import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_126565__k11_aux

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

def dom_11 : Nat := 0xf0f
def goal_11 : Nat := 0x99009900990099009900990099009900990099009900990099009900990099
def roots_11 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0]

def dom_14 : Nat := 0x5555
def goal_14 : Nat := 0xc033c033c033c033c033c033c033c033c033c033c033c033c033c033c033c033
def roots_14 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_19 : Nat := 0xf000f
def goal_19 : Nat := 0xffff9999ffff9999ffff9999ffff9999ffff9999ffff9999ffff9999ffff9999
def roots_19 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0]

def dom_25 : Nat := 0x3030303
def goal_25 : Nat := 0xff005500ff005500ff005500ff005500ff005500ff005500ff005500ff0055
def roots_25 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_26 : Nat := 0x5050505
def goal_26 : Nat := 0xff003300ff003300ff003300ff003300ff003300ff003300ff003300ff0033
def roots_26 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0xc099c099c099c099c099c099c099c099c099c099c099c099c099c099c099c099
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0xff009900ff009900ff009900ff009900ff009900ff009900ff009900ff0099
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0xc0ffc033c0ffc033c0ffc033c0ffc033c0ffc033c0ffc033c0ffc033c0ffc033
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xc0ffc099c0ffc099c0ffc099c0ffc099c0ffc099c0ffc099c0ffc099c0ffc099
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xf0fff0aa00ff0055f0fff0aa00ff0055f0fff0aa00ff0055f0fff0aa00ff0055
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xf0fff0aac0ffc099f0fff0aac0ffc099f0fff0aac0ffc099f0fff0aac0ffc099
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_11
def pairsG : List (Nat × Nat) := [(1, 0), (2, 0), (8, 0), (1, 3), (2, 3), (11, 3)]
def r1sG : List Nat := [1, 2, 8, 1, 2, 11]
def r2sG : List Nat := [0, 0, 0, 3, 3, 3]
def mpG : Nat := 0x3f
def pool6G : List Nat := [12142057095168]
def xsM : List Nat := roots_11.map (· &&& dom_11)
def goalM : Nat := goal_11 &&& dom_11
def NN : Nat → Nat
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x767389af183c7911125798bf00f1fb7f
  | 4, 0 => 0x183c7911
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfc0cf0cf00a0a303
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x869a84da26883
  | 4, 0, 0 => 0xa13
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 12 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x6f2da4a4d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff8e00e07
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_11 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_11 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_11 == dom_11) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_11 goalM u ys) : RunD dom_11 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_11 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_11 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_11 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_11 roots_11 goal_11 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_11 goal_11 := by
    have h0 : isConstB dom_11 goal_11 = false := by decide +kernel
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

end S_11

theorem low_11 : Lower dom_11 roots_11 goal_11 5 := S_11.noCircuit

namespace S_14
def pairsG : List (Nat × Nat) := [(2, 0), (8, 0), (6, 4), (12, 4), (6, 14), (10, 14), (12, 14)]
def r1sG : List Nat := [2, 8, 6, 12, 6, 10, 12]
def r2sG : List Nat := [0, 0, 4, 4, 14, 14, 14]
def mpG : Nat := 0x7f
def pool6G : List Nat := [6622940233728]
def xsM : List Nat := roots_14.map (· &&& dom_14)
def goalM : Nat := goal_14 &&& dom_14
def NN : Nat → Nat
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x74567b5861f8bd761d70052f0e657dcb
  | 4, 0 => 0x1d70052f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x20200505aa0141422220055
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x669b30da26883
  | 4, 0, 0 => 0xd13
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 15 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xa23d571a95
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3803e1f380f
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_14 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_14 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_14 == dom_14) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_14 goalM u ys) : RunD dom_14 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_14 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_14 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_14 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_14 roots_14 goal_14 5 := by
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

theorem low_14 : Lower dom_14 roots_14 goal_14 5 := S_14.noCircuit

namespace S_19
def pairsG : List (Nat × Nat) := [(1, 0), (2, 0), (1, 3), (1, 17), (2, 3), (2, 18)]
def r1sG : List Nat := [1, 2, 1, 1, 2, 2]
def r2sG : List Nat := [0, 0, 3, 17, 3, 18]
def mpG : Nat := 0x3f
def pool6G : List Nat := [1103823372288]
def xsM : List Nat := roots_19.map (· &&& dom_19)
def goalM : Nat := goal_19 &&& dom_19
def NN : Nat → Nat
  | 2 => 1
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x6a1f8264
  | 3, 0 => 0x7b147c0a59ab6d0b2468194f1d57fae2
  | 4, 0 => 0x2468194f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x30003f0000c000ca000a0000ff000cf000a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x82
  | 3, 0, 0 => 0xaf18b0ec671a3
  | 4, 0, 0 => 0x1633
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 10
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 20 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xd03237fc8d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xba34717f3c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_19 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_19 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_19 == dom_19) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_19 goalM u ys) : RunD dom_19 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_19 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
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
  scr dom_19 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_19 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_19 roots_19 goal_19 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_19 goal_19 := by
    have h0 : isConstB dom_19 goal_19 = false := by decide +kernel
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

end S_19

theorem low_19 : Lower dom_19 roots_19 goal_19 5 := S_19.noCircuit

namespace S_25
def pairsG : List (Nat × Nat) := [(1, 0), (8, 0), (1, 17), (24, 16), (25, 17)]
def r1sG : List Nat := [1, 8, 1, 24, 25]
def r2sG : List Nat := [0, 0, 17, 16, 17]
def mpG : Nat := 0x1f
def pool6G : List Nat := [27595584307200]
def xsM : List Nat := roots_25.map (· &&& dom_25)
def goalM : Nat := goal_25 &&& dom_25
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe0be1cc3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3030000c000c02020202
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 26 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x6355
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7014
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_25 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_25 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_25 goalM u ys) : RunD dom_25 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_25 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_25 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_25 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_25 roots_25 goal_25 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_25 goal_25 := by
    have h0 : isConstB dom_25 goal_25 = false := by decide +kernel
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

end S_25

theorem low_25 : Lower dom_25 roots_25 goal_25 4 := S_25.noCircuit

def isoMv_26 : List (Nat × Nat) := [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_26 : Lower dom_26 roots_26 goal_26 4 :=
  lower_iso isoMv_26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_25

namespace S_15
def pairsG : List (Nat × Nat) := [(1, 0), (2, 0), (8, 0), (1, 3), (2, 3), (11, 3), (5, 4), (6, 4), (12, 4), (5, 7), (6, 7), (6, 14), (10, 14), (11, 15), (12, 14), (13, 15)]
def r1sG : List Nat := [1, 2, 8, 1, 2, 11, 5, 6, 12, 5, 6, 6, 10, 11, 12, 13]
def r2sG : List Nat := [0, 0, 0, 3, 3, 3, 4, 4, 4, 7, 7, 14, 14, 15, 14, 15]
def mpG : Nat := 0xffff
def pool6G : List Nat := [12142057095168]
def xsM : List Nat := roots_15.map (· &&& dom_15)
def goalM : Nat := goal_15 &&& dom_15
def NN : Nat → Nat
  | 2 => 1
  | 3 => 3
  | 4 => 11
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xcefa1da
  | 3, 0 => 0xb1f536a68146b23d70ce933f
  | 4, 0 => 0xe525a3a2ca7ea1d2bc66d40ba0fae5aa8bf4bc2d67372ce64e07740f4a2698bc46a4896c264c4709188c1697
  | 5, 0 => 0xfd8d7772ef2c2d88a85dd04d61952de6366ccbf516bd30490c3cc1b2
  | 6, 0 => 0x57e3d3b0
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x55ff00f0ffccccaaaa00ffffaac0cc
  | 0, 1 => 0xffcceeaacc00f3f33333f0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x102
  | 3, 0, 0 => 0x603315430323
  | 4, 0, 0 => 0x54324d8b34839246a43468c441842416894184b46a3946543468474
  | 5, 0, 0 => 0x68394684b35016844d68435684395084324684325
  | 6, 0, 0 => 0x68434
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 12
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
  | 0, 0 => 0xc92f124cfdb3cb2a2690edbf36d0c92
  | 0, 1 => 0xfdb6b2693020cfcdc34dcfc0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1c7f800fffffe38a63807fffe38fe38
  | 0, 1 => 0xfe38fe38f800ffc701c7ffc0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 16 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 16 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 14 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 14 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 14 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 14 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 19
  | 5 => 17
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf25ef468bdb386049a070b5194c51dbf9158d81884514503815d5ad480d7527a7b9564e872589be95928e31257e3d3b05121868138f42c92338597cf2c12e6002ba7ab5512e32d2903f93bed
  | 5, 0 => 0xdb2daeb8d5ebc126cb5d2961c43dd8e2b37f3f509a7ddb1072cf6ba86d39896757e3d3b040208292365e6ce42c89b5bf2515589322bb9408129291b90fdaabe907006be5
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xa101851000210100000000010a1000610081100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x1c2e34351703408
  | 5, 0 => 0x46dc9237236dc
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_11 roots_11 5 s ws hint
  | 1 => checkCutEntry dom_14 roots_14 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_15 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_14 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_15 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_15 goalM u ys) : RunD dom_15 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_15 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 11 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 11 0 = true)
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

namespace S_27
def pairsG : List (Nat × Nat) := [(1, 0), (2, 0), (8, 0), (1, 3), (1, 17), (2, 3), (2, 18), (11, 3), (24, 16), (25, 17), (26, 18), (27, 19)]
def r1sG : List Nat := [1, 2, 8, 1, 1, 2, 2, 11, 24, 25, 26, 27]
def r2sG : List Nat := [0, 0, 0, 3, 17, 3, 18, 3, 16, 17, 18, 19]
def mpG : Nat := 0xfff
def pool6G : List Nat := [29803231051776]
def xsM : List Nat := roots_27.map (· &&& dom_27)
def goalM : Nat := goal_27 &&& dom_27
def NN : Nat → Nat
  | 4 => 1
  | 5 => 2
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x86753f20
  | 5, 0 => 0xc60a764c2543baa6
  | 6, 0 => 0x9d277db1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xe0e0e0ea0a0a0ac0c0c0cf0f0000f000f0050505053030303
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x1ad2a86a14
  | 6, 0, 0 => 0x6a54
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | 6 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 28 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xefba99ce2f00f8456631d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xef8ab8ce8f50000547317
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 10
  | 5 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd5ae1594cb9141e89ff375079d277db19ad1e5af85fd075549f520c83d98e66c0b3ffa3901e5031e
  | 5, 0 => 0xdfc18511b57ca9779d824dfa9d277db19babb3e27ce430df7ca810b7747c911a6a603d986a5fbd6e5ca6efbe39a06135256ff9441a9db4f60650cdc405d02eb9
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1840000080004202000b080a100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 15 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x36b0b408
  | 5, 0 => 0xb2cb64525922
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_19 roots_19 5 s ws hint
  | 1 => checkCutEntry dom_11 roots_11 5 s ws hint
  | 2 => checkCutEntry dom_26 roots_26 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_27 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_19 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_27 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_27 == dom_27) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_27 goalM u ys) : RunD dom_27 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_27 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 2 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 0 = true)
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
  scr dom_27 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_27 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_27 roots_27 goal_27 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_27 goal_27 := by
    have h0 : isConstB dom_27 goal_27 = false := by decide +kernel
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

end S_27

theorem low_27 : Lower dom_27 roots_27 goal_27 7 := S_27.noCircuit

namespace S_30
def pairsG : List (Nat × Nat) := [(2, 0), (8, 0), (2, 18), (6, 4), (12, 4), (6, 14), (6, 22), (10, 14), (12, 14), (24, 16), (26, 18), (28, 20), (26, 30), (28, 30)]
def r1sG : List Nat := [2, 8, 2, 6, 12, 6, 6, 10, 12, 24, 26, 28, 26, 28]
def r2sG : List Nat := [0, 0, 18, 4, 4, 14, 22, 14, 14, 16, 18, 20, 30, 30]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [28699407679488]
def xsM : List Nat := roots_30.map (· &&& dom_30)
def goalM : Nat := goal_30 &&& dom_30
def NN : Nat → Nat
  | 3 => 3
  | 4 => 26
  | 5 => 12
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xad538667a20f3e8266470268
  | 4, 0 => 0xfdaaaf94f07cf129e6d16281d727352ed3935756d0d80e9dcbe2ed49b8ae3f5eac6889989b03c7a7990b9b0d943eba59918371a08f157d728b5fb5967eb331aa749c160871e0cd4f61c2f0b0400a2fe0322ed3841ef579d31b9aaadb1903966418df622216d5ecb4
  | 5, 0 => 0xecbe9476e7827bf7c84f0f71c593c6b8bc639874ad69f7798dc753288908f2205afd4e8e571d9d083c68d64534c5e7fb
  | 6, 0 => 0xe17a4c91
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa2a2a2a31111111002a802ad55500008088808955544446a802a8040404040
  | 0, 1 => 0x808080940014002aa22aa244004400a0a0a001414141408888888d5555500
  | 0, 2 => 0xaaa0aaa151515150280028055554400a0aaa0aa000001542828282c4444400
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x4194c811988203
  | 4, 0, 0 => 0x238c54205314404d142342040a8d04204cf4205c94405c642354c4218054105464405664204094105494404c04204e64
  | 4, 0, 1 => 0x204e94204d54a0546424cc54229254428c5420666421a2544054940a8d24
  | 5, 0, 0 => 0x11462a102a3254040a928040546425c2a3280813450040b8c840d94652342a32902a331481518aa0204c04
  | 6, 0, 0 => 0x205464
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 31 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xade94ed01b7e0001b7f12fe48068
  | 0, 1 => 0x5216910fffd480a442978ac4bf92
  | 0, 2 => 0xffebdfd5a0be80a5f406d5a1d480
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xefef5e4397fe44d793e5fc6831e0
  | 0, 1 => 0x10131a0d7931a0e7839f8286ffe4
  | 0, 2 => 0xe7e3dfc0003fe4fffc01b181f5e4
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 24 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 24 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 24 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 24 then wireAt i else 0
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
  | 4 => 23
  | 5 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe9564709e17a4c91d6c102cfd357723ecb7cbaeac8c87686c4e6c204bd212104abaf0da0aa01aa0c8c419b908a5f05bb674424c263a7ba1b5aa792f53f383516315d9a8e2d9ffeca24531d1e1cd96c1919065d3c0ae0a10a04b078cd
  | 5, 0 => 0xe374b20ee17a4c91de11ff24c9b6fb73aeb30c78a757d74d8f106827586372364f93a7ba4f65886136e74ff5360efcfa268f6411
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xa101021014010106101000000000184101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x18e45551a0b4b13288
  | 5, 0 => 0x124a289251
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_26 roots_26 4 s ws hint
  | 1 => checkCutEntry dom_14 roots_14 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_30 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_14 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_30 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_30 goalM u ys) : RunD dom_30 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_30 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 26 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 26 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 12 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 0 = true)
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
  scr dom_30 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_30 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_30 roots_30 goal_30 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_30 goal_30 := by
    have h0 : isConstB dom_30 goal_30 = false := by decide +kernel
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

end S_30

theorem low_30 : Lower dom_30 roots_30 goal_30 7 := S_30.noCircuit

namespace S_31
def pairsG : List (Nat × Nat) := [(1, 0), (2, 0), (8, 0), (1, 3), (1, 17), (2, 3), (2, 18), (11, 3), (5, 4), (6, 4), (12, 4), (5, 7), (5, 21), (6, 7), (6, 14), (6, 22), (10, 14), (11, 15), (12, 14), (13, 15), (24, 16), (25, 17), (26, 18), (27, 19), (28, 20), (29, 21), (26, 30), (27, 31), (28, 30), (29, 31)]
def r1sG : List Nat := [1, 2, 8, 1, 1, 2, 2, 11, 5, 6, 12, 5, 5, 6, 6, 6, 10, 11, 12, 13, 24, 25, 26, 27, 28, 29, 26, 27, 28, 29]
def r2sG : List Nat := [0, 0, 0, 3, 17, 3, 18, 3, 4, 4, 4, 7, 21, 7, 14, 22, 14, 15, 14, 15, 16, 17, 18, 19, 20, 21, 30, 31, 30, 31]
def mpG : Nat := 0x3fffffff
def pool6G : List Nat := [5614009782531]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 2 => 1
  | 3 => 8
  | 4 => 143
  | 5 => 989
  | 6 => 1152
  | 7 => 279
  | 8 => 24
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x3ef49791
  | 3, 0 => 0xf72b3816f2e8e6f5dd9ddbd8d8202e69bf4e5c02b4fa45b9aaadbb8b4c0f66c0
  | 4, 0 => 0x789074497784fc8771e213896da8908f6d30e63e69ac90036893d56d6618ae3462e5c4f55f55902d5f3cac0d5f1736ed5e96c7a85ceba7165aaca35d58e7ca3356bc3a5c50ceddab4fefaf044e71f4434d4fdae34ccbd3e34c46646c4a88031d4a380ae346b0fc4a4504fa70446c2567413cc8f740316d173fe174dd3d5c096e3cb90a0f3aca7a823a99e84b3840824c35f33189354ccd13352685e83516ca933153b61b30ac1169301b55dc2f991d242acf86122aa5098b2571d44b21e46cfe219474c41ee665f61c3d47121993215f12f859921226e4630d30258f0c73347408facfc2082f11d10446074503ddda5b02af4f9b0201736c016a14bd0003b624
  | 4, 1 => 0xe5d4e712e56d2a6ee48c8f70e3c714a9e2cd0205df8b7bb2df3b4666dc818066d48ed33cd3131c0ccee31636cda53e80caa3b49fc9dbd1f7c6930017c63744a4c5a1ebe9c4961625c20aa7d0c1d2a92cbfca610cbfa71955bf1868b6bdf95dfbbaf74f5bb7ccc253b697b047b6427a80b1a971e3af410a8ead762c4da8cbd816a7fb764ba388557ba34e2aa7a2001e80a18a9a189fea83389bf356ea9bf28006998f880397a9e1b7976bcf1095d47c5d9555c7dc939d41089171b13191376b8c9056ceee8f292c348968a6df887290c486e0d5868350397c8301967881bc70658145ed13802841f77c2f6c3e7b96b95c7b83f356797273ca791f4c2e78f9a376
  | 4, 2 => 0xfca98aa4fc26074efc107102fa62df93f8b939a8f5c5686af3cbb0f1f27f6816ef3d39e4eb80c4a4eaae3defea763f4be9ed0dc4e84aaf74e6448e65
  | 5, 0 => 0x108e8166102124a70fd12c6d0fcc33910fb2593e0f9f6fe50f553a0a0f45b10e0f3332f80f30b3ef0ef71bff0ea2ff250e43665f0d8db9000d73e00e0d2582e00d177c360c8d167c0c17d6880bea9c510be2ff9d0be11e820bd0be810bab56430b93133a0b7e1f7e0b6e4b540b4786c00b285fcf0ac6c2fd0ab02a690a316a420a0471f709de0e7709a6e4c9099f6713095a4f000843c5b50818bbb607c24fa1079c9f150759d00a07376f060696b47a068cadb7065358a605d0f4ba055ae22b04a54cb2049e7480044269cd0433164b02bea3a2028d8dc9026eab680259acfc0256340702440df0022b489b01cb45fa015ac465012e4bcc011ee826006c2aca
  | 5, 1 => 0x20ca75f22090f9612079de5a1ffd44111fd0bd051f762b251f707d071e4bea3a1dfeff591da52d2e1d98c7671d7b85fb1ccf49851c530d1d1c4507601c3111721c0f04e01b6a42fe1b5392cc1b0fab5a1b07d4a31a5f2cda19b6d808195ef8ad18f609d3188ba610184b4f6a181f3b62170044ca16cebe0616c27ce916ac27f0169b26a01691577116467f2c1639f98b157b5fb81549e10015215e8c151722e41502474814ba81fb14a4bf5114a36128148fdca613f52a3e13e00a6213db9d6b1379a5ec1344ffc81340a3b912f5ceb512f5078e12e343e212ddb60a12cd6a8e129daec5127f099112644ccf12455bee1234bcd911b76eea11254d7610be2b75
  | 5, 2 => 0x34f234e5345851633444e0453425c03e3414737233aaa466330ad68c32fefcb532dfff0e32cc43b732bade5232a53dde327b22ba3218b95930d36cde30655d6d305e0dc23038c78b2fad35a52f6879122f6424d42eb8fbea2e301bc22e095fa52df142902db9676b2db32e882dae3cb02d9bc9762d7f9de02cf6f1512c664b812c048beb2b70399f2a3e042c29794156296dae902924804d28f6dd6a28f062fb28229e5427fb480b26b8075326a6628825f1a7c5258649662567705d253c8d4524eded6824cc791a2471ec82245eeeef23cd66f523bdfb5f23553e58229a06462286af7e22759007225f2c9b22513b582216b2e021e7177d21c2b4cf21809c26
  | 5, 3 => 0x4546a44d43ff60bd43ec236043c2ad6b439fe5f64397c50d4393fe12435d3e9c434b9f56433f5e394325047c42d5b7f542a4ecff429665b74252e06d420b094a41be2f2d4194050d4076b83e404c2ecf4027815d3ff4556f3fb3b1923f56fa223e87b1da3e2a433d3e0331403dabbd553d5169863cca87883cb659a33c79ae353c5b39773c0a7f3e3bb340103ba099673b86da013b802c523b7ec8323ae2c66e3ad962c13aa42e2139cea413398bd65c39874fe33958128938a0d9c3388af2e43869b822385b2f4a3844b75638145330380b19ee3802edf837a3143c36cbf8af36a030893683e13a36515015364e0ed3360c86a936092c9235f01ed8353d300f
  | 5, 4 => 0x561191a955c30917557b48315534d6b954e4de7f54834e2c5447c6665444c0cc5429208b53f668af53ca472653a7b2c95352c0bf530cc27551fa5b525181d1cf517c22f25155fb9251441b2e5131d99550cc73164fc7e1b54fc5d8514fc282044fb1bcc14f9f96d14f8c34314f41f03e4f10c9314f0bdec04eda9d7f4e8e4b154dfa1e074d1582a14cd800f74c4a68fd4beaeecc4b54c8214b4887044b483bcd4b2130bb4b1280544a8f205c49a768a7497761e6496e0c11494fe11b4940862f48cfee6d48a3fe1f4873801b484a15a64797d532477bd8d0475fccb9473caf2f47139f4746a45e9646336c0845f9931645f24bfe45ae8a9d459759e8454761ae
  | 5, 5 => 0x655e29c56534ad9965134aa16507d43464f391dd64e417dd64a4497764697cdb645d49a2644bd7a363c6b1f863abbb9f637cf8e0631d11d9631b226c62e7baca62dc445d62d743836269c1226254430f60f1820260f0f2fe60e6ce8960ac258160555f10600d840e5ff5046c5fe540235f46b2885f3067ee5ef73a5c5e0bbb295dd00b4b5d4d59b45cf12d0f5cefd1bd5c91a9d45c7470755c26afd75bb0db945b51ac655b0003775a3ffb2d5a2afe0e5a09f1b559f1e15f59d17f7a5973f783590adb9458d4a9385884b0fe585ab11e583d2180580ab8e457ae0b41577d3a3d576d2946576066905724c9da57106e5656d08d16567b1d0e5659fc3d56271f98
  | 5, 6 => 0x76cc2ca576c9f01276aeca6a7658bc457653b34875e861b175af0ca0759869777578e8cf755f146674db53f774ba569074acb43373baf77f72ebc10172abd1717281245c7240de9071b5807b715a8f4e70c581d0703514a6700362d86f8e2f9b6f61e55f6d879fb16d80c5146d26e3de6d10fcff6cfec8766c9d4a966c88f8136c87a2c56bd30ceb6bcdb8a96b7a091b6b263aa46b21156f6b0b711e6b09eb556b0137bc6ad11d356ac907f66abf59896abc56b66a9f40d06a8dceb46a4f231a6a0152a469eef2e56981a58d692ce4e268e9d21f68de5b7e688ddb4168623edd68183d6f672b47f967207c4467205fb86696fca6665fd57065debb2a6569cea7
  | 5, 7 => 0x866d56648636d053862a720086022d0d85f6da9a85db959c85da79c685a6e260858517808577df1d8516a3de8515425e850bb2ca85016c0f8489a7de844be26c83c99783835dca3e834c4f4683154a2f827797ac825b452082384cb881e44c61819070d3814078998139096b80e031798089befe8032c65b7fddbb577fb1695a7f91412e7f7efec07ec39a9b7eb4feba7eab50cf7e5f90477e5799157e34bff97e151a927df004ad7de0f6637d9f87fd7d724f037d6831ff7d65e3dd7d4386047d18a2ec7cccb6aa7c8136da7c4e02297c313ea07bcda38c7b87c1507b7038827a8413c97a742a737a691f507a3494b87a341b8f78b7128a77f376e7774f093b
  | 5, 8 => 0x978f3e419749b58696e538eb96d80088967c6321966dd049965e3ef095e9c94995b4931e95a70d0c956787a194d17ae594ba528394ac70b1947f2d5d93febed7939fda8d939399709362efa89309f9df926349879236f94e919cdf979167ec03915b523c90fa8f4490aa970a90a85a0c90289cef90088b098fe72f958fcef1b08fc412638fc144198eceff6d8e7f07338e5a26e88e21055d8e0237068dfd0d188dec2a9e8d14db958cce4a8c8c52cd928c2106538bf23e968bd6f1218b58921f8aefff6b8a4664f48a3ddb858a1373e98a05878889f632d989525dc28904a3da88fba3c088cacae78888d642885a9649882dbce487fec3fe8783325286c2235f
  | 5, 9 => 0xa80561d5a7b0b336a771cb1ca769f465a75ea1f2a70ea9b8a6ecded8a69f53a2a6852db1a5fbe483a5abec49a559731da4f19848a4acb9dfa48dcf3ca47ea0e6a4599ddaa413cea1a3fbee00a3e94bcea3cc2a66a36ebeeca358af0ba2a4e131a25ab0afa20ab875a200f1d8a1b26623a1b0f99ea15aa8a9a12de2d2a106df13a0c570ada04f95c2a0429925a02f20d8a01bd3799fdf289e9f57cc059f0bd2f29eda165b9e9621329e2e6bf79e17094e9e0fceff9ddbe46a9cace4569be43f289bbc800f9ba669d39b77c60e9b67b1219b4e1edb9b0531fe9a229fac99310a1c992429a498fdb64898cc38cc984cbc139831c5ba97fccf2d97e03f409796f1be
  | 5, 10 => 0xb7d25961b7a2cfd0b794b7b3b71f9c05b685b965b66a567cb6429437b55ce1feb55c0f6bb5554710b5496d39b5054ed6b4cbe764b4a25847b452600db4472b31b3e3e26fb3c5619bb3a5ae54b3714d10b34c4a28b334e948b2f4da60b2dc191eb2316befb2302eedb22aea43b2259218b21b9b5ab201f8d0b1e173b5b19ead07b17fc3f1b12e98dcb0d40c44b06867c6b05439e1b053ada7b036c6c5afe6ce8bafd06feeafa85f7caf3e79a5af0a0823aee9d5e0aedaf957aeb09810ae7742ffadbd9d21acf11155acef788bac9bb439ac865562abfdd1e0ab87eba6ab5236c0ab1aa48caada7c2caa9c266aaa8a83f2aa0f4e08a9a23ed3a8cae379a8b52cdf
  | 5, 11 => 0xc79114d1c784bf72c6b4b0b4c68c7b9bc684c22ec62c08cfc619686ec59f7054c539ecc3c4ed12a6c4a525c6c46d39b0c3d7fe28c3960b31c3309f49c2ecde76c2e6340bc2e03103c2dd4d63c294022fc27995efc2787dbdc268766fc2406218c23d4194c2187e35c1ac6e51c15454a7c0f287f2c0beea97c0baa434c0b57810c02637b5bf7ed0a6bf4d3f7bbf218c4bbf116668bef2a85fbee66742bed19411bec6f81bbec69105be8d99d1be819b9abe14abaebd919cefbd1ff2a2bd14796bbcd0cb3fbc5e750fbc24e669bc147ae0bb392e11bb1091edbabcda6eba154e4aba0e9a90b993b8f9b98e6ee1b94b2bdcb949e926b8e88f8fb8919489b88d7051
  | 5, 12 => 0xd7aa5b8fd791cc6dd7649236d75cf582d6dd7474d69a0e2ed6859b08d66f7c6cd638703ed5f2234dd5d981a8d55fee01d54db4fbd5320e2fd5061de1d50055fdd44f45d7d3ff4d9dd3f9f4f4d392b19bd3602076d3076f99d3067e58d2f83c1fd2df3b97d2ce482cd2b7775fd25314fed210aa5fd1aca9c4d16e7998d168ca6fd0c2e9ffd087710dd0278527cfb72f26cfad0c30cfac3e12cfac10becf42e9c1cdbe03d5cdaac422cd659938cd6054cacd448c30cd2c40a9cd11d7c1ccd9da6fccd8d800cc19170bcbdb01becbc9204bcb98e376cb6db843cb3eec23cae8f947caaa99d7ca82281dc9dbd1f7c9c53c52c9af71e7c94bcc17c9360c85c8731909
  | 5, 13 => 0xe6b63908e68f9cd9e68ef1e5e612c726e5ec03ffe5e122f8e5debecee5d922bfe47f23d0e463620ee39e4190e37036a0e33c6787e32d20e7e2f3cbd6e273282be24774fbe2261dd5e20c944ae1f77cc1e1ece0cbe1b3ef70e1788bd0e11c811de0dfcaf0e0ba53aae07cd826e04e2e9ae026d851e009d28bdfeaf45edf559350df294f84df1e2540de57abefde3d210ede05a927ddde42b4dd4c0c5cdd3164cfdd00fdecdcd91a8adc58652edc36bd51dc13dc83dba2a42bdb2ec0e5dae0557cdadec8abdac92837da53ad53da3ca3b2da1b0d83da067800d9cb1549d9bd5c44d977a263d9714bb8d8c8403fd8b12adfd881f81bd865d4a5d80c5685d7bea153
  | 5, 14 => 0xf70a9559f6efee76f6550814f5f9255ef5d62cf6f592844df54bf1e1f5428c13f53c23c1f4c45e9ff49c88f2f4114e62f36f3136f36c4e4cf36b6ec1f33b99d0f27f6816f19f46dcf17e51a9f169f3f6f0b6832af0b5b4bbf053bd3cf02d0677ef8b3e3cef3e641fef3011baeed53009eea1c870ee799f19ee3a5497ee1d7d6fedbb4441ed6e99aaed6b4c07ed6a8ea6ed456c79ed01baa7ecfb3bf7ecab4cf2ecab43bdeca64ae1ec28d9ebec0aef46ebec8d6eeaf9a24eeaee981ce9c5f610e99cb7c3e98eb8e9e98a56a0e978f53ee951f17fe90a191ee8fefd24e8b05a47e8aad5d1e869ec8ae85836cee812fb56e7c8d2ffe73e96f6e70ec31fe6de8947
  | 5, 15 => 0xffff033aff9fb623ff9a7602ff8df688ff42e38ffef2eb55fedb07bffeda59cdfe3f4e7afc973468fc6a1b67fc13bea3fb51c0b6fb508ec5fb30accefa3ae525f9e9bf73f9d9fdd3f9c69828f97975daf9731cc1f91f1eb0f8ff6a58f8f993c5f8e0d45ef89f4c4df7f5da6ff7e9c2aaf7b4d294
  | 6, 0 => 0xcebdec00cc0441b0c704be10c5fb18f0c57b3560b8f30340b67b78a0b442f0d0b10335a0adcc96e0ac1b0090a94d57a0a52246f0a331e840a2eeead0a1251eb0a09a3300a0678140a01a7bf09f7608009d46ec509c96b1c09c8039f09c259b109acb93d09861b930962503908c4c9e208a0ed4a086945a308677c81084c3d5607658921075677600736c06206903c1806487745063becaa063034fb05d0328a0582064b0508c39b04efebed049871030452801e044e8a8b037ed7a603567674032e4c67031119f302f6769802f13d2002de313002dd0210029aafff027ebc0402440df0022ec3ca01f87ec30106501600dfd25500b2a1590080bcb5002afb3f
  | 6, 1 => 0x19142d2018afb5b61890669917f4141f17edaa2417e0175617cba0b017c271a217a898b01792c8a71787ba781752c815172a963d16b26d6f16ac27f0167f9671164c8f2a1632839c1606888c15fd83de15f6cd6615d4d49615b4877f1584dc5c157282eb1512861014aa60b4148fdca61481fcb91440916314392a991434b78c1406f3c513f0992913db9d6b13a99bce1359a39412d7a9791286439112644ccf1258fa5c120902221202237111e674b311dd5efe11d40a8911ce01b211b0f688118b1caa1140864a10f82fb010d3ada0108c470f0f60692c0f14f6730f0a69570edcab7f0e67ceed0e5227780e44cfee0e2859370df4d7b40ddb4a700d8b2f16
  | 6, 2 => 0x27e8a41227d9e5d027b20cee27b03e9d26de647626cd53b026abf019267c5f24263ae227259b0510253c8d452509bd3924b9c4ff2493e57c2404385c23e71d9d230f157222f1a5af22c05eb222b77649221f2ad6221be99c221a68b121ed36e9215f04ed213ea6fb211f045b20186dc21fa0c2631f6f40031f33bf081ed97be71e9919101e4e019a1e14c3041dfeff591d85073f1d5caf061d43b02c1d2a87571d153ea81d0cb6cc1cb457561c9905711c8abcb11c4e1fac1bec3d921bdeccfd1bbe79cb1bba387b1b8ed4c31b8933b41b4de6391b311f2f1b298c871afefac51ae7e3481ae126f51a7aea9f1a5f2cda1a35aca81a017b3719dd3354193339f9
  | 6, 3 => 0x3639448d362ec53535edb46b35a803f935a4f2413597aa8434d8e96534d5a4a7349a0a603427ef62341abc95341797b43343ef3c3335c90a333146c9332722ff32c5589532bf265832b20cea329928c8327f25c63214d03d31ce4fad31b30f0031b0961f3099c8be3093e073304b6b902f7e16752ebcd0712ea9cb292e6cd8372e440af22e322e792e2fcfe22e1485e52d72d6272d27906f2d22df802ce584b82ccb75d72ca7dc8f2ca4b8e72c91409a2c8e2c062c8b85702c4148602ba71cdc2b911d912b3b99c52b3abacf2b09f57d2aaf2e282a79291029b82ef529567bcf2954358a2912455d2908e9c428f61b3a289e87ba288ab7a828389c4c2806214e
  | 6, 4 => 0x432d966f42ed95dd42da884a42ceccd341fec9c441ea139541d7ccde41bf01c041ab8cfb4144916140a33cfc40267d1e400fd0b83ff7a8783fe00d1e3fd684e43fae69ea3fa373bf3f83a28b3f04b5ad3eb4bd733e8d0a053e87b1da3e8300eb3e5a78e03e5616813db61c2f3da0d34f3d5b95583d26f7653caf3cd13c5f44973bfb0d3c3bb57c343b6583fa3b12b7d23b0cbf523b0825803ad962c13a83da8939da604c39d7638839c2a5a139988c1e398c4b01397f991a391cb61638c0c70e3874da31385ff1a238584ab2383e85e138386ec03824e1f737cb182937b4568237a7e5693758a0b8373c9bee36fb8ce236eca3b436ab94a8364af26136427929
  | 6, 5 => 0x54a7035c5487a891544d3e62544b0163542eee3e53f9558e53e4b863539e51a6536fac8a53326c67524272ec52035e675201901651b5d46851b0917250d91738502291934ff15e874fb6922d4f887b6f4f39512e4f287df34ef621f14ee958f44eda9d7f4ec8ac524ddbe63d4dc2326c4dbc69e64d08c7c24c7570c34c71d22d4c6ce0bd4ba6db5e4b54c8214b4887044b2130bb4ad7f59e4a7a0cb549f33c60492ae4c148fa91e048b1406348acf5f848a9d68f4860d8f5485ac302484ddcdf482bbd394810e0bb470d064d4702cc6846bac6f4464a8a8945ea42be45bdca25458edd0645887a7a458810cd454fe98a452f662344fdc1db44407b33433e5672
  | 6, 6 => 0x622845c061e28dbb6194c181615ec7de614a21576100d2ab60e89cda60db79055ffc20845ff411525fecd8325faf4cd75fa419185f698f5b5f40deed5f1997215ecaa8dd5e7940db5e2e0e305dff4b715dd1f3985d3e4bb25d124d1c5cfe4b205caeb9bb5c7f5a7c5c6c68ce5c3817095c0f2bf25bb0db945b646e915ad7b1ba5aba46d75a5ab34b5a288e6659c0120a59bae46d5973f783593f1a0d58ef21d358c4057b58bbb7b8588eb700587b36cd5863a674586185385858c9225808d0e857d0221257557bc35733ff205731a6be570cb99956ded911562d394b5624e5655624a12755dd411155d6418255b0bea254f4385d54ea5b3954e2877154c04dc8
  | 6, 7 => 0x6cdef7e86cca6e876cbf40b06c88f8136c1a68426c10cd336bb925a86b86c1a56b7860cf6b4d37b46b4785ac6b36c96b6b263aa46ac923626a8a17b26a6a3d426a62593869eed86b69c1a6a369b5a43769aa1759699384916964b62d695baec2693dfe6f6921649a68d445576894208b6861280068554ed3684073cb6834528d6823aa8b68112fc66805072c68020aa367b21269679d2b4c6790e0a76789a0a2678506d0674d49286740e86d67381705672b47f966f5d4c366eeaaf466c05c7166b4829a66706437661f7c06655976f96554e91f653ad061652cfa4664e417dd64a41e3163f3ec2f6377fabe6338a86062ac58b9628f69c0628e356c623f7186
  | 6, 8 => 0x7b0a38c47b03695f7a7f9d317a3466c27a2e1c567a05035179d9cce879ccae68795d5bb97924cb76790fcc1b790d637f78fc2a3278eeb37d77d6f15077ccec0c775bc21077571121770aa11377002b5076c43a56767d40e57635e3e47616911f76043f9c7602714b75d6908d75a020c275777330756c38e075611ce67530972474d7a45274a22627749a33bf747db29373487a437340a909731d9bc07313142072f111a772ac147b7296f77f727696507231c770721d976f71fb98f67106a35070fbf55970c581d07004d24d6fc3c3416fc37b3a6fbe85c26f8e2f9b6ee804bb6eccc40e6dfd2ce96dd999856dd3d4cc6dccef076db314ae6d6979df6d10fcff
  | 6, 9 => 0x8aad29b38aa16e3c89dca57d8994ada489238c338875de658852e2f6882dbce48792cc90874fc819873e3df286ffcfdf869a87a386907a1c86864a378681984f863651fd86202099860be58986022d0d85ebe5bb85b41e1c85ad9f7d855da74384de668884dbad28848f2d80844be26c84461fa884202462831993cc82b2d6b182ad89a9827d4cd48185509981549f8a81290f5480ee5b048042be69803835cc7ffc9fb27f9db9927f2d10727e7aa9ac7e5e5e027e1f621b7e16f7ce7d991a127d8a6e3d7d692b8c7d674b5a7d3c18587d2ea07c7cfc17c67cb5dcfe7cb1c7547cad591f7c055cbf7bea391d7be04e037bc333447b898f247b75122e7b10d273
  | 6, 10 => 0x992a284c991745149903b80f98b3bfd5987c71859879f64a9831c5ba98101d8c97ff272297ca190497c4344e97804204970f7ce1970dc0e896bdc8ae96acf5b0966691b996512ba0963a187095ea203695e579eb957d5b82957a8dac953c154d94f5a95e94db692b93de5da89323080a92685561924fe664924e7c6f923e4ecc923bd70692132a4391c332099120ff8190f272e990bab8e7907ab855906ac0ad9036e5af902ac01b8fc44b848faca99d8f95943d8f7719398f1041648ef56faa8edf0e588ec76cc58e8f73028e3f7ac88dc9ca128d8107e88d53e5ca8d406f6e8d02fe748cb4ff0c8c8a9edd8c30eaba8bf3ad5b8bd362c38b78a8db8acfb678
  | 6, 11 => 0xa671209aa6319f7ca618f7caa61484bda5ec765da5b99967a5895e1ea58631cea5764ce2a54e765da511d578a4ee7878a4e4dd69a4832975a4815b24a474be7ca44ef804a4404c18a31deeefa2fd4662a2ec7ba5a2e1b633a294a35ea26a994aa1a77d80a1295e5fa106df13a0691387a05917069fee827c9fed01919fdbc5ae9fa71f8a9f8f81d09f8892d09f5727509f4563a49f29eb7d9f18a5ac9ee129539ecf79869ea170819e3021749db788b79d735b439d6490219d560f339cc7272c9cc58c569c8344699c4c4a2b9c334c2f9c0cb8969c04db8f9c018fa79b383dea9ab69df19aa586219a49d05799efd8c299d5ffd099799bf8995bcc94993c2200
  | 6, 12 => 0xb644fed4b6429437b5bf711db5affb01b5ae093fb5a5982bb526a223b504667db4f1998cb4eee7b7b4da6ba0b48a7366b45d67cdb34153fdb32780e6b2e59a62b2362a14b22a80cdb2259218b1da8893b1c9901fb19ead07b0f90be9b0d40c44b0ab0186b05d3702b04ad600b0493d5fb00386e8affef0f6afaef8bcaf985b94ae8e567cae4f56abae466457ae2bfb96adf59f28adc5e35fad84b5e8ad6b3c54ad0cb583acd395b3acba9654ac831903ac4974e3ab729781aaae09fcaa63d97aaa13e140a9f3fc07a9ca1ae7a8fa3b6aa84ee598a84e5d54a84bc1f0a8401494a820998da81f03bba818b9e6a7b89cd3a7a3a5dba771cb1ca766c1dca679209c
  | 6, 13 => 0xc580995fc530a125c52bdf89c5193d57c4cbd7e4c46d39b0c40533fec3bac07ac399fc09c371f881c3550988c338d00dc305114ec2c663fdc2a498ebc24fd42dc1f56236c17e9032c15dd4f2c15454a7c11a8a54c08e11f7c08a78d1c080709dc017fe78c00cc428bfde204abf8e2810bf611c77bf4e8096bf0c2df5bec8b013be0b56d9be04fe4bbdff1addbd358ca0bd19be05bc9c243ebc7e1064bc7db09dbc5053fcbc3ae2e6bbcd8627bb7d8dedbb36063cbb11735ebabcda6eba6b7f67ba240f09ba1b872dba0b219bb9fde938b90fb1f9b8dce852b85645dab8064da0b7dddbd9b7db8ad8b7d94207b7d25961b7c8edd9b79cda91b7114deab6baf38a
  | 6, 14 => 0xd3e42a89d3e33b88d3b3b2e3d3afd9f1d1ea9a3cd13e41b5d0ee497bd0cac924d0aa9e98d058c2fdcff4476bcfd428f6cfa901b3cf408db2cf262a2bcf024ecfce706c7dcdc2b693cd7459a3cd6718f5cd643b18cd5388d7cd38d088cd18549bccda3fecccae4e91cca6d3d6cc71f07acc59c83acc5997f6cbe126f3cb867495cb31a36acaef5cd6ca7b43ffc9e17171c9c21f68c9b6acf0c9b38948c982ef46c942eeb4c93a6d6dc9290f44c9192637c9061393c8fbb0bdc87d2204c84b296fc847b21ec7e8f9c3c7e0e7f4c7ca64a8c7b5e19ac7a91225c79fd8e8c757a961c70081e1c68bac40c683d943c5cc6c5ac5c7147ac5b43df8c59d8858c5876883
  | 6, 15 => 0xe1226d8ae0d24dcae0ba53aae0a6e08edfdd9d34dfd4cc59deb3aa42de93520ade558ff2ddf9607eddbd2957ddb9e9a5dd5ad405dd3b36fadd354d7fdd2d21e5dd04b75bdce55545dc9421d1dc4bd9bbdc374a39dbea9b31db6c812ddb1c88f3daff2ab7dae162e6da9af8d0da7947a2da5c3dc9da3de59dd9e1c4d2d9e0dc3ad9be0d32d977a263d96e14f8d905cb53d90524fbd8fffa53d8f3a0ead8cb80dbd8c8227ad8b5d319d881f81bd86f55e9d8650584d792aaead783507dd70a2004d6e1ad6fd6c81113d6b52663d68e697bd6614fe0d6284c07d60ecb5fd5b3ecedd5a5e736d54b7ac8d546c9d9d532a1bfd4d59fddd4051ba7d3ffd22bd3f9f4f4
  | 6, 16 => 0xf11341e9f0985d58f08d01a5f087d1edf06a1627f00ddb61eff37375efa62eabef221a59ef20a52dee981ab0eda2a1ffed4abc9cec21996debb6c2cfeb633606eb2cc89feb1ee73eeaf8dcd0eaeab69eeadbca4aeaceef04eab5abb6eaaab60cea9e0b8ee9ef3feae9e36613e9b4a354e9af7976e99f47b0e9905d37e951f17fe93c3838e939c8dfe91d4d95e8fd1528e82bb86fe81e543be812fb56e7c1714be7ad8b01e75b3439e749c6cbe6d18551e6a6de37e6a21aefe6029b23e55468e7e4d5abeee4d0ea30e4c86da3e4c3a4fae4bcd0e0e4a27a01e46cd8a6e445cf29e4407304e388d664e332acd8e330a9abe32781ffe22aea8fe1c6850fe1753ab8
  | 6, 17 => 0xff57e979fef4b794fdff781dfdd9677ffdbf778bfd71b48ffd3d8d31fd257e0cfd1d7b6bfcd585d2fcc35771fc973468fc2b0dabfbf568c7fbd43238fb5d4ea8fb4f6155fb11b65bfaff691bfafca811fa918734fa8edadbfa8e305bfa5d3693fa3867e1fa3008b4fa2f0ec9f9f5da55f9bff6def9731cc1f93749cbf92c8e49f9057406f8d6a98af8b16a8af8a656a9f8944fcbf8634b04f8352cadf831a6bcf827fd89f806ffa2f7c91738f764a877f6db9287f6ab19b3f640b194f623c665f610f5cbf5679983f517a149f494874ff46825acf3cb096df3801733f36a77b0f333b5c6f2f91c68f2f25eb3f2e09fdcf297a96ef26495b0f1779335f15c0ec3
  | 7, 0 => 0x34b1055a34ade1b2341309da32db405e32d3405c32ab719231c1c23630b117c62f36eac22eb518e42d8b7e212d2c60c42cbb36c82c5545952c50a23e2c4f21532beab29229d57b05289999ce27b9bfe1277868ce25bdec56258c480e2565d7d1251e67732515df972493e57c242c38c622fed1a01fe940211e754a051e69702e1e3bac671e2551cb1d831f431c9905711b578f6c1b2ce85219d648321949af151843313c1463a74f13d00c0b13622b7013195c25129dfe45116b79041070a54c1058cbbe0f7bb38e0d8b2f160b13579c0ae759fb0ae593d5090f78e107d6cfc00755e2560550d33f042f0bce029803a602665f5e01d992f2010445e900dfd255
  | 7, 1 => 0x7423910d7308fdf9712a8d656f92c96d6f8e2f9b6e28a4d16dd75a7a6da1c3b66a2a836969676b8f6955366068adf97d67614a796643e49464d175ab64d1457163f4caac62c36fa2625700df61ad9a8a61a8e99b6061f1ed6011f9b35f247df25e2e0e305dd68d6a5c5b1f095c56672d5c3817095c3648b85bd2e1d65b646e91573d806455e50f0855a50e7654a9d1e053b9c92352e5f90551e2b9215192c0e74fb7294a4f6731104ea7eb694c7a1e3a4bb0a0584ad7f59e482fa5e947dfadaf44b8659c44686d62443b61c94428d30543e767d2428d035441fd8d204188c1e540b192b83e87b1da3e4f75373ace81603845e13f372727c736c5f93c36760102
  | 7, 2 => 0xae051815a9e72701a40ab872a385b72da2aeaeeca25fa3a0a252f922a236f458a1e6fc1ea1454acba096d74e9fd341cf9f1021cd9ee863539e3021749e13164a9dbf89be9d5a4f72992a284c990f53ed966897d695d2cc1195c46ffb959813a09398e02493788b2f92b4184b92aa9707925b8bc49036e5af8fe463b18f4050f28d14c11b8ce78f538c7d293d8c115cc38bba093b8aaaef8089d3d451887f5fa985d40fba858d3dba8508766b84691f64840e858a8215fd6d80f7dc4880c5dacf7f95d5887f5dffb97d809bfb7d7561ab7ce0cd1d7cb1f2f17cab4ef27afa3a727a04c1c177a09d667754d6ee764585d575ad19717529471774efc037748073fd
  | 7, 3 => 0xec4ef7f4ea902df2ea34135aea15b027e95dcf15e7c60b1de6bcd30de5a139cfe5514195e2870527e109231ee0fcc9b5e05b7550df948c29de17f42adaff2ab7d96ae784d8d3f1efd783507dd55cb1a2d4affca1d48ddcfbd36f260fd33acc35d1ea9a3cd1e36423cf3ca80cce6c23d6cda6b123cd96d6cdcd89c22acd39c9f0c7c55438c7a91225c76a4542c6e5fa4bc4ba6a74c24fd42dc228986bc2071203c13b0927c079b776c0049087bfe4b3a3bf277857bd32e713bcfbe880bc666fa9baa62ab4ba91efa4ba33a998b9e3b15eb9d4f5e9b7eab974b574651fb366aacdb29d01e9b1fd24d2b1ed5575b1734439b1419ff1b066581eb0493d5faf19960b
  | 7, 4 => 0xfed8b612fde5dfd5fd9f3052fc66f20ffc25e303fbf04f5df7af5776f75132b1f72b4324f53a7fdff51082ecf4642a65f414322bf3e72692f316a25cf1bb96bbf1063df3f0bec9aaefda1a80eefb8f7eeef18982eea19148ed62f26d
  | 8, 0 => 0xfbf04f5dea902df2e39fa026ceef2316c730a122b98e8086b41bdfa3aacb8ff0a78f08149dcd98c6974979bd92b4184b7f5dffb967614a7959ebe1ec599be9b22c356191258c480e1f16380d170d0f4214e17f6b0d59fc0a09e2bbbd090d6eb4
  | 9, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0ccffffffaaff00ff33c0c0c0c0f000f0ffccccccccff00ffaac000c0cc
  | 0, 1 => 0x5555000000aaff00ff00a000a0aa000000ffffff0000000000ccffffff00
  | 0, 2 => 0xf000f055f0f0f0f0ffffaaaac0c0c0ffaaaaaaaa3f3f3f33ffffcccc00ff00ff
  | 0, 3 => 0xf0f0f0fcc88cc880000ffeeccccccaaf0f0f055000033ffffaaffaa00ff0055
  | 0, 4 => 0xcccccc003f333f330000ffffc080c080c0ccc0ccffffcc88ffeeffeef000f000
  | 0, 5 => 0x33333333f0f0f0aaff00ff55eeee0000f000f333cccccc33f000f0a0f0ffc0cc
  | 0, 6 => 0x55f0f0f000ffffcc00f000f0aa00003333cc33cc3355555555f3f3f300
  | 0, 7 => 0xffffc0cc00ff00aaa0a0a0aaffffffcceeeeeeaa00000033ffff111100ff00cc
  | 0, 8 => 0xff33ff33c0f3c0f30000eeee33663366f0f0f0fff055f055c0c0f3f3c0c0c000
  | 0, 9 => 0xffff0011f0f0f0f5f0f0f0a0333333ccf0a0f0aaffc0ffcceaee0000ff00ffcc
  | 0, 10 => 0xbb00bb00e0e0e0e0f1f1f1f1ffccffcc0c0c0c0ccc99cc99ffff3333f0f3f0f3
  | 0, 11 => 0xf300f300cccccc88eeeeeeeef3f3f3f300aa00aaffffeeaaf0f0f0f300ff0000
  | 0, 12 => 0xbbbbbbaaf0a0f0a0ffee0000f0f0f0fcf0f0f3f3f0f0c080000000eef0fcf0fc
  | 0, 13 => 0xf0f0c0c0ffff0055cc00cc00f0fff0fff0fef0fef3b3f3b3f0f0f0e0f0f1f0f1
  | 0, 14 => 0xf0c0f0c00f0f0f00ffffffeef0e0f0e0ffaacc88f0f0e0e0f0f0f0c00f0f0e0e
  | 0, 15 => 0xeeeeee000e0e0e0ef1f5f1f5eeaaeeaaffaabbaaffffbbbbf0f5f0f500550055
  | 1, 0 => 0x33223322ffff00cc0f0a0f0affffeeeef333f3330c080c08ccccccff0f0f0c0c
  | 1, 1 => 0xff11ff110f030f03f030f0300c0c0c00f3f3f333f3a2f3a200001155bbbbbbbb
  | 1, 2 => 0xfefe0000fbaafbaaffffff11ff44ff4432323232c0c4c0c400330033cfcfcfcc
  | 1, 3 => 0xffeeffaa0f0e0f0e33333300bbaabbaaf0f0f1f10f000f00f3f2f3f2f0f4f0f4
  | 1, 4 => 0xffffbb00ee00ee00ffffbbaaffff3300ccccc8c8ffff00aae0e0e0a0ff00cc00
  | 1, 5 => 0xf3f0f3f0ff00ffee0000ccff0000fefeffffee000f0c0f0cff00ee00f3f3f3f0
  | 1, 6 => 0xc0d5c0d5ffffff3333003300f0f0f030fefefe00ccddccdd00440044ffeeff00
  | 1, 7 => 0xf111f11100110011aaee000044554455e2e2e2e20f0f0f0af0b0f0b0afafafaa
  | 1, 8 => 0x11111111ffaaeeaaffffff88fffff300eaeeeaee0f0f0f0c111111ffffffc8c8
  | 1, 9 => 0x22aa1111115511551155f0f0f3ff0000337700ee00eeffff0101f3f3f3ff
  | 1, 10 => 0xc0c0c0f0ffff0c0ce0eee0eec0d0c0d0f0fff0fc333333ffeeeecc00ff003300
  | 1, 11 => 0xffbbffbbfefefeaa888888aaffff1155d1d1d1d133773377c8c8c8c8f3f7f3f7
  | 1, 12 => 0xfffffafafafafafafcfcfcfc00ee0000ffff0033f033f033e0e0e000fafafa00
  | 1, 13 => 0xaaaaaafffffff0f0fffefffe00cc00ccfff0fff0fffcfffcfefefefefffffefe
  | 1, 14 => 0x303fffffcfcfcfcfcf00000000ffffafffafffffff0fffffffa03030303
  | 1, 15 => 0xaeaeaeaeccccccc0fcfcfc00aabbaabb00000505ff0cff0cfcf8fcf805050505
  | 2, 0 => 0xccc8ccc8aaeeaaeefca8fca8fffffffc00050005ffc8ffc8ffaaff0000001111
  | 2, 1 => 0xaaaabbbb0101010100030003
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x2002
  | 3, 0, 0 => 0x68001c60d00030c02070598280207300810126080081cc0c0502180406023
  | 4, 0, 0 => 0x4004041f4068583c1d406858041c4040343602400858041a4040641a0740b008300b4030201a074050342e02406800260b40680c040e400858040940a83404144040342612408810200f40680c040c4
  | 4, 0, 1 => 0x5034360240c8340e0b40a8345602406858541340400452024050641a0740a8a004104030340e0b400858042740684c4c254110841a244030281a07408854461040684c240b4110841a0440400440024
  | 4, 0, 2 => 0x680c043140403468024068101e3340a8282c32403034041440303408334050586431400880040b4008083e0b403034602f4040345c0240a8141a0440680c00134040b440024040b4041f41608c26104
  | 4, 0, 3 => 0x88340837406810120e4068b046134068b8040b4040340e0e40a83450024040046c0241a8042c0240508c200f4088541a234050640a0440a8284c104008a4040b4050c44c104040042c2f40a83406024
  | 4, 0, 4 => 0x50340e0e404004040441e034764040a83460024040b46c024008585e0b41e034080f41f85446104040585e3e4040340e3d41e034760440a834083a41c8342c1e4068d0040b40305804384040b42c2f4
  | 4, 0, 5 => 0x118c4202540303406024050340e3d404120081340511c8c134068583c454050342c444040048602405034842f4088541a41405034460f40681c160e40401c261040a8281a2640503462264008d8040b4
  | 4, 0, 6 => 0x1e034083740090c040b40403496024040541a0740a83404414040340e31405004860240384c200b4069080425400808080b4041280e1341f8541a2340a834823342488c26104040b4040440681c7a0b4
  | 4, 0, 7 => 0x40342e024040b49a02404058041840692446134050340e31404034001342501c260b40688c622540680c262f4030346002406858264c40a8102033424010260b4040340e134068502609403034083a4
  | 4, 0, 8 => 0x50342c52409898202540a834602f4288348213405140641340681c261a404014081340681c260b4030142c0240b0c8262540692c040b40a8340e0b4278342c1e40681c620b4040b49c024
  | 5, 0, 0 => 0x6934041305a818140d0114d4140d2c80826a0d0b0c45e58506880040b07282832162b8bd41a020f82c1ca1906858041d5050641a5617a8281a550104d4001506810668150500846105050641a0419a9501a2c0204d414131794c20a0a2804c5e105
  | 5, 0, 1 => 0x50346c3117a8541456010414140d3180862a0a0c834a0025110641a620128342c020998541a600104c4aa0a06808a60f50697c262f12a8442a0d0b17941a162e8784aa0a06970045b50b008261022a8202c3b010414100d1b0086ea5a06858041a5
  | 5, 0, 2 => 0x370281a1617a8441a163683d4140d360c45ea0d2e04c5e58505034d60209a828320d3500940c0a069a404a0a069a0041351e018100d0228281a16338bd4145d1184c20a220c834cc025328642c020828181a16010e941a640104c16a3c0685804375
  | 5, 0, 3 => 0x30281a72012818140d100bd40c0a068bc3ea0a0680c04135000042c0205a0202a0d020bd4100d0204c74a0606808080b524058041305a834e2020982d42a0a06808e0a151c8342c0250a8281a6c17a8281a6f188bd4100d020c45ea080b008200f5
  | 5, 0, 4 => 0x5034262f3b28281a201783d4780d1381026a000508c62104050345e1f07a8201a161783942a0d0b00870a75050342c1e5050841a740f28201a131794d4140d2e00862a5a088342c0250a858041019a8342c2f2d89540c730685804a0a0c83484025
  | 5, 0, 5 => 0x50585e103c2818140d218094140d3e9f004a110503446135370342c021ba83406020982d400150508c2080a3d8342c2f506998262f12a9e8720d0b0094140d3c84c5ea0d01010f02550a8281a5c0128281a770103d4220d0b09c62a0a0698c04135
  | 5, 0, 6 => 0x3034860205a9b8140d3c809414190680904a0a068585e37506970622f12a8342c021882d41a36098bc16a0d0b20426095051502c6d07a8281a0218a0140c220685804a19068105e255050340413382858fe020984141402099f820a390685804135
  | 5, 0, 7 => 0x40346c020728281a280104d4780d1390026a1543058041050a8342c020d2818220d0101140c080693804a0a0684c5e855110641a160128342c021886940c110c83408a02020c420255420442a0d022829061317841414190690c04a08068c004135
  | 5, 0, 8 => 0x51e404103c28201a8b098bd4100d2184c5ea0a0c83514025050342c0244a8641a56010954140d0b2210ea1106808080f50104ca61012a834aa2c0104d478060681026a0806858ba5e506970041305a8f02a0d010114320d2180816a110a834c6025
  | 5, 0, 9 => 0x50351a3117a8281a311794d422150697004a0a0b0ec0410528834081319a818100d388094140d1b0086ea3c0a834ee0250403404133f28201a16179e141454068101ea0806808268c5000281a42012028320d4180942215069bc5ea0d2e04c5e255
  | 5, 0, 10 => 0x5064b8020828205a16010dd4320d1600808a0a0104d1c10505034e8023c28f00c0a0681142a0a06a345ea20098bc202551e054a81636a84c5e1f080954100d4184c5ea0a0c858043850a8281a2f29a834d802188954ca190699804a080680808375
  | 5, 0, 11 => 0x5034a01317a828c00218841414194785804a0a0680846315088541a160f2818100d1b0bd422151000820a080a8585e105050641a7417a8000c1106811022150107c20a060b008200b50503408131d28b0ac020984141016188bc20a110a83404805
  | 5, 0, 12 => 0x5034cc2f3c28200a160104d414161904d22a0d0b09c263351e0181a1617a85804103c0954140d3b8c45ea0806a40267651e0584e1308285414600104142a0a0680846a08069e404785069e4041312a8281a161783940011068101e8001e0541a044
  | 5, 0, 13 => 0x4b8580413082818100d2e009478152a03408a0a06a58b8025068585e0b0728541a63010cd43216178404aa950685804135040342c3b0128292816011e142a0a069dc5ea1505034e42f505034b81349a8281a02491e147e0a1184c20a082e04c5e105
  | 5, 0, 14 => 0x40641a5c0129b8140d0101140c0d0b0bd3aa0d0204c5e0b505034b8024e28281a5d1184d41a0209a144aa0a068c004135030201a16012854140d4d8094720d2b00826a0a0b1743c1050684c5e9a12a834b82c0104d4140d4c80826a0a0c83530025
  | 5, 0, 15 => 0x1e0542c02082a95480d0b0bd422150685946a1151058041050403476a10128294016011e142c6d09a444aa084f8342c0250a8342c7f012854140d011f941416010c826a0608858041050503404134f2818140d27009422150680934a51050641a045
  | 5, 1, 0 => 0xa8281a8317a8281a5c179e142215068105ea0a0c8349c02505034861317a800140d118c50100d010101ca0606934040b505065401617a8281a83188bd4140d4d80826a110b008200f51e0181a36012828b82f0816d4402c0104c20a2c0104c3e105
  | 5, 1, 1 => 0x5034262f55283486131782d41a021894c4aa0605034e202506958041305a8342c7f0104d4140d0104cfca0d0b2705e255050342c2f3c281814a90b009414190695404a000a8281a23404035501317a8346c020583954e0d0b04c5ea190b0b14c025
  | 5, 1, 2 => 0x5170622f08283408134889541a16098bd5aa3906808261f505140da1348a8342c0209ab141016010406ea21068583c25505035141317a8201a4d098bd4140d010106eaab0a8342c02506958262f12a8201a162e87941a163e0084aa110503482135
  | 5, 1, 3 => 0x50355e0218a8f01a711384d42a0d0b20404a0d10008620b506808621f05a8550c0d0b0094320d3a0084aa0a0b0bc203e5040348602072828320d34009414020989820a15051705e105570342c0209a8642c2c0104140c1106858bca390688004135
  | 5, 1, 4 => 0x69dc043112a888320d1000944419068083ea0d100c45e2550a8281aaf012834622f0f8954221906858bca110503408785030441a4d0128541a200102d560190685804a15068083e0b5030281a3617a80014161904d01a500104c4aa110a81026105
  | 5, 1, 5 => 0x42802c0218a8641a6617895414540b0c826a0a0c834f22f505034de023c28f01a162f04d414190698c04a0a2e04c5e10506acc2c0209a8345804098bd40c08068105ea08069c4262f5050342cb258a8281a90099d941a66011e04aa0a069e404785
  | 5, 1, 6 => 0x4034b83117a828420d0f01141a560104c8aa0a06970040f51e0342c2718a8001a030104d08e0d0204c4aa06088342c275088280831082828320d378bd48e1609ad44aa08068102609504035681317a818140d2e009472190685804a540b1b462255
  | 5, 1, 7 => 0x503404b73c28201a4e010dd42aa40685804a080a834b82f5370282c02082828320d2e00940c110699804a3c0a834e2025040349a021baad81a1609a754b80209840b0a16098bc200b506858760205a8f02a0d0b09d4140d01214f0aa40685804315
  | 5, 1, 8 => 0x110841a160128201a0209ae94141906ae45ea08068097076506abc262f12a8281a60010c54140d2084c66a0a0697c622f5510342c0205a8181a160102d4100d218087aa000504c4c104050641a2f42a844320d0b09d40c080695804a0a3780862105
  | 5, 1, 9 => 0x1e0181a020228442a16178414a80d020c44aa0d16008267e51e0342c2709a82840020803d414190680900a1505034c0025328342c1317a828041f0803d4140d5d84c5ea080b008200e50a8281a4d17aa901a5c0104d42a0a0697c5ea0d0b0081e0b5
  | 5, 1, 10 => 0x403404313b2835060209895410110681062a22108342c1e51a8342c0218a968140d0b0bd41a020202c1ca0806858262f50680826aa12a8641a5c17895414210687848a3f050344613504034b81317a8281a165e0bd4140d5404c5ea0d0b008f0255
  | 5, 1, 11 => 0x3604c5e1012a8201a6f010c54140d0110426a0a0691826915041b81a160128344002099154100d100ec04a0d0104c3e45505150a06d09a8201a3b0107d4320d330b004a080685804675040541a023b285804bd0984141416010406ea0d3f95804135
  | 5, 1, 12 => 0x2e008261012a8348602058394100d100081ea08218082610504034041f07a8442a6c010414140d3e80826a080690c0e135328641a200128281a02299e14140d012681ea0a069705e5b5328641a020fa820140d0384d42a0a069985ea0a0690c040e5
  | 5, 1, 13 => 0x6858041360a828320d350bd580150685804a06088342c1e5050357e0209a8585813178414320d3c8084aa080681c260b55b0201a0409a828320d1794d4100d3c80826a06040585e1050508c262f0828281a160f2f940c0a068105ea110a9bc04105
  | 5, 1, 14 => 0x1c8342c024428641a1601115414021894c20a0a1184c4c105580342c1317aa94140d0b00942a0d0b0093aa0a6188c261050a834400219a8541a020f8cd4140d0111826a0a069080478505034082f07a8201a0209b094003c03034088350685804895
  | 5, 1, 15 => 0x33141a1601282842160f04141a203f80826a0a06970622f505034402f3c2b101a5c0104d41a7f0104c3ea0a068bc3e78505158262f08285414022984142a6e0685804a4f06858041350a8281a025d2828320d4c809414040984066a080685804375
  | 5, 2, 0 => 0x50641a024f28281a43010f541a161d9fc04a220ca802c02504035900209a8281a160f31d414c6068585ea0605034ac0250a8141a160128281a16178f941a040982c12a0a06938043750a8281a5c17a8641a02428954140d268086ea6e05034cc025
  | 5, 2, 1 => 0x690c043d05a8342c0209b2d41420188bc20a0a188bc3e105360b004130828881a16011e14142106858bca0d0b0c45e0b5030342c7f0128281a0209ae9414500104c20a0a0680970765628641a160128283216013295080a06858bcac90685804135
  | 5, 2, 2 => 0xc8342c7f012828320d011f942c020802c1ca21328342c1e506858ba2c0f2818100d268bd44419068585ea15051c804105030342c0219a85414201784142a0a1787c20aa00b008260b50a8342c2f05a8281acc0104d478060b00820a08068c0262f5
  | 5, 2, 3 => 0x328641a74012834aa02098954100d2b04c5ea080a8340453506858041a67a8201a020a04d4140d098bd00a08068102633506970262f05a8281a02189d94100d0b0099ca0a069f404cd505034cc021ba8201a021894d41a160103c66a0d2f80826255
  | 5, 2, 4 => 0x6859a20209a800140d0989901a16098bc34a0800858040b50204c5e1012a828a80d2304d410d00b04c5ea0a0b29804785050641a8317a854140d3c80941acc0104c34a0d2e0082658506858262f05a828320d450bd4140d0b008cea08108342c1e5
  | 5, 2, 5 => 0x30282c2f0828442a020204142a0a068bd34a0806880622f5030342c810128201a311787d4320d0114c4aa3c030342c5e50108c261012a8281a430384d4100d2800826a0a068c45e9a50a8346c0205a8442a0d2e0bd414190b2985ea0d1b008620b5
  | 5, 2, 6 => 0x5058da3148a83486070982d414192e0bc20a0a0b0bc200f5050640a160128f01a1609b494140d0104d84a150503404855040541a2017a8202a0d1787d40c0d1000816aa2050585e10503034041f05a8281a070982d444160104c20a0a069e404135
  | 5, 2, 7 => 0x50841a660f2829a602098414140d0b0086ea0d2e0086225506880047812a834041f3c0954ac02098404aa080690c043150a8282c6d48a8f01a201384d4780d1384c3ea0d0104cec0b521808261005a8541a04098cd4220d0204c16a3c030349a025
  | 5, 2, 8 => 0x1e0181a1613a8281a025b84d41a160102c6ea0a06a6004785030201a025d28281a1617b354ca540b1b426a0d3604c5e2550503404d43c28641a201789540c085005804a19068bc3e2551e0342c3b13a834de020982d410150690c04a0a4180826105
  | 5, 2, 9 => 0x68584e131d28201a8b0104d4100d2180826a0d2e0b0262f505035321317a8442a0d3600944002188404aa021887c20255328342c023c2818100d2e0bd4140d4b1705ea3c03034e20250c83458560128281a04188cd41a16098bc8aa0806858762f5
  | 5, 2, 10 => 0x51b0041007a8281a5c4e0bd400110a8102083c0c8342c275328641a1617a968440d0b0094140d1804c5ea2c0101026105030441a2001280046130809501460098bc20a06040342c2f505034083148a854140d2b0bd40c11068083ea0d2e00826255
  | 5, 2, 11 => 0x5034043129a8541423098414140d26808f0a0a069400431504034040709a8281ac31184d4140d0b2705ea06050349a2f5040641a5c17a8441a200103d4100d0b0bc1ea11068083e0f505064f2020828f02a0d1000947815068083ea150503408915
  | 5, 2, 12 => 0x288342c134ea8201a361d80941a026b84c16a0d0b008120e50ab581a0229a828320d268bd41421068583ca0806a0c041350685804130ea8281a020a04d40c0a069d004a1505034a0025329501a0409a829aa02098415080a068583ca0a0685804ce5
  | 5, 2, 13 => 0xa8342c021d283404314d09540c0806808eca08068800437506808281305a8342c7f098bd4140d098bcfca08068083e3751e0201a0418a8e41a020204d414010b00816a06040441a0450c8594c0212a8186a0d0b0094220d0b0086ea0a0c835b0025
  | 5, 2, 14 => 0xa8288e165aa834d82c0104d4ca160104c20a0605034cc2f506808083105a8342c7c178954320d100b004a110a8342cd950405804131c28641a2c0107d414470681062a0a06940041351e0202a0d0228f01a161d809414470b0c56aa3506858040f5
  | 5, 2, 15 => 0x1e0342c0207a83404132982d422150681066a08068580e1350a9cc1a16012820320d3c809444190680808a0d020c45e255288280813082820b8020984142a0d0101016a3c030342c0250a8288e0d022818100d378094100d1b0081ea75040342c5e5
  | 5, 3, 0 => 0x30342c024ea9686a0d0b0bd42a0a06abc5ea15069bc04335088541a165aa820020d0b00941a8d098bc4aaab06858262f50684c5e5312a82832940b009400080681c2680a0690c04315050355e3117a8288e0409a45414190680924a0a0690804135
  | 5, 3, 1 => 0x110641a02122ac02ca60104d4140d010c554a06370342c0250b0c45e102c2818140d012e94221506808a6a0d21808620b50515404130828882a0d0b00941a16013344aa4f0c8342c025030442a0d022828420d0b3694140d3c8bcf0a0d1b1fc04135
  | 5, 3, 2 => 0x370281a200129b8140d0107d4140d2180826a600104c2025506808461312a83440131782d4140d4180862a110a8641a0450685804dd05a818140d2e0bd41a131787c16a150503404aa50517004102dab70140d0b00942a0d2180816a0a06b6c04135
  | 5, 3, 3 => 0x6858049c12a828d831178414b81317840b0a0a3580826105069dc262f12a820a20d0204d5480d0b0c45ea110a834ba045510281a1617a8281a5c1783d4100d5400826a0a0c83404ba5030441a0409a854140d418094140d2e008f0a0806b782c025
  | 5, 3, 4 => 0x88541a2f0fa8181a161782d560160104c20a0d16158262f50403440020728342c2c3e0094100d0107c1ca15051b05e1050690c041305a820b40d0b00942a0d0b1b466a15520342c2f5050641a5c17a82804040803d4320d0b00996a3c0a83408135
  | 5, 3, 5 => 0x68080e1305a8201a550104d42a160104070aa406970262f50537c1a1643a828b80218841410155485804a1617840b625506858047805a8201a4e0104d4100d3880862a0a06b4c0413505035140209a8214016098bd42215068805ea0d0b0087a0b5
  | 5, 3, 6 => 0x503440021ba8e42c02098414100d3200826a0a068083e3751e0281a0418a84414230984140c0806808a6a08069640413508854a81636aa901a16098bd4320d0b0bc16a0d0104cfc255068585e7812a854145c0104140c0d7005804a0a3180826105
  | 5, 3, 7 => 0x34461312a02090160104d46a15068585ea75050342c5e5069fdc20209a8f02aa00b00941a83098bc4aa16010c4200b506a5c2c1317a8d41a16188bd40c0a069e404a0608a802c025051bc262f0828340404099154100d1d80808a060503404765
  | 5, 3, 8 => 0x1a8342c0267a8442c270984141a160109c1ca220c85804105050641a790128202a0d1b0bd42c31178404aa06068d8040b5030201a690128281a6c0103d4100d0b19c5ea0a2e00826105328641a020228281ae20104d400080085804808068d8622f5
  | 5, 3, 9 => 0x6880581317a8281ad50104d41a2c098bc3ea3c0a8342c2f5030281a0242a800140d0384d00c08068805ea3c068d84e135030201a2f0fa8201a030104d42a0a0688c26a0a14008261051a835980209a818220d0b0bd5c60a0681026a0806808080f5
  | 5, 3, 10 => 0x340e1305a0f01a040982d4140d1580826a080a834b80252e04c5e1012a8201a630104d4100d098bceca08068ec04405288281a0418a8201a5c010c541a160384c16a15068080833508854a80d022834f2023c0954140209a0020a11068585e0f5
  | 5, 3, 11 => 0xb0082610722854140d2f80942216010407caa5050342c2f50a8342c2f4ea828420d1007941aaf0104c4aa0a108343c1f5050641a025ba8281a5f010c54100d3784c5ea0106858040b5069fc040409a9502c2c3684d40c080690c04a0a068105e785
  | 5, 3, 12 => 0x50141a0409a8641a16160bd42a0a0695404a1906970042551c834aa0209a8f02215068115880d2e04c5ea080697004135040641a430128281aa80104d4d802188404aa06088346c025050641a9917a854140d270094100d0b0bc6ea0d0b0b004785
  | 5, 3, 13 => 0xa06938041350500846310828201a0209a014220d378081ea3c03034400251e0181a020fa8f02a0d378094140d2b008f0a15050105e1052d0281a16012818220d3780941404188bc20a3c0a8346c025
  | 6, 0, 0 => 0x1b004130809540c08088342c02605034d802098bd9ce0a0c8342c0260a8281ae50b0bd8a8190685804256420281a720104d8141906880042f6000281a550104d41419068085e1f6040342c0209b1d8101506b982c026050342c0209a458140d72858622f6050342c3b0104d8145d2b00826106
  | 6, 0, 1 => 0x50641a5c0104d8b435050342c026050342c6d188bd814eb069700413600028081317841414470685804316750342c020989580c0806858045e61e0202a0d0b00981421069dc041361c8342c5d0104d81ae90b00826256040340404098bd9d015050342c026050641a020f011878080685804316
  | 6, 0, 2 => 0x5084a8163684d8101506858262f600018101601041414ed0685804136000280423098414a20a0b0082610600018140d010114221506808261f6030342c020982d8320d73058042560a8281a16368bd810110c8342c0260a828d802098418140d0b00862ec60a8288e0d0b0098140d2a80826c76
  | 6, 0, 3 => 0x281a020203d4100d100084e1360403404270987d8140d0b20404136740281a160104d8100d0b00910136430281a160104d8221506858043360a8281a16010798140d2e174041360005858020984142a0a0685804ec600028320d0114d4100d0b00826d2606858043117895822150688004136
  | 6, 0, 4 => 0x4034ba560104d82a0a069702c026770281a16188bd8100d0b0ec0427605034c6160104d8320d0b008260b605034b816010c581a160104cf0256051501a161384d8000d0b04c5e585050841a16011e18140d10008260b6050641a020f0918140d0104c3e0b60511c2c0209a45878080685804136
  | 6, 0, 5 => 0x50342c3117ad58220a06808621f6000281a630104d414202e808261060517404130f84181a162e808260b60c8342c13178958000a0697004315000281a20011e14000a068083e785110641a160107981a5c0104c5e2560685902020982d80c110a8342c02605084320d0b0bd9d60d0b04c5e256
  | 6, 0, 6 => 0x281a6c098bd42a0a068585eb56030281a160102d81a162e84c5e256040342c0209a758000a0c834402f5050342c0218bc18000a0c8345e1f51a8541a160104d8100d0b009de136050342c020803d8001505034b8025030201a160109d8220a0688004316000281a36098bd4100a06858622f6
  | 6, 0, 7 => 0x238342c13178959dc0a06970262f6050342c0209af980c0a0c85804106040541a360104d82a0a0685804f0605084a80d0204d8000a069bc262f5000201a04098bd414210b2980413608854320d0b009814190b1754c0264205414160104182215758342c026000e41a160104d4140d0b04c5e876
  | 6, 0, 8 => 0x5034b81317ad58141906858040b6030201a020987d9e40a06858043161e0281a710104d8000a1000862105041441a160104d8221506858ba0260a8281a160128d8000a010c43e105788201a160104d8000d0b008620b5040641a160109d8780a068584e136030441a160104d8220a0c834cc026
  | 6, 0, 9 => 0x18100d268094140d0b008f0b16000441a161384d400220c8342c025000342c3117895400150508004105050340404188bd800000508c261040a8281a160131d80015050083e1051c8342c0209b1d8000a0697004135000541a160102d478150685804136040281a5c098bd80c080688004136
  | 6, 0, 10 => 0x51501a5c0104d8140d2e808269a6000281a0209a014220a0b04c5e106050340404099e18100a068d80431606b942c021889581a5c0b04c5e256050842c02098418100d7a85804136050642c5d010418100d0b00826f461a8281a16010c582a0a06808082f6420282c02098419e6190685804256
  | 6, 0, 11 => 0x3020140d0107d8000d0b008261a504058041317841800020204c20255050642c020f0418100d0b008263760a8281a16012218780a068580431673854140d0b0bd8141906810262f600034b813178954100d101740413604034ba020987d8000d0b008260b57b0281a16098bd8100d0b04c5e0b6
  | 6, 0, 12 => 0x40281a02099d99e40d0b008260b63d054140d0b0bd8a80d0b008260b60a8281a5c098bd8000a06808629a505035cc5c0104d81a162e8082645603020320d0b0098140d2e810262f604035c0160104d80c0a06858045e606858046d18895810840a8342c02603020140d100098140d0b00826ca6
  | 6, 0, 13 => 0x738281a16098bd8426506858041362a0342c1317895800a20505804105000281a163e0bd4000605058041050a82804040984181454068583c136030201a162e80982a0a06974ac02600054140d012694000806880043150404540160104d80c0a0c8349a026000201a021887d4140d0b00826f76
  | 6, 0, 14 => 0x54140d020bd41021068580413608828d8020984186a0d0b008261a6040641a162e809814600104c20ec6040346c020982d81ae60b008260b60537c320d0b0098000a06810622f5042101a160104d8000a0b008200f5718281a160104d800080a83440025050641a1601179800080a834041f5
  | 6, 0, 15 => 0x281a8d098bd4780d0b008260b6050641a16179e19800a0685804136000281a131794d5e215050342c02606b982c131789581416010bc205b6050641a16013e18220a3780826106288281a16010c58101106858262f608828320d0b07984219068580425608854a80d0b0098100a0685804376
  | 6, 1, 0 => 0x50344002098cd8000a0685804cd5050342c31178418101906858041e6050342c027784d8140d0104c3e336050342c02179e18000d3600826255030281a160109d81a164404c5e256000641a200109540c150503440026000641a020f89540c1505034041f60685804d90989596c0806858262f6
  | 6, 1, 1 => 0x370281a160104d8140d10008269160503404130fa458000d0b00826455053a42c0209841800080b04c5e105000201a161d80942a0a068585e106088541ae60b0098b40a06858f802603028320d3300981a162e9fc0413605034ba02099f982a0a798342c026050342c0209a758140d0b298262f6
  | 6, 1, 2 => 0x194320d0b00941a160104d6a256088d41a160104d80c0a0688004136030281a020987d8000a300082610500018100d0b009410150680808136000281a021184d478110a8342c0260685804ef0982d9e20a0685804136050641a160109d82a0a069b0041360a828320d1000982a0a0c834041f6
  | 6, 1, 3 => 0x50841a660104d8141906998ba026088541a16098bd82a0a0b0085e106040441a360104d82a0a0685804376000281a77098bd40006050349a025000201a160103d4145406810262f60505804311784182a0a06880ba02605034b8131784181416098bc20916050141a160104d82a0a06974041f6
  | 6, 1, 4 => 0x282c2f0816d4780806808261f6050342c131782d8320d0101026256000541a16010cd414210c83404046050641a16010cd8a80d0b0b004136558342c5d0104d8100d0b09c262f6040441a6f0104d81a161600826c7679018100d0b00980c082a0342c026050641a79011e18140d0b00826f46
  | 6, 1, 5 => 0x4035d2160104d80c0806b982c026000342c7f0104d4000a06808267e5000281a16179e1414160104c5e106069740404098958140d0b00826376050641a1601245814190b04c5e106040281a02020c58141906998041e6050641af90b0098780806880041360517004131784181454069dc262f6
  | 6, 1, 6 => 0x1e018100d0b00980c0a06858ba02605035ca16011e1814470b04c5e1060688004131789582a0a0685804fb600018140d3300941a02098bc3e256000342c7c01095414eb06858040f60a828420d0b009814fa0680826536040281a020994d8220a06858622f605034ac0209b1d814162e84c5e106
  | 6, 1, 7 => 0x30201a16098bd82c5d0104c205860a8281a163e00982215069bc04136040541a16010bd8000a0b0c45e105040342c02098e98100d0b008160e6040346c021384d8141906b942c2f6053b4320d0b0098100d0b008622f60003404041889541416098bc20ec600000140d1184d0000a06a0c262f5
  | 6, 1, 8 => 0x1e0342c021384d8320d0b008f0256088280404098418140d0b00826fb6000340413298954100d0b00826786051501a20010c580015050585e10505034f216011e18145406808621f61e020320d0b00980c0a06858041e6050346c020982d8a816011b4262560697458560104d8220a06970262f6
  | 6, 1, 9 => 0xa829ca16010418101906858262f6068594c020989581a16010c42025604034b802098bd8000a069e404785040281a20098bd8100a0684c5e1f6050342c9c098bd81419238342c026053942c02188418005a1a8342c0250403404040982d8145c0b04c5e1060a828a80d1000982a0a2a034041f6
  | 6, 1, 10 => 0x50641a1617a1d8220a069bc04316000282c13178414000a0685876025040342c5d098bd81421068583c13678818100d0b0098141906858ba1e60c8342c021789582a0a0680826536051b0ba02098418100d0b008262f6000580431081614000a2e04c5e105050641a16010798140d0b2c804786
  | 6, 1, 11 => 0x3044320d0b009810150b00826106050641a5c0b009908110a8342c026088541a163684d80c08050342c2f60411c1a16098bd814190685804be6770281a16011e18140d1000826c76050342c1317be18100a0690c041360503404136387d8000d10008260b505034be02098bd8000d0104c3e0b5
  | 6, 1, 12 => 0x4028320d0b0bd8220a0c834041f600054146c010414000806858622f5050354016010c58140d3a174041360403486020982d8000a0c834b8025051502c13178418000a360086210577028320d0b0bd8100a06858047862a0340404098958000d1004c5e255030201a360104d8000d098bc3e255
  | 6, 1, 13 => 0x3028a80d0b00981a5d16008261f604035fa160104d82a0a06880262f60a8281a131787d8140d0b009f8136000442a0d1000942a0a06ba42c026000202a0d0b0bd4140d3300826786000442a0d0107d4220a069b004136000181a160102d414ea06858043161e0181a160104d8220a0c83440026
  | 6, 1, 14 => 0xc8580413080958100d728580431604034b816098bd8a80d3b80826256050843216010418001601040b6255030201a16010dd8140d0b0085e5b61a8342c5d0104d82a0a750342c026770282c021884181011068080813606880ba2c0104d9e406050342c026001502c6d09895414190685804f06
  | 6, 1, 15 => 0x641a160102d4140d2e17c262f60505804d9098418000d0b008f0255040541ae50b0098100a0b00862106040346c5d0104d8780a0688004136088281a16368c5814e60b04c5e106051501a160103d8780a06808261f6000f01a161384d4141906998262f600044140409841414190680808786
  | 6, 2, 0 => 0x503404ff0994d800350685804315000641a161789540c15050342c2f6050641a02020bd8100d0b009fc136000201a16098bd40c08050346c026030281ae60b0098a20d0b008263360b174041308095814190685804da60505910131784182a0a2a058da136050641a160131d8000806970262f5
  | 6, 2, 1 => 0xa8281a5c010bd82a0a758342c2f60c835ca16010958140d0b04c5e9161e018140d0b00980008068d8043150b0082610760958000a0698004135000d42a0d0b0094140d2e008622f6000281a5f098bd414eb06858622f6000281a162e8795ac0a06808265360a8281a16011e182a0a0685805006
  | 6, 2, 2 => 0x18220d0b009422150680808136050342c02098e9814190685804886050342c0205839842650c8342c026790201a16098bd8420d0b0b004136041501a16098bd8005406810262550c8342c5d160098140d0b1f004cd60a828320d0b0bd800080a8346c02500058043108095414540c8342c1e6
  | 6, 2, 3 => 0x4084320d0b0098141906970262f6000441a160103d410ee0685804316053ac1a5c098bd8100d0109c081360511c1a16188bd8003c0a8342c02500018100d100094220a06859b2136050342c0209c018000604034041f51e028320d0b00982a0a06858ba2f61e020140d0204d80c0a06858262f6
  | 6, 2, 4 => 0x4066020d0b009814730685804136288282c1317841814210695804136088541aa00b0098141906974ac026000201a02099d94000a068585e5b504035cc16098bd82a0a238342c2f600020220d0204d5ec0a0b008261060405804130802d8140d01010260b60a828a80d0204d9080a0695804136
  | 6, 2, 5 => 0x5034de02098cd8220a0685826b56088281a02020c581a160104df02561e0201a16098bd8145d01010261061e054a80d0b0099e206050342c026000281a66098bd4000a0680808785040342c88098bd8140d2e174262f6088281a163e0098100d0b009b2136738541416010418220a0681026336
  | 6, 2, 6 => 0x42054140d0107d9ce0a0b008261062a0580413080958000a06970622f578828320d0b00980c0a068d8041360508004131784181402098bc3e1060a8281a5c0b0bd81a160104c5e0b6110281a160104d80008068580437537028320d0b00980c0a798342c02600028320d020bd4140d2e058622f6
  | 6, 2, 7 => 0x442a0d0204d40015050080810508828320d0204d8100d0b04c5e9d6030201a020204d8000a01010621050503486020982d8001505034b82f5000641a161600940c0a0c834400260403404272004d80c0a0c834041f628828320d0b0098220a068082653642054140d10009815020685804136
  | 6, 2, 8 => 0x50346c5d0104d8105106858262f6420281a200104d9080a06808261f6050642c02081e18000a0104ca6105088281a5d0204d810f60685804136088541a16010bd9cc160104c20256030281a16010dd8320d3300826256040442c020984181419069e40413605084320d330098ea080685804136
  | 6, 2, 9 => 0x50342c024431d8220a06880262f6088281a131787d82a0a2a0342c2f605034d85d0104d814210688004136050641a202e8098142106808261f6000281a5c098bd4141906974041f606ba42c2c0104d8140d0b1b426336520281a16098bd810e70a8342c0261e0201a360104d8145406858622f6
  | 6, 2, 10 => 0x281a36010c540c84050342c026050641a200107981419068083c1f60685804134889580c080503404046050641a0209a15814160104c2038605034041317a69800110503408315758342c0218895814190b0085e10605034de5d0104d8140d0b0082703604034ba020204d814190685804376
  | 6, 2, 11 => 0x51501a16098bd8220a0b008205b6000284013178414000a098bc3e10503028420d0b0098000a069b004315000342c131782d6080806858041360882832a00b00982a0a06b982c2f608828a8163684d810e706858041362d054140d0b0098100d10008262f60403404131787d8145406970262f6
  | 6, 2, 12 => 0x1e02940160104d800060503440025050342c1317a4d8000605034041f5088281a16011e19080a0c8342c026000202a0d0101141416011b426916088542c02098418001505034d80250a8281a16440bd8000a069bc04315000201a02020c54006e050342c025790281a16098bd82a0a0685804d96
  | 6, 2, 13 => 0x281a200103d41a1616008262f608828320d0b0bd8000a068083e0f5000201a16010394101906858047862d0281a160104d800080680826535030201a16010bd8140d0b15c262f605084320d0b0098140d3c858041361a8281a16098bd810160109c2610605035cc5c098bd81ae50b008260b6
  | 6, 2, 14 => 0x1e0281a16098bd80c15050340404605034a00209a458000a0b00820785050342c024e0bd8140d0b008268760a8281a16012d58140d0b2c80413605035a016098bd81a162e8b0262f6000281a790104d4140d0b00862b56000442a0d0b0bd4100a068d8262f606b942c13178958000a0680826765
  | 6, 2, 15 => 0x6858da13178959ec0a0685804316000346c020982d4100d0b008620b63a854140d0b0098140d010102633605084320d0b0798220a2a03408136238342c0209895814df0c8342c2f6770281a5c0104d8221506b942c026088282c02188418101906858042f6000641a02020954100d0b00826096
  | 6, 3, 0 => 0x201a131787d42a0a0c83404046040441a161384d8140d010102691605034ba56098bd8100a0697004136000281a1317a694101506858040b605034b80209ad581a160107826256050342c5d3e0098a20a06858622f6068580413760958000a0685804375050841a16010798000a0c8585e105
  | 6, 3, 1 => 0x282c6d09a4541a5c0b00826256050641b050b009814190685804b163a8281a160104d81421069d0041360403486160104d82a0a0697404046770342c020982d814190680826536050342c1317a7580c080b00826106030281a020204d8221506858046d6000281a0209a154000806880262f5
  | 6, 3, 2 => 0x1e0281a360104d82a0a06880042f600018100d0b0bd42a0a068085e1f6000442a0d378094000d2e0082625508828320d37809800080690c041351e044140d0204d8a80d0b0086225605034ba020994d8100d0b008260b605034ee0209a458140d10008622f60503404311787d814190699804786
  | 6, 3, 3 => 0x40441a16010c58000a06859382f51e0281a6f0104d814540b008da31604058ba0209841878080680808136053cc1a16098bd814540b1b426916050641a66010bd81a160104de0256050344002099e18140d0104c3e786000201a16011e141a16098bd6a256050580506098418000d0b0b0262f5
  | 6, 3, 4 => 0x6858041363895800020987c20255000281a56098bd400150503404535000281a04098cd40c080505804106050641a20098bd814190684c5e1f6050641ae90b00982a0a2a058046d600020320d0b0bd4000a06808625350505804137c0418f415050342c0260a8281a5c0104d80c0806b942c026
  | 6, 3, 5 => 0x7b0442a0d0b0098140d28058041360685858023684d800080b008621050a8281a165300980c0a0685804786068080813178958140d3b97404136000281a0409a454140d391740413605034405d098bd8140d2e84c5e1f6820281a160104d8145406859b213600028420d0b079400200104c20255
  | 6, 3, 6 => 0x30281a16010bd814540b174da13606ba52e160104d8000a0694004135030201a4d0104d8140d57808262f60505804270984184419068580413603028320d0b0bd80006040346c0250a82840020984182a0a0104c3e106000202a160104150815050342c2f60a8342c020982d800110a8342c6d5
  | 6, 3, 7 => 0x54140d100bd40015050345e1f5050641a5c010bd8140d0b0085e0f6000281a66011e14003c030342c025000281a77010c541a160122026256050641a160141d814540680808316000281a20188bd4100d0b008bc136000281a311787d4145406810269165b0201a160104d814190685804786
  | 6, 3, 8 => 0x28320d330bd4000d0b008160e5000642c0208095414540694004136040342c02138c58141906858042f6030541416010419080a06858262f603021dc0d0b00982c02098bc20586040281a04098bd8140d0b00827086050342c5d011e181419398342c0260a828a80d010118720a0685804136
  | 6, 3, 9 => 0x5414540b1b54000a2385826b55051501a77010c5810150685804276050342c02098e181a5d2b008262560003404134d0954142106858262f6050641a162e8bd8140d0b008620b6040342c0209be1814160104c2033600028a816368c54003c0403408135051501a020994d9ce110a8342c026
  | 6, 3, 10 => 0x51b00413178418140d0b0082709603020140d268098ea06040342c026520342c02098bd82a0a0c8580410605034040409b1d81a160104c1609611028320d0b0098000d01010260b50a828a80d3b8098140d2e008261060505804130824581419238342c2f6000288e0d0204d4140d0b0083c786
  | 6, 3, 11 => 0x281aaf098bd41416010c420ec642044140d0204d814540684c5e1f6040342c021384d810150688004136040541a020987d82a0a0b174041060503486160104d8148f0685804136050342c7c098bd8000d0204c5e255030282c02098418145406974081360a8281a0209a6981419068583c2f6
  | 6, 3, 12 => 0x430282c02098418000a2a03408315050342c02098699e60d0b00826256053942c131784181a430b008260b60a8282c02083b18002206858041350697458020204d80006050342c2f50a8281a04098bd81419069702c2f6000442a0d010114220a0c83404046051501a20098bd8000a0690c04135
  | 6, 3, 13 => 0xc8344002098958000d21808260b50c83404130f895814210c834400261e0202c020984180c080a8342c026000541454068114780a0680808136420281a6f0104d814210c834041f600028320d2e0bd4000a068585e0f5088281a630104d81a16098bc20256000281a16011e14100d0b1fc04136
  | 6, 3, 14 => 0x5035ca160103d81a5d0104c3e256088541a16010418220a069bc262f603054140d26809814470b00826106040281a20010c58100a06808621f600028320d0b0bd4140d0b00826cd6050641a160140d8100d0b00826336000281a0209aa94220a630342c02600058262f0816140c0a06b942c026
  | 6, 3, 15 => 0x88281a5c0104d814540680826aa6002901a16098bd4000a0b008203e50b008262f080958780a069dc0413604054320d0b0098141601078261060a8281a1601179814540685804786040346c02098bd8100d0b00826916040342c3b0104d8000a06a0c0413506880ba02098958a20a0685826b56
  | 6, 4, 0 => 0x1e028a8163684d82a0a06aa42c026053a81a16098bd8145c0b00826106000344002188954140d73058047860003404310f89542a0a0685804f86030281a4d0104d8140d0b008da0f600018140d1b0094140d74858262f6050354016098bd8101506858ba02600028d81317841414540c8342c2f6
  | 6, 4, 1 => 0xa8342c02098cd8100d0b20404136088342c020982d82a0a2a05804106000002215068110141906b982c2f600028b802098414100d72858262f6050342c028304d80011050641a045088281a0209a01814540b00862106770282c1317841800060403404045050641a790b00981a161629804136
  | 6, 4, 2 => 0x50641a160121d8100d10008260b6088281a160f04d8420d0b00826256050342c02138c58100d0104c3e0b6050641a16590098320d0b17404256050641a16440bd8220a1000826106040282c13178418100a0685876026000641a66010954220a0104c3e106050641a16013658000a0c834f2025
  | 6, 4, 3 => 0x201a36098bd414160104d8e1063a818140d0b0098140d2a974041360c8342c020f095800160104c200b5040342c020f04d82a0a73058041060a828320d3300981a161600826106000d41a16098bd4140d0b04c5e7860411c1a160104d8003c0503408135041501a161384d814160104de0106
  | 6, 4, 4 => 0x5084320d3a0098a80d10008262562a03404130f89580c0a0c83404046370281a16011e1908150503404046050580413083298140d0b0086233600058262f080954000a0c834048550500808131784180c0806858040b61e028a80d0204d8140d3180826336030281a660104d81a163e00826256
  | 6, 4, 5 => 0xb17458020984182a0a06858049167b028320d0b00982a0a0b04c5e106040641a160102d9e4080685804316000442a16010414105406858043161e0201a710104d810ee06858262f6728580413080958220a0c858041061e0201a161384d8140d0b008629163a828320d0b0098100d2e05804136
  | 6, 4, 6 => 0x40441a200104d81a160104c5e586040441a020987d8b435068580413642054140d390099e4080a8342c0260685804270982d810152a0342c02628828320d0b0bd8140d0b1fc0413605058048809841814f3068580478600144140d0204d400080697004135088281a0209a698140d2e17c04136
  | 6, 4, 7 => 0x88281a04098bd8140d2a85804136050841a020204d8ca540685804136050641a5d01011814f30c8342c2f60339c140d0b009814190688004786580342c5d0104d81419068083e786040342c0209bc18005a050342c0251e0282c02098418140d3c80826786420281a020204d8140d0b00a14136
  | 7, 0, 0 => 0x5150320d0b00826e0000028320d010114003c040342c0209b020140d0b008262f7000281ae50b04c5ec0a06858041317ad5c000806b982c0209b3b8140d0b008262f7051501a160104d22e000a8281a162e80980006050342c0209b001e408068580413600020a80d0b00826c000a828320d0b00980015053ac1a16013000140d0b00826916
  | 7, 0, 1 => 0x281a16098bd6ac00088281a020987d80015051501a16013000000a069700413500028a80d0b00862c00770281a16098bd82a0a06858041317b800140d2e0580413642044140d0b00826e00068580413178958145406858ba0209b8281a162e80826c77000281a160107826c00050342c0209bb18000a06858da1317b00014470685804136
  | 7, 0, 2 => 0x4414190685804c001a8281a160104d9ec0a06b942c0209b800000d0b04c5e255000281a020204c5ec00790281a160104d8000a2a0342c0209b000000a1000826105000281a160104d8ec000002804130f8414000006858041305a8002a0a06b982c026040281ae50b00826e00050342c0209bc18001105034400209b000100a06858262f6
  | 7, 0, 3 => 0x281a5d2b00826c00000281a0209a694220a06a802c0209b800000a0c85804105000342c023684c4ac0a2a035cc160104dc2a0a06b942c0209b800780a0685804136050342c02098bc20e00050342c024404d8000d0b174580209b0002a0a06858262f60000022150685804a0a798641a160104dc0008050346c0209b0001ae50b00826256
  | 7, 0, 4 => 0x28320d1000826c00050641a020987d80000040641a16012828420d0b17404137088281a160104c5ee00050342c13178419080a06858ba0209b80014f3068580413605084320d0b00826e0000018100d0b00940051050342c0209b000000a06810262f50a8281a16011b426e3c051501a160104dc000004034400209a800000806808261f5
  | 7, 0, 5 => 0x44140d0b04c5ec00050841a160104d8000a0c8342c5d013000000a0c834cc02500210140d0b00826c00040281a020204d800000a8281a20012800001505034041f500000140d1000862a00000281a021887d414f306b982c0209b8000c0a0c8342c026002102a0a0685804c00050580413178418000a06880ba0209b000140d2e808261f6
  | 7, 0, 6 => 0x342c02098404ac00053942c02098418220a06858046d09b8000006050342c02500054140d0101026c00051501a200104d8000a2a03404130fb020140d0b008260b7000001416098bc20a0a06ba42c5d0104dc14212a0342c0209b800140d0b1f004136000201a160104c5ec00000340404098954220a06b942c0209b800141906858041e6
  | 7, 0, 7 => 0x201ae50b00826c00770282c02098418000a750342c0209b000140d748580413600000100d0b04c5ea0000028d802098414000a2a0641a160130281a162e808262f7050641a160104c5ee15050342c0209841c14eb06858041317b800220a069bc041360000014190685804a000005804130816140000050342c0207a828320d0b00826787
  | 7, 0, 8 => 0x2c02098404aa00050342c02098bd8000a0c8342c1317b0000008068d804135000281a5c0104c5ec0a06ba5cc160104dc000a758342c1317b00000350685804135000281a160104cf0c0a751501a160104dc0015050342c0217b000100a0b0082610600044140d0b1b426c00050342c02188bd9ec11050342c0209b800141906b982c026
  | 7, 0, 9 => 0x281ae50b00862c0005034b816098bd8140d73058041317b8281a162e808da13700044140d0101026c0000054140d0b0bd4000a798641a16013000000a06858622f5051501a160104c5ee0a06b942c5d0104dc001505058041308300010ee0685804136000288e0d0b04c5ec0a0c835ca160104dc000a06858ba1317b020140d0b0084e137
  | 7, 0, 10 => 0x51501ae50b00826e00770281a16010c58000a2a0342c1317b020140d0b17404137000202a0d0b00826cee050342c5d0104dc0015050342c0236b02014190685804137000281a16011b462c11050342c0209841c0000050342c1317a800000a010102610577028320d0b00826e00000281a5c098bd40c08050342c0209b8002a0a06b942c026
  | 7, 0, 11 => 0x77028a80d0b00826e00000342c02188954000004034040409a85414eb068580413700000140d3600826a0006858ba02098958000a06859101317b000000a0c83440025000001419068083ea00050342c026c84d80008050342c0218b000140d73058262f600000220a0681026a000c8342c02098958000a108641a16013001d60d0b00826256
  | 7, 0, 12 => 0x39c140d0b00826c002a0342c02098958000a06880041317b000140d0104c5e1f600000140d0b1f004a0805035cc160104dc000a06974040409b0281a162ea98041370039c2a0a0685804c00050641a020204d80051050342c1317b3c8100a068580413704028a80d0b00826e007b0281a160104d8000806858041305b000220a0b00826106
  | 7, 0, 13 => 0x738281ae60b00826e00050641a16010bd800000405804130828002a0a0685804106000281a16010c420c00050641a16011e18220a06858041319b800000a068082653500035cc160104c4ac00040441a160104d82a0a2a0342c0209b80014540b008da136000002a0a0680808a0a06858ba0209841c000005034040418a8f0100a0685804137
  | 7, 0, 14 => 0x44140d0b00862c0005058ba020984180000050342c023c280014190b0082610600028a80d3b80826c00000282c020816d4000a06858041305b000000a2a058da135000201a160109c26c11050342c5d0104dc00110a8342c0209b0441419068580413700028a80d0101026c11053ac1a160104dc000005034401317a800000a0684c5e1f5
  | 7, 0, 15 => 0x281a160104df0c00000282c02098414000806858ba0209b04414540685804137053a81ae50b00826e0a06ba5ca160104dc00080c8342c0209b000100a068800413600020140d0104c3ec000005414160104140006040342c0209b000000a2a03408135000001416010c420a00050641ae50b0098000a0b0082610763000000a0c8342c2f5
  | 7, 1, 0 => 0x53ac1a162e80826e00050641a660104d87811050342c0209b800140d0b0084e13600054140d1000826c000a8281a020987d80000040541a16012800100a0c8342c02600000100d0b00862a00051502c02098418220a06b982c0209b801dc0a0c8342c02603028320d0b00826e00000344002098954000006808261f12a8000c08050342c026
  | 7, 1, 1 => 0x53ac1a16010c58141906858041e09b800140d0b0082633600000320d0b0084aa0003054140d0b00980000040342c0209a80014e60b00826106
  | 8, 0, 0 => 0x770281a160104d8140d0b008da13605035ca160104d8000a06858262f5050342c02098bd8000a0c8342c025000281a200104d4000a06808261f505035cc160104d814540685804136000281a160104d40015050342c025000281a16010c54140d0b17404136050641a160104d814eb0685804136
  | 8, 0, 1 => 0x201a160104d4000a0b00826105088281a160104d8140d0b00826106000281a020204d42a0a0685804136000342c02098954100a0685804136
  | 9, 0, 0 => 0xa0685804135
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
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3898bfff1d9dfffc7674000e200cc33fdeccc3e2e2fffc7674000e262
  | 0, 1 => 0x1799980001919fffc121220819190003edefff000000003898bfff0484
  | 0, 2 => 0xcc33998b30cff00ffe86664000fb7baaa86667fff1d9dffcf8b88000fb7b
  | 0, 3 => 0x33cc03fccc30080003ffffccc31999cc33998800cff7ffffc7674000e262
  | 0, 4 => 0x330c0203fff1d9d003ffffc00000000003898bff30080ffffffff30c0400
  | 0, 5 => 0xccf0747730c1d19ffff9b9aee00000cc307474cc31999cc307403300e262
  | 0, 6 => 0x3898b30c0400ffcc020330c1d1900307474cc319995557999b33c0404
  | 0, 7 => 0xffc38988000191988206467fffe6e6bbac66640001919ffd01010000e262
  | 0, 8 => 0xfffc7674000fb19002fefef33cff7fcc33fdef30ce6620033fc740000000
  | 0, 9 => 0xffc0000330cff62cc30740333ce666cc307467fffe6e6aa800003fffe6e6
  | 0, 10 => 0xeef81212208fb00cc73fc13fffe6e6330c0388cc30080fff0747730cff19
  | 0, 11 => 0xccf01010cc30080bbafefef33cff1d00006467ffb1999cc33fc640000000
  | 0, 12 => 0xeef8767730c1d00ffc0000330cff62cc33fc7730000000003edef30cff62
  | 0, 13 => 0xcc038803ff0e262330c020330cff7bcc33fdef33c1d1dcc33fc0330cff00
  | 0, 14 => 0xcc339800cf30084ffffffff30cff00ffcc0203308fb00cc339800cf300fb
  | 0, 15 => 0xbbac0200ce300fbcc73fd9aeeb1999fff87677ffe1d9dcc33fd88000e262
  | 1, 0 => 0xccf07477ff0e26233cc0277ffbfbfbccf07474cc30080330fefeccf300e2
  | 1, 1 => 0xfffc1210cf3009dcc307400cc30080ccf0747733c1d1d0013999bbbe1d9d
  | 1, 2 => 0xff800003bbe1d9dfffc1213fffe6e6ccb07464000e26200006464cf3e2e6
  | 1, 3 => 0xfffc7674cf300ffccf01013bbe1d9dcc33fc10cf30084ccf3fc7730cff62
  | 1, 4 => 0xfff81212eeb0080fff87677ffc0404330b8a03ff0191988206403ff30080
  | 1, 5 => 0xccf3fc13fffffff000fefec00ffffbffec0200cf300e6ffec020333cff04
  | 1, 6 => 0x3898bfff1d9dccf0101330c1d00ffbc1200cc3e2e20003898bfff0484
  | 1, 7 => 0xcc7010100000000aa800000441e26288a3ec64cf3009dcc307402efb199d
  | 1, 8 => 0x44501013ffb1999fffc1213ffc0404aaabefeccf300e64453fdffff2e280
  | 1, 9 => 0x206465114e6664453999b30cff7f0033fdfc000fb7bffc0001333cff7f
  | 1, 10 => 0x3ec03ff300e28823edec000e200cc33fd8b33cff7fbb8c0203ffc0404
  | 1, 11 => 0xfffc7677fef1d9922086667ff4e6664453981333cff7f220b8a0333cff7f
  | 1, 12 => 0xfffbfe67baeff99ff3fff880000000ffc0646730c1d1988200003bae0480
  | 1, 13 => 0xaaabefefffcff00fffffffc000e262fffffe13fffffe6ffbfffefffffffb
  | 1, 14 => 0x77fffffe2ff3ffe00000007bfffffe77fffff84fffffe74030001d
  | 1, 15 => 0xbbac67eccc3e280ff3c1202aaa19990004019bfff04e6ff3ffe004510066
  | 2, 0 => 0x330f8a02aaafbfbff3c7603fffffe60000018bfffe684fffc12100040404
  | 2, 1 => 0x2aae1d9d004000100000019
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf03fa2a3ffff8f8f03d1c1fc0fe800f03dbebfccfe8e8f03da2a3c0f68a8
  | 0, 1 => 0x151c1c00028a8f03d000280a28a80000bebfff090500000a2a3fffd050
  | 0, 2 => 0xf03d1c1ff0fff00ffeae3e3c0fefafaaa8e2e03f01757ffffe3e03f0bfff
  | 0, 3 => 0x3c003ffc8f68a8003da2a3ccfe8e8fc3f5c1c0002faffabde2e03f09757
  | 0, 4 => 0xf33f01003301717003dbebfc0f6800f33fa3a3ffff8f8fbbfe3e3c0f4000
  | 0, 5 => 0xcc05c5ff0ff8a8f03d1c1fee09050f03d1c1fccfc747f03da003ffff8f8
  | 0, 6 => 0x1c1ff0fd000ffff4143c0f68a800001c1ff3f571755571d1ff3fd010
  | 0, 7 => 0xffffe3e03f0b8f8a828e2a3ffff8f8fbbfe3e00000707ffc25d5c3f0b8f8
  | 0, 8 => 0xfcfd5c5ff3fff17003da2a02609050fc3ffebfd5fc747f03fbc1fc0fc000
  | 0, 9 => 0xffc25d5ff0fff07fc3fe00033038b8f83de2a3c0fe8a8fb824143c0f68a8
  | 0, 10 => 0xa0280003e0ff800fc7ffc1fccfe8e8030003a3d9f6fafffc25d5ff3fff17
  | 0, 11 => 0xf03d0003ccfe8e8fbbfe3e3f3fff170a80e2e3ffff8f8fc3ffc1c3f09050
  | 0, 12 => 0xaee8e2e3e0f7800fb824143f0fffa8fc3ffc1ff0ff8000000a2a3fcfffe8
  | 0, 13 => 0xfc3fe003ff09757f03d0003fffffffffbfffe3f3f7f17fc3fe003f1fff07
  | 0, 14 => 0xf03fa0000f00050ffffe3e3e0ff800fabde2e3f0ff800fc3fe0000f000f8
  | 0, 15 => 0xfbbf41400e000f8fd7ffd1feaf78b8faa8e2e3ffabffffd7ffd1c1508747
  | 1, 0 => 0x8804043ff0b8f8028002e3ffff8f8fcfd5c5c08000a8f33fbfbc0f000f8
  | 1, 1 => 0xf47d1c1c0300017fc3d5c000c00040fcff5c5fe2f781000001c1ebba3fbf
  | 1, 2 => 0xff824143eaf78b8ffff5d5fc4fc0400c805c43c4fe8400cc05c5fcffe8f8
  | 1, 3 => 0xfbbfe3e00e000f80cc04042aaa38b8fc3ffc1c0000000fcbffc43f4fff40
  | 1, 4 => 0xffea4143c0f4000ffeae3e3ff09050f33fa3a3ff0b8f8f83fe003c0f4000
  | 1, 5 => 0xfc3ffc03c0f68a8003dbebc00f6fa8ffff41400c000e8f03d0003f3fff10
  | 1, 6 => 0xf57fbd1ffffd75700000003f0fd700ffbf4143ddfefef01020103eefd050
  | 1, 7 => 0xf47d1c1c1100707ab824141555c747f8bfe0400f000f8fc3dfc02afa38f8
  | 1, 8 => 0x4401c1feaf78b8ffffe3e3fffd050fbbfe3e00f000f80440bebfffff8f8
  | 1, 9 => 0xa2a0110070705421d1ff0fffaf00001c1c2e0b8f8ffc2415ff3fffbf
  | 1, 10 => 0xf03fbc03ff090f8fbbfe3e3d0fef00ffffffe03303fbffbbf4143c000000
  | 1, 11 => 0xfefdfefffeff8f8a228a2a3ff09757f47fbc1c3709757f23fa2a3f7fff57
  | 1, 12 => 0xffffffe3fafffb8ff3fffa02e09050ffc25d5ff3f5717f83f4003fafd010
  | 1, 13 => 0xaaa8fefffffff50ffbfffe00c0a8e8fc3ffc03fcfffe8ffbfffe3ffffff8
  | 1, 14 => 0x1fffffff8ff3ffd0000000affebffee3fffff50ffffffe00300017
  | 1, 15 => 0xaba8e3e3ccfe840ff3f4102bba3fbf0000001fccf40e8fe3ffea00500047
  | 2, 0 => 0xf23fa2a2aeab8f8fa3de2a3ffffff80140011fc8fe8a8fabd40400000707
  | 2, 1 => 0x2aaa3fbf0040001c0300017
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 30 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 30 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 267 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 267 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 267 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 267 then wireAt i else 0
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
  | 3 => 3
  | 4 => 142
  | 5 => 2139
  | 6 => 3123
  | 7 => 566
  | 8 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xa12800079b745018348fcdd5
  | 4, 0 => 0x72d08c5c6c2c43e6682ae32067205fb867004f94630828645f5cc84158e1da6c551b4f7e51b09172511e0ec14f9975174cc00a054b57b13c49a768a748e5bd0c477bd8d04551e13742766ab040057e583d75c5483d3be2bf37a639cb364ba2f435f01ed8353d300f34ab208032cc43b7327a45793189ea0030b4bf9c2f014b742dff59572c6ae8e32ad6be2626817ff725275c1c2455f020244af21522a834c6213fe6401d2a875718a9430915d7d9af15215e8c134139f312f5ceb510cbd71c104cb9fd0ff3cfd30fb2593e0d35db9d0b8b3a8e08535d3f07a7f3ca06603cec059ed1a1055bc33803de46ce02cbbf1502b16462022b489b00dc18a300b725f4
  | 4, 1 => 0xe6e95eb8e6b63908e5309080e4f891dce492457ee3f17c3fe2d4165adead103dddff4a39dbfcb1d5db6dc5b8d7053073d5979fc7d457efb9d321e9afce4e37b1cdb5dd95ccc3d3d0c4e1ddb3bb0e4f6db9f0aa4fb93dbb86b87bb08cb6cccf2eb3a5ae54b2302eedb1c589bbaff15fd7ae698930aa270622a93c056aa6956299a5e273d0a3718778a23ebacda1eab98aa151a49f9ee0b8479c3e47949c2dddf69ba669d399c82d96972295c0968b408494b57d019447f3ef9100ceb390d5152e8eeb3a358ea985578ddb210b8d16f5f88cca415588203a54862bd412841f7f32826c8a658207623d7fddbb577e9b61a07dadc33b79e37f157880812377eb8c57
  | 4, 2 => 0xff332f12fe958623fe46399cfd74a301fb7b197cf2d53a00f16b9daaf082ff18ed01baa7ecb9dc25e91ebe57e8dc8bb0e82bb86fe70ec31f
  | 5, 0 => 0x885a9e80873633a0871fc33083428020753406007353deb07283660071ed647071a1f4306cede0d065ea622065524de06487745061bf1ab0619b48606074d490601a60605fadf6605e91b6805b7550f0580acec05750e7b056d40d7055bc33804b6d292049b6668049158c4045683f8043cab060429950703dbbd7203d9e78703a2d3a7039e4509038bc538032e4c670323ecc402ff31a702e0a18002c607fa02b8873e02b691d3028d5420027ca88d0266999901d0659301b33a720197b9bf01897c7b0162e051016031a7011797cd00cd3cef00c27d6200a051a200959fe2008cf767006e43820054b2e000541227004a88ec003ed891002a5a39000893c9
  | 5, 1 => 0xf934c0a0f7bb38e0f6e1e640f62f8d50f5efc700ed9b76e0ecee3ed0eadb52a0ea1f9b30e9d9a190e9bf3450e67ceed0e4b68e80e3959d70dfb70ae0da80cd50d9a7fa90d80360b0d51c2c30d4a0e100d3bd85e0d38f7a50d3610980cef63140ce0a10c0ccc9dfe0ca6d3680c776f4e0c7669dc0c720a420c6dd0a60c5ebf740c3c624f0c3001ce0c1f6f140c021f4a0bfcb3fa0bf48f5c0bda27b30bd274a00bc48ebd0ba6e0680b8168fb0b2713d40b20538c0ae676bb0a9fb9e60a7b43910a7258e10a7187b40a641fb80a52246f0a4ced770a19af590a0f1e010a01a7bf09d46ec509c8039f09bd9679097ed03709693b5b09481f380934be8a0913e716
  | 5, 2 => 0x17013e4016ab227e16a6c2e416a5bff116578b7f1655c7b7164c8f2a16423155162ac87e15e8282d15e6c94615d4d49615d22eb215b47d841584dc5c1559eeb3153a08f2152ceaa915269ee5151c6ffb1512833914f960fd14b76eb114affc33148791ba1471853014677677142c395f1425708813ff38a713660e37134e2f98133a6f42131938ba13135bdd12eca79412e34bb812a5746c1258fa5c12413a1b1209022211fe9bb411dc6ce311adeda61187f90211846e70115a90571146c3291136b71510f7569f10d9f3d810d14f1d10b24d8f10a2a020108996cc105adce010399e9210332667101f2d02100ad2660fe344440fc643ca0fb948d70f99216d
  | 5, 3 => 0x1e996f3c1e9919101e69997a1e5ef0821e5358c31e4b605a1e440ea01e14c3041de4b8f21de09f081dd68b471dc3ea421d8caade1d73f2081d51b3fd1d33647a1d2a87571d0543281cf09a221cca36bb1cb4ee2f1c9905711c5b6f071c3e35291c2f3cf51c1cbcad1b9a79351b8ffd891b85dea11b7c8a6d1b756a841b7435221b40054f1b3e2fe21b3490301b2c92331b28fcef1b0b7abc1aeb17d41ad271431ab735e71a8d8fdd1a7017d61a5493641a4c30851a2e259a1a25351f1a03be2f194df6ee18f5983518dfeae518dbf4a218a0e2731896d297188bde1218880a771857f4bb1838123d1808b74c17a898b0176ac93a1768253b1764285e1758053b
  | 5, 4 => 0x257da6142565d7d1255f5a122536163e252ff263252dadda251aa73b2515df972505d48924f5b21624ea15f824e1d35124cc30692493e57c2491e64124687af0244cc8ff2434bac624341d0c242ecdbc2420072923fd51b823f52cb223e5cbe623a4d4342395d3ac23942c322314a3872310ad4422eae9cf22c05eb222a750352298463322910ee4228ec8922274d4ab2266566a2249755c22390497222cd73e222c879b222436d2219347d22192860621763fa621557f9e20c778d7207dc55e201de585200d9b2820021b1e1ffc14b01fe31d581fa715d21f999bea1f16380d1ef599031ec6f68b1ec009c11eba60ce1eb1e42e1eb0fd041eaee8bc1ea5a0c9
  | 5, 5 => 0x2e29117d2e1485e52d72d6272d27906f2d009eb32cf597bd2ce548aa2cbb36c82cb242742cad12db2ca7ac082ca4b8e72c91409a2c891e5a2c2451492c123da02bd039412bc73ea82ba486e32b909f742b6c394f2b3952cf2b33796e2b1ba08c2af5a38b2ae385402adb122f2a938d062a7929102a42b9e82a11977b29f2c1ae29e110c129b4f5ba296dc48f295d109d2945692d291dcc552905661628cf7c5028cd450f28bf11b628a9a411288ab90e2881e69b2866cdf528451c2c280b43e928034ded28001d7127dcbb4227bd789527b9bfe1279c37d6278ae9e92733777227212cd92715a5cf2695bd412684bf6e2672c2452670a15a263b3e1e258591f3
  | 5, 6 => 0x35c89c5b35a4f241359838ac35586f7d353ae5253515a06134e16d4434dabcfb34ade1b234acc720346cabd9345ccee63437884b340fb3bc33fc8bbb33f15db233ef2d0733b0ad4f33ac9381336cc40332db405e32c5589532a0c87c327c4b7c32794f703239015d3234945c31f9e9a031edd9b331e9092331cc04f831c033c031a9f1663188ebff317c0cbe316dbc933138f3c53136f1cd311c0c7830f19cca30ddff30309bad3a3099c8be30959d683064a87e304bb5003042506b300b68e2300ab5662ff3c3f32fab2db72f8f2d3e2f7ced5b2f3b78132ef580582ed8303c2ecff5b52ebcd0712eb98a1b2e8e1d672e8aa8c22e7f438e2e6bdf342e2a5826
  | 5, 7 => 0x3c7772b23c5a06ac3c3f77b53c1d744f3c118a363bf38b553beb6ae23bb1c6c23ba4db873b8dc2cd3b3d53b13b1d81863b12b7d23b0825803aff208e3af89e883ace81603a2b8f213a1cdf143a1728a33a03126b3a01bec839fab9fb39cedfa939c95c8b39b31a3139a0f47e399662fd398dbd963986019b39791751396c3d63395e5455395a34b638f3b54d38a4d605389f22233858edcd3854ddcb37eb98cc37d5e4e337bbec9637b456823793a178376cde47376674fc3750cfaa374d9614374384d237413038373c9bee3733ec54371ce60d37160e1736e32d1c36d4887036c5f93c369013ce367601023630c0be3610e05d35e27a1b35d93f8535d294d9
  | 5, 8 => 0x443b61c943f05ea243d7096a43d5f3e743d2dddd439dde89439498ba437a2ab74344a080432803ce42f9935642d66f1342c1116d42a4b3f9427b54e2427102494206402641d7ccde41c4cb094194ff27418a7c8f417c673041200f7f4113ce6240fc73f740f3dac140ef4ea940ec37ae40e62ec540ce037f40796cb740668ea34050df7340439e153ffcf3d43fe70ca63fae69ea3f7a8c043f73729c3f4a59033f47ba243f416d853f26ff1f3f14726f3eeb126e3ee34f403ed046bd3eba9eee3e8d0a053e6b078c3e5a78e03e31fe133e10ed643de156093dcc6b6e3db5c1733da161773d88b0413d8484053d5392523d103d703c866ab43c8042623c7d1522
  | 5, 9 => 0x4cfc3c344cfaa6ae4c8540234c789e994bbfd1564b99e65f4b795ed34b7695974b6fd91c4b17af774aefbb454ad84c9c4acf16d74ab6f6464a3fab354a118ecb49cc4b384998e4ab4951cd2b494d14584944b293493d78cc48f4ba5948ed809248b0f11548ab7aa348a1f95f48756ca5483032ac482fd2e3482bbd394807bc0147f261ca47b97e8c47b64aeb47a30576479415cd47787af8476d54d4476652b147642f02474429ad471072f446c8385646c07aba469f6ed3467f20b5467672d646743057466d415d462e4807461a3e9245f452fb45d3ae0c45cbf42045a31ea6457ae39e457802f145772408456b96fc454f4e7244d7519e44b0f35b44875964
  | 5, 10 => 0x5588dec95581a5d45507842554df63c954c721e854a9d1e054a3efa05487c6bb5441f528541f5b7f5412401853f9558e53d4b46d53d123b453809f33536fa8c9535eb03b52ca18bb52bc9a2051fe18ec51e2b92151b091725192c0e7517c6cc3515040d6512c748950d9173850c6304350c43f4450aeda0850ac96f45098f9dc50660d6850486fb350176bf24fed2b704fe1b26a4fd2fb8b4fb7294a4f710ecf4f6df6504f6731104f442bd54f3a9db74f237c164f18529b4f0390ce4ef6b0734ef621f14ed383dc4ed30e3a4e9389b14e6d6a054e15598f4e06ff1e4dd7ab644d87b32a4d7dc5bb4d65859a4d5862564d51c2744d2dcd814d113e454d0603ef
  | 5, 11 => 0x5b4907845b362a7e5b31e9525af32e485addacd75ac89c8a5aa641275a8640f55a6758085a3648bb5a3249ae5a277f4f5a1bf3bc5a021aca59ebe1ec59c937ad59bc2059599c3652598bdea4593e2561590862cb58fe189458ea6ce358d62b5458d0fc3058a61144589a74a958841860587b36cd5849258c5837a8d358360dfd5826a173580ae091580766fa580077fa57df422057bdcf6257a10be55796842e57771f1b5753b1d5574b190957475eb0573f7f9857297ba0571e504e570cb99956f8fd8156d288bd56cf7f7756b2e15956ae580956a8bf9156a0bfa95692acb35688aea9567ab2fb5674c9ae566e525f565d474c5624e565561e5a2555f31b81
  | 5, 12 => 0x62af8faf62a6e0fd629a900062868bef6280eee762760084625f977561ef5efe61e0879e61ad9a8a61a22123614ad777612db623610b6f806107415f606c0e57605efa1f60464a4b60374b006033ca035ff3ab1c5fb5dba65fa3079e5f7a4ed75f698f5b5f491d615f3772e65f1997215f1153925efa34fd5ef1d5505e97a1965e959aa95e777b2a5e6716505e5cfd4c5e45dc735e407e805e3abbc95e2e0e305e2782f05e221b615e171e165dff4b715db20b0f5dac4a585d7a3bb15d77fb485d5528605cfdd6685cf42c615cd6b7025ccea5265ccd9cf55cc6dd2e5cc5cf9c5cacc96f5c8958085c8548de5c843d055c77d0e25c5a97305c3648b85c0f2bf2
  | 5, 13 => 0x6aa2a6666a943b576a8a17b26a85b5696a653a9f6a5b1f386a51225e69eabb6a69c5578369bfd852699384916973ed896963e3996963839869559d0368ff9c8a68d81ac7689a378a68783a4c68488006683d61cf683d5376682fffae682842126827ab4367fd3a4e67f887cc67d1e37367ad4214677b858c67614a79674b24f46747375a67424b506720e7ec6714db3466ff598b66e3192866dfca4966c5cea66683274c6643e494663933c86623e0ba661f7c066610962a65e6fa1d65a13d92657d9758655e512b655976f9654ff5b5651ba78364fd552c64d175ab64805266643f576d63f3ec2f63ee832d63e4adf76394b5bd6314278262fc693362c0b9ef
  | 5, 14 => 0x72cb48ca72c57f8172b8082e7296f77f7281cc737231c770722b7531721929d672143b3871ecc13071c442fe7192edaf717f334a717a67e7716d0c6471439ef071207ca8707e4b06707174fd705f695e7024f83c702224e4701e315c7004d24d7004212d6ffb51096feda6b46fce39226f6424046f5060256f48b0456f0baa026eede3996eab595f6e7489186e28a4d16df948806dd80d0e6dc260cf6d815a236d783f776d74fd7f6d29222a6d1c736c6cdef7e86cde5cef6cd32d896cc4c21a6c80d4f86c38756d6c2e26c36c2c43e66c1039d26c059e4f6bece3b76b926b196b8fbf7c6b5bbfb06b55bb936af3a29d6ad2bb8c6ac3e78d6ac21fff6aacba27
  | 5, 15 => 0x795d5bb97951fd2f793dbb80793a9ed9792596ba790d637f78f7394978bb092c78976879787b6d67785f93267838546e782f39027829c82677fe745b77d449fe77cf173477c3028a777f9d71777f1efa777eb6f1775bc210774b15a97745442f771e298176ee869876edbb0676de1a8476a687e3762ee940762ba62b7627ffe1761a88cb7602714b75e1ee2e75ddcf5f75c7e71075b5b86c75ac8824758dd725757241c975540d9a75443df5753f2ef275342909749edda07463957d745c8a9e73edc4da73e6ad5a73e5abb273c83a7773c78f2e73c5b7d573ad72f773a65240734c0c7f7340a90973359b817321a5d67313142072fc020572f50f2d72e5a347
  | 5, 16 => 0x7f926f9a7f8eda617f89e2b97f543e747f3ee2277f27524c7f18b7d77ea222597e9048177e8456f97e7057817e30cd887e1753c57dce56027dc082557dbbb3ba7d9122817d8a34257d7561ab7d61a79a7d50e6be7d28037a7d2570687cf8f41e7cf2a5fc7cefe0e77ccaf8057cc64f177cc1bfca7cbde8f87cb5dcfe7cb1c7547c8e64fb7c7656dd7c60dbcf7c5ccf197c5ac6287c3299187c18e3a87bea391d7be1bb1f7ba435707b90281e7b84b6357b3edcc47b30c9417b2acea17b23e0dd7b0cb80f7afc7cf17afa3a727aabf42a7a86835d7a6d47607a5557fd7a3a6bed7a2002e27a1bdef57a004c7979f8716d79d00aa879ccae68797bd88079757ff2
  | 5, 17 => 0x85ccc9ad8597ca6585882567854eebce8547d22b8532a10f8525d94085039be684fbcec784e809ca84c5d81084c4921b84b7b3eb84a12dab848807b5843bc1e384314ef8842d2a0f84268ce38419a29983ea7f2783d9d3e983bbab168381248283794b41835337ec833681e183312c48831f55e0831993cc830b28d38301671882d9205782b16ede828acb89826cc42b821ecf8f820ce8f281fc2de781e1bb8081df1ca181ced75581bc8a1c81b8262a818c0e0a813cee0181274103811e1649810d05ce810020a180eafa1980a33a8e809b275d807e814a80787111805f3bb28042e39c802131d38020f74f7fff68ee7fd75db27fa37ba67f9db9927f95d588
  | 5, 18 => 0x8e155a348df523368de999d18dc88f168dc3155d8db8b55e8da52afc8d9aede48d9a1e9e8d8107e88d1575518cd6152b8c51dea68c3a58398c25eab58c12d4858bf3a7f28be08d8e8bd5f27b8ba7e4a58b86ba0d8b686dcc8b3123778b08a9788adbb4e18abc14b58aaf95e18aad29b38aaaef808a4a082e8a4902bc8a473b238a44a3228a42a5f88a3bb7a48a24a7118a22df4a89b0475e89aad77e8980f73e89604f24894d2c0389322e8d892373be88d4bcbf88c149a3887f5fa98867e97288505141884ddc7187f9173a87ca49e187956b6f8788214c87797da987646b468714730c86bfdd6a86b4a96386a7051086a58b4c869fe1c3863629b6862e79b5
  | 5, 19 => 0x96af0d3996a7f3969694dd9796878b3b964092bb961fb63b95ae67449591799b956a7f0f95515de1954a69169539f554952d7f2d95131e1694dfd44694db692b948ba65d9475a6a2943bae2393c1a80393975dad9381504a937c3f05936d9e239350e0ac933eef38931cab879300e87292d3923892c2654a92b4184b92aa9707926f39c592522f16922dcfdc920a0f559200225691aab9ba91a30507919e8b75919cdbfe9181533e917f4d069166d970914f885e912a8b1c90ec6a379095360d90574fb39045cdc99036e5af8f7f29e38f7775308f53bd2f8f179f078f1215608f117c868eefad8b8ec7a6cd8ec59e748ea285ed8e9b37c68e80d1f18e1ec078
  | 5, 20 => 0x9df868fd9df07e659de06c709dc496719dc0049f9d5418989d4ee1e59c8344699c5b8cba9c334c2f9c1c36209c0360029bb367c89bb337e89ba924279b5e265a9b44aa669b36ace79ad772d19ac9eeaf9ac2d6db9aa586219a4b6f609a22d08499fba3de99d307ab99aacdd79988d0c099799bf8997114ce9969e225992a6b4c99150b1c991065a898de3df998d4f55098c06d6e98b3bfd59884fd169879f64a9877468198753902986c26259855825e9838f87b982bd53298284476981ded0f9804a37897d29ce397c3224d97b675339787791e9781b183975b1cd8972f4caf97288e7b9713ad8a970c960a96f7ebd096f42c0d96e4d5d196d2267196cc25ab
  | 5, 21 => 0xa415d121a40ab872a3c5d8e7a39ea3dca36a9c56a3547053a3231c5ba3161daaa30b088aa30adb25a2fd4662a2da6dcca2d95851a2cb2c80a2c85ebba2c80d6ea2c62570a2aeaeeca2ab2c7ea2aa8354a28a7592a25e1729a25143c2a24206f8a236f458a1f18656a1e6fc1ea1a5ef34a180db23a1414af1a14070aba13f0c7fa13b0342a0df4b4ea0a701d7a09b4a5ba087904aa079515aa03426a19ff151629fe3d1a89fdbc5ae9fa159289f99d5529f98f2409f7dc0939f7b587c9f757b9f9f73ead99f651ee69f5e206e9f4563a49f3ea8d69f10c42e9f1021cd9ef1fb7d9ee129539ecdab359e6221329e36fd2b9e1d75129e1a96469e198eac9e1228f8
  | 5, 22 => 0xaad13639aab4f35baaae09fcaa72834caa63d97aaa3ba578aa260a04aa13e140a9e72701a9d611caa9c83c87a9b9a35ea9a9a7a4a995843ca978c88fa9771fc3a950a7e5a93ed22fa93aca48a8f87e77a8e667bba8e14501a8db4711a8bb3e43a8b0e1c0a8b02aa2a87edc6fa84bc1f0a841019aa820554ea80bbabaa7dd347ca7c97426a7b4a1c7a77bac78a764a98da74a0bf7a747d1a1a71d7d50a70f3a71a6d3b7ada6870c11a679209ca618f7caa6137354a61264b1a5e9953ba5e02ae3a5d633aea5d607aea5419b41a53f610da521c96ea5167ebfa4e3f9f8a4d6bc55a4ba147da4b19d7da4871d38a46d96cfa4692e70a452d539a4249164a4193636
  | 5, 23 => 0xb30dfef9b30d7e05b2e83941b2d52a1eb262569cb23cbf5db21e30c1b21c10d4b2125e62b20713b5b1f8591eb1e7c2a2b1acfcc4b194480cb143f313b106892eb0d957f0b0c0498eb0c0074eb0be41d9b0bbc890b08b8637b05657f8b04fd659b047eba8b0297e19b014e385b0046f68aff7f36eafe01848afd668f9af5334c2af4d6803af2adcb5aeb43a03aeaca2bdae8e567cae683648ae08543aadeebd1cadc6bb86ad8db20dad76c34cad3db9d3ad309ad4ad07714facc81938acb77915aca5858bac9efebaac34498fabff2232abda1800abb0ca14ab9b2bafab8aa6a2ab86bab5ab7a7998ab73c521ab4b3375ab471edcab432e4caaf726a2aadc7197
  | 5, 24 => 0xbac284f1bab667f9ba923b84ba8c77e8ba58a732ba40c0a7ba121095b9fde938b9fbd72bb9d4f5e9b9ad73ebb991b3cfb985b467b97afd34b92c55feb90fb1f9b909773ab904908cb8c68a79b86e43d7b866abadb85710c0b833d918b7e999b5b7d94207b7c60648b79b8f52b79b7291b79b544ab7959930b7877133b77d0b9db76ef9f4b758e944b73e1821b73778f9b7365519b6c5e40cb6bfdd9eb6a738fab68971c9b6823802b621f21ab5cfe451b5cdb83ab5c3f11db5be31acb5a42064b57fec17b5773ff9b5296f5bb4fb0a21b4f574c5b49a5435b48a17ecb45d67cdb4590c5fb455322ab43703cbb43353dab421ec31b3a22863b33998dfb32d60f1
  | 5, 25 => 0xc31a2d7bc2fc7454c2a6d3d7c29e35a6c29b644fc2986c5dc26fa3ecc26b4c54c24fc3f1c24c3aa9c22f6a18c22d3805c207c6acc2071203c1aa607dc1a0b6a2c1303339c10f3c94c10c97bdc0fa0674c0cf6b51c0cccc72c0be4670c0776ca2c065b2b2c025afbac012cd11c00cc428bfc39470bf421ed0bf41a3e4bf37c69dbf277857bed083ccbecf0cd7bec8b013bec12bf9bea09c5fbe7b064fbe73124dbe639f5abe4d83b7bdfff661bde51ea0bdd79aa8bd80f7debd59acffbcfbe880bce70b4fbcd03c4cbc8d37cebc862339bc834d68bc683b4cbc5053fcbc4b5722bc036ccfbba3c8c5bb9d7e11bb5e268cbb1c6a9abb0bf30dbae705eebae209eb
  | 5, 26 => 0xcbb5f486cbabd586cba4501ecb8a7fcbcb7f344bcb212f4dcb18dae2cb101ba6cafae7ffcae19c8fcac69cd6caa75e71caa19528ca85781aca77153dca730d26ca4ee242ca352321c9feea08c9f0892ac9d4f0dbc9d0f9e8c9b38948c949bb20c9395c04c8fbb0bdc8f59f76c8ed4b0bc87f9411c8722a3ac847b21ec8112a4dc7e8f9c3c7dfd566c7cb002bc7c4f953c76a4542c74e0352c730a122c6d83931c6d0b608c6c48c8cc6bd5995c690d246c675d728c62f2c19c6055721c5ee476bc5759e56c56bcc8fc5511326c500ef6ac4cbd7e4c4a0d7c1c456137bc4354b89c3df73dbc3d9c74ac3b31195c375b786c3503d3cc34ce748c3454cdec336a832
  | 5, 27 => 0xd4d59fddd4ba30bcd4a5219dd48ddcfbd47062e9d3f88dc8d3e42a89d3d1aa41d3b79a0fd375bf09d36866bad35098fdd33acc35d3196317d3088060d2a37f2dd29067c9d2768880d244d312d23141c4d22e13e2d222ef16d20c6161d1e23fe9d1d89c07d19d2bafd19247afd168768bd1296d2dd1250926d108af20d0bd9999d09b1db9d0686751d067f22bd006ea9dcff44ee5cfd428f6cfd333b8cfcf8c8ecf6017cccead46cace6d078cce698a5cce5a9765ce39eca0ce1d0f52ce0e7feccd89c22acd618e28cd39c9f0cd1cb5cfcd11afa4ccf8cbfccccfb8d9ccb107f1ccae4e91cc8c6549cbfcc8b6cbf0cc29cbe126f3cbd5925ecbc43418cbbc3a60
  | 5, 28 => 0xdcde0780dc798bb4dc43904fdbdeeb5bdbd987aadbd32e91dbbcb010dbb21419db9c1da4db5d3a29db352dfcdb2f5b73db2c2d06db0d41efdaff2ab7daeb7376daa13e06daa035d5da9b7b3cda954ffdda8b47d4da5c3dc9da4f5697da0b8a6ad9ff5e5dd9e8fe99d9e78932d9e1c4d2d9aba215d9622d46d956e2c0d9384912d8f3a0ead8b987c1d8b879a4d88892d7d871901cd85a96f1d82dd2aed827a4f6d8092f9bd7f0839cd7b31797d7885ce9d783507dd72a5791d728fef8d6c81113d6c4a956d673ae8dd634eb5ed6329c2ed62eeefad6021b8dd5cc1a54d5bcf982d5b3ecedd562a80dd5608ebed54b7ac8d541f984d5327dc7d52cfc65d50b7ebb
  | 5, 29 => 0xe59f2b04e599062be55fc138e5553527e5461169e513d66ae4cb5f6be4b4aea0e4abdee5e41fef24e41870a2e40f553be3fbc987e3f15040e332acd8e3300e07e3228e95e2ee4063e29f6d4ae2870527e249399de238941ae1ece3d3e1d332a8e1c6850fe1c5c069e1a7844ae14eca7be12fadf9e12bff39e0fed241e0fcc9b5e0a6e08ee0852c4de07a5ab7e0710dc7e05b7550e036d42fe00d6835dfcc0701dfc93867dfc7c81cdfb3207edfa7a2d1df845dbfdf58fa6edf4080eddf388a4adf29557fdefd59cfdef088b3de83f505de7bf76addfedf15dded357cddd2f041ddb26098dda7543fdd8aea58dd82f807dd65e955dd62f092dd3b36fadd16fc87
  | 5, 30 => 0xecefdd6decd39997ecc1a277ecbd5b94ec8f7cdeec6d635aec4f4925ec21996dec21666bec1ae814ebf878ccebdef35febce847ceba8d24aeba64b46eba154a9eb2a8cfbeaa5440aea9a57f2ea94eca2ea902df2ea7496f9ea551263ea2a39deea1effedea130ef5ea0b0e4de9fd4a14e9bab85ce9b2644be9b20937e9994cd9e989d63be964005be95eaed7e95c0073e9479cbee9453fb8e927a7d9e914e065e9140821e9102207e90c0839e8d20947e87e9edae871809ee82bb86fe826d81ae804b296e7feadade764c218e75b3439e72c3bbfe7179e83e7129e65e6b0f45ee6a7b50ce6a21aefe692ef6be68d1dd0e67a7724e655e86ce63dce54e63c0f7a
  | 5, 31 => 0xf304f307f2f91c68f2e8d704f2dc899bf2c0e096f2aeebe6f2ad8c1cf2ac4602f27cdb11f2711c70f25ef3acf2212436f204b5caf1f6874bf1d1cca8f1bb96bbf1b6ce13f1183e16f11341e9f0fb8eadf0d57273f0c845dcf0c5e3b8f0b6c839f096d45cf05e9546f046264ef042fd53f0150e22f00ddb61efdc18d5ef807e96ef638ec5ef5a2eb3ef3311acef2a46efef1bc730ef0b6256eef18982eee31972eecbd261eec14e92eea30b0eeea19148ee981ab0ee8aa329ee888aceee7dd8c2ee7976fcee6b6eb7ee640a36ee360456ee33056fee28a100edf841d0edd6ba0dedcce480edab666deda7ca3ded98721aed2bfb70ed1afa22ed131d44ecff010a
  | 5, 32 => 0xfbee317ffbe9eca5fb8dacf3fb526d74fb47cadffb46b1fdfb39e26cfb25239cfaf42432fa91d585fa88a882fa36c656fa02fcc2f9e6ce1cf9dc6b62f9da5f39f9bff6def99e59f2f98f057ff983507cf96aa9ebf95ad40ef959b786f94e61b8f91b2226f8eccc0cf8a8df82f855d2bcf83620a6f8208625f81eaeccf80f554ef80b367ff7cb0a4df7bb3e45f7810ac3f72b27b8f6ff4c6ff6f50694f6d968e8f6077642f5f4f64ef5f31ef5f5e3c54ff5c5a35af57892c3f56221c7f54ae1f3f512298df4bf5f12f4abb9d5f4aa9fc8f4a92a7cf45aa78ef42e15eaf4180426f3e72692f3db5590f3d21dcef3bed78df353dbb5f34a0a3df333b5c6f326a67a
  | 5, 33 => 0xffedb846ffeac494ff9b3e67ff8fbf48ff7e4ddeff6978ffff67a6aafef91741fef3b637fee3ec35fedbf23ffea3bdfdfe6dc03dfe28c8c5fdc64bf1fd9c0ee9fd7adeb8fd5f2f33fd40f633fcf24e5afcf0fdf9fca5cae5fc7f4cc0fc66f20ffc5c5e3dfc2ca4b1fbf04f5d
  | 6, 0 => 0x5e7fa2c05df0b850578eca70531379d051d28ee0517f4bd04ef4e1e0496729d048c1d040482bce90470d042046c59100461dffc045596a90451a62a04481645043c24ca04362bd2042f0bce041e662a03df100c03d1223d03cd277803beb3d903b86fbb03732ac503730a790369a9810367e3620364a72a03600225035f4dfa034fdac8033350e50308608002f920e902e6912702b3f8ad029803a602665f5e02657154023fef2101eff6e701e54b1c01da7e1701c0ae8f01bba42a019d2ee6019b5fa4016babf00106404d00f7b9a500f5f82900e9e49100e3120700e2cf8900dcd0a900bc2d0d0061e38c00616852005ec4230033471e0029aef00027d797
  | 6, 1 => 0xbc438440b710c2d0b6b3ca10b4b2d6b0b11894b0b0ef74d0b04c0d00afd82840af6a9760af69a160aea6c850ae759fb0ae321810addd8b70abeaa720ab2c1070a7364c80a71277e09ec53e709e2bbbd09c867e509c4ccf509b30680099c88640981ba140974d4bb094b65df0930c27709286ed9091764ea0913e716090f78e1090d6eb408e4a38308d8769f08beeedb08be2d9f08a423e2087b0db0086a275f0865eee508542ba808428fee082fc60f080ea58f07fea0e107dae83d07c0faa807a0fc8607909dff078e2e06072cd91106eb4e7b06af92550695f6490678ad430678940b06755d730663b0240642b82606289bd10601de9205ee31b205ea43b0
  | 6, 2 => 0x111ab21910ef034110ea277710e9d43d10e5309510d02a8710ada10b10953ad7107afb551070a54c106bd74d105287fc104bb8b9103bf3ab10325b81102916811008f6b60fef75350fe344440fe281f20fe263470fcf34470fba94b20fb5658e0fb557ae0f934c0a0f8175a20f7bb38e0f6386da0f138ea00f09a4000ef5c6fd0ef0f93b0eee46680eb9abc60ea5cec30e97e0e60e8f61600e8b1c230e6f08b40e5e4da90e5df0210e1c1b500e1076140e02b9ac0df372b00dc07dda0dbecd270db3e8d50d8529070d7a72cd0d6df93c0d59fc0a0d15fc5c0d02b7ca0ce0a10c0ca62a4f0c6790470c660f320c5a7e840c3ac9150c2c5d320c14f5d50c0f33c1
  | 6, 3 => 0x15c21a4d15b1772f15af4bc515a837b015982d79157a04071574bc1c152ceaa9152a45d1151f252714f7e5aa14ef78f114e32b0914e17f6b14c9caec14c18a7d14b338b414affc33147fb58f14731b461463a74f14594254144dd237143340301424f735140c7b2413c68b08138543d6137692ce13711278136dc1661346f314133c9b871337f3411335a8b01323bf87131afadd13195c251302018512fd38ce12f908b512f606d212d4cf7512a81bdc12a60e98129dfe451288ee2a12857e3a12564ce212358600121652b0120282f31201859111f3001b11e7374211929912119098e9118ae2df118a288b1187f90211868593117fcf9b116b7904116aaa53
  | 6, 4 => 0x1b98a8801b92e06c1b85dea11b716d8c1b6957791b6438a61b578f6c1b4ac88a1b49c2b41b2ce8521b23670e1ae9aed11ae49aed1ab6e36e1a6a36081a25351f1a1cbd951a1a3dce1a0e1e011a0d58aa19bd60701951cc271949af151944f67a18ed9e0918ce8c0b189da5cf18880a77186f054b186ec524183acace1838123d17f89e0017f8716b17f3b30d17e28e2a17e1c8d317ad328217a8e17017a40ad61791d099176ac93a175e7a861743637d1742444c173a3582171bb45e170d0f42170b7d6b16f24c1216e3da4416dbe4e816d5dec316ab227e16a6c2e4169dd7661684ff0c166c213a166c11a616604763163424e8161c290015f1c38f15de9e5b
  | 6, 5 => 0x214284b22130b6752115b8de20ee551120cf24c820bfb0d1209e5cd7204e41f8202fbf562023c7c520150b2d1ff802511fc54d2b1fbc84251fb097161f9db1c61f8726571f7a65621f671aa41f4cb5901f3338981f2b2f6f1f29b7541f294b2e1f16380d1eed030f1ee012e01e939a471e69702e1e62d9351e5feeea1e3bac671e33f1491e2ba0b81e29e5df1e22b53a1e19824f1dedd7871dc782861db4c38b1db28cba1d831f431d6dbd741d6c0d851d39514a1d19de2e1d010e751cfb0f0d1ce461a31cd6d2541cd471691ca642361c9ff0f71c9add121c9469691c6b2f8a1c6200b61c57d3141c4b90ac1c3dfa221bc8b6081bb5ea671bacb3431b9dc571
  | 6, 6 => 0x25b71e3c25ad6cc5259024ad258fc2bd258c480e2588c260258255562554d964254f218d25486ea2251647102515df97250066c724ec0a0824ddb1de24c5b80724ad21de249be686249b183d249814ac2480604224800cd1247985a32460e841245d29a4245240ba244d825c244779732445f888243c5d7924298d69240d8b8823e998e023d2dba623a94e2723a7934e23a1d14b23916c71238cbb82236494d62356c57f234758ad231647112314a387231290212310ad4422f7a82222f10c1322dbf21d22c2192b22a26893224ed9af2243e2692221f28521cc523a21c6893b21ba08c421b2b62e219c151621927cec2180da6d217ab55721660fa5214bc1e1
  | 6, 7 => 0x2b00d0ed2af74fa92ad3257b2acd4cad2aca17912ac579b02ab416b62aafc45f2aafc30b2a9408632a7f2c422a7c4cb82a5fcc252a59ca302a529e272a51d5e52a4be9df2a2f77b12a2b25da29ecbca429d9788b29d57b0529c3318f29b101a729a354c3295addc4294bb8b02947dc212941ea3e293ef0cb290f041828f8a49628f1f20428d3472a28ae69ed28a8ac5c28a7eefb28839e51287ee8812866e182283a9252282441e8280b43e927d0de0527d05d1227bf950e27b9bfe12793b1cc2780e5cb277868ce276293b627260f7a2724a1d326d4a99926cf288c267f5f1a2667ed5026630696264f9a5c263702a3262f66e02619a8e025fe6b7d25f885c5
  | 6, 8 => 0x2f8e81762f7bd1d72f79af052f7602392f61f1a42f4d60c62f43fc842f3843e62f2115aa2f1ece9a2f0915632f0450062eeaa05e2ed1494c2eb518e42ea1a60e2e9aa8242e9a8ca62e81b44c2e71161b2e6406cf2e4f71bd2e3492d42e3298702e1a10362e099d422dec4c3b2dd4be112da820352da2906d2da12c412d9c54012d6a12472d5907342d4e4cb42d4a72622d3818ee2d2c60c42d2a35522d1a1a0d2ccea50d2cbc26f52c9b0f0c2c9a21ca2c8ab25d2c8388792c7d65bc2c56ab272c44bc582c37e6482c3561912c28ee9f2bee805f2beab2922be4164f2bdbe7d22ba81ad42b8bef982b6d7a152b42ebdb2b3724822b25634e2b1d81db2b039043
  | 6, 9 => 0x34b5192234ade1b234a01d183476687c3465002634637c9f3436cc6c3415c963340a509433f9965033f4c7a733eec38a33ed459233c18f8433be143a339d4d58338293e13376a2e03343e39a3326aaa633111f0d3305c1c332fcf47f32f3ca5832e9ee3132e0fbd832db405e32d9481332c6247d3287c029325ff70832559be532459d3f3235091b323398f33208379931fabbc731faa9a731f5e56f31eeee3031ee3d6631bba5333183e930313b98a831255c9e3100485330e4b5d730df106930c4f79530b117c630a9151d308f182f3084056f306ff6c030647804306041de3005b71f2fe68ad12fe62ccb2fd869492fccbc182fa473fc2f9634912f9412b4
  | 6, 10 => 0x3a3578003a33b4c03a2e78fe3a1f68033a03e49239e22f3239d640f339cf6fc939ae5ff139ab2092398e074e39886a463974f096395e67b73951505f3938a8d539307e7d38d448ec38bf8b3a38a8931b38a0ea4c388c56a2384751be382957bc38208b0e37f79a3137df808537d3d8fe37d092d4378f884b377f2b04376c07f4375cda6f375aba07375409433741152c373e915936c5f93c3690c18036760102366e0d2336464c6c3623390135fdb04935f3e15035d9a70e35c768fb35ab76ca359c7ee43589aed43574b17535733b123571e9f4356d6a5c355562113548877d3546469235423728353f5bd1352f2a30352342d8351585553501f86834fa7d57
  | 6, 11 => 0x3f6f9dc73f4a59033f40ca6a3f2c17733f1e85253f1d5b413f1826db3f0e78d83ee601e03e8a56bd3e8876823e733b293e6fab643e6418923e5478f63e4f75373e4d06af3e4bf4e43e49a4933e48d4a43dfaed473dfa28443df8dc6a3dded9103daaf50d3d9b5fac3d889f303d867f143d82fea63d6dad853d5453633d3c093d3d34f3b03d1db54b3cf96d553cec11033ca4834a3ca37c713c72d8c53c6008eb3c5771143c4f4f863c22e08b3c20476b3be808a93bd9efc83bd2429b3bb349393b89f78e3b49ff043b3db3a93b23f1b33b14c2363b0397a63afb678e3af30ead3ad62e4b3ace81603aca560a3aa6b79b3aa316733a8e12103a83acfa3a3bae77
  | 6, 12 => 0x454c0a154540cac04535ec6644d98c9444ce56ea44b9308244b8659c4489945a44648fab443b61c944235b53441f3da143f9deaf43e699ac43e522c043d192ba43b16cdc43952a864388078c434f0f9b432803ce4324b8bf4321fd6042f73de342e8a39f4299b0ed428d03544267168f4255ca4a424dc5f04244d742422890ce4220516e41fb1dfc41f0a53841d8989441cc9c9941ca285341c6d4e841adb6e7419c067741887fb841790f1f416c5a414169a6594165d88a41270f564119dbd840fdbf6140fc73f740c82de840be72bc40b751ec409afff0407e9c10406e21164029b3d93ffa69e23fd9bb9f3fd749383fb4d4913fa139233f9d86f23f7076a0
  | 6, 13 => 0x4ac220864ab171ca4ab0d2994aa2d9b84a9023c44a7e712a4a760d7f4a6d62374a4875344a346a574a210feb49ea496c49e8415249b7fb9649a6cea8498510814975830c495fb3e049492b114920a53548ef579048cc295f48be544b48ab7aa348876e65488542c24868773a4852e153484262f7482544d7480ef47a48081ffa47edaae447eb6c7747bdfd5c47b365c547a2a97f479e5e7e4772b1af47617c3d474925b0473bb91147289a1f46f8507046f2fd0b46ec485246cd8bc746995043468606aa46743057466d2e50466697ff465fe3ec46370201462d7f5f46261df445bd03da45a00134458a4dcc457eb7a64574b887456d0ba0456bffb44554e912
  | 6, 14 => 0x4f9df95b4f9328614f73bd3a4f5b530e4f3660e74f3457994f1921214ee90cd64ecad71c4eb239ba4e9fe0464e7adee24e436a8b4e20a4374e05bf744e04a4b54dfdbbbd4df279b54def06044dea46804dd79d914dc7e76c4da435f84d9f1c664d9f0dca4d73a8244d67988a4d40dc154d2fc3374d23afea4ce3515e4cc11eab4c9f68ef4c8ec1674c7b51494c7a1e3a4c6898454c63b9114c608cbe4c5fb0ae4c4122e34c364fb64c2ed2744c25c57e4c17dab44c1094844bf12aa94bd22be64bbe3d314bb0a0584bb056664ba6cb954ba4d1314b92ed324b6e0de54b64397b4b464f2b4b380dc74b312c994b02bc214b004db34af656f14ae316124adcd03a
  | 6, 15 => 0x541f58f4541ed8c053fd9cbd53fd7c6d53e9658f53e3a37b53cf60ba53c4fb1e53c34f7153bd7fb253b9c9235389b1ec5382dcac5382151e535c9bb7534617a1532e7696531f7957531539a852fc406a52d9308a52b8353e52ac4830529a48f3528be3cb528799f5528730c1524ef521522a38b65221ae8b520fdf615200147151d7be1851bfe72751bc4ce751bbdc2f51b5da2151aefe8d51a73c9a51a20d76515a8b4d515a7b8451588120515040d6512422d9511068445107c7d850f666f350f4855150c9518450b93b9b50a66eb9506914e25041939d503ed7da500a7aab4ff99f304ff4cf064fef61944fe315494fd7d7484faf070a4fabd24a4fa4d6cc
  | 6, 16 => 0x597019ad596861d9595f6189595e5af2594796cc59300b6559264aee5911564658f85f1958f5288158ee850b58d652b458c905b058c2679458c15e0c58a866df58a222a75880c1335865448158642c15582653da580fb53357f58c9057c0103057a841e257a41dad579c512c577b86cb577afaa4577430f957715f43574a5efb573d8064573bfbde56b2bca7565fc1da563e7ee7563ab1365624790a560f05cc5606e4885602923155e5a24855e50f0855d18c8e55c6356e55c3592955b299f755ac9802554f6acd554dca365503cf7954ee971554d6fd7e54c738b954b773a254a9d1e05493a543544d4f7b5441f528542d1fed542ba4485422455c5421c38b
  | 6, 17 => 0x5f01e2a55ef024185ef01b2a5ee600e35edbaede5ed8a8425eb1ea6b5ea008a25e434cd05e3abbc95d9424225d866a6c5d85e6e95d75583d5d6a37935d4fd0015d41bc025d2650f05d06ad025d0363f15cf6ce0f5cc09c6d5c9f45c45c69c1515c56672d5c4f4d8a5c4cd6fd5c2241f15c1a38ff5c07afea5bf0452f5beba1e15bca40c55bbb25b35bb39c3c5b4f406c5b4bb1635b1fe1e15b0f668c5ae910b15ae14f485acc23335abeea005ab76afe5aa3dacd5aa3717f5a6ef1c65a53caa55a3b450a5a1ce3d55a07be8a59f97e0359f6b9fb59f696eb59ef448359ebe1ec59d5f54b59cbaacc59bdc1af59b68b7059b5fc7e599be9b2598566425973cf66
  | 6, 18 => 0x6464de7f645b2caa64418a4b643fc4886415375963fc720b63f4caac63f1921163e5237d63db1430639a1f90638c77536377ed066372352b634f6d18633f9436633877d8630f1ff862d025aa62c721d362c36fa262c093c9627bb88f61ef5efe61c8fb6461c3901461c0daf561bce03061b06b0961af845961ad9a8a61534b90613e65e0612db6236107415f60f37a9160c5e0fd60c2f24860c1485c60c0382e60a4d0b260a495d360991464609396356079ed9a6061f1ed60439dfb604334de603fd900601f33a66011f9b35ff03dda5fe1a4ac5fcc59ea5fb6fde45fb42a6e5f7d59c45f6bbea55f5356c85f4795795f4013645f3ff98c5f25078f5f12d609
  | 6, 19 => 0x690625d668f6c7c068d60e9268d180ae68c5e9e468b2351968ae632a68878369687ad1c2687537226874cda5684ee9906841e55b6804c3ed67ff1cb867f64a4367b3ff5067b2d6bd67856df5677d4ca36764071667614a79675d6bdd67530f9b673ac156672d5469672c55066724cb3267035dc86702559766dc5ccc66d7558c66d4d2f866bd75ec66adeba1669ec374669bb37b669ada586686bed36674f84b6643e494663248a6662b309f660dae8f65fb51eb65e0e92a65d67acc65c6be2265c6667265868292655e10cb65594d3f654f3c7a65277fc46525e0c6651ba78365126579650a0f8a65008e4664fd552c64f1711964ecbd9864ab24e46472cb29
  | 6, 20 => 0x6e708f1a6e5dbf0a6e48274d6e3c5d0a6e3b71716e28a4d16e08fec26df98a116dd75a7a6db0ea3d6da8ea3b6da3f0a66d60f2036d58f2016d4f7b696d3d4fe56d3c52a36d1f6a6b6d1b471e6d065b786cdb4d8a6cd4d3896cc4e70f6cb9f4956cb221986ca687206c6f87f76c4f30ed6c41e7c66c3557fb6c1540406bd6d9c56bc9930d6bb00eb06b9aaa0c6b8784d76b6e814a6b1cb35a6b17bd386affd52e6ae86d616ad94e756a6a6b076a4e82cf6a4465626a3262896a12f3c86a119ba769f2685769c608fb69ade0f2698d0c2f698ac2c3697599bc6967b87b6955723c6948eecd6946bffa69402742693f6148693aca89693753596925c4b46920319b
  | 6, 21 => 0x7423910d73eb4b3a73d1275c73c8a1b273bd534173bb450c73ad215873a7b608736f9bfd73630e18735aedcc734be3597308fdf972f94ceb72e79e6272cbdbb272b8082e72b31aef729e874b72539bfc724fc8537234ab5172208d7172205999721ce2847206f16571f09f2f71dffd0c71d0dc3a71a69f3271724203716879bf715ee5e8713d1090712a8d6570e8c16d70e1439270dd6c9770bd630070a7b6e4709660aa708b90a47072f774707174fd6ff152ad6fd0091f6fc3bdc46f9e87496f92c96d6f8e96c06f89a1c16f84ae576f7717e56f5060256f47a1236f422c1a6f0868366f0625746f0063606eea95d06eca9dac6eadb7446ea1dd6d6e9a9d96
  | 6, 22 => 0x7958efb4794982577934ee7c7930a407792fe1c679251f16790be50578f1ea3878d526dc78c87cc478a2a6ce789ae2c1788ec9db787e4e1b78147fc57805deee77d957d0778cacbd777e3bf47754d6ee77482e0c773ddbc277246fcf7721e0b0771c5bb8770f4e3f77098c2b76fde26376fc77b476f70c6476e9837376c323a676bc288776a7fdce76a5356c7695953a766d2e0f7657f31d7617c20e760e055d75f7304d75f403fa75efb07475e8e31875e45fe475c6702675be0d2375ad197175a40bc075770027757241c9753b0f24753540cf752a8495752967dd75294717751566f174f8dff874a1bd93749eb4d2749bb4aa7480afc7747b582a743e165d
  | 6, 23 => 0x7db5bc987daf52587da1c2f37d8c64707d809bfb7d771ab77d7561ab7d6d1c657d62ad337d50e5887d28037a7d27c2267d1a81217d12b4f97cf8f41e7ce0cd1d7ccea2b57cca88e77cad49567cab4ef27ca846107c890f7d7c6f89a97c5e6bc47c4e63367c4916a07c3a86337c231fd17c13c1bb7c0e738a7bde37b47bd1b70d7bc1b54c7b9283f47b71bd127b55354a7b5289c27b4ee99d7b4e95217b4c6d027b47ce557b1f29077b1e52c87b17bfe17b052ad07afa3a727af0c72d7aeca21a7ad3bdc97ac68b0c7ac6224a7aa7b0167aa6e1657a776b9d7a6c2fa37a56e92b7a38d9cf7a260b4f7a1d64037a0de84479f82a8c79cd6bc9797345b5796a729a
  | 6, 24 => 0x84870382844b2ceb841d15f4840e858a83fb34b183ee409383eb71ac83b67d7883b0e07083aab2ee838d5573832851d28320c26b82dce69482abb2fc8293a73b827ee24d82689a03826787e2825e80c882453fcc8243af018227ff868203cfd681d69f5c81c2b0bc81b3d79c819152ee81914cb981704a73815b7e9b814d648681449e6d811932cc8118530b810b4a3e80fea8b480f7dc4880e9850580af5cd18070f81a803ac6088033d1dc8020f74f7fca3d707fa848b87f95d5887f88c63c7f5dffb97f110ba87f0f2a6c7f08ad717ef39ffb7ed7b74a7ec1136e7eaf69897eab3e337ea71a067e8ef5107e8ee8f47e667ce37e5187567e006d167db8b537
  | 6, 25 => 0x8a2ba6e88a2920d98a1d8f488a162a828a157a5889fdcc7589d3d45189c874a889c14ef589be9d528969d1fb895e119b89360db7892860f9891a9e158919d9c1890db2ac89075874890081ac88ee594f88c9cc3288bd0565887f5fa988625c36885f6abb884c0c6788380703881c49f2881963f687aef53e87930d7b878089a38777e3798765ed6c875dd357875c3b86875217e0873e4224873d1d2386ee49ea86b8db1b86b73c6386b042d186a160688671f899863bde8386325d3f860c772c85e5703e85ccc9ad85be3aa2859e37c885505a07854eebce8535a5c58528c31d8526880985142e958508766b8501e6e884e6856e84dfc21684dc39bf84920124
  | 6, 26 => 0x916bcf4f91516de091506cf891326c57912b8a9990d5b4be909cdcb59095360d9094cdf490090fc88fc598fb8f7938638f5b40ab8f4a93818f123c0c8ef115148ed73c228ed4ecfa8eb853c98e878f0f8e8731c38e6cc6478e6481688e44bb3e8e4314e28e3314478e1bc80b8d8b4ba18d7b329c8d705be18d5817eb8d3d197e8cffe2958cfe48f58ce78f538cd127ec8cbfb1058cb6d2a28cafea5b8ca00cef8c89ca3e8c4fd8088c44f81c8c33df348c3025638c2394268bc476c98bba093b8b967e3e8b91934b8b68fd6d8b67ce0b8b44cc0a8b2aefdc8adcf7268ad815c08acfdfff8abd117f8aaaef808a948b2f8a93f4548a8fe9ae8a84cfe28a51f6aa
  | 6, 27 => 0x96334bec9624ea4b960b80a89609ed7f95d4f21195c3a14a95bfd2c395b461b3959e892d95809a0c9578d28c9573a910956a02a795685e63956469799552f7f69546424995337a0a9530690a952a9fee95159d3b94d78f7b94cc472194c80ea794b3aab19473d8a99469610994580ad79443b9d0943d07ff93cd9f9493c41e50939c72a99398117393975dad9387205f937c3f0593491b5f934819399347170a93173b5d930ff52d92ed4ba092e46e7292c90fad92c354b992c0c5e492b4184b92aa970792a4d7e892967d77929678d79280870292780d7a922dcfdc9223d5e391f1e11491ee814d91c7c61d91c0957891be44d991a0bc9e918c12cf9179b95b
  | 6, 28 => 0x9ac5089d9aaed17d9a754b229a567ad599c03c8199b3e28599ac2dd299a5b1059997027e998875d199833cc8997d9f7d997506c199486fe89934b3649933ee0d992da2fb9920a70899191b5198e3f5d398cff06898bc47b198b79c0698b2394b988aba099847749f982aeafe981e4080981dac8f9814175797f4839597eb629a97e0a93897be347697b5b77497a18fab9795927e9782734e97562fc597526026974979bd97454143972c110c971ce01197109229970c960a970989579706f90296e9d2bd96df3a8896dc18d296b4274f96b0705f96af43d996af0d3996a2d67c96a08266968d98729686a97496745000966f49a796648c29963d63cc96391f75
  | 6, 29 => 0xa0bb6216a0baf7ada0b056eda087904aa08716f7a07c35afa0458302a04069d1a029f286a029a916a015c9979ff48b659ff071979fe763989fd5c6869fd341cf9fc9c08b9f9a13039f98a8619f7a74259f79acb89f66b86a9f616b199f12f8d89f1172df9f1021cd9ee91bf49ee79dfc9eca748b9eb901629e97a5c29e7a7c519e64a2b59e51f6f49e23cf9f9e198eac9e1510ae9dd731c59dcd98c69dccca159d7cd1db9d7a3fdd9d7758c99d73a7da9d59bf379d4921479d3ca2d59d2aec019cbecaf39cb4345a9c57c92e9c2f5f949c2602879c07d0f49be3302e9bd872909bb4ab1b9ba853209b50662a9b503fd59b310b719b050dd09ad61cba9ac9eeaf
  | 6, 30 => 0xa69f33f1a690455ca677c3b4a63e9811a625a067a5ef5754a5d9d164a5d19baca5d17931a5d11e0ba5b4c229a5aef854a58e82b3a56cf42ca5654a44a5243fbba509c572a4ce50bca4ab7790a4a17999a46ad70ea44d0fd9a40ab872a3f5496ca3cc2c90a3c83635a3c0119ba3ae418da39a52d8a38c2f8fa3507ba1a34b4635a338ab12a3368cc4a31e6644a3008367a2df275aa2c9a16ea2b7fa48a2aeaeeca29644aaa288ad07a27e1e97a252f922a23f864ca23bc8b1a236f458a20ef659a1fcfe20a1eb96eda1e6fc1ea1c25cbea1a57486a1997a9fa19481c4a164670aa14aa22aa144b377a1372db6a13204c8a1198e73a0faa9f0a0e1d551a0c99639
  | 6, 31 => 0xaab26cbbaa9dcc29aa9aa165aa8f8041aa80c873aa68734caa6426a2aa5f4ba0aa260a04aa226dcaaa187b12aa0f5366a9fb51d9a9e42caaa9e39ea7a9d611caa9c1193fa9b797fba9acbe1da985995fa92c567da927693ea924beeda91eaefea8fc8faca8b25dd4a8ad0459a87edc6fa87d017ca86bb5cda85d2f53a85d0c1fa84eabcda8398aa7a837cde3a82ffce6a8246ec5a81448baa802226fa7e69052a7e004aca7c86c30a7c4ad94a7b6aa4fa7b2cc2fa79e9a32a798fb65a78f0814a7850bb6a775eda3a7642739a742fea4a735137ca726cb25a7264e23a714831ea7115a5ca7106d40a6f4b12fa6f31f27a6e3d43aa6c7bbeea6c48ae4a6b50909
  | 6, 32 => 0xb0d6726db0d4c319b0cb377ab084cadfb082c350b0717212b066581eb032cb16b0328fe8b014e385b00ac050afa53322af90988eaf803354af7022d9af6d5004af561ddcaf4e51faaf46c454af19960baf0625a2af04ef83aef93aecaebc3a59aea942b2ae8ef700ae865694ae841cd1ae7a39c3adf49cb7ade2fa2fadd81a01adba73dfadb5d25ead99ae17ad8eaf9ead88ada9ad7a49fead6e730fad6508b7acdfe520ac76bf9aac6c009eac588cfaac3fdd18ac2f4b51ac2a36e0ac003744abc93a66abb03f0aab8d93daab78f445ab77dc71ab73c521ab4232a2ab40601fab3fac7dab303c00ab15da7fab1403f0ab0e820eab07d3c0aae33dc0aacb8ff0
  | 6, 33 => 0xb5c05b9db57fec17b57d59f5b574651fb5516de4b52d61bbb5213178b50e62f8b4fbb52eb4fa7443b4f70235b4e8f564b4e5be13b4dcfc66b4db6cefb4c8edb7b4aab54fb4a73beeb4807847b47d250db42f4f67b41bdfa3b3f5d18eb3ec3847b3ebbbb7b3caaf8db381053cb37af19bb36f17c4b36b98bbb365426bb32af961b32460e1b31a485ab2e81e35b2bd64efb2b16c8fb29d5de0b29d01e9b28b7e53b288c6d9b2808df5b251df28b236c8f2b23095bbb21e4bcab2098cfab207fa7fb202e6e6b1ed5575b1e7b1b5b1e784d1b1e4f81eb1d1db1cb194ffe4b1910fe5b18a13f1b167f44bb143f313b143bae8b129e1f6b11b2fb4b0fa346eb0da9590
  | 6, 34 => 0xba33a998ba1dd480b9ff81bdb9e3b15eb9d4f5e9b9cddc46b9b88c03b9a54bf4b99cf09cb998f5d7b9968efbb98e8086b985e219b97b0eecb9759fd1b946b1bdb931e05cb91f48aab9067050b900fda0b8ecd21fb8e8a3bbb8e666bcb8b1f087b89417fcb88b0e61b8752a0bb85fde04b849426eb8449b05b830bd09b803af6cb7d4b42db7d187dab7b3b732b7ae5bedb7a74ad2b79b7291b799c159b7994444b792bb6bb7818fa0b780f8d1b77afbd4b7310097b71c290bb715b018b7065085b6f454d3b6cf437bb6cc30d1b6bbcb3fb6a4d9aab67c3d19b673b73db654e170b647fc4cb617019cb60a4000b5fb8827b5f919b7b5f80412b5e2b780b5cfe451
  | 6, 35 => 0xbf6167a7bf5a60abbf549e97bf4c0df3bf421ed0bf3ec943bf04d10cbef047d8beeed109bee8cf14bee42f69bedb229bbecf0cd7bec30c54bec1868fbeb7bba7bea39963bea0830dbe94372fbe909841be40b9f6be3b2629be1a19c4be0e5e4dbe074fe5be024282bdf82bddbdd6e105bdcd39d9bdb6cc26bdb29073bd983225bd629839bd4a4947bd430f80bd3f1293bd398e3cbcf21e2fbce62531bce09e1ebcbd6dccbca6a663bc9688f7bc7024fabc6ea379bc671fe7bc509128bc3a890bbc0f9652bbf2c874bbb71e67bbada7dabb763537bb541065bb33c53abb0f72afbaf20b7abaee7d32bac393ecbab8675aba93a632ba91efa4ba8c77e8ba878aa9
  | 6, 36 => 0xc4b76331c4abb28fc4a97e30c46be923c469f4bcc45985f6c41e0c58c41d865ac3e14ac6c3c9e990c3b6d0a5c3afb5d6c3976b91c38b3cc6c3482683c3475167c3454cdec331089fc320994cc30d3bdec2f2c282c2e817d0c2e16d79c2d1a0f8c2be9111c2b7420fc2a53909c2a1cb9bc29e9fc2c29b644fc2711dbbc26b4c54c251d361c232085ac2314303c2071203c1e14ac9c1a21ea2c1835c6fc17c8188c17a8724c164182ac15649d4c11abfd5c10ab287c10578c8c0f05a28c0e054bfc0baba4dc0b5dda2c0633995c04b05eac040ffa0c0067883c005b32cbfe4b3a3bfd25feabfcbeb1bbfc5680abfb5baf2bfa6035cbf9be436bf8eec64bf8267b0
  | 6, 37 => 0xc9fda218c9fc6f40c9ea7394c9e404fac9c7b516c9c60297c9b71105c98c361dc95ef835c91a9387c8f6e205c8c4d714c8bcfecec891d097c883cc8bc87ee448c815a333c803a936c7ea6afac7dbbffdc7c08a2bc7bd3932c7a9973fc79b7cfbc79aa72cc79a72c0c77fa148c778ab06c76d40f8c76a4542c761404bc730a122c71c8981c7017e15c6f41f6dc6e5fa4bc6b18f4fc67df314c66b0a24c656157cc63d1e4fc63860b5c630c3d5c6257a33c6178718c612ddb5c5edf61ec5e586b0c5dd46cbc5cbfa1bc5c818f4c5c07417c5b6bf5cc5ac5a61c5820377c57917f9c568e45ac524a216c522e6d0c507ef6ac505d5b2c4f85bc2c4f6615ec4ba6a74
  | 6, 38 => 0xce8acc57ce6e8a03ce535139ce46469cce3c6e99ce39eca0ce1e91c9ce11f98bce0e7fecce0cd204cdf71ee9cde05543cdddef58cdd8556bcdd3c7f6cda6b123cd9d4f2fcd91fe38cd89c22acd505a33cd448249cd39c9f0ccfa9a54ccf00397ccdd1390ccdb8c79ccd656a2ccb431d0cc9d6ffccc84d29acc7e3bcecc6047d2cc4d77c2cc492c68cc46a1dbcc3c7f4ecc3272ebcc16f453cbf75575cbea3da8cbc94d65cb975ab3cb936ccecb8f9372cb8e3735cb6da426cb65fd44cb3a316acb370373cb28e097cb27f900cb025c17caffb0e6cafd1207caf91742caea9644cac3b409cabf2990caa7c88dca52abf7ca4375cbca4256e5ca3a6bceca15fad1
  | 6, 39 => 0xd40b3f35d4055a74d3a18acdd378bab7d377850fd375bf09d37292b6d3666143d3613299d35a7032d3551ccdd33acc35d32a5818d3229a7cd32203add31b3a02d302400dd2ccdcd4d2a2a0b3d26cad04d26c3efad24e7a07d24e2d5cd2229940d1f9b1f5d1efe41ad1da22b3d1c1fb18d1a2ea82d1911bd6d1864981d16ada60d159016ad1328155d11a8567d0ef0dcfd0e8278dd0cdffdfd09a19dad094d42dd07755a9d05e7cabd05cee82d04a21a0d02401b1cfd2ad51cfc4bc01cfa9b338cf9827d1cf6f896bcf6e7fb8cf6bbfd2cf12b1decefb553dceef2316ceed20aacee61164cee33047cedd74a4cec2b9a4cea34973ce9f394dce900a5ece8bd7a9
  | 6, 40 => 0xd96d6260d95cc670d92ddebad908a030d8e8c029d8d3f1efd8b26037d8a46079d89cd7c6d898c7efd88c423ad87e4608d83d46a3d82ff951d829a178d8239297d80a6b6cd7e00117d7d9ff22d7d8b559d7c9f8c1d7a65317d7a1a585d777a883d7313699d71fff66d71220f7d6e6847cd6d46a7cd6cf81f9d696fe4fd6950074d68b7f30d65ba17dd61998cdd617849cd5e24e13d5ccf633d5c2af95d5ba0975d5b9f9add5a44a8ed57dd89ad5747fe5d54e1fabd50d9a65d4fa7943d4f8be86d4c8d4fbd4c20bd9d4ba30bcd4affca1d497ced1d48ddcfbd4896ec6d4895efdd471143cd46cd085d469dbc3d4698a68d454537ed4427bcad4201d1ed417cdd8
  | 6, 41 => 0xdf6f2322df66f12adf3cfd51df3a463fdf3178fbdee7b74bde774636de772eb3de772644de6f5347de17f42addfa0f2dddde5d39ddc49718ddb751e9ddb26098ddad7359dd981104dd9154b5dd4818cadd28a301dd22a1e7dce56ee9dcd8aac7dcc3a4f2dc9724dedc881a6bdc798bb4dc620f72dc2f5506dc23d574dc1af4aadc18b200dc16f777dc121738dc01b693dbf2767adbd01612dbcafc70dbb2cd62db83aa66db72e8f3db71ee7edb6eb602db59c1c8db591624db55503ddb42021edb13ea21db03ecfcdaf5a973daeda971daca3544daa8ebaeda7a3d0ada58f374da35026fda24f87fda157a7bda12d889da058ef9d9c7a55cd9b6e1bbd97caf91
  | 6, 42 => 0xe42122b1e41fef24e40bdddde40a1b75e402c21ee3ffbd87e3d93edde3a08c70e39fa026e38b9b62e37f3936e352c493e33dc774e338c330e325ab6ee32455ace2fa18a4e2f109f6e2ee4063e2d8706be2d45d72e2c67b84e2870527e26c3903e25303f7e22fdb2ee22e214ae21a3f52e21650fee20eb7c4e2015efee2009d63e1e46545e1cf0aebe1ad067fe1a48a4fe19ab2f9e17fc5d0e16d7a84e167d7b7e12941aae122397de11d824ae109231ee0fcc9b5e0f83345e0b647eee064fb43e05f29c3e05b7550e059f5b9e04d4215e03c4506e036d42fe0120207e0107787dfff5ab8dfeda4b3dfebd1aedfe3567cdf948c29df8ff24ddf8e0d6fdf821d39
  | 6, 43 => 0xe83f9dd1e83b2f9ee7f31687e7eba09be7e6b1b9e7dbff3ce7bfa2fae7a1aea2e7940914e78d418be783a1d5e7622339e73a01ade73776aae72fe04ce709ec39e7037f10e6efd240e6e860b7e6ddfa05e6c384dee6bcd30de6a1530fe69ee445e698687de68f9715e68d1dd0e68d0517e669de4ce660231ae65eb8bde65e28b6e65be681e64eec0be61fe171e619d1ece618ab32e617dc81e5e98068e5e78604e5d2ed26e5ca819be5c7e447e5c786b0e5a97512e5a71b7be5a139cfe597066be5737608e572ab61e567d70be5237dcee5192f25e4e4698be4dc6213e48cdc77e488a414e486ccbbe4711aebe4704c9ee45b433ee42cfe3fe4287099e423c810
  | 6, 44 => 0xed2257f0ed1de3ffed075a21ecf68a82ece2f8ceecda12fbecc2ff54eca1f8c2ec79f020ec73071aec6fa3d0ec6a236fec55cadeec4f413aec4327faec2d8f71ec18c586ec0bcdb4ebfa790bebd4ade8ebb94ceceba9b53beb9addefeb6f4c73eb523aeceb3c01fdeb1943d4eaf9c158eaec09c3eacd83cbeaad2e7deaa7fc35eaa76c69ea902df2ea843b23ea5f4057ea34135aea2f71c3ea266a91ea23b163ea0d902ce9f422f3e9df7989e9dc5b73e9d777ffe9ca96f4e9b5a24ce9a3dbc4e9a32afae99d8a4ce99cf978e96583b3e9630681e938d6c4e9204d74e9148542e9102207e9067482e8e7b359e8e65cc7e8d24311e8bf70b9e8af1290e8ab22af
  | 6, 45 => 0xf15b496cf13a74a9f137e23bf1344481f10f32e4f10b5132f1063df3f0fb9201f0cf448df0cbe5cbf099be39f086cd8ef06a6af9f05d80aff050a6c1f0226133f015dc6bf00b10cbefdd3853efda1a80efd86671efcacb4eefbb1891ef96ad97ef838b81ef7ce289ef781595ef6d1009ef63057aef4cd18bef488f0cef36aa20ef362d54ef1032abef08b4aaeebcb49bee908421ee89aa7dee858bd8ee810114ee6e1e36ee609ce3ee573519ee4ade5aee459054ee3af611ee347425ee259996ee1c9916ee1bf339ee154bdbee07c0deee06f22dedc3eb8dedb6f9f3ed8763fded7a9ed4ed72abc8ed62f26ded4a45b2ed4391caed376bc3ed3243dded22b38e
  | 6, 46 => 0xf6462c66f62e0c9bf6056820f5e8ac2cf5d60d4bf5c6035bf5a8a35bf5a0ea9bf5960787f58854ecf57bd493f54f70eaf5491c9bf53d8cc4f535d4def52bdc59f51d4feef51867b5f514e21ef51082ecf500addbf4b8d797f4aa9fc8f497fb18f489cb05f483015af4621271f45aa78ef449afd7f42e44f7f42d53bff421ee51f414f67ff4144cd2f402717bf3cf201cf38b728bf366cd84f3536250f32d7c22f316a25cf304abbaf2e8de95f2cb78d8f2c304e1f2b40e1df286007cf26f6b38f2389a8ef230784ef221bd0ff21f72fef20fcc9df1f93c77f1f7d089f1e8a254f1e68378f1dfb71af1c64403f1bb96bbf1a87260f18fec21f1786162f16c2f4c
  | 6, 47 => 0xfba9c0e5fb9b8740fb7c5abafb6a01fafb15c3b7fb05b808fb03fd2ffafccc8afabb72c8faba5d82faa7c51efa869084fa6a6548fa4e230ffa44a1cbfa35fe19f9fc6be8f9fa532cf9ddfcb4f9d71d41f9d2e8e6f9b19b2bf994061bf99168d0f9818a2df926e1dcf913435df901d00df8e4b083f867be11f8584b56f82198a9f8055e75f7d0a10cf7ca9823f7bcdf4af7bbcf10f7b3e4c3f7af5776f7a364a7f77b6c51f76bd6d6f7687644f763577ef757ab13f74a156bf73d0b7af7243fc1f71e7678f7151687f7071100f6f65b19f6e9dcbbf6c3666cf6b34220f6ae9131f6a174d8f6975d37f68da248f689df89f67ac6d2f6795090f670a082f66d202f
  | 6, 48 => 0xffff9b07fff890afffe4d3c5ffe3fa89ffdef60bffa89875ffa563f9ff95499cff901453ff8ee1d6ff52034aff49be24ff401c19ff2d688cff279f43ff1f8203ff1cd430fefee09efef91c0dfef91741fedac03ffeb317dbfea3b335fea0a08bfe930854fe909d36fe8d7fd2fe82795bfe6caf6cfe4e86b4fe4d3641fe04bfccfdff8b5afdcf2c26fdce8535fdb5de12fdb3a113fd90d7d0fd807958fd79d422fd4d44e0fd09d6a6fcf3f22cfc66f20ffc5f4cfcfc2cc264fc25e303fc10b306fbf04f5dfbd848e7fbc0bacc
  | 7, 0 => 0x1e50a10f1e29e5df1e22b53a1c27b8bd1b8aa26a1b25f3a91b0173181ad5fb6f1a79258e199f3940184e1a8e1826968b17aab85b173a3582170d0f421701e541162c9838162a946a1620bd141600da76151f252714e17f6b13f52d3d12d00b3f118ae2df10ad4cad105d54730fec26080fb522fd0f837eb50e8cab400e7383530df36c7b0d59fc0a0c74e5bb0c6da9dc0c5ebf740c2c5d320b9f98b20b11894b0afc43060a26f5fd0a03e2b509e2bbbd09c4ccf50974d4bb0913e716090f6918090d6eb408f6698f08211c8608088c3707ae8cc4078efde60752e6ef0728aace0675769906257e5f055409fa03732ac503254368019d2ee6002ac174001d64ce
  | 7, 1 => 0x3f63e2d23f4a3df73f47ba243c94afaa3c148c763b26db903b1e5a1b38df282538ce2060388c56a237efb39c37d5e4e3377f2b0436892dda36233901361f6a7a361a516834b0cb8f34868e873467e4ca3414ebf133d80d653376a2e033445ff73326aaa63216e1eb3161aefe2f96325f2ec78b8f2e71161b2e0794482d994d782d4ee8da2cde55712ca7a2c42c56ab272c3561912b7ff88c2b490f632b00d0ed2ab416b62a4d930029bbdef92982f0a92941749e29014be2281e720c2780884f26a5cf57264668cd249ff5e02429127222f48f8c221681752200a8ef21c99be521c6893b21a8620b202fbf561fc249c41f7d4f3f1f16380d1ea802361e561c02
  | 7, 2 => 0x579c512c5767f31d57647bd9569c8b90564c93565606e488551e732d548f0387545eb2a052b9fb64528799f5522a38b651db3928515a7b8451588120513ae43350ce08e54fa971294f96a2a94f6aa5084f3843994e94281c4e9362c54e436a8b4e0ae47e4dc3a3e64da683cf4cee56dd4c6898454c67d2ee4c5a1acd4c17dab44b312c994aa2d9b849a52f424975830c47bdfd5c472e25f7472264c6466d415d45e801db4543d86944e04f8d44c1fdc64490575343e3189343932059431efabb431deb014318489243111aac42b0cbf64298ab7f4244d7424207508d41cff51341690f40415bb280411917064093c2374043c9fd3fdbc0b63fd137863fae3590
  | 7, 3 => 0x78a547bc770f4e3f77098c2b75ff193a73ba35cf736c0bfb70b86cf8704feb47701649ba6f89a1c16f86756e6f5c38666f54f8096f5060256f367d346e312aad6e1e5c2d6d5a53076caf61d76c18702d6bf2120f6be43cfb6ae1d4516ad94e7569f37477696d303769478eab687ad1c2673bdbb8670b0b7066bb13366674f84b656abff2655ea321648bc13a63bbb514636bbcda62f7203662446dd561b03f6d618cfab1612065035f84236f5f7d59c45e59933f5e5072d55d129b915cc2a3575cc09c6d5c34cd135b6e43635b4f406c5b21c40c5b0569355aedf76b5ab570fb5aa47af95a9c45fa59ebe1ec599be9b258ff8fbe58e6f25c58c2679458af9784
  | 7, 4 => 0x9ac9eeaf9a610ae799dba3bb989ce8d798630106981c81d1974979bd965d278f964b5a88957984ac954642499515d9ac94f8933b94c2c697943d07ff93cd9f9493b7475f9241ef5391c7c61d91863ebb90a0713690412fce8fd54a878f9570a78f5b40ab8efce0908c9e72d38c58e9438c461a4b8bf7695e889a1c76886ab2df87cc21bc87c4cf6d86b042d186981ddb863508a885b08dd7839f2b3c82dce69481f029b78140b06480abcf99807787027f5bec7e7f482aa17f2d989a7f162ddf7e71ad8b7e190e847e17e89f7df20be37d2e058d7cfbddfb7ce14cc37c8480f57bec58c87bcf2fcb7b72526d7aa7b0167aa1ce377a260b4f79cc812e799176c1
  | 7, 5 => 0xaf59c7e4aeadce76ae64744fae36bc5dade2fa2fadd8816dad5db9eeace40d3fac12b6d8abe51739abc93a66ab95585aab4232a2aaecc24aaacb8ff0aa9dcc29aa213212a9df3dc2a99b710ca8c42078a8a88f5da88cdbbea84eabcda7d24483a78f0814a6f26c63a6a2b5e6a5a6b4aca4a088c4a468a341a45b0436a443a8c7a4249164a2ce3168a2c26725a22f745fa1cb2f68a18c6593a15a2756a15198b3a1451a55a0d53b08a0bb6216a09b4a5ba05fc2c49ff48b659fcc52739f9ebb499f85df499f5f58909ee79dfc9ee7200f9eb86ca49ea754479e97a5c29e973ce39e7872729dcd98c69dccca159d7cd1db9d4bf3ff9cf4740b9ce146989bc0cb71
  | 7, 6 => 0xce7fd506ce52c4face39eca0ce02d0e8cdce7a03cd3587facc603af1cba2ea2ccb3a316acaea9644caaaf466ca5afc2cca575ac7ca3a6bcec9ea7394c9b67325c84a286bc730a122c6adaa0ac6444ef4c522e6d0c4821a33c459b9f3c41b66cbc3e14ac6c33ee7e2c276e94ec0a4267ec0662372bfced975bf55ea1abf431b9abdd900b0bd299b96bce62531bcd21682bc20aa84bc0693bebbd821fbbaa807cfb9bba6c6b9ac9224b99a38b0b98e8086b8ecd21fb8e659bdb8a22e58b7e418d8b799c159b762f0afb6e4533cb6ae09a1b6945b02b68d459cb5e349fcb53566ecb4ae3198b41bdfa3b3682c48b33def40b331484eb2b1ba1eb2250ec3b127d7c9
  | 7, 7 => 0xe7436f0ae631ca24e618ab32e5fc240ae5e78604e5c07ab4e4b9276fe489b698e4063d6fe39fa026e2f6cc52e2b34df8e269044ae264b1f3e251e373e214b9b9e20eb7c4e201eb39e1ae80efe165ef3bdf155b97dec5635ddde07f51ddb26098ddad7359dccb34a4dca0f79cdc6c9a6ddc66beb4dc4db2cfdc0e4c9adb96775bdb77fd26db2a61e6db0dc7e6da5fdb7fd946d8ecd8f0e129d8a342a5d8534a6bd8344ba8d8205cf3d6950074d5d7a2ced5653317d553ec49d50d9a65d503f40fd4876499d44fcaa6d4201d1ed4007e40d21f239cd1cf2b62d1814d14d160a645d100744ad0acc847d008aa5fcfb7b15bcf291408ceef2316cecfcd40ce8d4ace
  | 7, 8 => 0xffbd0d8effae031bff49be24fe96cb13fe82795bfe156072fd6f68affd4ae12ffd09d6a6fb3be1aefb03fd2ffa9d9133fa8b0680f9b19b2bf9818a2df97e1a4bf96e2178f93d6d4cf93a33a8f8267fbaf7914169f760da4af62828bdf609668af4586a05f414f67ff3dbecc8f3d9f264f2946868f2389a8ef1e8a254f16c2f4cf12017d5f114d409f0c4dbcff01d1233effc3f52ef882dceeeac7819ee32119cee22fab7ee1efff2ed2257f0ecfb3426eba9b53beba23326eb6ff03deb523aecea290f74e9d777ffe9a3dbc4e8df144be88e01bae884c7c5
  | 8, 0 => 0xe269044ad5d7a2cec3e14ac6b762f0af8fd54a8762f72036569c8b90564c935634b0cb8f21a8620b202fbf561e29e5df
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x18000000000000000000000841400400400e3030015091038c0000c1414c930200314d1204c0800c5048c130200000c521080000003048420000000500388000101314c9302000000002841400c13140a30200000000284040000104842000000000204404000021481201000001232480c01442440e300000000001841001401440a30300000c110080c00000000610100000000000140101414c930200000000084040000000000070030412314c0800d110002303c151091039000000020485201
  | 1 => 0xc102880000002100e200000000602880800000000610200000c5008808000030481202000010430480c000032440203000001003880000000400e20300000410388000000048c1202000000202880c000030485202000005102880c0000410c920300000c103880000002040e20200000c002880c00000180e200000004d1308000000420c1200000000000000400c131481302000001220480800c5424c130200000001004140000048c9202000000000001000c12440e300000000021440400c131406302
  | 2 => 0x500288000000000c910200000c1314808000032484203000008403880c000012006200000000603880c00003040a202000008402880c00003448120200000c901880800002100220000000c1324808000034402203000000202880800002100220300000c801880000002440620000000c1018808000032402202000010132480c00000000000200001013108000000144022030000084018800000000000003000010132480800000080e20000000c530480800003240220300000c1320800000020406202
  | 3 => 0x5000880c0000048c520200000910188080000048c120000000c902880c0000000c910300000020188080000414c9202000000003840000002400620300000c1008808000031406202000000a03880c000021402202000009103880000000400620300000d1018808000034480203000010032480c00003040a20300000c901880c0000000c4100000000602880000000280e202000004003880c000041081202000004d120800000024002203000000602880c0000410c920200000c1120800000034406200
  | 4 => 0x2044080000100022030000101130800000030481200000008000880c00000180e20200000c121080c0000414c120000000c101880c00000080620000000c50288080000310062000000081008808000001802200000008120080c00003400a200000000a00880000000008410500304d1214c0800003200e200000000001841400000280e20000000002144080000314c420000504c9314c08000012002200000010420480c000004885202000000e01880000000080e20300000c8008800000030406200
  | 5 => 0xc100880c00000008010300000c810480000001040a200000009130080c00003400a203000010402880800000000210300000c131080000002040620000000850188080000038022000000000018400000024041200000010930480800002000e20300000c910480800c131484302000000002840c00000000410500001003248080000314c9202000004002880c0000304412000000002038808000030040203000000201880c00001040a20200000d00188000000324802030000081314808000020440203
  | 6 => 0xc113080000004204120000000410188080000210c020300000c001880c00001048120200000003144080000324c120200000c903880c000012041200000008110480800000004c100000008103880000003040e20300000c400880000002400620200000c000880c0000324c1203000000a01880000001200e200000000030440c00000440620000001043048000000424c1200000010530480800003148120200000c93148080000000c510000000020288000000000c11000000085038808000010406200
  | 7 => 0x2144000000000c0103000010121080800003448420200000003244000000314c8200000008102880800003140a200000000000840000000008110300000001044080000104022030000081214808000000002104000000010440c000000084103000000001840c00000004010300000c521080800000400a20200000d0028808000021484202000000032040000000000a100000000031440c0000204c920200000000084080000000c11020000000028408000000084100000000003840c00000000e102
  | 8 => 0x8501880000002140e203000004102880c00002040220300000d010480800000004810000000c931480c00002140220300000001344000000314062000000000204400000030485200000000020441000003140a203000000002440000001400a20200000c90288080000414c9203000009100880c000030441202000004103880c0000000851030000000214410000032402200000008121080c000020406203000000002841000000000410200000c12108080000304c52000000084008808000000041100
  | 9 => 0x841020000085008800000031402203000001002880c00003448520200000c9204808000000005100000000012440000001040e20200000c50088000000044062020000085038800000032481203000008403880800002040a203000010520480800003240620000000c503880000002100620200000c921480800002140a202000010831480000000000d100000008103880c000032441203
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 50 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x40200
  | 4, 0 => 0x9844140f0201424110503010100783c0a0c050381a0c0502c14090401c0c050200c0400
  | 4, 1 => 0x18803e080f07414000e030101b0480018040503034140c83024130c05c1c160a8500411
  | 4, 2 => 0xd0500e0c0000018110400012131183c100c0a0140e0603888061b110300006108301003
  | 4, 3 => 0x130303e0c06020100c128181c0a0287014000009018070c0681814090441c02060302218
  | 4, 4 => 0x800000522802818080a1089c060d
  | 5, 0 => 0x1809c0a111b84462361a844681e088941033148a46431180bc5c0f1683c582b1505c3c29
  | 5, 1 => 0x229101843029085241200fc583e1e878080f1e01c520f1d82074071482052391c0140a05
  | 5, 2 => 0x2513c102e11810004e1483c4827268a41e4c04128962904128920f14858900f0011c5246
  | 5, 3 => 0x2c8b80804078788c432c078ae2c149585207038a410552483ca8080388ca652289105850
  | 5, 4 => 0x41801029230dc4e5f0284422112f0a4522104974b80f148a40811020d452232d884b40d
  | 5, 5 => 0x228f43c0f1483c10292c0900e40078a4802a028dc5c300f0441062309581008199448e07
  | 5, 6 => 0x408c520f3183cb6672f8c41e1102154cc23328200a3b1382470573218c66551f0a42223
  | 5, 7 => 0x36114266b0581c146a0f130984f239a4d04e149001e3314938520c041000e081483c521e
  | 5, 8 => 0xa80e6e391c4e008379083c3b020b8dc3d028cca65c368f822462b844be2304014b863
  | 5, 9 => 0x209a0980f098fcf068040100a55041dc6458149d8e275189141e4f201a41e293a1cc4629
  | 5, 10 => 0x2a1f8101d168201004121e4ba2917134e855189f4947c161eca6111a03c0a29099e8f242
  | 5, 11 => 0x1c8dc082f05a101a1e06915060f261ac8c8207928e41e40a00fe29020440e110293c1069
  | 5, 12 => 0x4590514421f85cf66e1b03cf2441a83d123017220e258438790c293f14c2211149f10a42
  | 5, 13 => 0x298f03a3402911202c25204428f14928b8291ea00d6301793430680888c8a8e4688d1846
  | 5, 14 => 0x42100e2900044524425258e2160783d2a943e1dc5c0407a4c10921201c4823488149449
  | 5, 15 => 0x3e05c0a4e18138f638339c08c9b038208a294d0440e1e4c8a530212325cf06e1794c3c5d
  | 5, 16 => 0x4227c5280038209c77168bd3c05068a530051483c5273040213a170ea205c243f1f53829
  | 5, 17 => 0x1487c00a25003caea1319341ea0228a4aa29148200e042b844da703c8b0a62c07815340f
  | 5, 18 => 0x20311ca753118e48b108a4a00852915480a14a7890293e07946812e90008522a83c9c0f
  | 5, 19 => 0x3c13552292088c22081f8148c5f3c9744848020c808082d820b2085520952a8128a46655
  | 5, 20 => 0x1487810293e914b6080e964466e2da40beac1516490080291c12411fa3134ab0f2285211
  | 5, 21 => 0x6ab81223040b80a215683c46334d0a4f0210982852291a0a4688c19a28082906090420f
  | 5, 22 => 0x1491446a1578cc46092102452451482000234b130e2083e020703014800108e020b1164e
  | 5, 23 => 0x98a49a2f221c80a4f0f1a452111c8e09409078a4102f0294c085d2e8c40829078a44821
  | 5, 24 => 0x59238b808401e4ee2c45820d60404024102707810640802a9cf090588c56008028dcd044
  | 5, 25 => 0x88e08c331f1202229029f0763159830484d2e8a5104a0405862041204460113d83c5e08
  | 5, 26 => 0xf03d72b8088005c045b8b00e4d078c48a555b0c08405222d5685f07814082914844b039
  | 5, 27 => 0x228b12a1f378a5005d25268e63d0e8201a710f03cb608042e822594d03c10290783c8c0a
  | 5, 28 => 0x1187810710b8a412081e248ba29088449c42189509c5d591540e2909a84522d201dc3a45
  | 5, 29 => 0x5f810e608022f88aa95e8457811088743a5f029281a9a089e0828026045403f0387810bb
  | 5, 30 => 0x2730490082807c6e080f014a427250d02c53369087cc02a8200811078c00a461488c9c05
  | 5, 31 => 0x229382e0739914104010230004104014e0884089c1ec314b081e0f1281c7a523c0445229
  | 5, 32 => 0x31a42c33632b010c538244522c201148c273e0285230149141e484607cf64c45310ba84
  | 5, 33 => 0x22f422295e024ac292e820524928810de001a100487b0219c1e9f6381c904f150a4bc33
  | 5, 34 => 0x148201e4846208102f54228100f08a102e081284408702887412052c254cc1102ab40a68
  | 5, 35 => 0x5495c5229318841098252401a29178110039429288ac8078f486501c020e2a5199000808
  | 5, 36 => 0x16001000f0404448910882122aa0403d0456021540a08178a49c50529f1500514a00fa29
  | 5, 37 => 0x14a641445201192e29078a5228506aa4a01e1c03d4a05078203c47340a4625d491487a27
  | 5, 38 => 0x2088452071483ca60824b141e906591c68ba2e8149c0526014aeca1a0a4c6472911052c9
  | 5, 39 => 0x149ac0a2938920420c079143e5508834ec3b470851608230a4804a07814100f2e8586668
  | 5, 40 => 0x6a305204450f40831120d03a68412302208002405ecc239c0104211919705c50014624a
  | 5, 41 => 0x78201e73670a48041260fc524f66954aa171b08d401e149c46e2e1489c6c043e0a40a08
  | 5, 42 => 0x2015584a399d87a81148a586045008c3c29389d0100d128f8fc2e148581e5404034e60f
  | 5, 43 => 0x1489052452689008110283d5a29651588a23089c4a229148a45205171505c05230e10479
  | 5, 44 => 0x4044521107824524c1e88c102414acc520514a58d034040c054582303ce60f088009411
  | 5, 45 => 0x14844523b2a81d185539a286ec60513900b50993ca623401385e0867ab04e080f01c1e07
  | 5, 46 => 0x170b8520f040b08c080796c1e592e810b4043b0a410b4389a00a11369c1a0052e0b0d6c0
  | 5, 47 => 0x2c02058214601c080f450a4082f07954c447549001e080784424292781c5229349253c7b
  | 5, 48 => 0xf8159e0814934a04a338205e290781c5808148282225069e4580510a780e1e50814d017
  | 5, 49 => 0x1f1b4467b598a410231b924942a08b440e7e29058100f0fb00aa290417c422f02118106e
  | 5, 50 => 0x1a1f478d41f020dc294f044b0b11483da6670411410d20399d08001800852290b14c5808
  | 5, 51 => 0x1b8114e132503c144612174522f4312920c1118101e7b462f4524a550310045230a4200b
  | 5, 52 => 0x68cc8e053b8209421531157e465d0101e4a4d0756829139edac21040144a4f6aa945292
  | 5, 53 => 0xf0e06a713703c9a292b9c4e26c149e4ba29209307e0f068e82229251e00a790f010800f
  | 5, 54 => 0x6c894522908a68520f6c0ccb80018928d6294d119342919b5d204d08934fc71041381025
  | 5, 55 => 0x2e8f0aa730783c1040088a4084d440240808240200a5e0f175b450160114a57149e4de04
  | 5, 56 => 0x1925822c01284c725b550a89a003e0750a7215120f03107a9c5267021183c80078205213
  | 5, 57 => 0xe8a48a23040a44e461195c90953718d008e042691643068a5b8116d9cc482c0204c0a30
  | 5, 58 => 0x1bad00a4e39a68844e161cc100502040ae4018174c62317918ba05230c14e05148580827
  | 5, 59 => 0x149ec8a2907950a859119182e421503c8a0d040b06eb42708c9271040142c08078a410c1
  | 5, 60 => 0x148202a5c398248a42042ccd6dd13890ba293b8847ca1149f82604609149c2908a087c5a
  | 5, 61 => 0x27040885c551ac22173d0112205148a45251161d880041981d4e562f83c8e0a03810f882
  | 5, 62 => 0x1f0780aa0099ecd005598a5ba6802254ec083988c22292637808552c03c2207088145209
  | 5, 63 => 0x24a7ce2a903820940f44104103f508c03c0d23820aa2a460213c160414c1027399dc3c29
  | 5, 64 => 0x29540a240f8a422082b9300a29149b4b85d358b418294f0a4e21e0f1145240089d85808
  | 5, 65 => 0x20f5be43501601271108a42e0f6083c1e4a2380052504f1e01e00288201a805894c1e48
  | 5, 66 => 0x101547c1f07c8a7114a040803618f494092ea68101f5087c6e293e2a4da1e
  | 6, 0 => 0x71ae1c43d2f878bc29568a4529f228a41e296c83c74e12438008042a1dc080702148bc29
  | 6, 1 => 0x2f8a494294f87d66e32d8a452047008d3ea92c878f49f1e078bae503ae052a972010083c
  | 6, 2 => 0x252f9d0ad3d3a45204023a00e293b8a484e74f879cc1e118a4bc45408c494b361a7cbce4
  | 6, 3 => 0x761285477703adc27a11890883c0238c086a2f3a8944644b8c94343d38db21e748f08c7a
  | 6, 4 => 0x3d0104ea55205822e1149e93e2910810527b388e04629231dc5207770a5dab35c27ce611
  | 6, 5 => 0x349e9845514bc412ee1481042b303b8c52295981de05e14825b2d914bbc8c9f148a44e50
  | 6, 6 => 0x4a0cde6b3022f83c0803bc05277778a43c4052900784870bc85289771e8222907bb8104f
  | 6, 7 => 0x183805238022c9dc07401dc0e2c02118703c5f178907459955c2115c3b9e040778a4626e
  | 6, 8 => 0x39e83c7328bd5962928b8852d9780a51046253bc1ee73338c3cc214ba5e8b337ba05229
  | 6, 9 => 0x3bdc5246149f1ec7a228f1c6b871b9d3e9f0227cee582c2b478891492852f0610dc8cef
  | 6, 10 => 0x718783cc27707c42fb243105204598f00e297d079f20477a7df0465b129e05e148449c11
  | 6, 11 => 0x14bf5ce296cb885289230a584af7e079663c728a4107a199215277230a50046598a45208
  | 6, 12 => 0x71144ee77039e9dce57f0a47a29273657004148a53e040f258d4e303b90bc291ea2452e1
  | 6, 13 => 0x59835c81e6201200be14b89dce322a7c2e3c20879c2425c0a518681f9e83ce97f91114d9
  | 6, 14 => 0x262083ebc621201ef0148d0bce914a256604740f1dc0d72bbd66573b8a566c231bd4b0f3
  | 6, 15 => 0x5c2a45277353893e9f382f9c0ee4fc0853014127c10e4271a80e9f7bbdd12292608c52bd
  | 6, 16 => 0x4701052791e2e20a8b82179121f0417a061e2f0108c0402b088c293b8a4a6080239ca629
  | 6, 17 => 0x4f9d0bc4d14b2c4277568a4942983a7d7029832cc087714bb9cc29078a452cb14b85ca29
  | 6, 18 => 0x2f38c902972308942f4f9a852e07d87cf6e97731052e8040f094d956bb80804720f0085e
  | 6, 19 => 0x2128425508879d2e2230115a7717240b22e02178085e44bd6003c3e954527c38011ee3c
  | 6, 20 => 0x4b92141e0f179d65e542cc529f84ba4ecad7bba1b28e802b570c261078f4e545c20789f
  | 6, 21 => 0x2f3bc1a8e7211ca48b72b8d70e27ab9452b814ab562c8568a53e7b07a6cb90b079ac78ad
  | 6, 22 => 0x3979ee2914a7c52461c22452fc4f3900805722b45229860a462e9718f0ee647401de07a
  | 6, 23 => 0x149dd2d0d2f0143cad3408d6a3a2288d84b37e2248c50782e14a0f77b088c9f021790429
  | 6, 24 => 0xf3f9668b7c8201a3c0f27d5ab33b9e8427a7ab94bc29771cc5205148a452465c1e85244
  | 6, 25 => 0x14921ca9962079e097020a4ac7748b08bccb8717912c2722e1e01e039dc106a658a4f48e
  | 6, 26 => 0x1e03d70298894052e43bb64f44e59ab4f4057f8a4951003af9c0ef1e43c52ad728f1fe7a
  | 6, 27 => 0x568a5c8778903cbc043b1e81e0714b642ccb59bb852ee149e8bcb82f3958405568208e9f
  | 6, 28 => 0x8ae052c2708a4b8ef041783ee3779ac10795c401ec5607844526a0222494294f81052e2
  | 6, 29 => 0x3936280f89accee2140a9dc0c37201cdc2926844080759bd58829020a4f2f1028a45229
  | 6, 30 => 0x700a4eea0712b5128914a7d3eb8788a48ce9023c566e84f0a478b84fa30522974bbe2a8a
  | 6, 31 => 0x1e32c08293d8a478be440a9963c0f92c2cad801180ef03d0a5dea0028a4424656af852e5
  | 6, 32 => 0x59bc0941e4f8155a5e1e0f1e2f671119e03c8b394523c2f0a40e0f4fae22aad71390f427
  | 6, 33 => 0x3881161187da24b608208a494598bb84103f14b648c3414b943cad5f2e094f2723b9c6e4
  | 6, 34 => 0x1238c52ad710a55a291e38878e4250a4787072308087c6cb2c524a3d0a594080392810ad
  | 6, 35 => 0x720a534b3020a5c8fd149de00e72f2005e671632c5204598a5e0be5f3bcfa7a120a63277
  | 6, 36 => 0x7accbce3251e984338d015665e27224bc294d17912c114918f629770203c334d0a40e05
  | 6, 37 => 0x230a4ba7a25394ee5d7bb9078077a8a636237f9e81e7a71b9094294f8a5804d14b958404
  | 6, 38 => 0x700a452237081010c23b875ce4a02010a0297da95e27714b9478f73b8205289149185313
  | 6, 39 => 0x2da29745e8788c08d9230f0ee29148a4523c74c700ef07411974e44abbc9ee014b80d246
  | 6, 40 => 0x3bbb93e91160783c7706b8c1a7a7818dc2f971934521102224f4e07aa30530a0229d047a
  | 6, 41 => 0x7bba23a770e8a45229148a4226a148441029388f4bc2f1e014522914810f4950443c52d9
  | 6, 42 => 0x2f2cd121d0f394944224bd40a7a262b45229789e8d42914878103114ab41ef0613a566ef
  | 6, 43 => 0x2f400a4332a2cc944a148a478b871bdc3a2970b041e5e02820524229a7c0e2933b81c2b5
  | 6, 44 => 0x17918940471364524514bc03ce24fb108ad4779e83c0875b8584b83b8150029148101ed3
  | 6, 45 => 0x7628094d925011c21d0217dc8c54824494ea519dc3cb33d0a41ee04fab5c6042512894b8
  | 6, 46 => 0x731adcc292f0101e3c1484c231a250a43a4a56c7e3c29748103ce825178466a0f08d3ef7
  | 6, 47 => 0x3d3157e6e5c0a4bc29040a5dcfd2e0205204599ac803c14ba62a9f13b813cc23727dc900
  | 6, 48 => 0x71bb816ee14ae1887314bb88c9f20480ee29598a5d46a800a452473b83c1e300f1180e5e
  | 6, 49 => 0x7713cbc0434b9052b8710c43a13252b4ee507ab08942962294e6e914b95d0041e0a5b315
  | 6, 50 => 0x1491886052c16c3c59020115a462501052e5783b9ec1e5c0a4524228b8d5ae056b08f44a
  | 6, 51 => 0x3785c526a720253eb8252cdd2e00222642e803b653ee1568b170f61e38dc8c214a7d2ce3
  | 6, 52 => 0x14b907889039dc52be36a7c3c7a4fbf970d90eacdaa2972810520871c3d665e149e97c23
  | 6, 53 => 0x4f8789123910a45207372e016c2719387229148a852b834085ec7c700a494ad14b9090b8
  | 6, 54 => 0x8a048c3c4fbb9860f260c010042408c3cb371acc8cfb11a7c52e10b20966801f0a476d9
  | 6, 55 => 0x4415decfb31ba52c3d5c1de2ae8688a47a0d5c390e605711280804708a5ca4a729e970a9
  | 6, 56 => 0x7605d3ed40f3901e46250105244772e052e27ab08523d273bc52111dba8985e724902110
  | 6, 57 => 0x230945300148a4bc46658a43c29039dd8445270a452453bae0e2531501dc2b81e0a53eb3
  | 6, 58 => 0x24101c407171d8d4e0703ac9c291e38dc80414b8068a0658d19608251e8082914a7c4e1e
  | 6, 59 => 0x2f0788cad232cd705c148240eb33590008b8718cc42577f3dde0f677b64ee9f0881d3e11
  | 6, 60 => 0x42bd5c4ef770904a29250a410b80432d3e2c149253e711ec280a23208a4782e148fc8c29
  | 6, 61 => 0x77129de1e02364b0772412970e3611d81e381e2245229569a8bc17148c41e5156919e011
  | 6, 62 => 0x5c245c4f093154f4ad77bba4a465c27c524a2e2cc4a5e35bb85255149dc3ce514bc0aa04
  | 6, 63 => 0x2f0a4529f14bd4082974a7dea2989acc46e8040a43cd056c9052e47bbdc529f7bb89fe29
  | 6, 64 => 0x25119eae3938785205718a53c0508b64108914a253c3c078f184ad77385ea2914ae9c01e
  | 6, 65 => 0xf3c052ef10b9db221598a5660707ab408254f820f4774f978bcb82f0a48c0f2e989c604
  | 6, 66 => 0x1492a50e302b95c84a623f196297e024e30a232ccf4b82bb94c6e4148a4bc4a2f0a4845c
  | 6, 67 => 0x3f0a452ee178a5ca4c2f1e852e4241dd70e404929b2f64f878085e6597852e959b0852e8
  | 6, 68 => 0x14bc1d0074fb08520407bbc78231e1a184e136b84d0dd74a7c52e8783d9c0a0723bc8429
  | 6, 69 => 0x1e3c0523c14bbc08381a9615a4604178527a8ab08528456926343004010ee3c18a2462e9
  | 6, 70 => 0x31b84580f1f128ee0d22a7e00f114af88c042a4a45c07718a4090a14af9f62956b10f525
  | 6, 71 => 0x7fab4524a1497a149f2f078086a1e3bdc04a149280829043880e1314b90422962128ae04
  | 6, 72 => 0x77acc9a4a26960ee27028f1d25f781e5847a779c8522977208f229718f18479020a654e3
  | 6, 73 => 0x718a53e0814a7dee5e770c1961e70179123c14934e06814c2864ad109f052f063929cc46
  | 6, 74 => 0x708a45277611dcce080b1184608099e8466a022241029621e03cc2780a57ccb0790010ad
  | 6, 75 => 0x301ec78ee23390092b123853e0f1e1f4f646148f1cad90f0f21404023948c291e0a48c4a
  | 6, 76 => 0x34b09c91a4f919e0c2149dd6629230a4ee3c718455a083b878a64a09c4094051492878e4
  | 6, 77 => 0x250154a29119280a29148f0942914978ce890384478e02f0f0ec6a4fb80bc2927a681e96
  | 6, 78 => 0x14978952c118a41e082f020080f708f1e2f559af80ef62e0a4ee33250a4bc6b282b48cb3
  | 6, 79 => 0x568a46e72250a5e08914939662914bbc789e6c04e5a7a72a21c829148a4942924084ba3c
  | 6, 80 => 0x1f43e5c5e1e24452b3230c8d8c205919f6e2623b87889722b452f92384494e048a7c8c4e
  | 6, 81 => 0x71b90e242702b48a2956b813f3156b9571301e3965e29613e4e007728a8bc5e3d010f8b3
  | 6, 82 => 0x5c2cc7e297111a08057b08e2af01e128ee04778a45211278f0d23c7183d5a800f3813e21
  | 6, 83 => 0x223d8bce40f0c4520814978522907a7c8c4644ba570e80227c100441178f42920bb80f04
  | 6, 84 => 0x4f8f15aad3bb094e07149194e7a44ae2640f14ab4524225381e2173d31078454fae1b23c
  | 6, 85 => 0x7411942d90f09c8cad0f129d8453c3b894501e389662952bdcee461201c52ef500793e9f
  | 6, 86 => 0x148a43c1e14906665e6c8107ee57201cbce6148a48c295687cba292f0a5d2e01e01decc2
  | 6, 87 => 0x40119c8e212225c10572045fe2314814229a778c1d2ce4f9e88c29741c45229020b80811
  | 6, 88 => 0x41dc52383d3c184e59a8a5de29611cc10774fbfd70043b8a5422359b9852299a4003cea
  | 6, 89 => 0x56ab4d4f0148a4089a14810521114b91664a0791852f7372b45290703648c296c978661e
  | 6, 90 => 0x252e1ca772326052e38003c8c2904118607723224086a74955d0e956b9184f756ba1c8e4
  | 6, 91 => 0x7eb8052e44e3f4521e7bacd70f72f079b2080a96d709f4f428b2291081452b30f145c4e4
  | 6, 92 => 0x230a5feb156b905229611e852085d4d9c829783bc8c29231dd92ef61078227a0791cb077
  | 6, 93 => 0x14be478f77181cbc4659b95c82961119c6e403978da6a3d27c52297019c0a291e01d2029
  | 6, 94 => 0xf0b0521e14b915a29788a40a1e23381664611ae0ee7708ab584e214a801e07199e8de89
  | 6, 95 => 0x1487984b8040783cc2108a4626a148205208721e852f75c0a41ee1719e9c6235c178eead
  | 6, 96 => 0x149e9d27a8781d74e43d0a53e1103af852c224c695ae172bc0f5376136452c27007894e0
  | 6, 97 => 0x2e052295c04452e41e0155a777b8148c4a0f0de2ae1
  | 7, 0 => 0x251188d002527e14e2234288c46148a48c4a25309f6f12539c0e1e71b8c52b8230a55a1e
  | 7, 1 => 0x7087984233d365e2d923119ce465c0a43c46251183c293b919ee773d3a5d046148a57c46
  | 7, 2 => 0x230788c1e230a62ab84f91894297d979ec1e7b0a5883c2338c8c46719188c4a2311a146a
  | 7, 3 => 0x250783c1e253d88c23770a5dc4a1e0a452b35f11894b823078bc1e2f119eaf1231dc944a
  | 7, 4 => 0x250a43cb35c078524a14879ea4a7a9289423251e97c3c9c1e83c464f8a53e4a2539c3cad
  | 7, 5 => 0x250a4524a250f00e6a6592852292327c530014928bc4a14879c8e47fb0852fb70b9494e5
  | 7, 6 => 0x233648c4a2507894230f4e094ee720791289149295aad14bc03cef14928944a74b81eee8
  | 7, 7 => 0xf2b4524671b80081e8a8a5e04a0f079de4a2f118f41e2312894292331052465692894c2
  | 7, 8 => 0x230a45229231dc3cad5c12894b87f9185246599183ce20f119c829658788c292317a1404
  | 7, 9 => 0xf079e2467881094ff7b12970075c0a4f4b814b8d664a721288c467181166c22312852d9
  | 7, 10 => 0x251183c460387a147714928bc4a5f2cc0e1e0f0a53ebe7781d3e04250a5d2e825118d4d9
  | 7, 11 => 0x2327c3e2371928f4f10f1e85246610a43c29738783c1e738a57046253643c46119288c29
  | 7, 12 => 0x7b39c524a23129c84614b949446148a43c3c1491878e11e0a62ae1250797d380f079ea4a
  | 7, 13 => 0x2507894770f27c94f71e129e0ef448f078e1771288ce2149188d00252cc52c23d3ec945e
  | 7, 14 => 0x14bfc52e414918522972919661e14ce08d38149288cf0251295a89253d55b0a230a494cb
  | 7, 15 => 0x2532c52291491996ad2307a2a1e25128bc4a0f178d44a25129c64644bb8944680310521e
  | 7, 16 => 0x2507894464f8a40ef0778a4f4e4722e0944a0f01c3ce4568795ae00f38046c23ba2452c4
  | 7, 17 => 0x9446038a4f4040f01cf4290f01dec29719dc3e4a659180829
  | 8, 0 => 0x25078944623078944a231188c1e
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_15 roots_15 7 s ws hint
  | 1 => checkCutEntry dom_19 roots_19 5 s ws hint
  | 2 => checkCutEntry dom_27 roots_27 7 s ws hint
  | 3 => checkCutEntry dom_30 roots_30 7 s ws hint
  | 4 => checkCutEntry dom_11 roots_11 5 s ws hint
  | 5 => checkCutEntry dom_14 roots_14 5 s ws hint
  | 6 => checkCutEntry dom_26 roots_26 4 s ws hint
  | 7 => checkCutEntry dom_25 roots_25 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_19 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_14 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_25 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_112 : ∀ i, 112 ≤ i → i < 128 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_128 : ∀ i, 128 ≤ i → i < 143 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 15 128 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 143 → Z 4 i = true := (range_split (range_split (range_split z4_0 z4_16) (range_split z4_32 z4_48)) (range_split (range_split z4_64 z4_80) (range_split z4_96 (range_split z4_112 z4_128))))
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
private theorem z5_976 : ∀ i, 976 ≤ i → i < 989 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 976 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 989 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96))) (range_split (range_split (range_split z5_112 z5_128) (range_split z5_144 z5_160)) (range_split (range_split z5_176 z5_192) (range_split z5_208 z5_224)))) (range_split (range_split (range_split (range_split z5_240 z5_256) (range_split z5_272 z5_288)) (range_split (range_split z5_304 z5_320) (range_split z5_336 z5_352))) (range_split (range_split (range_split z5_368 z5_384) (range_split z5_400 z5_416)) (range_split (range_split z5_432 z5_448) (range_split z5_464 z5_480))))) (range_split (range_split (range_split (range_split z5_496 (range_split z5_512 z5_528)) (range_split (range_split z5_544 z5_560) (range_split z5_576 z5_592))) (range_split (range_split (range_split z5_608 z5_624) (range_split z5_640 z5_656)) (range_split (range_split z5_672 z5_688) (range_split z5_704 z5_720)))) (range_split (range_split (range_split (range_split z5_736 z5_752) (range_split z5_768 z5_784)) (range_split (range_split z5_800 z5_816) (range_split z5_832 z5_848))) (range_split (range_split (range_split z5_864 z5_880) (range_split z5_896 z5_912)) (range_split (range_split z5_928 z5_944) (range_split z5_960 z5_976))))))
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
private theorem z6 : ∀ i, 0 ≤ i → i < 1152 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)) (range_split (range_split z6_208 z6_224) (range_split z6_240 (range_split z6_256 z6_272))))) (range_split (range_split (range_split (range_split z6_288 z6_304) (range_split z6_320 z6_336)) (range_split (range_split z6_352 z6_368) (range_split z6_384 (range_split z6_400 z6_416)))) (range_split (range_split (range_split z6_432 z6_448) (range_split z6_464 z6_480)) (range_split (range_split z6_496 z6_512) (range_split z6_528 (range_split z6_544 z6_560)))))) (range_split (range_split (range_split (range_split (range_split z6_576 z6_592) (range_split z6_608 z6_624)) (range_split (range_split z6_640 z6_656) (range_split z6_672 (range_split z6_688 z6_704)))) (range_split (range_split (range_split z6_720 z6_736) (range_split z6_752 z6_768)) (range_split (range_split z6_784 z6_800) (range_split z6_816 (range_split z6_832 z6_848))))) (range_split (range_split (range_split (range_split z6_864 z6_880) (range_split z6_896 z6_912)) (range_split (range_split z6_928 z6_944) (range_split z6_960 (range_split z6_976 z6_992)))) (range_split (range_split (range_split z6_1008 z6_1024) (range_split z6_1040 z6_1056)) (range_split (range_split z6_1072 z6_1088) (range_split z6_1104 (range_split z6_1120 z6_1136)))))))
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
private theorem z7_272 : ∀ i, 272 ≤ i → i < 279 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 272 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 279 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)) (range_split (range_split z7_208 z7_224) (range_split z7_240 (range_split z7_256 z7_272)))))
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
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 10 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_31 goal_31 := by
    have h0 : isConstB dom_31 goal_31 = false := by decide +kernel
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

end S_31

theorem low_31 : Lower dom_31 roots_31 goal_31 10 := S_31.noCircuit

def isoMv_61 : List (Nat × Nat) := [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]
theorem low_61 : Lower dom_61 roots_61 goal_61 10 :=
  lower_iso isoMv_61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31

theorem low_63 : Lower dom_63 roots_63 goal_63 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccccccccccccccc, 0, 2)] (by decide +kernel) (by decide +kernel) low_61

def target (x : Fin 6 → Bool) : Bool := (17365863304337014937 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.or, [3, 0]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [0, 6]⟩, ⟨.not, [9]⟩, ⟨.not, [3]⟩, ⟨.or, [4, 10]⟩, ⟨.or, [2, 11]⟩, ⟨.and, [11, 12]⟩, ⟨.and, [13, 8]⟩, ⟨.or, [14, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_126565__k11_aux

theorem PEqualNP.Outside.V_meta_126565__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17365863304337014937 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17365863304337014937 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126565__k11_aux.upper, PEqualNP.Outside.V_meta_126565__k11_aux.lower⟩
