import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_102463__k11_aux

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
def goal_122 : Nat := 0xffffff00cc000000cc000000cc000000ffffff00cc000000cc000000cc000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xffffff00f000f000f0f0000000000000ffffff00f000f000f0f0000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffffaacc000000cc000000cc000000ffffffaacc000000cc000000cc000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffffaaf000f000f0f0000000000000ffffffaaf000f000f0f0000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffff00fc00f000fcf00000cc000000ffffff00fc00f000fcf00000cc000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffaafc00f000fcf00000cc000000ffffffaafc00f000fcf00000cc000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_122
def pairsG : List (Nat × Nat) := [(10, 26), (18, 26), (24, 26), (40, 104), (42, 58), (42, 106), (48, 112), (50, 58), (50, 114), (56, 58), (56, 120), (72, 104), (74, 90), (74, 106), (80, 112), (82, 90), (82, 114), (88, 90), (88, 120), (96, 104), (96, 112), (98, 106), (98, 114)]
def r1sG : List Nat := [10, 18, 24, 40, 42, 42, 48, 50, 50, 56, 56, 72, 74, 74, 80, 82, 82, 88, 88, 96, 96, 98, 98]
def r2sG : List Nat := [26, 26, 26, 104, 58, 106, 112, 58, 114, 58, 120, 104, 90, 106, 112, 90, 114, 90, 120, 104, 112, 106, 114]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [107967599352432, 107933374356072, 55157621549082]
def xsM : List Nat := roots_122.map (· &&& dom_122)
def goalM : Nat := goal_122 &&& dom_122
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x3bd2040c
  | 5, 0 => 0x53eefe43
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x28282828000000002828282800000005050505050505050000000000000000a0a00000a0a00000a0a00000a0a000140014001400140014001400140014020202020202020202020202020202025050505000000000000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x568c5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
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
  | 0, 0 => 0x3c03fc7ff8000f8f8c18f8f70d8d9f80000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3eb7fc7ffd68afafaebafaff1d9dbfd6d68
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_122 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_122 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_122 == dom_122) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_122 goalM u ys) : RunD dom_122 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_122 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def pairsG : List (Nat × Nat) := [(12, 76), (20, 52), (28, 60), (28, 92), (36, 52), (40, 104), (44, 60), (44, 108), (48, 52), (48, 112), (56, 60), (56, 120), (68, 76), (72, 76), (72, 104), (80, 112), (84, 92), (84, 116), (88, 92), (88, 120), (96, 104), (96, 112), (100, 108), (100, 116)]
def r1sG : List Nat := [12, 20, 28, 28, 36, 40, 44, 44, 48, 48, 56, 56, 68, 72, 72, 80, 84, 84, 88, 88, 96, 96, 100, 100]
def r2sG : List Nat := [76, 52, 60, 92, 52, 104, 60, 108, 52, 112, 60, 120, 76, 76, 104, 112, 92, 116, 92, 120, 104, 112, 108, 116]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [61694393470004, 96878228681804]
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
  | 0, 0 => 0xf00ff00f8f0e0c6cedc310dffff000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfacff6af8f5e5d7cedc735dffffaa9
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

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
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

theorem low_123 : Lower dom_123 roots_123 goal_123 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 96, 97)] (by decide +kernel) (by decide +kernel) low_122

namespace S_125
def pairsG : List (Nat × Nat) := [(12, 76), (13, 77), (20, 52), (21, 53), (28, 60), (28, 92), (29, 61), (29, 93), (33, 97), (36, 52), (37, 53), (37, 101), (40, 104), (41, 105), (44, 60), (44, 108), (45, 61), (45, 109), (48, 52), (48, 112), (49, 53), (49, 113), (56, 60), (56, 120), (57, 61), (57, 121), (65, 97), (68, 76), (69, 77), (69, 101), (72, 76), (72, 104), (73, 77), (73, 105), (80, 112), (81, 113), (84, 92), (84, 116), (85, 93), (85, 117), (88, 92), (88, 120), (89, 93), (89, 121), (96, 97), (96, 104), (96, 112), (100, 101), (100, 108), (100, 116)]
def r1sG : List Nat := [12, 13, 20, 21, 28, 28, 29, 29, 33, 36, 37, 37, 40, 41, 44, 44, 45, 45, 48, 48, 49, 49, 56, 56, 57, 57, 65, 68, 69, 69, 72, 72, 73, 73, 80, 81, 84, 84, 85, 85, 88, 88, 89, 89, 96, 96, 96, 100, 100, 100]
def r2sG : List Nat := [76, 77, 52, 53, 60, 92, 61, 93, 97, 52, 53, 101, 104, 105, 60, 108, 61, 109, 52, 112, 53, 113, 60, 120, 61, 121, 97, 76, 77, 101, 76, 104, 77, 105, 112, 113, 92, 116, 93, 117, 92, 120, 93, 121, 97, 104, 112, 101, 108, 116]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [62798216065076, 110334847306856, 110196737258608, 61694408483124, 93652253422689, 97982051595340]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 6 => 6
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xab927ca78b63455073bf584e68cbee9b159f1e9e0437be2d
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc8888cccc8888cccc8888cccc888b3003300330033003300330033003300cccccccc00000000cccccccc000000033330000333300003333000033330000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c22222222222222222222222222222222cccccccccccccccc00000000000000033003300330033000000000000000000
  | 0, 1 => 0xcccccccccccccccc03300330033003300330033003300330c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f3333333000000000000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0xb54632605432a1605462916546321870574631605432106
  | 7, 0, 0 => 0x5463216
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 32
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
  | 0, 0 => 0x3ffcdffcb7f80f03c3c3f0f3fc0000ffffc000ffc03fc00fce03c0e00f3bfc0ccb37332dcaffffff00000000f03c0000000
  | 0, 1 => 0xffffffff0fc3c3c0f0c1fc3f1ff0c403f00000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xb7ffcdffdbff92f53dbc3f0f3feaba9ffffd724ffc03fd46fce17c5e55f3bfc9ccb37332dcaffffffaaae68d2f53da82b0a3
  | 0, 1 => 0x5551972d0ac243c0f0c1e83a1aa0c403faaea6aab900
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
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
  | 6 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xc3e03a505c549113328aca9e
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_125 == dom_125) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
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
def pairsG : List (Nat × Nat) := [(10, 26), (12, 76), (14, 30), (14, 78), (18, 26), (20, 52), (22, 30), (22, 54), (24, 26), (28, 30), (28, 60), (28, 92), (36, 52), (38, 54), (40, 104), (42, 58), (42, 106), (44, 60), (44, 108), (46, 62), (46, 110), (48, 52), (48, 112), (50, 54), (50, 58), (50, 114), (56, 58), (56, 60), (56, 120), (68, 76), (70, 78), (72, 76), (72, 104), (74, 78), (74, 90), (74, 106), (80, 112), (82, 90), (82, 114), (84, 92), (84, 116), (86, 94), (86, 118), (88, 90), (88, 92), (88, 120), (96, 104), (96, 112), (98, 106), (98, 114), (100, 108), (100, 116), (102, 110), (102, 118)]
def r1sG : List Nat := [10, 12, 14, 14, 18, 20, 22, 22, 24, 28, 28, 28, 36, 38, 40, 42, 42, 44, 44, 46, 46, 48, 48, 50, 50, 50, 56, 56, 56, 68, 70, 72, 72, 74, 74, 74, 80, 82, 82, 84, 84, 86, 86, 88, 88, 88, 96, 96, 98, 98, 100, 100, 102, 102]
def r2sG : List Nat := [26, 76, 30, 78, 26, 52, 30, 54, 26, 30, 60, 92, 52, 54, 104, 58, 106, 60, 108, 62, 110, 52, 112, 54, 58, 114, 58, 60, 120, 76, 78, 76, 104, 78, 90, 106, 112, 90, 114, 92, 116, 94, 118, 90, 92, 120, 104, 112, 106, 114, 108, 116, 110, 118]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [55346196925492, 24388542942234, 94756414691916, 55174396385846, 81803393374824, 97127232707164, 81562375304268, 94756816820788, 55414444792432, 94757284886042]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 1
  | 6 => 31
  | 7 => 21
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x34382ca7
  | 6, 0 => 0xf77c9c79ef1d8f74d7dcbb9cd53f521eadb1ba19abe7c392a5fb77a3a419e321941b813090e8d0e190c14e078870eb76721a0e6b6554d61063a15aab5ce13a794900c2cb47d0e34d38ed4b972f2285752cc3c19824ddc689233de51b20b6c2f51fd30ae51e7f40b4175643130b71a2b90794ed70017a20cc0114de3f
  | 7, 0 => 0xef1d8f74d37497c9c9dcc0d1c4b9451aafb03a38a6db65159f0900429eb586be6b3ea21163fab46e635d6ed14900c2cb45cf79b544996c483b20f4e134e3af23313480692cdfff61183a16db17d70c3014e06d24
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaaaaaaaaa000000000000000155555555555555555555555400000002828282828282828282828282828282855550000555500005555000055550000aa00aa00aa00aa00aa00aa00aa00aa0141414141414141414141414000000002222222222222222222222222222222255555555000000000000000000000000
  | 0, 1 => 0x8888aaaa8888aaaa8888aaaa8888aaaa015401540154015401540154015401562220000222200002222000022220000000055550000555500005555000055550000000000000000aaaaaaaaaaaaaaab555555540000000155555554000000008888888888888888888888888888888d5555500000000005555550000000000
  | 0, 2 => 0xaa00aa00aa00aa00000000000000000110011001100110011001100110011000282828282828282828282828282828280000000555555550000000055555555aaaaaaaa00000000aaaa00000000000155555555555555555554000155540002aaa80002aaa8000000000000000000055005500550055004400440044004400
  | 0, 3 => 0xaaaa0000aa000000aaaa0000aa00000044440000444400004444000044440002aaaaaaaa8282828282828282828282855555500555555005555550055555500aa000000aa000000aa000000aa00000155555555414141400000000000000002aaa8000000000002aaa80000000000055555555555555555500550055005500
  | 0, 4 => 0x155554141555541415555414155554142a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a55555555444444445555555544444444aa88aa88aa88aa88aa88aa88aa88aa8955555555555555554141414141414142aaaaaaaa2222222222222222222222244554455445544554455445544554455
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x40c20405
  | 6, 0, 0 => 0x2990c534762ca103141628460505762840d654762ca10504e610305550761130c504762ca0c504c62920c5051628414140762840c53c7628414d387628314d30762ca10314962040c504761840c50406
  | 6, 0, 1 => 0x2840c584762831413076284160387628504e307628314930762c40c5054629f0c50476283055307610314d50762840c578762840dd04762840c9547629c6c504762ca10314d62840c505a6
  | 7, 0, 0 => 0x2840db1411dca1180c504772840c504745ca1031411d772921031411dca7040c5047700b2840c5058a9840c504772840e51411de42840c5047718a1031411dc02840c534762840c504e1dca1230c504772840e21411dc02840c50476
  | 7, 0, 1 => 0x283141307600a1031491d802840c154762ca1031411dca1031411c07
  | 8, 0, 0 => 0x2840c50476
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xffffff80000003ffffffffff000f01e018078fbb803ff01fe00ff000e03e707f3c3fc0780601e3000cc19b90e668377fc00000000000
  | 0, 1 => 0xff19bf8e7fc37ffc7f063e030f00019800e000343fc00fe01ff00f0000007ffffffffc0001ffff00033e646f1997c88000001fffc000
  | 0, 2 => 0xe03e000000000000e0019800d0fe1fe7f87044403fffe0000fffff00007f800003fffffffe00ff000ffc0000000000380f8019800d
  | 0, 3 => 0xe0007f803c00039901c600f20ff1e018078fbb803fff9fffcfff00e00070003c03fc780600000000000007f800003ffffffc1fcf0f
  | 0, 4 => 0x3c3ff07ffe3ffefc1fb98e7efbfffc66e5ffff0ddccf9bf7e7fbf7ffffffe01e3eeeff19b90e668377fc7fe63f9b0fd
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffffc955202bffffffffffcaaf05e0ba2f8fbbaabff41feabff555eabff47f3d7fc1782e8be3caacc39b91e668f77fe55912554000
  | 0, 1 => 0xdd39bf9e778f7ea855002e030a08839901e228f555400be015400a00000036aadfd7fe5591ffff4a033c646e199708bfe5591ffff4a0
  | 0, 2 => 0x55eabfc055202910a2e4519835d0fa1f45d07044401aa6e0000b5fff95647fffd283fffffffffffffaaffd04900200157aaff51dcb5f
  | 0, 3 => 0xaaffd07faaffd48b19018621c20ffdf6febfdfbbbfffffffffffff00ea90742a3d57ff7dbf255480aaa95407faad283fffffff5fcf5f
  | 0, 4 => 0x3ebff6fffebffffc7fbbbefefffffef7f5ffff7fdddfbbffe7fbf7fffffffaff7eeeffbdfd5f778f77b8f7e47f9b3fd
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 39 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 39 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 39 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 39 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 1
  | 6 => 18
  | 7 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x50a142be
  | 6, 0 => 0xd3864eabd37497c9cbfa0de6c9dcc0d1a44baa918d5c9d228329b9df74da41bc70b5af5c6806fd8b556cd20e313480692c0bc92f28dd5a3c1f376cbd1c041e2e14e06d2411d0d488
  | 7, 0 => 0xffa470197d93125060b05f565f4485972ebb9d3527880699112cbf77
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x10c100
  | 6, 0 => 0x200001000008000000000000000000000000040000200000000008000040000200001000000000040000200001
  | 7, 0 => 0x1000008000040000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 1 => checkCutEntry dom_124 roots_124 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 21 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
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
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 31 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 31 → Z 6 i = true := (range_split z6_0 z6_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 21 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 21 → Z 7 i = true := (range_split z7_0 z7_16)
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
def pairsG : List (Nat × Nat) := [(10, 26), (11, 27), (12, 76), (13, 77), (14, 30), (14, 78), (15, 31), (15, 79), (18, 26), (19, 27), (20, 52), (21, 53), (22, 30), (22, 54), (23, 31), (23, 55), (24, 26), (25, 27), (28, 30), (28, 60), (28, 92), (29, 31), (29, 61), (29, 93), (33, 97), (35, 99), (36, 52), (37, 53), (37, 101), (38, 54), (39, 55), (39, 103), (40, 104), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 52), (48, 112), (49, 53), (49, 113), (50, 54), (50, 58), (50, 114), (51, 55), (51, 59), (51, 115), (56, 58), (56, 60), (56, 120), (57, 59), (57, 61), (57, 121), (65, 97), (67, 99), (68, 76), (69, 77), (69, 101), (70, 78), (71, 79), (71, 103), (72, 76), (72, 104), (73, 77), (73, 105), (74, 78), (74, 90), (74, 106), (75, 79), (75, 91), (75, 107), (80, 112), (81, 113), (82, 90), (82, 114), (83, 91), (83, 115), (84, 92), (84, 116), (85, 93), (85, 117), (86, 94), (86, 118), (87, 95), (87, 119), (88, 90), (88, 92), (88, 120), (89, 91), (89, 93), (89, 121), (96, 97), (96, 104), (96, 112), (98, 99), (98, 106), (98, 114), (100, 101), (100, 108), (100, 116), (102, 103), (102, 110), (102, 118)]
def r1sG : List Nat := [10, 11, 12, 13, 14, 14, 15, 15, 18, 19, 20, 21, 22, 22, 23, 23, 24, 25, 28, 28, 28, 29, 29, 29, 33, 35, 36, 37, 37, 38, 39, 39, 40, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 50, 50, 50, 51, 51, 51, 56, 56, 56, 57, 57, 57, 65, 67, 68, 69, 69, 70, 71, 71, 72, 72, 73, 73, 74, 74, 74, 75, 75, 75, 80, 81, 82, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 88, 88, 88, 89, 89, 89, 96, 96, 96, 98, 98, 98, 100, 100, 100, 102, 102, 102]
def r2sG : List Nat := [26, 27, 76, 77, 30, 78, 31, 79, 26, 27, 52, 53, 30, 54, 31, 55, 26, 27, 30, 60, 92, 31, 61, 93, 97, 99, 52, 53, 101, 54, 55, 103, 104, 105, 58, 106, 59, 107, 60, 108, 61, 109, 62, 110, 63, 111, 52, 112, 53, 113, 54, 58, 114, 55, 59, 115, 58, 60, 120, 59, 61, 121, 97, 99, 76, 77, 101, 78, 79, 103, 76, 104, 77, 105, 78, 90, 106, 79, 91, 107, 112, 113, 90, 114, 91, 115, 92, 116, 93, 117, 94, 118, 95, 119, 90, 92, 120, 91, 93, 121, 97, 104, 112, 99, 106, 114, 101, 108, 116, 103, 110, 118]
def mpG : Nat := 0xffffffffffffffffffffffffffff
def pool6G : List Nat := [56450020297780, 112370024264816, 95859866612833, 82837893290574, 25492349668890, 112473774574696, 62866699721268, 94756425916748, 49603842087476, 112525112842864, 112352911497832, 55346446819636, 94757284754458, 32260361361996, 62797981634100, 82666097554508, 96032639770906, 78268052150860, 16868054676506, 112473773192296, 56278219823668, 112370022881904, 82838750508058, 55174868519962, 112473771612776, 24388540576794]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 4
  | 6 => 87
  | 7 => 550
  | 8 => 350
  | 9 => 24
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x9267512f572f07c32cda2c3007942dcc
  | 6, 0 => 0x8c98cfbe890e09fe836f92b4810cb5e87e2ecd737af2edbc76d806df727f97f56d4330da6b52dd2668e03a3d635031466158d84a601095f85ecebcc05aef8d5f594311d4591270ca58dd5ded4fd94bd54f639cad4c6a15604a722e714a219f00482fdca244d1162d43e80a1440d44b243db75edb3933736232cd53bd307309c32e8c16ee2b7f17e22a3df87628351231265f2d601db701da1da5d55e1d3cdd7a1d07eda61bd5797c1b9c741f1b09a15519d7d279198a080318fe1a4817f6bf5a17e6ffa4166817a2144128301103f12510459ded10319c8a0f9bcdb70b37d2940a799b0f0a380ef1084cc215075d56cf057f54000518b6fd047949ec01dccffe
  | 6, 1 => 0xfb4a3a47e7ac0757e704dad0e62a4ff5df4548b4d67c4db8d5ddbf54d1b0c57dc9439cb4c6e596babe57dd98b8b82eedb3a8e8daaf0daa21ad74c293acde5b1da1c302ef9c8671be9b98ebb198e784b792a816898cdb9e198cd22a01
  | 7, 0 => 0xe6fa2b50e657e930e3a65150e150fb00e0bb6c30da8d0900ce5b7c40c902a490c52c6710c451f2e0c18f2de0bb16cc90ba052fb0b5dff560b5aefaf0b54e87e0b4e86960b37d2940aef37990aec1de60a35e04f09e8b8d709e815d9098f4acd089a90f10891d3ec085d631f07dca6b807b3f6a50703f3cf06e6a5af06da9beb06a7373d067fba6506702c4b06477c680630f1ee062261d505f64e7405edd8740593684105566afd0549c272054191a10531292b04ea104704e9f38404d04f7504c8ed3704c274a2047e33be0409a9b203d1490503688d65031d5df90313334202d6b597029cf2ff02884e5101c0a2e70162624000e3454100957acb003959e7
  | 7, 1 => 0x1d3c2d0e1ce97c7c1c9097a41c8e841f1c8d0fad1c8bd1f21c71e4881c5e9a9f1c4774511bb75dc71b5a390f1b10e6f41b072cbb1ad6e1dd1a8af6b41a82b8fc1a565cc81a1bdaef19f6988819edad7f19011df9188ddd571889f6b818639dcd17498e5f1749637517219a4d16d5794f163d2d17162a77ff1626f00815e7beba15e1007b15c14435158ea45c14de0a04146ac20b143cdd4213cca60e13870ab21385109f137367a5134bd7691300b68012b0971f12a87f78124f981e124b489e1223d71311fd0d5211523d8b11333a9711191dab10d0e74110c2f5051090d49310820ec21019c3b410048b0e0fc21ad20f03be340ef3b7fd0ef32bf10e9ae28d
  | 7, 2 => 0x2de1a7bd2d8fa4172cbc7aba2c4f87552c4f33532bf013192bba257a2bb31bf82b895bc02b0759e62ae907422adb17f52acd8b622abb391d2a974a332a6230c02a23f4e029ffda8d29e3487529dbb78d293cc1c1293a71f928e73446277ca5ed2757fe68274327e3268e3f46267858ab26653d7e265d7657263cde682634f4c4263428a32604191425fe02b425b64e9e25970400259602d1251ff9a024dc2bde24b64aa324a7126b248b05f6247402ee246cacb82457c97324510b1c23daaaca23d79136239e6b4b22cbbd5722c9928a2271615e2246f047221de1df21aef5ac211686482086e9f02014f6c6200418632003596b1efd96b61eeae19e1d79596f
  | 7, 3 => 0x417fc09440f8443e40cb0ceb4080d437406732c93ff50f153f1870c53f0028873e365d9a3df1af803d6d90453d3b064c3d0b30453ce114f33cd70c963c766e513c26095c3b41eb9b3b3596cf3af7f12a3ad32eb03a6769953a12801f39c4b5a939b6d15138b37c9b380135dd37b0ce073714f1c435a094a8357a787a353cf9ff352a871634f2d6df34dbcbf634b07cb8346259883449c641343c79b933a88a1d33a2557d339b81943352c3963315346132f7c6e732bdc41632988ce5328181fc327dfa05325632be32385ea931db9e1630fc9c9530c1874830b353c12fca71a22f4f3ae72f3605002efc0c8a2ee83a8a2edc79862ea2529b2e5b0b2a2e548825
  | 7, 4 => 0x56522feb562077c355e8acb955de241e55999c045596417f55645e6455440f9954f1538154c5c3a15476faa35462dc1653b74a9a536a91e2533f520a530a146a515f63465149e0dc510e3f3a510786b550da0ef25025c54b4f2f8ef04edfaee24eddeff44daf738d4d9b1f0e4c83a5fa4c37c6724be803844bd606374b526d134b0679804afb42544aa1671049dd75b7498c6bec496f69e7496e2537494dc8ea49489e2a491384b748a0f85a4891a86948471d16483e998a4800f8fb472df71a472c79c246b6f1a64634331745b5c21a45553f884410d9a143f6006e43947847434e2aa442eea78f42e5da05428bfec1427afdc54234e4024207394041c1df4a
  | 7, 5 => 0x796f7775796ca7a0776d562d7713c9a176f2570573c50db873405c567318b35072e6cfca721be5d9716ac3be70ff8aad70607915705a60a2703e3a6a6fb0790f6ed9ebf36e93a4626e6c0d696dd475796da50fba6d884ea76d5c33046cf638bd6cf2899a6bb3172d6b828e3b6b7f01cc6b12ba756b04a4196a5e80fa6a09992e69d17f0b69944ca7689745af681828b067f86621673ef0156602d47965f834e664e4a61b630a18df62f2ad8e6279d8166227006461b2090b60f9d6d75fd6dc105f57bf115e84028c5d378f395c8906145bffbba95bf9ce315bca7e095ad2b60c5a9addfb59e6eac659b0721d585f81d556cf2e8f56b5173b56a325ad566de424
  | 7, 6 => 0x93da54a193c53f1393b4f3169267466c9221ab1091a1805b913fc5b290faa97290660a74901c17b59004c8ca8f5a87fa8f4736618f203fe48f0fd9888ebddac68e24fbd48e0bc07a8dc931fe8da56d178d32f1478d2739828cd964bb8c3351a28c0fcc978ba885288b4773958a3541e589b5f81089b4ce248959ec9e892ffc6e89260e2888de689b88d3e42b87e2d2c087bd0df287aacd86875cc5a7875bae16872c744a8698f62585c8c0fd8550838c84a63bd983af9dc38395fa1282c4879382649a2081a40185813bbc6e80c9e8bc80b06233804ce90d8024b1fc7ebd748f7e8830077e0913087d475ee27c867c877c674eb079be925779a807f879945916
  | 7, 7 => 0xc3ec82f8c3d27677c25696b2c244f79fc1322c55c047c27ebdce535ebd1d9028bcb499b3bcaa9f8cbbc864ccbba7e2a8bb45ae94b9d0372db9388b3db8f1c043b6b77083b55bb435b54cfe78b48a66c7b45d2689b2b0923cb256d965b1ea7882b1c24a7fb1b2d846b12eba5eb112c5baaff6235bafae72acaf750a15adf88a58ad5428b2ad3bdcdaacbd1471ac9d4b7eac65e7a8ac5bd2c7abc92984a9cf8fa6a975b853a7beda6da6b712faa59c86faa4dddfcfa4536275a401d783a147638e9f473ef19ee33ce79e5494c79e1e2fe69b680f909b0e5f319ae143e999a96ef6994f053598f6efde9886f9ef97ec0a08966ae86f9659883f94d7cd7593ff3e45
  | 7, 8 => 0xf4cee2faf4cad83af4959a9af4216b0bee587d50ee0f2c2aeb1ba777e9d2a346e7d97a98e485ba91e2dbfd61e18d4dece0e9f8b1e0a04c60de50faa1db264698d8b84927d8034276d7e9df34d739dc77d670a0d3d63069a2d416bb34d3d6489fd28a48fcd2053240d16d7dc2d045cd86cf47edd7cd7b9949cd2dcdf1cc496e56cc057ca9cb214f4fca2017aec9f7080bc5bbbe75c5321e52
  | 8, 0 => 0x211ed87820d53b2f20d44a15207f55312073dbac1f233dd11f1de2f31e7a9e281d6cc1251d29cf891cf51ab41ca7503e1bcad3701b5611741a69146e1a19358c19cec221198c7073194af0fa191da05119056fde17beeb92168f19c115ecdf7b15c9f8f414e4c63814d87607143b447a13e03d4013d5d67113525e1412afea6012621fea12034bf410fb98ac10cf47f7100ddd37100673930f4b63b70e6e27760ce1d5850c5d09e50c3965cf0b907baf0b0c56a20b0609310a7c280e0a1fa6d609de22d109362f25090539cd072f7f9a0703f3cf06e1b5240630f1ee04782a160455b239039fa6b5030285c302c61e3b021425eb0207384501203cb500274461
  | 8, 1 => 0x3f4c73e93f3c68383ed3e4373ea9d6383e8e344a3e70b6583c82caf53c1a0eb13b860e3b3b6409d33accaced3ab9038339fd135939a231d3394fb8b4392c4c5d3918c5e238bf936638b598033878e26b37933a553740a3f836703f8936703943362d840b360b263134f2412834ee810e3415ef493380ffa7326090e2322fe9df3209bee4316461b03157935130f8a7682f407caf2ecb0af82e8161812e5ad0f42e33970b2d8fa4172d3767d92c54b4db2c07c3d52b6edaf12b61d0852b1fd4852a23fcd829cf964b299e18fb28e43b1e28d33cda28c93b4a263c19f42603f20d25050bbd24bbdf5924b7414724adcced24582c8423d4433c23c8f7f121b11340
  | 8, 2 => 0x5e2929975e10b92b5dfdfb1f5df314645d85382e5d220a4f5d16d8ca5ccd19515c09abb45bbbe13e5b75e7395b104e755b0a368f5ad63cb15ab1743c5aa50f235a3189ca59e3bf5458d9d41758afec955759a0dd56cab36256bc14ea5628883b54acda40536d36bc52f4ce4052c74340528778155259d3f651e8ca484fd860234f402cf04ef8d9b44c976bcf4bb054c548812873485d335648262bfc479eb2bf4747e7a846a7880d46a00c7e462e36a145d30e8d4553225e454ab35b451c491b44a1f91244542e9c431145a44210a9cf41bedf38416b83fa41579f7d412e2e314129e34b411db98440cb005240c24e1740bb73744005044c3fb6052e3f6bf118
  | 8, 3 => 0x7e29734e7e1902957dc3de7e7be224367b6994847adff66a7a915ed17a5260d57a4a86af79fcbc3978bbf1df781bbe88775fe21d771805597656ba3b7610422375f5044775ae762f741abbac73ed845973e2a59b73c806ee739aba4d737eae2a723112c271e3484c71246430709007b36ffb47d66e9f6f316ddf9bf86dc9ac696d7021b16bc50eb06b6945db6a08f33d69a020e96990f250698745fb694327da68cac95766a00faf66963696661c891c65a3f96a65a071736589e6d0657e3cb16388f31c637cf86f632f3cb56256236e623d59bb61ef8f4561aab76f619d587e6176ff9361705634615cecf960de9ed75ffebdc45fe8db155f42f66a5e917944
  | 8, 4 => 0xba6412eab8fca74cb6e81122b6ad522db2eae545b270e6dfb1b9b89caed3962eadeac070aaf8f363aaab0016aa8f5ebaa86d7689a69ea38aa6132c8fa5131d6fa4dddfcfa3bc95ada2dc573ea22ad984a1227608a01ea3699e57715f9d5b548d9cf57c319ac5a49b9a24df759a1ae87b99563c299953801d980b9786973ed5bb971b78fa971576b396598bf093ef512a93b4f316924c0e44913ca0a890e1f93d8fd5b8278e53f6198d7050208cac0e998ca08ee28c39ef2c8bf9ac1f8bd8affb8bd5dd3d8b313f378a59084f8a4cadd08a31c075890870db873abcfc873a7812863e8dca862c0e7885d3cf878379858d8335bccb8245fc6c7e439ce07e29b610
  | 8, 5 => 0xfcfd74c7fc53be82fc481500fa551912fa3b72c5e9b0e5b2e8b74285e7ab016fe4fa4eb6d64c5e49d303e22ad18f0176ce88a557ccc3229fcb53f772caa8a944ca247a61c95ae30ec954b4f9c8f9ad78c87dfbd2c749d4ecc57e8c6bc4852277c24a4dcbbd29a123bcfc50b1bbec2fc5baf6b536bac7e909
  | 9, 0 => 0xb398956eac905a35aa83b7fa904481bd85e9baae7be7163e475dbbe84328eb013d421e4431caa44b30be63352efa42272a92cbe4227957f71acd78dd19d937851467593812859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0cccc0000cccc0000cccc0000cccc0000ffffffffffffffff0000000000000000ffff0000ffff0000ffff0000ffff0000ff00ff00ff00ff00ff00ff00ff00ff00fcf0fcf0cc00cc00fcf0fcf0cc00cc00aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafffffffff0f0f0f00000000000000000
  | 0, 1 => 0xffffffaa00000000ffffffaa00000000ff000000ff000000ff000000ff000000f0f0f000f0f0f000f0f0f000f0f0f000ccccccccccccccccccccccccccccccccffff0000cccc0000fcfc0000cccc0000ffffffff00000000f0f0f0f000000000f0f0f0f0f0f0f0f00000000000000000ffffffaa00000000ffff000000000000
  | 0, 2 => 0xf0f0f0f000000000f0f0f0f000000000fffffffffcfcfcfcccccccccccccccccffaaffaaffaaffaa0000000000000000ffffffff00000000ffffffff00000000cc00cc00cc00cc00cc00cc00cc00cc00ffffffaaffffffaa0000000000000000cccccc00cccccc00cccccc00cccccc00cccc8888cccc8888cccc8888cccc8888
  | 0, 3 => 0xf0f0f0f0f0f0f0f0f0f0f0f000000000fffffffff0f0f0f0f0f0f0f000000000ffffffffcc000000cc000000cc000000ffffffaaff00ff000000000000000000f0f0f0f0f0f0f0f0f0f0000000000000ffffffff000000000000000000000000ffffffaaffffffaaff00ff00ff00ff00ff00ff00ff00ff000000000000000000
  | 0, 4 => 0xffffaaaaffffaaaaff00aa00ff00aa00ff00ff0000ff00ffff00ff0000ff00ffffffff00ffffff00ffffff00ffffff00fffffffffcfcf0f0cccc0000cccc0000ffaaffaaffaaffaaffaaffaaffaaffaaffffffffff00ff0000000000000000000000005500000055ffffffffffffffff00000000ffffffffffffffffffffffff
  | 0, 5 => 0xf0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0fcfcfcfcfcfcfcfcfcfcfcfcccccccccffaaffaacc88cc88cc88cc88cc88cc88ffff000000000000ffff000000000000ffaaffaa00000000ffaaffaa00000000ffffaaaa00000000f0f0a0a00000000000000000ffffffff00000000ffffffff33333333333333333333333333333333
  | 0, 6 => 0xffff0000ffff0000ffff0000ffffffaaffaaf0a0f0a00000000000000000ffffaaaa00000000ffffaaaa00000000fffffffff0f0f0f0f0f0f0f0f0f0f0f0ff00ff00fc00fc00cc00cc00cc00cc0000000000ffffffff0f0f0f0fffffffffffffffaaff00ff00ff00ff00ff00ff0000ff00ff00ff00ff00ff00ff00ff00ff
  | 0, 7 => 0xffff0000ffaa0000ffff0000ffaa000000ff00ff00ff00ffff00ff00ff00ff00f0f0f0f00f0f0f0ff0f0f0f00f0f0f0fcccccc88cccccc88cccccc88cccccc88ccdd0055ccdd0055ccdd0055ccdd0055cc88ffaacc88ffaacc88ffaacc88ffaaffffffffff00ff00ff00ff00ff00ff00ffffaaaaffffaaaaffffaaaaffffaaaa
  | 0, 8 => 0xccccaaaaccccaaaaccccaaaaccccaaaafffffffffffffffff0f0f0f0f0f0f0f0fcfcf0f0fcfcf0f0cccc0000cccc0000ffffffaaffaaffaa0000000000000000f0f0f0f0f0f0f0f0f0f00000f0f0000000000000ffffffffffffffff00000000f00ff00ff00ff00ff00ff00ff00ff00fffffffaaffffffaaffff0000ffff0000
  | 0, 9 => 0xff00ff00ff00ff00ff000000ff000000ffff0000ffff00000000000000000000ff00ff00ff00ff00cc00cc00cc00cc00ffffffffcccccccc0000000000000000ffffffffff00ff00ffffffffff00ff00ffffff00ff00ff00ffff000000000000ffffffffccccccccccccccccccccccccffff0000ff000000ffff0000ff000000
  | 0, 10 => 0xf0f0f0f0f0f0f0f0f0f0f0fffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffffffcccc0000cccc0000cccc0000ffffffaaff00ff00ffffffaaff00ff00ff00ff0000000000ff00ff0000000000fc00fc00fc00fc00cc00cc00cc00cc00ffff00000000ffffffff00000000ffffffffffff00000000ffff000000000000
  | 0, 11 => 0xffffffaaffffffaaffffffaaffffffaa00ff00ffff00ff0000ff00ffff00ff00ff0000ffff0000ffff0000ffff0000ffff00aa00ff00aa00ff00aa00ff00aa00ffffffff0000000000000000ffffffffffff0000cccc0000ffff0000cccc000000ffff0000ffff0000ffff0000ffff00cc55cc55cc55cc55cc55cc55cc55cc55
  | 0, 12 => 0xcc88cc88cc88cc88cc88cc88cc88cc88ffffffffffffffffffffffff00000000ffffffffffffffffff00ff00ff00ff00ffaaaaaaffaaaaaaffaaaaaaffaaaaaaffffffffffff0000ffffffffffff0000ffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff000000000055000000550000005500000055
  | 0, 13 => 0xccff0000ccff0000ccff0000ccff0000cccccccccc88cc88cccccccccc88cc8800005555000055550000555500005555ffffffffffffffffffff0000ffff0000afaaafaaafaaafaaafaaafaaafaaafaaffaaffaaaaaaaaaaffaaffaaaaaaaaaa0000000000000000ffffffffffffffffffffaaaacccc8888ffffaaaacccc8888
  | 0, 14 => 0xffffffff00000000ffffffff0000ffffffaaffaafaaafaaaffaaffaafaaafaaafafaaaaafafaaaaafafaaaaafafaaaaaccffccffccffccffccffccffccffccfffff0fff0fff0fff0fff0fff0fff0fff0f000f000f000f000f000f000f000f000cc000000cc000000cc000000cc000000ccccffffccccffffccccffffccccffff
  | 0, 15 => 0xfcfcfcfc00000000fcfcfcfc00000000fffffffff000f00000000000000000000000ffff0000cccc0000ffff0000ccccffffaaaa00000000aaaaaaaa00000000aaaaaaaaffaaffaaaaaaaaaaffaaffaa33333333333300003333333333330000aaaaaaaaafafafafaaaaaaaaafafafafccccffccccccffccccccffccccccffcc
  | 1, 0 => 0xaaaaaaaaffffffffaaaaaaaafffffffffffffffff0f0f0f0fffffffff0f0f0f0ffffffaaffffffaaaaaaaaaaaaaaaaaaffff0000cccc0000cccc0000cccc0000ffffffaaffffaaaaffffffaaffffaaaaffaaffaaffaaffaaeeaaeeaaeeaaeeaaffffaaaaaaaaaaaaffffaaaaaaaaaaaaffffffffccccccccffffffffcccccccc
  | 1, 1 => 0xfaaafaaafaaafaaafaaafaaafaaafaaaffffaaaaffffaaaaaaaaaaaaaaaaaaaa0000ffaa0000ffaa0000ffaa0000ffaafcfcfcfcccccccccfcfcfcfcccccccccffaaffaaffaaffaaaaaaaaaaaaaaaaaafffff0f0fffff0f0fffff0f0fffff0f0f0f00000f0f00000f0f00000f0f00000ccccc0c0ccccc0c0ccccc0c0ccccc0c0
  | 1, 2 => 0xcccccccccc00cc00cccccccccc00cc003300000033000000330000003300000000ff00ff00ff00ff00ffffff00ffffff0f0f0f0f0f0f0f0f0f0f0f0f00000000aaaaffaaaaaaffaaaaaaffaaaaaaffaaf0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f000550055005500550055005500550055
  | 1, 3 => 0xff00ff00ff00ff00ff00aa00ff00aa000000000000000000fffffffff0f0f0f0ffff0000ffff00ffffff0000ffff00ffffff0000f0f00000ffff0000f0f00000fffffffffffff0f00000000000000000cccc00cccccc00cccccc00cccccc00cccccc0000cc000000cccc0000cc00000000ffffff00ffffff00ffffff00ffffff
  | 1, 4 => 0xccccddddccccddddccccddddccccddddffffaaaaaaaaaaaa0000000000000000ffffaaaaffffaaaaffaaaaaaffaaaaaa03030303030303033333333333333333ffaaffaaffffffffffaaffaaffffffffff00ff00ff00ff00ff00cc00ff00cc00ffffffff00000000ffffff0000000000fffffffff0f0f0f0ffffffff00000000
  | 1, 5 => 0xffffffffffffffffcccccccccccccccccccccccccccccccccccc0000cccc0000aaaaaaaaaaaaaaaaffffffffffffffffcccccccccccc0000cccccccccccc0000aaaaaaaaaaaaaaaaffffffffaaaaaaaaafafaaaaafafaaaaafafaaaaafafaaaaff00f000ff00f000ff00f000ff00f000ccddccddccddccddccddccddccddccdd
  | 1, 6 => 0x33330000333300003333000033330000f0f0f0f0f000f000f0f0f0f0f000f000aaaaaaaafffffffffffffffffffffffff0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0ffffffff00000000ffffaaaa00000000ffeeaaaaffeeaaaaffeeaaaaffeeaaaaffaaffaaffaaffaaffffffffffffffff
  | 1, 7 => 0xf0fff0fff0fff0fff0f0f0f0f0f0f0f0aaaaaaaa00000000ffffffff000000000f0f0f0f0f0f0f0f0f0f00000f0f0000ffff0000ffff0000fff00000fff000003333303033333030333330303333303033332222333322223333222233332222cccccccccccccccccc00cc00cc00cc000000ffff0000ff000000ffff0000ff00
  | 1, 8 => 0xccccc8c8ccccc8c8ccccc8c8ccccc8c8aaffaaaaaaffaaaaaaffaaaaaaffaaaafcfcfcfcfcfcfcfcccccccccccccccccffffff00ffff0000ffff0000ffff0000000000000000000000ff00ff00ff00ffffff0000ffffffffffff0000ffffffffffffaaaaff00aa00ffffaaaaff00aa00ffaaffaaeeaaeeaaffaaffaaeeaaeeaa
  | 1, 9 => 0xfefeaaaafefeaaaafefeaaaafefeaaaaffffffaaffff0000ffffffaaffff0000fffffafafffffafafffffafafffffafaf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0ffffaaaaffffaaaa000000000000000000000000ffffffff0000fffffffffffffc00fc00cc00cc00fc00fc00cc00cc0033003300330033003300330033003300
  | 1, 10 => 0xffaaffaaffaaffaaffaaffaaaaaaaaaa00ff00aa00ff00aa00ff00aa00ff00aaffffaaaaeeeeaaaaffffaaaaeeeeaaaa00005555000055555555555555555555ccccccccccccccccccccffffccccffff00550055005500555555555555555555ff00ff55ff00ff55ff00ff55ff00ff55ffaafaaaffaafaaaffaafaaaffaafaaa
  | 1, 11 => 0xffff000000000000ffff0000ffffffaaffffffaaffffaaaaffffaaaaaaaaaaaaaaaaaaaaaaffaaffaaffaaff00550055ffffffff00550055ffffffffffccffcccccccccccccccccccccccccc000000000f0f0f0f0f0f0f0f0f0f0f0fffffaaaaffffaaaaffffffffffffffff00000000ffffffff00000000ffff0000
  | 1, 12 => 0xccccffffccccffffccccccccccccccccaaaaaaaaaaaaaaaaffaaffaaffaaffaaffff0000ffff0000fcfc0000fcfc0000ccffccffccffccffccccccccccccccccffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000ffff0000fff00000ffff0000fff00000cccccfcfcccccfcfcccccfcfcccccfcf
  | 1, 13 => 0xffff0000ffff0000ffff0000cccc0000ccffffffccffffffccffffffccffffffccccfcfcccccfcfcccccfcfcccccfcfcccffccffccccccccccffccffcccccccc00ff00ffffffffff00ff00ffffffffff33333300333333003333330033333300ccccffffccccccccccccffffcccccccc00555555005555550055555500555555
  | 1, 14 => 0xffaaffaaffaa0000ffaaffaaffaa0000ffffaaaa000000000000000000000000ff00ff00ff00ff00ff00ff0000000000ffaaffaaaaaaaaaaaaaaaaaaaaaaaaaacc00ffffcc00ffffcc00ffffcc00ffffffffaaaaf0f0a0a0ffffaaaaf0f0a0a0ffffffffcc00cc00cc00cc00cc00cc00aaaaaaaabbbbbbbbaaaaaaaabbbbbbbb
  | 1, 15 => 0xaaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccfffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0000000000000000000000000ffffffffffff0000ffff0000ffff0000ff000000ccccccccccccccccccffccffccffccffcc00cc00cccccccccc00cc00cccccccccccc0000cccccccccccc0000cccccccc
  | 2, 0 => 0xffaaffaaffaaffaaffaaaaaaffaaaaaa3333333333333333333300003333000000000f0f00000f0f00000f0f00000f0fccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc00000ffff3333ffff0000ffff3333ffff0f0f0f000f0f0f000f0f0f000f0f0f0000ff00ff00ff00ff0000000000000000ffffffffffffffffffff000000000000
  | 2, 1 => 0xffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000ffaaffaaffaaffaafaaafaaafaaafaaafff0fff0ff00ff00fff0fff0ff00ff00fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffff0000ffff3333ffff0000ffff3333ff00ff00ff00ff00fc00fc00fc00fc00f0f0f0f0f0fff0fff0f0f0f0f0fff0ff
  | 2, 2 => 0xbbbbaaaabbbbaaaabbbbaaaabbbbaaaaffff0000ffff0000f0f00000f0f00000f0f00000f0f0f0f0f0f00000f0f0f0f0ffffffffccccccccfcfcfcfcccccccccffffffffffaaffaaffffffffffaaffaaffaaaaaaffaaaaaaaaaaaaaaaaaaaaaaf0f0f0fff0f0f0fff0f0f0fff0f0f0ff00ff00ff00ff00ffffffffffffffffff
  | 2, 3 => 0xaaaaaaaaffffaaaaaaaaaaaaffffaaaafffffffffff0fff0000000000000000000550055005500550000000000000000ccff00ffccff00ffccff00ffccff00ffffffffffffffffff000000000f0f0f0f00005555000055550000000000000000000000000f0f0f0f000000000f0f0f0faaaaaaaaaaaaaaaafafafafafafafafa
  | 2, 4 => 0xff000000ff000000ff000000ffffffffffffffffff00000000ffffffff00000000ffffffff00000000000000000055005500550055ffffffffffffffffffffaaaaffaaaaaaffffaaaaffaaaaaafffaffaafffaffaafffaffaafffaffaafcf0fcf0fcf0fcf0cc00cc00cc00cc00cccccccccccccccccc88cc88cc88cc88
  | 2, 5 => 0xffffffff00000000fcfcfcfc00000000ffffaaaaffffaaaacccc8888cccc8888ffffaaaaffffaaaaf0f0a0a0f0f0a0a0ffffffff00000000ffffcccc00000000f0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0ffffaaaaffffaaaaffffaaaa00000000ffffffffffffffffffaaffaaffaaffaafc00fc00fc00fc00fc00fc00fc00fc00
  | 2, 6 => 0x3333333333333333333333330000000000ff00ff0000000000ff00ffff00ff00ff00ff00ffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffff00ffffff00ffff0000ffff0000ffaaaaaa00000000ffaaaaaa00000000ffffffffff000000ffffffffff000000f0f0f0f0f0f0f0f0f0f0f0f0ffffffff
  | 2, 7 => 0xffff0000ffff0000cccc0000cccc0000fcccfcccfcccfcccfcccfcccfcccfcccffffffff00000000ff00ff000000000000003333000033330000333300003333ccccccccffffffffccccccccffffffffcc888888cc888888cc888888cc888888ffffffff00ff00ffffffffff00ff00ff00ff00ff0000000000ff00ff00000000
  | 2, 8 => 0xffffffffffffffff0000ffff0000ffffffccffccffccffcc0000000000000000ffffffccffffffccffffffccffffffcc00000000000000000000ffff0000ffffffccffccffccffccffccffccffccffccffffffffffffaaaaffffffffffffaaaaf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0fffcfffcfffcfffcfffcfffcfffcfffc
  | 2, 9 => 0xfcfc0000fcfc0000fcfc0000fcfc0000fffff000fffff000fffff000fffff0000000000000000000ffffffff00000000ffffffffffffffff00ff00ff00ff00ff0000000000000000ff00ff00ff00ff000f0f0f0f000000000f0f0f0f00000000000f000f000f000f000f000f000f000ff0f0fffff0f0fffff0f0fffff0f0ffff
  | 2, 10 => 0xffffccccffffccccffffccccffffccccffccccccffccccccffccccccffccccccff000000ff000000000000000000000000000000333333330000000033333333ffffffffffff0000ffffffff00000000ffffccccccccccccffffccccccccccccff00ffffff00ffffff00ffffff00ffffffffccccffffcccccccccccccccccccc
  | 2, 11 => 0xffff0000ffff0000ff000000ff000000fffffffffff0fff0fffffffffff0fff0fff0fff0fff0fff0ff00ff00ff00ff000f000f000f000f000f000f000f000f00ffffff00ffff0000ffffff00ffff0000ffffccccffffcccc0000000000000000fff0fff0f0f0f0f0fff0fff0f0f0f0f0fffafffafffafffafffafffafffafffa
  | 2, 12 => 0xffffffffffffccccffffffffffffcccc03030303030303030303030303030303fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff000000f0f00000f0f00000f0f00000f0f0000000000000ffff000000000000fffffff0f0f0fff0f0f0fff0f0f0fff0f0f0ffffffffffccffccffffffffffccffcc
  | 2, 13 => 0xccccccccccccccccffffffffffffffffffffffff00000000cccccccc00000000ffffff00ffffff000000000000000000ffffeeeeffffeeeeffffeeeeffffeeee0f0f00000f0f00000f0f00000f0f0000fff0fff000000000fff0fff0000000000000ff000000ff000000ff000000ff000f0f0f0f0f0f0f0f0000000000000000
  | 2, 14 => 0xffff0000000000000000000000000000fffffff0fffffff0fffffff0fffffff0fffffffff0f00000fffffffff0f00000ffffffff00000000ffffffffffffffffffffffffffffff00ffffffffffffff00fffff0f000000000fffff0f000000000fffffffffffffffffcfcfcfcfcfcfcfcfffffffffffffffff0f00000f0f00000
  | 2, 15 => 0xffffffffffffffffffffffffccccccccffcc0000ffcc0000ffcc0000ffcc0000fffffffffffffffffff0fff0fff0fff0fffffffffffffffff0f0f0f000000000ff00ff00ff00ff00f000f000f000f000ff00ff00ffffffffff00ff00fffffffffff0fff0fff0fff0f0f0f0f0f0f0f0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x78381a0c02a80c160a0082541003038180aa040180802005
  | 6, 0, 0 => 0x3c4a0e038300ac140200c0e2400815c00140208c0e1311300042140200c0e0c60008008030f83002c000200c3c0c00869828040181c3a0102b8001e040181c180560005008030383038c000200c360c0086980014020640e0c0c300008030b858020060a0100607060002ae000a0100607098498000f0200c0e1102b0001e040181c20056
  | 6, 0, 1 => 0xa0100607060006ce001a810063406015800140201c660100300008030600464096000500831038300ac000207c180118069800140200c5e0c09300008031707c021a6000500803038b40ac00160ac060703015828040181c540c02b8000803038305212600010061f008a034c000208c061f06069800140209c0e0c0c300008260383002056
  | 6, 0, 2 => 0x10808030383002c000a010820c00815800142000c0e0602b0d40803038300a007000fc5603038300ac0007810060d0601580014020f80e0c00b00008031e830020560003c0803038f00ac000a010060708049800140200c0e3b02b0002803038e86e056000500839038302ac000200c2e1300801800380200c2e0c0030000617060046e006
  | 6, 0, 3 => 0x10060a008a012c002813c0e0c00939800140201c9a0126300008030f84c021a600050060b038040ac000a0100607030498004b020ac0e1302b010940303830021a700010061f2480434c00240ac060706015800140181c8e3702b0002804019188a0160005008030383088c000a0e00643030158000f0201c183002b0001e040181c50056
  | 6, 0, 4 => 0x1046030b83000c000a01c18012c815800140200c0e5802b000080306004ae1a60a01006071200400e0007810060c2b015800040185c0c01003000580303954020560003c08030383024c000a0100e0c1804980004018281801003000a8042981c18056000500823039480ac000a01006071d015800510181c180102b0006a040181c18006
  | 6, 0, 5 => 0xa17c1c0d060158000403830025e02b000285d038300205600050085c0383024c000200c0e0c0096d800142d01c9a0102b00008170600460006
  | 7, 0, 0 => 0x50080303830d6057000500846060046009700050086a0181c500570005008030503002097001a40803038281801700050d0040181c1805700050082b0181cce05700198080303818021a700050086506004ac1870005008640181c260570018c6a040181c1805700050c40706004c2057000506a040181c500570005008032300450097000500823019181809700050080303830c0057
  | 7, 0, 1 => 0x5008760181c1805700010067503830520570005008733900450057000100e74008c0520570005008030383002007000500873119c81805700010060600958520570005008640181ce205700050080308804ac0570000c0e70008dc520570005008073780460057000506a0403830600570005008230181cdc05700050080303818da05700050706c0181c0c05700050900306004ac057
  | 7, 0, 2 => 0x500607088046e057000001e040181c1805600050080303830f80570005070043281c18187000500601141586e057000100607061ec52057000504603061586e05700050080303804f405700050080303830f205700050ca07060046e18700050086a03830600570005006073c0046e057001a428040187c180170005008030392402057001dc080303830020570001056030383052057
  | 7, 0, 3 => 0x1a4280401834180170020008033f81c02057001a42804018d0180170005018012b0c06e057000e0080303818520570005070040181c220570005070480181c18057000507004018a0ac057000500839038300218700050d80303818024e700050be042e01c180570000c0e06008dc52057000500803061580a157000500813009580a18700050080303830027e700050060706004fa057
  | 7, 0, 4 => 0xa0e0080303828180580003c08230181c180570005008650384c02187000500803038300a127000500e13008dc0a18700050080323030020070019808030f830021a700051140344a20020570005008030621cac0570021808030b83002007000500803038310a05700050080303a10020570005106040181c180570005080040181c18057000500807410309a057001a428810200c0e0c7
  | 7, 0, 5 => 0x500803060052805700050be040181c181270005006070624c6e057000504a040181c181270005008920600522057000500803038a120057000500643060046e05700050068f038306e05700010060706238520570005070040384c0a1870005090030384c02057000500607060dd1a05700010068c03804520570005008230184cac0570005008650383116187000507003038a06e057
  | 7, 0, 6 => 0x50900303a64020570005008030384c0a157000504a0706005300570012c085303a5c02057000504a0e06004ac05700010c80303830520570a01006070504c020580005046030384c6e057000500803038052c0570019808031a030021a700010a003038180205700050081300958600570005006070621c6e057000507007060c06e0570005070040190c18057000500807060052a057
  | 7, 0, 7 => 0x27828040181c1801700050700303a240c057000500e13008c06e057000513a0303830020570005008032184c0205700050be0401830ac05700080cc040181c1801700050b40306004ac0570005008034781c2605700050080303914020570005138030381802057000500803038309c157001a428350200c0e0c700050080709a2c0a18700050080303830029b70005008074d00460057
  | 7, 0, 8 => 0x5008230181d5005700050080303a9cda057000500803038300aa670005008a50181c1805700050080303a5c0222700050be03038306e05700050080303805480570001146030383052057000504a380701c180570005008a20383002057001a42804399c818017002840803038300205700280080303830021a70005008030384d0e0570005070040384c600570005070044f81c18057
  | 7, 0, 9 => 0x5008b10181c1805700198080303804501a7002c028040181c180570019808230181c181a700050b40303abc0205700050080321ab802057002b4d2140200c185670005008230199cac0570021808030b84c0205700050080356004ac057000500803448300200700050705a0181c18057002ac28040181c18057000500803062a8ac0570005008235481c18057001a4280306004ac377
  | 7, 0, 10 => 0x5008030380576057000100607088045205700198080706004601a70005070040181d7405700120060706004520570005008075c8040a1870001006011415852057000504a0e0384c02057000500607060057005700010ca0706004521870005008230181d6e0570012c08535b03002057002d428040181c18057002d0280401acc18017000e164040181c18057001a428380200c18567
  | 7, 0, 11 => 0x1a428040181c1890700050084f03830020570005070040181d580570005008030399c0a1570005008bf0600460057001a428380181c18377000500807060c0da057001a428be0200c0e0c7000500803060057a05700050be040181c260570005178030383002057002b4d2140181c18377000504a0e039c40205700050080700adc600570005046030399c6e057000500607560046e057
  | 7, 0, 12 => 0x1006430600452057001a428030384c0237700010068f03830520570005188030383002057000e00803038a05205700050080706005861870005184030381802057000100e13008a40a18700050084f218300205700050d80303804504e70005008035b0300222700050d8230181c184e70005182040181c180570000c0e01140dc520570005008c00181c180570008c0607060dc52057
  | 7, 0, 13 => 0x10060706005940570005070040181d8a057000e00807060c052057001a428380200c0e1370005008036481c0205700050080300b20ac0570005070040181d8e05700050082303818600570012c085306004ac057002b4d2140200c0e137000500803038318c05700050d80706004604e7000500803038180200700050080338004ac057000500607628046e0570001c1801180dc52057
  | 7, 0, 14 => 0x50080306004ac227000100e13008c052057000500607060dc0acb700050080303b4c020570005008230181d1005700050080303831a405700010a003038045005700010a0230181c180570005008d10181c180570005008d00181c180570005008036781c18057000519c040181c180570001046030384c52057000519a0401b3018057000500803061580acb70005008230181ce8057
  | 7, 0, 15 => 0x1a428040181c186d70017c080303830520570016806070600452057001a428040181c02b7700010060706005b00570005114034484c020570005008d70181c18057000500807440046005700050080303831ac05700010a0070600460057000941c07060045205700050be040181cce05700050080303830f6057000000803050300209600051aa040181c1805700050080303831a8057
  | 7, 1, 0 => 0x50080303b80020570a010940303830020580005008074b804600570012c082b0181c1805700308060706005be05700051bc040181c180570005008030384c0acb700050be04018bc1805700050080303831ba05700050080303831b805700010060a06004ac057001a4080306004ac29700050080303b6c0205700050080306005b40570005008230181d2e0570036428040181c18057
  | 7, 1, 1 => 0x5008032301c18157000e008030382818057001a470040181c182970038c060706005c4057002b4d2040181c182970005008030b83002007001a428041180c0e0670018c580303ab0020570001046030399c5205700010060756004520570000c0e0a060046e0570005008030381916057001a40607060046e29700051c20303830020570005008031a124020570005008031a03002007
  | 7, 1, 2 => 0x5070040181c78057000100607628045205700050080303ba402057001a408030384c022970005008231c81c1805700050080303831d0057001a428040181ce80170005008035b004500570005070040187c1805700051020401830ac057001a42804038180230700050061f060046e057000500607738046e0570005008e60181c180570005006e503830020570005008077200460057
  | 7, 1, 3 => 0x500607768046e057000500803038303415700050080303804500070005008070980434187000507004018341805700050080303bb002057000507004018d0180570005008030f84c020570005008230181c18127001a428040181d100170012c080706005d605700050080303805d4057001a408500181c18017000510203038306e05700050060d060046e057000500634060046e057
  | 7, 1, 4 => 0x500646060046e09700051e4040181c1805700050086a01830ac0570a0d408032301c180580005008030684c02057001a428040181d2e0170005008031a04c0205700050080303bc4020570005008072480460057000100607060a40acb7000500803039e002057000504a640701c1805700050080303831e005700051de03038300205700050080303bb8020570005008230181c92057
  | 7, 1, 5 => 0x504a0e03844020570001006077c00452057000506a040181c260570005008032304c020970005008f70181c18057000507004399c818057000500803038300af67001b0a00303830024e700050e672060046e057002b428040181c5005700050d403038306e0570005008f50384c0205700050080303831e80570005070040191818097000500607798046e057000506a03038306e057
  | 7, 1, 6 => 0x12000303830021a700050080303831fe05700050080303bf8020570005008037e830020570005008733904c020570005008230181ce205700050be040181c22057000500803061592005700010060706005f81a700050086a0181c2605700050080303a2c5005700051f603038300205700050080303be802057000507003061586e0570001006070f830021a70001006077c80452057
  | 7, 1, 7 => 0x198080303924021a70005009072781c1805700050080757004600570005008078200460057000500803038060c0570005070040184cac0570005008230181d5c057000500689060060a0570005008230181e080570020408030383052057000500613009586e0570005006070600606057001a428040181c920170005008030600604057001a428041181c18307000500807098040b017
  | 7, 1, 8 => 0x43c290e0181c1801700010d40303830520570005008038681c1805700050be250701c180570018c5803038045005700050090c1181c180570a0100607098040a00800198080306004ac1a7000d408030383052057000100646060045209700050084f038045005700050b4038581c0205700052140303830020570a0e00803038300a00800050090903830020570005008038403002057
  | 7, 1, 9 => 0x50900303818020570044c082b0181c18057000500823039d060057000504603039c06e05700050080303832240570005070040181d6e05700050080388830020570000c18012b0dc5205700050086503818021870044028043281c18017000100607060046405700050060700adc6e057000100607438a0520570012c9053038300205700010e6720600452057000500823018bc18057
  | 7, 1, 10 => 0x50080303c5d6e057000500e0c268046e057001a556140200c0e0c70005008030399d20057001a428040181d5c01700010061f060040a1a7001a428040181e080170005090030383002227000500e70008c06e0570005006078b0180205700050080303858020070001007150600452057000e00803061585205700050082b0181c500570005008033a81c500570005008038a01c02057
  | 7, 1, 11 => 0x50080344004ac05700050080303830031b7000500803038300222700050080321818020570005008034781c0c0570005070040181d72057000500803038300b1a70001006170600632057000507004038309a057000100613009585205700050706c0181c184e7002c0d2140200c0e0c70005006075c8046e0570044028040384c020570005008030384cda057001a4280401c600e0c7
  | 7, 1, 12 => 0x50086403830600570005008230181e4005700050080306844020570001006070647c520570005008640181c500570005008034b804ac057000e008500181c1805700050080303830031e7000500803038300b1d700050080303c7002057001400607060046e057000500803038319618700050d8030384c024e70005070040181ce8057000500803038190e0570005006073a0046e057
  | 7, 1, 13 => 0x5006b6060046e0570005008239401c18057000100e0c2680452057000501c07060064e057000100607060064d257001b0060706004524e70005090230181c180570005008233281c18187002b4d2140200c0e0670049028040181c180570005246040181c180570005009220181c180570005008031a0300205700050080303c840205700010060700adc5205700010a0030384c02057
  | 7, 1, 14 => 0x5070040181c18007000500e01140c06e05700050be0401834180570005254040181c18057000500607060046e0070001006073a004520570005008230384c0a1870005009290181c18157000504a0e0683002057000500803039bc02057000504603038a06e05700050be040181c78057000509007060046005700050700401ad81805700050080324804ac0570001006075c80452057
  | 7, 1, 15 => 0x500803038325c05700050be040181c50057000517c040181c1805700050d803038311c4e70001006340b83002057000504a0e03804500570005008230384c600570005008030384c0200700050080303cb418057020b006070600434188004b0080303830020570005008070621c6005700050082301cac18057000500803038180acb7000507003038406e05700050088f0383060057
  | 7, 2, 0 => 0xa0100607388040a1a80005008230181d8a05700050080303abc024c70005102040181c0c057001a428040181c18877002b4d2140201c183070005008030394802057001a428380200c0e2870005008039803002057001a428040384c021870001006b60600452057001a4280303804503770000008030f830021a60005006070622c6e057001a428480181c1801700010072f0383002057
  | 7, 2, 1 => 0x50900303a5c02057001a408030380450297000500803038066e05700010a607060066c057004d4d2140201c2601700050086a0181c0c057000500670009586e057000500807060c00acb7000500803038326805700052660303818020570005008035f830020570005008076280460057000e00803038405205700052660e03830020570005009320181c18057004c458030383002057
  | 7, 2, 2 => 0x5008640181e7405700050080306804500570005008031a0045005700050086401830ac057004e4080706006700570005008030f80450057
  | 8, 0, 0 => 0x5008039f01c180102c00028040181c18019c016000140200e7a07060040b000000500807008a0600570000028040181c920102b80000140208c0e0c18015c00000a01006070600400e000a22808030384c020580005102041600c0e0c02c00096040181c180114816000000a0104603038a00ae000a010060706006780580005008650181c0c0102c00028040181e760c00816000140200c0e0c00c980b0000a0100e0c0095860058
  | 8, 0, 1 => 0x50082c1180c0e0c02c00029450200c0e0c008160004b0200ca607060040b0000a0100607060068805800218280401a24180102c00009430181c180114816001420a0e00803038300b0000a010460303d041805800000282c0181c0c0102b8002804a000c0e0c0081600014360100643060040b0000a0100607030040a4e80000028380200c0e1002b800280303830023771016000140200c0e0c9f8040b0000200c0e0c008c052058
  | 8, 0, 2 => 0x50074803830023702c00028381a810060706016000140200d2407060040b0000a0100607060068e05800200280403830023002c00028030383002370282600014020b00e0c008c00b0003485008030383002568000500803038300205a3400028040181c18018c816000800a0104603038300b0000200c0e170600452058001a4cc140200c0e0c00c000c6041600c0e0c0081600000568500803038300ae000a01058030380450058
  | 8, 0, 3 => 0x4c428040181c180102c00168140200c0e0c00816000003485008070600460e000a0100607098040a09800050080303924180102c000280401d2c0e0c00816000140200c0e0c00d280b00043050080303818020580005008650383002050c400028040181c1801a4816000003485008030380450e00001a428041180c0e0c70000028040181c188b02b80028040181ce0011b8160008a0200c0e0c008a40b0000a0e00803038300a098
  | 8, 0, 4 => 0x54c28040181c180102c00029520200c0e0c0081600014a880c0e0c008dc0b0000a010ca07060046005800050080303d40180102c000280401d3c0e0c0081600014a70100607060040b000348529a040181c180180005008650181c022802c00028040181c18010d062000140208cca03038300b0000a010060703004520580018c280401830025602c00028250200c0e1100816000140200c0e0c00d300b0000a0100607030046e058
  | 8, 0, 5 => 0x5008032981c0c0102c00029570201c180118016000140200dea07060040b0000018c580303830020570012c28480181c180102c000d2800a010060706006000140200c0e01140149d0000a010070b06004ac0580005008230181c180527400000140213c0e0c00815c0014ab8104603038300b00034850082c0181c180180005009560181c180102c00028040181c180102d560010f34850080303830030000a010060706006a8058
  | 8, 0, 6 => 0x280401818025602b8002804ac08c060706016000690a010060c009580b000000500607380046e0570005008038581d5e0102c000286c0200c0e0600816000040181c180114814130000a0e008038581c180580001006070b83002050d4000d2140200c0eb306006000860a0100617060040b0000001006070621c5205700050070b03830023702c000d21402438060706006000140201c1801180149d0000a0e008032e01c18058
  | 8, 0, 7 => 0x5008030701c0c0102c00028042400c0e0c00816000000a00c0e06008dc0ae003485008650181c1801800050080303830020580c000d2140181c18011b81600014021cc0672060040b0000a010060706006b80580005008032301c0c0102c000295b0200c0e0c00816000142f8940803038300b0000a0100607060040b5a80000028041580c0e0c02b80000140200cea0706015c00040181c180114b7c0b0000a012b2030383002058
  | 8, 0, 8 => 0x50080303804503702c00028041180c0e0c1b81600014024000607060040b000b00500803038300205800050080303c58180102c0010c140200c0e0114016000140200ebe07060040b0000005070040181c0c0570005008030383002fc02c0010c140208c060706016000690a0e00803038300b0000a010462b0181c180580057828040181c180102c00028380200c0e0c36816000ad348500803038300b0000a012ba030383002058
  | 8, 0, 9 => 0x50080303a240c0102c002c8140200c0e0c00816000140181c18011bd8c0b0000005008640181c1805700050080706004603702c0026a140200c0e0c00816000690a0100607060049d0000a0100607008a05205800050080303830036202c00000140200c0e0c47015c00140200c0e0600814350000a012c203038300205800000280401a300e0102b80008032301c140c00816000860a0100e0c008c00b0000a01006340383002058
  | 8, 0, 10 => 0x50d8040181c022802c000286c0208c060706016000140214c0e0c008c00b000330500607060046e058000504a040181c0c0102c00028042d00c0e0c00816000140200c0e0c00814450000a010d4032981c180580005008230194c0e0c02c0002825020380e0c00816000660a010060c009580b0000200e160706004520580005008650181d720102c00096140214c0e0c00816000140181ce00c008dc0b000b285008030383002058
  | 8, 0, 11 => 0x500823019180e0c02c000286c0201c180118016001100a0100607060040b0000a010060706006cc05800000080303818022902b800d2040181c180114816000141c0100607061580b0000a0100e0c008c27005800000280401804505602b80000140208c060c2b015c00140200c0e72030040b00034a1828040181c180180019828380200c0e0c02c0002804018d018010286a000140200d5207060040b0000a0101c07060040a188
  | 8, 0, 12 => 0x12c28040181c0c0102c00028040181c26012b016000000a0100607060142ae000a0108c0706004600580005008030701c022802c00028041180c1c070601600014021cc0607008a00b0000a010060705030020580000028230181c183702b800cc140200c0e130081600014021cc4603038300b000b3850080303830020580008028040181c180102c000001402030025618015c00140200d1807060040b0000a0100607030040a188
  | 8, 0, 13 => 0x5008070600460050d400028250200c1a0c0081600014020b0060c009580b0000a01006070300460058000500607060046f6902c00028040181c02280286a000140200c18012b016d10000a0104603038300a1a800050080303830026102c00028040181c1801938160004b0a010060706004450000a0101c07060046005800000280706004603702b80000140200c860c00815c0014021cc0e0c008c00b0000a18808030383002058
  | 8, 0, 14 => 0x20028380200c0e0c02c00000690a010060c00959c00000a17c0803038300ae0000050b403038300205700052d8380200c0e0c02c0002804018300256b5816000800a00c0e0c008dc0b0000a0e0082c0181c1805800050080303a24022802c00028041180c0e8906016000141600c0e0c008dc0b000000504a0e038300205700050096a0181c180102c000d2140200ca60706006000800a010060c009580b0000021808030b83002057
  | 8, 0, 15 => 0x50080303dc0180102c00028041180c0e7206016000003485070040181c18e003485008030701c1801800000d2140181c18011bb800285f0208c0607060160016f34850080303830030000a22808030381802058000504a040181c022802c00028250208c060706016000140200c0e0cb70040b0003485008032301c1801800050080706006983002c00100140200c0eaf00816000140200c0e0c00816db0000a0100e890600460058
  | 8, 1, 0 => 0x1a428040181d120c00c000004b0214c0e0c00815c004b0a0100e0c008c00b000000500803039c002057002d0d2140200c0e0c00c00000144500d120c00815c00140200c18012b0149d0000a0107203038300205800052ae0401830025602c00096140208c060706016000141c010ca03038300b0000a1940607060046e058001a428040181c18010d40002804039c8180118016000140200ee207060040b0000a09408070600460058
  | 8, 1, 1 => 0x5cc28040181c180102c00028040181c2e0114016000140200c0e060081413000348504a040181c180180000028040181c180111380100040181c18011481600014998100607060040b014020b00607060040a18900010580303830022902c00029571c010060706016000140200cfe07060040b0000a0104603038306005800052e4040181c180102c00028043280c0e130081600014ab80c0e0c008dc0b0000005008030380590057
  | 8, 1, 2 => 0x2804018d0180102b80028040181ce00c0081600014bb0100607060040b000021940607060045205800051140403830023002c000d24b0a010060706006000000a010061f060040ae000a010060c009586e0580005114041180c0e0c02c002ea140200c0e0c00816000860a010060c009580b000001a40803038300229700050080303830020592c000cc040181c18010286a000690a01006073903003000ba1a428040181c18018
  | 8, 1, 3 => 0x50087301830025602c00028041180c0e0c02826000690a228080303830030000a0121803038300205800050d80401830025602c0002804bc80c0e0c008160013534850080303830030000a01006070980452058000500803bc01c180102c000280403abc184d00816001570200c0e0c008a40b0000a0100607060040b7780005070040181c182902c000d2140200c0e0c008c2000140181c18011b8a40b0000005008030683002057
  | 8, 1, 4 => 0x28380200c0e1302b8002804be00c0e0c0081600014024380607060040b0000a0100607bd830020580044c28041180c0e0c02c00000140181c26011b815c2804018380e0c00814352000a00c0e0c00d1c6e0580012c28040181d2e0102c00000140200c0e0c48015c00140200c18012b014350000a0100e0c008c00a0980005008030392402050d400028040181c18014c016000140200c1c0c009580b0000a0100607bd03002058
  | 8, 1, 5 => 0x17e0a0100607060040b000430500803230300205800050080303804505602c00028043200c1c0706016000660a0100607008a00b0000a012fa0303830020580005008030384c02050c400000040181c260114815c00660a010061f060040b00000198080303830021a7000504a0401830025602c00028043980c0f0400816000140200c0e0c00bac0b0000a010060e039c402058
  | 9, 0, 0 => 0xa010060706004600580a0100607060040a18800010060706004520570a010060757830020580a094080303830020580a010060744830020580005008030384c020570a0100607060040a1a80005070040181c180570a010060e0383002058000500607060046e0570a010e60303830020580a0100646038300205800050080306004ac0570a1b0080303830020580a01006530383002058
  | 9, 0, 1 => 0x50080303804500570a010060706004ac058330500803038300205834850080303830020580a010070b038300205831850080303830020580a01006070b830020580a01286030383002058
  | 10, 0, 0 => 0x5008030383002057
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 49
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
  | 0, 0 => 0xfc003fc0003f00003fc0fcfcfcfc00003c3c000000fc00000000f300ffffffffffffc000000000000000000fffff00003fffc00000ffff00000fc000ffc03f003fff00ff00fffc000000fc0000003ffcfc0000f3000e3332e336f8e33332dbe2cacafff03fc0003f0000000000000000
  | 0, 1 => 0x3fffffffdb000000000fc00000003f00000000ff000000003fc0000000003fc000fcfcfce3803c3cfc3880fc3c3ce200f3f300003c3c000000fc00000000f300fff00000000000003fc0fc000000fc003fc0003f00000000000000000000000000003fffc00000000000
  | 0, 2 => 0xfc000000000000003fc0fc000000fff03ffcfc3f80fc3c3ce200f3f3000ff332fff6c000000000000000fff0000000003fffffffff00000000000000fc0000003c3c000000f3000ffffffff6c00000000000000000003c3cfc0000fc3c3c0000f3f300003c3ce03080fc3030c200f3c2
  | 0, 3 => 0xfc003fc0003f00003fc0fc000000fff03fc0003f00003fc0fc000000fff0000000000000000000000000000fc000ffc00000000000000000fc003fc0003f0000000000000000fff0000000000000000000000000000ffffffff6ff003fff00ff00ff000fc000ffc00000000000000000
  | 0, 4 => 0xfffffe336ff00333200ff00ca00003fff003fff003fff0000ff00000fffffffc03fffffff00fffffffff03ffc003f00fc00000000f300000ff332fff6ffe33fffdbffcaffffffc000ffc00000000000000000fff0000000093fffffffffffffff000fffffffffffffffffffffffff
  | 0, 5 => 0x3fc0003600003fc0d8fcfcfcff803ffcfc3f80fc3ffcfe00f3f300003030fc3080e03c3cc200c2f30000000000003fffc000000000000000000000003fe33fffdb00000000000000000000003300d8000000000fffffffffc000000000ffffff1c7fc3c303c77f03c3c31dff0c0c
  | 0, 6 => 0xfff00000ffffc0003fffff0000ff00003300003600000000000000000000000000003ffff332db000000fff03fc0003f00003fc0fcfcfcfc00000000fc0000003c3c000000f3000fffffffffffffc03f03ffffff000fc000ffc03f003fff00ff00fffff03fff003fc0ffc000ff00ff00
  | 0, 7 => 0xff33200003fffc00000ffca00fff03fff003fff003fff00ff00fffc0fc03fffc0c0003fc0fc03030300003c3cfc3080fc3c3cc200f3f3fff03cfd000900fcc0002400f70000003030fff6c0e03fffdb00c2ffffffc000ffc03f003fff00ff00ff000fffffe336fffff332dbffffca
  | 0, 8 => 0x3c3ce336c0fc3332db00f3caffffffffffffc0003fc0fcfcfcfcfc003ffc003f00fc00000000f300000ff332fff6c000000000000000fc003fc0003f0000000000fcfc00000fffffffffffffffffff00000003f0003f0000c0ffffc003fc03fc000ffffffff6ffffc00000ffff00
  | 0, 9 => 0xfc000ffc03f00000000ff0000000fffff00000000000000000000000fc000ffc000003c3c000000f3fff03c3cfc388000000000000000ffffc000ffc03fffffffffff00ff000fc000ffc03fffc00000000000fff03c3cfc3880fc3c3ce200f3f3000fc00000003fffc00000ff0000
  | 0, 10 => 0x3ffc03fffc0ffffc03f03ffffff03ffc03fffc0ffffc03f03030303fff03c3c000000fc00000000f300000fc000ffc03fffffffdbff00ff0000000000003f003fff0000000000000000fc0000003c3c000000f300000000ffffffffc000000000fffff0000000003fffc00000000000
  | 0, 11 => 0xffffffff6ffffffffdbffffffffffc000ffc000ffc000ffff00ffffffc000003fff000000ffff0000000fc000e3003f00333200ff00cafff0000000000000000000ffffff00003c3c00003fffc0000000f30000003fffffc000ffffff0000fffffff00ccdfc09001cfc3c240035f3
  | 0, 12 => 0x3030fc3080e03c3cc200c2f3ffffffffffffffffffffff000000ffffffffffffff003fff00ff00ff000ff332e336ffe33332dbffcacaffffffff00003fffffffffffff00ffffffff003fffffc000ffffff0000003fff000000ffc0000000ff00fff0000000090000000024000000
  | 0, 13 => 0x3fff000000ffc0000000ff00e3803030fc3080fc3c3ce200c2f3fff000001cc900000ccd24000035ffffffffffffffffc00000ffff00000ff332fff6ffe3333fdbe3cacb000e3332e336ffe33fffdbe2caca0000000000003fffffffffffffff00003c3ce030bffff332db00f3c2
  | 0, 14 => 0xfff0000000003fffffffff0000ff000e3332e336ffe33fffdbfecafe000e3ff2e336f8e33332dbfefecafff03ffffc3fc0fffc3cff00fff3fc0fffc0ffff3f003ffffcfffcff00000000000000003fc000fc00fc0000000000000000000000000000fff03c3cffffc0fc3fffff00f3ff
  | 0, 15 => 0xff800000000000fc3ffcfe000000fff0000000000000000000000000fff00000fc3880003fffff0000f300000000000038e33332db000000000ff332fff6f8e33332dbffcaff1c7fc3c300003f03c3c31dff0c00000ff33ffff6f8e33332dbe3cbcbe3803c3cfff880fc3fffe200f3ff
  | 1, 0 => 0xffffffffff8e33332dbfffffffff03fc0003f3ffffffffffcfcfc000ffffffff6f8e33332dbe2caca00003c3c000000fc00000000f300000fffffe336ffffffffdbffffca000ff332fff6f8e33f3edbe2cafb000e3332e336fffff332dbe2cacafff03c3cfc38bfffffffff00f3f3
  | 1, 1 => 0xe3332e336f8e33ff2dbfecafe000fffffe336f8e33332dbe2caca00000000fff6c0003fffdb0000ffff803c3cfc3880fc3ffcfe00f3f3000ff332fff6f8e33332dbe2cacafc0fffff003f3fffffc0fcfffffc00003fc000000000000000fcfc00e0003c3c003800fc3c00e000f3f0
  | 1, 2 => 0xe3800000fc0000fc3c3ce20000f3000fc00000003f00000000ff0000fff03fff003fc0ffffffff00ffff03ffc03fffc0ffffc03f03000000000e3332fff6f8e33fffdbe2cafffff03fff003fc0ffffc0fffcfffcfc003fc0003f00000000fc00fc00fff00ccd0009001cc00024003500
  | 1, 3 => 0xfc000ffc03f00333200ff00ca0000000000003ffffffffffcfcfc000fffff003fffffc00000ffff0000003fc000003fffc00000fcfc00ffffffff003f0000000000000000e3803c3c003880fc0000e200f30000000000000000fc000000000000fff03fffffffc0ffffffff00ffff
  | 1, 4 => 0xfff03c3cfcf980fc3cfde600f3f7000e3332e336c000000000000000000fffffe336ffe33332dbffcaca007fc00303c07f03c3c31dff0c0c000fffffffffffe33fffdbffffff000fc000ffc03f003c3c00ff00f3fff0000000003fffffff00000000fff03fc0003f3fffffffff000000
  | 1, 5 => 0xffffffffffffc0fc3c3ce200f3f3e3803c3cfc3880fc00000000f300000e3332e336ffffffffffffffffe3803c3c000000fc3c3ce200f300000e3332e336ffffffffffe2caca000ff33fe336fffff332dbe3cbca000fc00000003f003fc000ff00fcfff03cfdfc3980fcfc3ce600f7f3
  | 1, 6 => 0xfc3c300003f03c00000ff0c00fc000000000000003fc0fcfc00fc000ffffffffffffffffffffffffffc003fc0003f3fffffffffffffff00000000000000003fc0fcfcfcfcfff0000000003ffff332db000000000fff3ee336ffff3332dbfffbca000ff332fff6ffffffffffffffff
  | 1, 7 => 0xfff03fff003fc0003fc0fcfcfcfc0000000000003fffffffff00000003ffc03fffc0ffffc00000030300000fffff00003f00000000fffc001c0fc3c300073f03c3c01cff0c0c000fc3c303067f03c30219ff0c08e3803c3cfc3880003c3c000000f3fff00000ffc000003fffff0000ff
  | 1, 8 => 0xe0003c3ce03880fc3c30e200f3f2000e3fffe336f8fff332dbe2ffcaff803ffcfc3f80fc3c3ce200f3f3000fffff00003fffc00000ffff0000000000000000ffc000ff00ff00000fffffffffffffc00000ffffff000fc000e3003ffff332dbff00ca000e3332ff36ffe33fffdbe2cafb
  | 1, 9 => 0xe3ffee336f8ff3332dbfeffca000fffff00003fffffffdbffff00fc0fffffe33ffffffff2fffffffe00003fc0003600003300d8fcfcc8000fffffe336c000000000000000000fffffffffc0003fffffffffff00000000fc0000003ffc000000f3000fc00003c03f0003c300ff000c
  | 1, 10 => 0xff332fff6ffe33fffdbe2caca00003fff0036c0ffc000db00ff00000e3f3ee336fffff332dbe2fbcafff000001cc9071ccccd241d3535e3803c3cfc3880fc3fffff00f3fffff00ccd0009071ccccd241d3535ffffc000ffc93f003fff24ff00ff000ff332e336ffe33ff2dbffcafe
  | 1, 11 => 0xfffff00000000000000ffff00000ffffffff6fffff332dbffffca000e3332e336f8fff332ffe2ffcaffffffffffffc01cc00024ffffffe3803c3cfc3880fc3c3ce200f3f3000fc03fffc0ffffc03f03030303000fffffe336ffffffffffffffff000fffffffffc000000000ffff00
  | 1, 12 => 0xfff03c3cffffc0fc3c3ce200f3f3000e3332e336ffe33fffdbffcaff000fffff000000fc000000fcff00fff03ffffc3fc0fc3c3ce200f3f3fff00000ffffffffffffff0000fffff00000000000003fffff000000000fffc000003fffc00000fffc00e3f03c3cfff8c0fc3c3fe300f3f3
  | 1, 13 => 0xfffff00003fffc0000000f300fff03fffffffc0ffffffff00ffffff803c3cfc3f80fc3ffcfe00f3fffff03c3cfc3880fffc3cff00f3f3ffffffffffffc0ffc000ffffffff000fc3c303c03f03c3c300ff0c0cfff03c3cfc3880fc3fffff00f3f3fff00ccd1cc9001ccccd24003535
  | 1, 14 => 0xff33200003fe33fffdbffca000000000000000000000000000000000fc000ffc03f003fff00000000000e3332e336f8e33332dbe2cacafff00000ffffc0003fffff0000ff00003fc000363ffff332dbfcfcc8fff00000fc0000003c3c000000f3000ff3f3e3f7f8e33332dbffcece
  | 1, 15 => 0xe3332e336f8e33fffffe2cafffff03c3cfc3fc0fc3c3cff00f3f3fc003fc0003f00003fc0fcfcfcfc0000000000000000000000ffffff000fffff00003fffc00000ff0000e3803c3cfc3880fffc3cff00fff300003c3cfc3880003c3c0000f3f300003c3cfc3880fc00000000f3f3
  | 2, 0 => 0xff332fff6ffe33332dbffcaca1c7fc3c303c77f03c00000ff0c0003f00000ffc0c000003f03000003e0003c00fc3800003c3ce000f0f3ffffc3c3ffffc0003fffffff0cff000fc03fffc03fffc03f00030303fff03fff003fc000000000000000ffffffffffffffffc00000000000
  | 2, 1 => 0xfffff00003fffffffffffffff0000000000003fffc00000ffff00000ff332fff6f8e33ff2dbfecafefc0fc000ffc03f003ffffcff00ffff803ffcfc3f80fc3ffcfefcffff000fffff03c77fffc00000ffff0c000fc000ffc000003ffc00fc00fffc003fff003fc0003fc0fcfcfffc
  | 2, 2 => 0xff3f3e336ffe3f332dbffceca000fffff00000000000000fcfc0000003fc0003f0000000000fcfcfcfff03c3cfc3880fc3ffcfe00f3f3fffff332fff6ffffffffffffcaff000ff332e336f8e33332dbe2cacafff03fc0003fc0003fc0fffcfcfcfff03fff003fffffffffffffffff
  | 2, 3 => 0xfffffe336f8e33332dbffffcaffffffc0ffff0000000000000000fff00ccd00090000000000000000fff03fff003fc0ffc000ff00ff00ffffffffffffc000000000030303fff000001cc90000000000000000000fc03fffc0c000000000030303000e3332e336f8e33ff2fffefefe
  | 2, 4 => 0xfff00000003fc0000000ff000000ffffffffffffc000000000ffffff000fffffffffc000000000000000fff00ccd00093fffffffffffffff000ff332e336fffff332dbffcaca000ffff2fff6ffe33fffdbfffefffc003fc0fc3f00003c3c000000f3e3803c3cfc3880e03c3cc200c2f3
  | 2, 5 => 0xfff00000000000fc3ffcfe000000000fffffe336c0fc3030c200f3c2000fffffe336c0003300d8fcfcc8fff0000000003ffffc3ce2000000fc003300003600003fc0fcfcc8fc000fffffe336fffff332db000000ffffffffffffffe33fffdbffcaff00000000fc0000003ffc00fc00ff
  | 2, 6 => 0xfc3c303c77f03c3c31dff0c0c00003fff003fc00000000000ff00000fc000ffc03fffffffffffffff000e3332e336f8e33332dbffffff000fffffffc03fffc00000ffff000000000000003fe33332db000000ffffc00000003fffffffffff0000fc003fc0003f00003fc0fcffffff
  | 2, 7 => 0xfffff000000fc00000000f300e3803c3cfc3880fc3ffce2fcf3fffff0000000003f003fff000000001c70000003c7400003c31d00000ce38fffffffffc0fc3c3ce2ffffff00003030e03080e03030c200c2c2fff03fff003fffffffffff00ff00fff00000000000ffc000ff000000
  | 2, 8 => 0xffffffffffffc0003fffff0000ffe38ffc3cfff88000000000000000e38ffffffff8bfffffffe2ffffff00000000000000003fffff0000ffe38ffc3cfff8bffc3fffe2fff3ffffffffffe336ffffffffffffffca00003300003600003fc0d8fcc8fcff8ffffcffffbffc3ffffeffffff
  | 2, 9 => 0x3ffc000000fc000000fcff00000fffff00003fffffc000fffffc0000000000003fffffffff000000ffffffffffffc0ffc000ff00ff000000000000003f003fff00ff00ff03f0000000003fffc03f0300000003f0003f0000c0ffc00003000300fff03fc0ffffc0003ffffffcfcff
  | 2, 10 => 0xe38ffffffc38bffffc3ce2fffff3e38ffc3cfc38bffc3c3ce2fff3f3000fc00000000000000000000000000fc3c303c74000000000ff0c0cffffffff00003fffffffff000000e3803c3cfc38bffffc3ce200f3f3ffffc000ffffff003fffffff00ffe38ffffffc3880fc3c3ce200f3f3
  | 2, 11 => 0xfffff00003f00000000ff0000ffffffc0ffff3ffffffffffffcfffc0fffc0ffff3f003fff00ff00ff000fc000ffc03f00003f00030003000fffff00003fffffff00ffff00e38ffffffc388000000000000000fc003fc0003f3f003ffffcfcfcfcfc0ffff2ffffffe33ffffffffeff
  | 2, 12 => 0xfffffffffc38bffffffffffffff3007fc00303c07f03c00301030000fffffffffffffffffffffffcfcfcffffffffffffffffffffffff00fffc000000003f00003fc0fc0000fc00000000ffffc0000000000000fffc0fffc0003f3f003fc0fcfffcfcfffffc3cfff8bffffffffffff3ff
  | 2, 13 => 0xe3803c3cfc38bffffffffffffffffff00000000000fc3c3ce2000000000fffffffc00000000000000000e38fffffff3effffff3efbfffffb000fc03f00003fffc00000030300fc00000000003f003ffffc00000000000000ffc000003fff000000ff03ffc03fffc0c000000000000000
  | 2, 14 => 0xfc0fffffffff3ffffffffcfffffffff03fc000003ffffffffffcfc00fff0000000003fffffffffffffffffffffffffc03ffffffffffffffffc00000000003fffffc0fc000000ffffffffffffc0fc3ffcfefcffffffffffffffffc000000000fcfc00
  | 2, 15 => 0xffffffffffffffffffffff00f3f3000ffc3c00003ffc000000fff300ffffffffffffff003ffffcfffcffffffffffffffc0003fc0fc000000000fc000ffc000003fc000fc00fc000fffffffffff003fff00fffffffc0fffc0ffff00003fc0fcfcfcfc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc04bfc0257f12257fc0fcfcfcfc82027c3c480009fc14146027f353ffffffffffffe492aaab939000ac924fffff48003fffd5546cffff53492fd554ffdb3f483fff00ff53fffd027e94fc3c1b6d7ffcfc6ffff3249e3332e336f8e33332dbe2cacafffdbfebb7ffe492aaab939000ac
  | 0, 1 => 0xfff92aab92a4ffffffffff48ac00000fd55448003f48155400ff5353d804bfc0255b12257fc06cfcfcfce3827c3cfc3889fc3c3ce227f3f3924b7ebf48003fffd5546c6fff53fff92aab92a4f6b7ffebff48ac00fc04bfc0257f00002a80909000acfff92aab92a4ffffffffff48ac00
  | 0, 2 => 0xfc002a80002412257fc0fc48ac00ffffffffffffedfebebff3b7f3ff6dbff776ffffe4822aab939000acfff92aab92a4ffffffffff48ac0041025414fc1809483c3c002753f3ffffffffffffe492aaab939000acc3027c3cfc1809fc3c3c6027f3f3a2827c3ce83089fc3434e227f3d3
  | 0, 3 => 0xfc04bfc0257f12257fc0fcd8acacfffdbfebb7fff6b7ffebffd8acacfffb7ebfdaa4eddabebf93275353ffffffffffffe492aaab939000acfc04bfc0257f12257fc0fcd8acacfff92aab92a4e492aaab93000000ffffffffffffffdabfff93ff53ff492fd554ffdb24002aab009000ac
  | 0, 4 => 0xb6dfffffeb36ffdab77693ff53db4929000092803f483fff00480000db6fffffffdb3fffffff6cffffffffffffffffffedfebebff3b7f3ff6dbff776ffffffeb3fffdbffdbffffffffffffffe492aaab939000ac0000000000001b6d55546c6fff530006d5546d5b1b6d55546cffffff
  | 0, 5 => 0xfc04bfc0257f12257fc0fcfcfcfcff86fffcfd7f9bfd7ffcfeffffff6dbb7636febcedea3ebfd327d3f392492aab00003fffd5546c48ac006db9222292a4ffeb3fffdb488800b6d92aab8224f6b7f762ff48ac000006d5546d5b0000000000b753ff1c7d83c303c77603c3c31dd80c0c
  | 0, 6 => 0x6db00000b7ffc0002aab930000ac6dbdb762b7ffe4822aab939000acb6d92aab8224fffff776ff48ac00fffdbfebb7fff6b7ffebfffcfcfc492fd554ffdb2d483ebf00b753ff0006d5546d5b0948001400b753ffffffffffffffffdabfff93ff53ffb6d02aab0024c0b7c000ff00ac00
  | 0, 7 => 0x924fffff48003fffd5546cffff53b6d02aab0024dbda9554936f5353fc026a94482412257fc0fc4baf03e3827c3cfc3889fc3c3ce227f3f392427cbd480009fcd4146427f7536db27434ffffc9e83ebfd327d3ffffffffffffffffdabfff93ff53ffb6dfffffeb36fffff776ffffffdb
  | 0, 8 => 0xa6927c3ceb36c9fc3636f327f3dbfffffffffffff6b7ffebfffcfcfcfe06fffc6d7f09fc3e94f0b7f3ffffffffffffffe492aaab939000acfc04bfc0257f12257fc0fcfcfcfc0006d5546d5b1b6d55546cd8acac4ad4956b255bd292bfc003fc50fcffffffffffffffffffffffffffff
  | 0, 9 => 0x492fd554ffdb3f483fff00ff53ff924fffff48002492800000900000492fd554ffdb2d483ebf00b753fffffb7ebffebce492aaab930000a0ffffffffffffffffffffffffffffdb6fffffffdb3fffffff6cd8acacfffb7ebffebcedfebebff327f3f3924fffff48003fffd5546cffff53
  | 0, 10 => 0x3fb403fda80edda803f0327535303fb403fda80edda803f03030303fffb7ebfdaa4edfebebff327f353ffffffffffffffffffffffffffff4929000092803f483fff004800004906d554fd5b09483ebc00b753ff92492aab255b3fffd5546c48acacfff92aab92a4ffffffffff48ac00
  | 0, 11 => 0xffffffffffffffffffffffffffffb6d6ffff6d7fc0b7c000ffb7ffff249fd5544824ff48155493ff5353000fd554eb123f48377600ff53dbfff92aab92a4e492aaab93275353924b7ebf48003fffd5546c6fff53db602aabb7db00b7eaab6c00acacd3425c9dfc18095cfc3c242777f3
  | 0, 12 => 0x61827434fc3889e83c3cc227d3f3ffffffffffffffffffffffd8acacffffffffffffffdabfff93ff53ff249ff776eb36ffeb3776dbffdbdbffffffffdaa4ffffffffffffff53b6dfffff4824ffffd554ffffff5392402aab000000b7c0006c00ac000000000000000000000000000000
  | 0, 13 => 0x92427ebf480009ffd4146c27ff53e3827c3cfc3889fc3c3ce227f3f34920000014c90000088900000024ffffffffffffffffffffffffffff25bf7336fbb6fdeb333fdbe3cbcb6dbf3332f3b6ffeb3fffdbeacaca0000000000001b6d55546c6fff53b6db7ebfea34fffff776ff6fffd3
  | 0, 14 => 0xfff92aab92a4ffffffffff48ac006dbfb772f7ffffeb3fffdbfedafeb49ebff2e336fae77772fffefedaf7d27ebffc3cc9fffc3cff27fff3fd2fffd4ffff3f6d7ffffcffffff48049540255b12003fc000fc50fc0002541448000948141400275353efb27c3cffffc9fc3ebff327f3ff
  | 0, 15 => 0xff802aa890249bfd7ffcfe48ac00fffdbfebb7ffe492aaab939000ac6db00000b6bcc0002aab930000a0b6d92aab8224fcf3b332db408800249ef776ef7ff8e33332dbf7dbff1c7d83c302847603c3c31dd80c00249e7336eb36f8e33332dbe3cbcbeba27c3cfffb89fc3ebfe227f3ff
  | 1, 0 => 0x249ef776ef7ff8e33332dbf7dbfffffdbfebb7fffffffffffffcfcfcfffffffffffffcf3bbbbdbf2caee924b7ebf48002dfe94146027f353fffffffffbb6ffffffffffffffdb6dbff776fffffdeb3fbfdbf7dbffb6df3bbbe336fffff776ffeaeecafffb7ebffebcffffffffff6ffff3
  | 1, 1 => 0x6c9eb772e77ffae33ff2dbfedafeb6dfffffeb36fcf3b332dbf2caca6db00000b7ffc0002aab930000acff827ebcfc3c9bfd7ffcfe6ffff36dbff776fffffce33bbbdbf2caeefe4fffff6d7f3fffffd4fcffffff9004bfc00000122555406cfcfc50e2027c3c6c3809fc3c14e027f3f3
  | 1, 2 => 0xe3827c3cfc3889fc3c3ce227f3f3000d814000003600014000d80000b6d02aab0024c0b7c000ff00ac0003fb403fda80edda803f030000006dbe3332f7fff8e33bbbdbe2caeefed4bfeb257fd2b7ffc0fffcfcfcb4002a80002400254000fc00ac009240088900000014c00024002400
  | 1, 3 => 0x492fd554ffdb3f483fff00ff53ff0000000000001b6d55546c6cfc50924fffff48003fffd5546cffff53924dbfeb00003fffd5546cfcfc50ffffffffffffe492aaab939000aca2827c3c482089fc1414e227f35382027c3c480009fc14146027f353fff02aabb7ffc0b7eaabff00acac
  | 1, 4 => 0xeba27c3cfcf989fc3cbde227f3f7b6df3bbbe336e492a22293800088b6dfffffeb36fffbb776dbffdbdb0079000302807603c1430d480c006dbff776ffffffeb3fffdbffdbff492fd554ffdb3f483fff00ff53fffff92aab92a4ffffffffff48ac00fffdbfebb7ffffffffffffd8acac
  | 1, 5 => 0xffffffffffffedfebebff3b7f3ffe3827c3cfc3889fc3c3ce227f3f3249e3332e336fbef7776ffefffdbe3827c3cd82089fc3c3ce227f353249e3332e336fbef7776ffeaeeca26df733feb36fdfbb336dbe3cbcb480fd5546d5b3f483fd400ff53fff3c27cbdfc3889fcfc3ce627f7f3
  | 1, 6 => 0x104d83c300003603c1400cd80c00fc04bfc0257f12257fc0fcfcfcfc249ef776ef7ffbef7776fffffffffc04bfc0257f1b6d7fd4fcffffff000000000000122555406c6cfc50fff92aab92a4ffffffffff48ac00a69fff7eeb36ffff3776fbfffbdb6dbff776ffffffef7fffffffffff
  | 1, 7 => 0xfed4bfeb257fd2b7ffc0fffcfcfc249822228224fbef7776ff48ac0003fb403fda80edda803f03030303924fffff48003fffd5546cffff531c4d83c301473603c3c01cd80c0c145d83c303067603c3421dd80c08e3827c3cfc3889d83c3c822753f36db00000b7ffc0002aab930000ac
  | 1, 8 => 0xe2827c3cec3889fc3c34e227f3f3b6de3bbbe336f8f7f332ffe2eecaff86fffcfd7f89fc3ebcf2b7f3ffdb6fffffda803fffffff6cffff53000000000000002540006c00ac00924fffff6d5b3fffd5546cffffffb6dfffffeb36fffff776ffffffdb6dbf7736ffbeffeb3fffdbefdbfb
  | 1, 9 => 0xb69efffeeb36fbff7776ffffffdbffffffffdaa4ffffffffffffff53fedfffffef7ffffffff6ffffffffb404bfc0213612257740fcfcfcd8b6dfffffeb36e492a222939000880006d5546d5b0000000000b753ff49025414fc181b483ffc006f53f3082d814003c3360003c300d8000c
  | 1, 10 => 0x6dbff776ffffffeb3fffdbfacaeeb6d02aab0024c0b7c000ff00ac00b6df7fbfeb36fffff776ffefffdb4920000014c9030c4ccd240d3535e3827c3cfc3889fc3c3ce227f3f3924008890000031cc444240d3511492fd554ffdb3f483fff00ff53ff6c9ff776ef7fffeb3ff6dbffdbff
  | 1, 11 => 0x6d55448000000000000b75353ffffffffffffffffffffffffffff249e3332e336f8e77332ffe2eeca9246dddd6d5b0014c00024b777ffebab7c3cfeb8adfc3ebfe227f3f30002401448000948001400030303b6dfffffeb36fffff776ffffffdb0006d5546d5b0000000000b753ff
  | 1, 12 => 0xefb27c3cffffc9fc3ebff327f3ff249e3332e336fbeb3776dbefdbdb924fffff48003fffd5546cffff53f7d27ebffc3cc9febc3cf327f3f3fff92aabb7ffffffffffff48acac6db0000092a4c0002aab93000000924fffff48003fffd5546cffff53e3b27c3cfeb8c9fc3c3fe327f3f3
  | 1, 13 => 0x924fffff48003fffd5546cffff53fff27ebfffffc9fffebfff27ffffef827c3cfd7f89fc3ebcf227f3fff7d27ebffc3cc9fffc3cff27fff3b6d6ffff6d7fc0b7c000ffb7ffff186d83c303c33603c3c30cd80c0cefb27c3cfebcc9fc3ebff327f3f3db60088914c90014c88924002424
  | 1, 14 => 0x6dbff776daa4ffeb3fffdbffdb53b6d92aab8224e492a22293000000492fd554ffdb3f483fff00d800ac6dbf3332f3b6fce33bbbdbe2caca6db25414ffffc9483ebf932753ffb6ddbfeba336fffff776fffcfcd8fffb7ebffebceddabebf932753f3249eb372e377f8e33332dbf2cace
  | 1, 15 => 0x249e3332e336f8e33332dbe2cacae7927c3cfc3cc9fc3c3cf327f3f3fe4dbfeb257f36b7ffc0fcfcfcfc0000000000000000000000275353924fffff48003fffd5546cffff53e3827c3cfc3889fd7c3cee27fff341025414fc1809483c3c002753f382027c3c6c1809fc14146027f3f3
  | 2, 0 => 0x6dbff776ffffffeb3fffdbffdbff1c7d83c303c77603c3c31dd80c0c01b000009280c000002b03000000e1027c14fc38096c3c3ce027f3f36db48140b7ffc0002aab939000ac036b403fda802dda803f00030303b6d02aab0024c092800093000000ffffffffffffffffffffffd8acac
  | 2, 1 => 0x924fffff48003fffd5546cffff530000000000001b6d55546c6fff536dbff776fffffee33ffbdbfedafefd2fffd4ffff3f6d7ffffcffffffff86fffcfd7f9bfd7ffcfeffffff924fffff49433fffd5546cffff5f492fd554ffdb3f483fff00ff53fffc04bfc0257f12257fc0fcfcfcfc
  | 2, 2 => 0x34dfb3f3e336fee3f372dffaceca924fffff480036b7d5406cfcfc509004bfc0255b122555406cfcfcfcfffb7ebffebcffffffffff6ffff3ffffffffffffffffffffffffffff249ff776eb36fce33332dbf2cacafc94bfc0257fd2257fc0fffcfcfcb6d02aab0024dbffd554ff6fff53
  | 2, 3 => 0x249ef776eb36f8e33332dbf7dbdbffffffffffffe492aaab939000ac9240088900000010800000000000b6d27ebf4824c9ffd414ff27ff53ffffffffffffe492aaab939303af4920000014c900000889000000240002401448000000000000030303249e3332e336fae77772ffeefeda
  | 2, 4 => 0x249000000024c000000093000000ffffffffffffe492aaab93b753ff0006d5546d5b00000000009000ac9240088900001b7dd5546c6fff53b6dfffffeb36fffff776ffffffdbfdbffff6ffffffef7ffffffffffffd06ffd4fd7f09483ebc90b753ffe3827c3cfc3889f83c3cc227d3f3
  | 2, 5 => 0xfff92aab92a4ffffffffff48ac00b6dfffffeb36edfeb636f3b7f3dbb6dfffffeb36f6b7f762fffcfcd8fff92aab92a4ffffffffff48ac00fc04bfc0257f12257fc0fcfcfcfcb6dfffffeb36fffff776ffd8ac88fffffffffffffffbbfffdbffdbff4906d554fd5b1b483ffc00ff53ff
  | 2, 6 => 0x481400143120141400cd80c0c0000000000000000000000000000492fd554ffdb3f6d7fff6cffffff249e3332e336f8e33332dbe7dbdbdb6fffffffdb3fffffff6cffffff249922228224ffeb3776db488800ffffffffdaa4ffffffffffffff53fc04bfc0257f12257fc0fcffffff
  | 2, 7 => 0x924fffff48002dfe941460b7f353eb86fd7cfd7b9bfc3ffce2fff3fffff92aab92a4ffdabfff934800000c30000003c7400002831100000ce386fd7cfd7b89fc3c3ce2b7f3ff20827434e83089e83434c227d3d3fff92aab92a4ffffffffff48ac00b6d02aab0024c0b7c000ff00ac00
  | 2, 8 => 0xffffffffffffe492aaab939000acebaffd7cfffba4902aab829000acfbeffffffffbbfffffffeeffffff0000000000000000000000000000ebaffd7cfffbbffc3fffe2fff3fffffffffffbb6ffffffffffffffdb6c04b740257f12213fc0d8fcd8fcffaffffcffffbffd7ffffeffffff
  | 2, 9 => 0x9206fffc48001bfd55546cffff53da4fffff6d5b3fffffd46cffffff0000000000001b6d55546c48ac00ffffffffffffe4b7eaabff90acac0000000000001b481554006f535303f9002b9280edda803f0300000002d0002b0000c092800003000000fdb4bfc0b7ffd2257febfffcfcfc
  | 2, 10 => 0xf3cffffffc38bffffd7ceefffff3e38ffd7cfc38bffc3d7ce2fff3f3000fd55448002400000000900000000481400143000000000090000cffffffffdaa4ffffffffffd8ac00f3cb7ebffc38bffffd7cee6ffff36dbfd554ffffff483fff93ff53fff3cffffffc38adfebc3ce2b7f3f3
  | 2, 11 => 0x924fffff48003fda955400ff5353fffffffffffffffffffffffffffffd2fffd4ffff3f483fff90ff53ff012b4014da802d48003f00030303db6fffffda803fffffff6cffff53f3cffffffc38a492a828829000a0fd2dbfc0b7ff3f6d7ffffcfcfcfcfdbffff6ffffffef7fffffffffff
  | 2, 12 => 0xfffffffffebcfffffffffffffff30079000302806402800301000000fffffffffffffffffffffffcfcfcffffffffffffffffffffffffffff6c000000257f00002a80900000ac00000000255b00000000000000acfc0fffd46d7f3f6d7fd4fcffffffffffffffffffffffffffffffffff
  | 2, 13 => 0xe3827c3cfc389bfd7d7cee6ffff3fff92aab92a4edfebebff300a000db6fffffffdb2492aaab009000acf7dfffffff3effffff7efffffffb024b403f48002dda801400030303fd292a8092a43f6d7ffffc48ac0049200000b7db00002aab000000ac03fb403fda80e492802b03000000
  | 2, 14 => 0x92492aab00002492800000000000ff6fffffffff3ffffffffcfffffffffdbfeb92a4fffffffffffcfc50fff92aab92a4ffffffffff6fff53fffffffffffffffffffffffffffffe492aab00243fffffd4fc48ac00fffffffffffffffffffffffffffffffffffffffff6b7ffebfffcfcfc
  | 2, 15 => 0xffffffffffffffffffffffffffff820ffd7c48003ffc155460fff353fffffffffffffffffffffffffffffffffffffffff6b7ffebffd8acac492fd554ffdb36003feb00fc50fc492fd554ffdb3f483fff00ff53fffd2fffd4ffff36257febfcfcfcfc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 112 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 112 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 383 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 383 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 383 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 383 then wireAt i else 0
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
  | 6 => 17
  | 7 => 356
  | 8 => 289
  | 9 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xcd7e540fca2017ae991f83307c27438e7a7fede97a11cc446986089d5d6c929a58351cc944dfdc1d3ce114f3351a2db433354f042c4b05752a790497175fd78d0750ceff
  | 7, 0 => 0x1acd78dd1abab8251a7d1fc81a4307a91931313f190d62d618fa936918780cfb1874ded0181c0ca317c643f817115e6916d54357166030cc165ad6cc160187df157da31b152e3375149189b6146759381455064213db80c41399e5af137d159a13525e1412e3be4f12373fbc12344f22120d0f3e1184775f107118590fd0eae90ea00bde0dcbec5d0d69f8b30cd142340ca660d80c51f0e90ac65b250a91bd830a61ec200a5779500975d7d208ff05a5076ca8b5076b1da6072b8fbc06931115067b72fa062a64c905f4b6be056c0a580536ccb8051aee4604bc783904b784ae02af43b602a5da070285c8da00ddacaa00d8554d0074a1c2006f4674002483ea
  | 7, 1 => 0x39023eba3878e26b377d3bda37235dc3370cfcf836ee023836a54b323652973f35d2ac5934fe19b334ee810e3347206532dee4323233e70f31a30c9730e893b330be633530b1fb2c3065364c30166e862fab20bf2f9746aa2eecde952e8bd2fe2e51cea52e2d98992d4018832d3c4e342cdd6e902b03cfe629d8b8d129529a612931c02928a985ec28727a44283e1289278b7ca526cf67d325c8bcd825ba81a224dbb8c024d1ae5b23977c0c238c1e28234eb8fc2303c0fb22ee679722853e742277646121d7fe3c21aab8b8218d87cb21811b9d208cfc251f111cbb1e1e5e521d5ce7251d1043301cbc460c1caf01861cadccc41c1b4f211bbca6341ad7126d
  | 7, 2 => 0x5a5d21cb5a3f1ea55a25d20559fde2ca5991b0c857b36da457896fd05756bf3655cf124055be50ef5540c7ae549851f05443b3ae5442c4755432c211540b8bee53877f1852f5349d529eb81251f84f4f517586c7512a4ed84fbbe0534d5727714cdeec904cafc42b4b4b224f4ab3b23d4a1cc89e4a128cd649880388493db08448e36a4a4803ee5846ec3db9462bf69345d30e8d45cebaee452fd3f844b67073449786b1446036eb444e344d4434ab204361a93f414c2a24412e2e314128b858403878c83fd7371e3f61959f3ed3e4373e0c274e3d7fd1de3c58ab683c1464d73c01a6cb3b8dcaae3b801cbc3a6dfa2b39fd1359399a680e398866643927368d
  | 7, 3 => 0x8031dae57f16c98d7d9d1b4f7ca5710b7c8e66227c6316e47c049b887a94adbc78af36c1789757187664c19b75a999bc7567283f741e3007741abbac73fad5ba73f21ba573ed845973b93c3b73a2ad4571b5487e71258e106f4ed3d16e295eb96df22b9e6d25bd346d0f56f16bfb4b7e6bc734426b72a6146ac05b686a9dabb869fc764668c920746889e073680d38bc67bc2ba967ba188f675ce0b8669d7bca6689ded7663dce8565cee4de65a0717363e0daa3632f3cb562ccf2c461b8fef3608021b66073d7435fc444005ef28c9d5ec9c80b5ea905645ddd122b5dd98a345d81b6995d448e255d2738d75c8581a55c7829765c19f3645bc1c96e5b2601d1
  | 7, 4 => 0xc627700cc61e73d1c5f95e5cc403ad38c3f6374ac3b5201bc21db6f2c1275bc5c03691f8bd0f724abce877c6ba286b0cb89f86c5b89c9b0fb89a4bd5b3e0c6e7b398956eb2b73e45b1e2c690b01f7f16aef18a41adc0bf04acc838f7aafa63baaa7b3ef3a964a337a84c7657a76b286fa5131d6fa454e127a2d4b0bba1af4b509e57715f9d693aad9d1992669b69b2ca9ab5ef7f9a3a2cdd9971b2cb993fbe53993a630596cc2a1996908a2093e0da41928f37499254013c919a97cf9117501e9085ce4d8f212ce38deb1aab8d31ab898bd8affb8a89fb078a6c67b38a4cadd0896d434e877ae39883e2b033837e504a8303c5de82a18ab2829bc4ac812d36fe
  | 7, 5 => 0xfacdb0a8f7b43823f21d9faef174372bf0efa983eefdf988ee5ea42fe56d3d5be3d9d697e3d1af63e37b7936e293de15e243d4c0e20e9720e0f8803fe0a2eb0ade0c226bdda7b50cdb8828b0d899d53fd7b762f6d74b9fccd621e117d4467142d3984e2ad2239776d168923ccf5d67b2cf1008b0ce143b7dcb7a328fc9e741a6c952a32ec8024131c68f7498c639282c
  | 8, 0 => 0x1b5837d81b23c1681afe2ed51aea0a4d1ab270b818f6971718d249fc1795e897165c07191526407d13f182571398ef50133beb4813172ba71306919e127e0843121250461203cd3d11f56dd811aa665d113370610fd78a7a0f597a970f3ad1d20f0eb80d0e0815b50d82bce40ce9471e0c96cc030c773f860c0d30c80bfe0a830adca4e30abeb7b10ab35a530a944c7d0a7b81a90a6e173a0a4627ff0a2c1565089092cb0833f08107db97c807d6e69c06f85203069910f8068a022605dedabf053879fc04d9263804c06354048b09aa0449746d030b9f2e02b2e7c0029f3d0302364b0c01dbcf08012c9525011ae94c00e490f200e34df100ddf2a30028e6e6
  | 8, 1 => 0x3cd658e83b833cf43b7a38d33b6203c23ac240543a93fdb639b58883378e462f375cae67367490733665029135a63ddb357b370535758c3a353ad8eb351f28e73517af45340a2dc33281b02f3242a89b321af59831cd2cc230290db42efd20052efb36e42ee480802dc2dfc42d85324f2c15bd4a2b7606152adb030f2a709c1529c14690298a64c9294fefd22946da27292cd5a028f77bf627b71d742770017726e82b012651bd622629e4ba25c7729b254a64ef247c3e7f2406283b23d66c01237cdf7523511c7e22e9472922cbe4a522a83ace224ab5592192b39b209f67771f6c42e51e1e5e521dedaf2f1cb620801c726da01c4f9d401bfa5e071b7a5e6c
  | 8, 2 => 0x659bd6d4658d4dec650d018564551b28640b0b2163e0daa3632cf89861cbcfb85faa0f485f0070025ec4e5225d2251fb5c99a7b05bc117205b642e405a9e160e5843cc14583fe4dd57fe302e57b36da45709eed657071c3855802c5953af9a6d5288adbf5146eedb4fb656414f47666b4f3dc68f4f23b3f54ddd2f934d1f0d0a4d0926484c197ce34b8bd0864b1a6c94498803884982a83a490f85aa48f2133348729a8747aa86504732c7a14719203d460f732745c4a49d455186bb44bce07c429c681a4231548841a5e6104127055140fbaa51404f1c0b404bf1993ff68f7c3f96d4a93f236fb03f22939f3ef803273e95daab3d79f0be3d421e443ceb4816
  | 8, 3 => 0xb1209a82acd12ef0ac905a35ac0707d9a87d0737a85be6eea8249728a4219285a381d7eaa1f939249f7083209ea809f79d9b0b2d98a02c33988a940b95a5e40292b76c1d922391349117501e90bdf752904481bd8f532f108e8a72468ad60a1f891d8b73878f7c00878bfb7785096e75848e7339847d64f584515c6282af41db80f8674380bf2f297e22d36f7d7af2fe7c35fc257b2665c67b0410d47a73dcc579eed83c789c2ad676f5200b769239d875835276757c98e975799391749a91207265fc2771ed8a3971df6540709f29e06ff842d26fefbffa6fc605806f18262b6c21c35c6a9ca6ba687be4eb686b79bd67c383356718f764668492776673a3f3
  | 8, 4 => 0xfdcbb131f4c26ffbf3481209f0c94cbff02010b5e9c11186e7b46f4be5e6e061e4c3df4fe2699555e1daa23be052c65fdd4e61d9da3e4308d8a178c2d5a17579d2239776cd8669b3cd087d4bccf611f9ccc2315bccaea0ebcb0bf4d2caea6e3dc7b2b977c401c7bcc31a71ffc28895cfc1a17268bc493651b8d96746b873dd03b5f3d32a
  | 9, 0 => 0xfbb07c3fcd087d4bbe137c31b2f317faa11191f49222e7706aa6156163e0daa35c4f4d0e5c19f364586cdc5d3f2081f13dd5d1c1343d60ba15d5932113753dcd
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x1d44145030100000a8080000005404000000228201d441450301e828a2a180f4145150c0400002a02000000000002000000000080000450402888c0aa60314611153010010048900e1150544c07088a22a6038445115301
  | 7, 0 => 0x1c401008000000000000000000000000000000000004a08200006008804000000000800344d02010003207100800d1048804000000000000534d4201003088a90080000304410002c81c40200244122010002c051008000e200804000001c202006108d201000b2a8100800c03408040000000002005400a201000a205100800003044100000000008000000000100228011008000a20080400031004020003806201
  | 7, 1 => 0x200012054804008a02c402000009410400000000000000a058804000000000000000000010002c289008000002840400000000080021484201000320510080012018804000001c208000440620100000000018000205880400001822080000000001001b0011008011835480400000000000045115201000000b08080016038804000001c20800000000010002c0710080145150804000002c2080000000001
  | 7, 2 => 0x1a26810080000038410004a80c4020000000001002306a9008000000000400c41aa402000000a10400024401008000030441000031004020045115201000006808200019028804000000c208000015010000000070820000000001000000000020000081104000000000080151028804000c8144020000000004000000000080098054804000000c20800534d42010022a0110080012038804008081c4020003806201
  | 7, 3 => 0x708200019038804006c00440200000000000001c601008009520080400a82a24020045416201001aa03100800000000100000024202000000610400000000020018c244804000c814402000001210400024051008001903880400000142080000000004000000000080000250410000000000200000000010000000000800950388040000000006000000000400000000000000030441000000000080003880201
  | 7, 4 => 0x5082000800488040000128208000640a2010000000000001181548040000000000000008110400014601008000a008804006a9004020006514201002b0289008000000000400001802020000012104001300a9008014d350804008a22a402000000e10400302281008000000000400c212240200000061040028a601008014d038804000002c20800044122010000048080800000000040003024402006540e201
  | 7, 5 => 0x2c6010080012354804000b0044020003802201002280310080000038404002880c4020000000004003006890080012300804000001c2080063091201000328a1008000600880400000000000002880201000000000200158028804004a92840200038062010032005100800d9028804000000000000600d5201000244a90080000038410000701440200460d52010000000000800c0340804000000000200000c1104
  | 7, 6 => 0x2405100800c932080400000000020045080201000000000080119038804000caa04020002880201002b02890080000250410000000000200000000000000000000800002504040000000002000000000000320469008000e20080400000000020015402201000000000000000058410000501c40200610d520100000000000010503880400000000020051454201002b02890080000000004000002c2080020094201
  | 7, 7 => 0x200000000010006c022402006045420100024051008008005880400071804020000006104000240110080055058804000901c402000640e2010022a0310080000204410000011a202000000000000000090820000034041000001a02080003816201000000508200000000004002ca2840200344d02010000000000000000000100000000002000000000400000000000000000001000c41aa4020000000001
  | 7, 8 => 0x4000500c4020000000000000246010080000000004000318040200028022010000c011008000025041000c222a4020000000000000000000000012058804000002c2020000012101000000000080184354804000000000000344022010000000002000003404100000000002000640e201001220110080000058410008a90040200000000000030228100800190388040000000008000580a201
  | 7, 9 => 0xaa401008000004841000c21aa40200000000030000000000800002044100007004402000440a20100000000008000000000400001a020800534c0201000000000080000048404000b01c40200000000040000c011008000e018804000000000800000000040010a42100800c932080400a4980402004145020100000000020014515080400000000080003802201000000000000000000000000501c4020000094104
  | 7, 10 => 0x8000000000000ca8244020000000001000000b0820000000000400ac12240200460d520100308649008005945080400a6814402000651420100032051008000005841000c222a40200001141000029a6a10080016048804000000000200360112010012a0510080000000010000900c4020036002201000000000000000028410000c8144020000081104000000000000000000004000000c20800314c4201
  | 7, 11 => 0x2302a9008000a038804002ca284020000000000
  | 8, 0 => 0xa88808000032040400000242020000000004000000708080000058404000001c202000008510100000000020000000001000000000000000000004000002a8808000003840400000142020000000000000000000080000000010000000c202000000610100000000020000032040400001aa202000001110100000000020000003840400000a02020000012104000000000080000000004000000c20200000d0101
  | 8, 1 => 0x1822020000000001000006208080000054404000001c20200000000040000000000000000000100000004202000011510100000400808000001840400001002020000095101000008a080800000000000000000008000000a10100000000020000004440400001002020000000001000000708080000000000000000c202000000610100000488808000005840400000000080000012104
  | 8, 2 => 0x708080000000004000000000000000000000000009080800000484040000000008000001610100000420808000034041000000142020000011101000000908080000304410000000c2020000000004000000000200000340404000001420200000c91010000000000000000084040000100202000000a1040000009080800000000100000000000000008410100000408820000005840400001a82020000002101
  | 8, 3 => 0x2000000000100000000000000008110100000408808000001840400000000020000000004000000000080000000004000002c20800000951010000005080800000000040000000002000001610100000090808000005840400001002020000000004000000708080000000004000000000000000000040000048880800001444040000000008000000000400000000020000032440400001aa2020000012101
  | 8, 4 => 0x104404000000c20200000811040000000000800000184040000100202000008110400000090808000035440400000000080000006104000002a8808000031440400000000000000000001000006008080000200404000000000800000000040000000000000000384040000000008000000000000000280808000000001000001a8202000000000100000000000000000000400000142020000051101
  | 8, 5 => 0x4808080000008404000002c20800000000040000000002000000000040000004202000005410100000620808000004840400001a22020000000004000006808080000000010000000c20200000c11040000007082000000484040000100202000000e101000008a0808000000840400001a2202000000e1010000003082000000384040000190202000000a1040000007080800002144040000000002000000a104
  | 8, 6 => 0x70820000003840400000822020000000004000000000200000200404000000c202000000000000000070808000005841000000242080000000004000000000080000000000000000c2080000000004000000708080000000000000018020200000000040000009080800000000100000000008000005510100000480808000030040400000000020000000000000006488080000450404000000c2020000000001
  | 8, 7 => 0x80000000000000000c2020000002101000000b0820000030040400000042020000006104000004088080000018410000002420200000000040000005080800000484040000000000000000000400000050820000025040400000242020000002101000000b08080000054404000010220800000000040000062880800004544040000000008000000000000000280808000000000400000000020000080101
  | 8, 8 => 0x400808000000001000000042020000012101000000308080000454404000000000800000c11040000007082000000084040000024202000000000400000030808000000000400000000080000000004000004a8808000000840400000000020000080101000000000000000450404000000000000000000040000007080800001044040000000008000000e10100000000000000000001000000000000000006101
  | 8, 9 => 0x4
  | 9, 0 => 0x20000000001000000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000400000000008000000001000000000020000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_123 roots_123 7 s ws hint
  | 1 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 2 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 3 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 4 => checkCutEntry dom_125 roots_125 8 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 41 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_127 == dom_127) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 4 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 0 = true)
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
private theorem z6_80 : ∀ i, 80 ≤ i → i < 87 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 80 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 87 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80)))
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
private theorem z7_544 : ∀ i, 544 ≤ i → i < 550 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 544 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 550 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 (range_split z7_240 z7_256))))) (range_split (range_split (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320)) (range_split (range_split z7_336 z7_352) (range_split z7_368 (range_split z7_384 z7_400)))) (range_split (range_split (range_split z7_416 z7_432) (range_split z7_448 z7_464)) (range_split (range_split z7_480 z7_496) (range_split z7_512 (range_split z7_528 z7_544))))))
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
private theorem z8_336 : ∀ i, 336 ≤ i → i < 350 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 14 336 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 350 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 (range_split z8_96 z8_112)) (range_split z8_128 (range_split z8_144 z8_160)))) (range_split (range_split (range_split z8_176 z8_192) (range_split z8_208 (range_split z8_224 z8_240))) (range_split (range_split z8_256 (range_split z8_272 z8_288)) (range_split z8_304 (range_split z8_320 z8_336)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 24 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 8 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 24 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 7 → Bool) : Bool := (340282360185307843097802488115875545088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [6, 2]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [5, 10]⟩, ⟨.or, [5, 2]⟩, ⟨.and, [6, 12]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [3, 15]⟩, ⟨.or, [11, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_102463__k11_aux

theorem PEqualNP.Outside.V_meta_102463__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282360185307843097802488115875545088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282360185307843097802488115875545088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_102463__k11_aux.upper, PEqualNP.Outside.V_meta_102463__k11_aux.lower⟩
