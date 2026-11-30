import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_105534__k11_aux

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
def goal_122 : Nat := 0xffffffffcc000000ff00000000000000ffffffffcc000000ff00000000000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfffffffff0f00000ff00000000000000fffffffff0f00000ff00000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xfcf08080fcf080808000000080000000fcf08080fcf080808000000080000000
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffffffcf00000ff00000000000000fffffffffcf00000ff00000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffffcf08080ff00000080000000fffffffffcf08080ff00000080000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_122
def pairsG : List (Nat × Nat) := [(24, 56), (26, 58), (26, 90), (32, 96), (34, 98), (40, 56), (40, 104), (42, 58), (42, 106), (48, 56), (48, 112), (50, 58), (50, 114), (64, 96), (66, 98), (72, 104), (74, 90), (74, 106), (80, 112), (82, 90), (82, 114), (88, 90), (88, 120)]
def r1sG : List Nat := [24, 26, 26, 32, 34, 40, 40, 42, 42, 48, 48, 50, 50, 64, 66, 72, 74, 74, 80, 82, 82, 88, 88]
def r2sG : List Nat := [56, 58, 90, 96, 98, 56, 104, 58, 106, 56, 112, 58, 114, 96, 98, 104, 90, 106, 112, 90, 114, 90, 120]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [81544691202144, 46292404953144]
def xsM : List Nat := roots_122.map (· &&& dom_122)
def goalM : Nat := goal_122 &&& dom_122
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x272b0508
  | 5, 0 => 0x53eefe43
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x28280000282800002828000028280005000500050005000500050005000500a0a0a0a000000000a0a0a0a0000000140000001400000014000000140000020202020202020202020202020202025050505050505050000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x3b085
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
  | 0, 0 => 0x3e0f03e381e7003ff180001cdaccb7fe000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3e8f53eb8be7adfff7a42a9ddaccb7ff55c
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

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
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
def pairsG : List (Nat × Nat) := [(20, 84), (24, 56), (28, 60), (28, 92), (32, 96), (36, 100), (40, 56), (40, 104), (44, 60), (44, 108), (48, 56), (48, 112), (52, 60), (52, 116), (64, 96), (68, 84), (68, 100), (72, 104), (76, 92), (76, 108), (80, 84), (80, 112), (88, 92), (88, 120)]
def r1sG : List Nat := [20, 24, 28, 28, 32, 36, 40, 40, 44, 44, 48, 48, 52, 52, 64, 68, 68, 72, 76, 76, 80, 80, 88, 88]
def r2sG : List Nat := [84, 56, 60, 92, 96, 100, 56, 104, 60, 108, 56, 112, 60, 116, 96, 84, 100, 104, 92, 108, 84, 112, 92, 120]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [83752337553504, 48500051304504, 83683884687444]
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
  | 0, 0 => 0x3ff0f03c0fce03ce0db32dffc000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xab7ff6f4bd4fce17ce5db32dffeab9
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

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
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

namespace S_95
def pairsG : List (Nat × Nat) := [(7, 71), (15, 31), (15, 79), (20, 84), (21, 85), (22, 86), (23, 31), (23, 87), (26, 90), (27, 31), (27, 91), (28, 92), (29, 31), (29, 93), (30, 31), (30, 94), (67, 71), (68, 84), (69, 71), (69, 85), (70, 71), (70, 86), (74, 90), (75, 79), (75, 91), (76, 92), (77, 79), (77, 93), (78, 79), (78, 94), (80, 84), (81, 85), (82, 86), (82, 90), (83, 87), (83, 91), (88, 90), (88, 92), (89, 91), (89, 93)]
def r1sG : List Nat := [7, 15, 15, 20, 21, 22, 23, 23, 26, 27, 27, 28, 29, 29, 30, 30, 67, 68, 69, 69, 70, 70, 74, 75, 75, 76, 77, 77, 78, 78, 80, 81, 82, 82, 83, 83, 88, 88, 89, 89]
def r2sG : List Nat := [71, 31, 79, 84, 85, 86, 31, 87, 90, 31, 91, 92, 31, 93, 31, 94, 71, 84, 71, 85, 71, 86, 90, 79, 91, 92, 79, 93, 79, 94, 84, 85, 86, 90, 87, 91, 90, 92, 91, 93]
def mpG : Nat := 0xffffffffff
def pool6G : List Nat := [91358704392788, 85891009693524, 84727308440647, 91591441794900, 84986016977991, 98179953939546]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 5 => 1
  | 6 => 7
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xc250c22
  | 6, 0 => 0xfe90c564dc0183aa83d52acc77d83d70755dd7702045feb61e6d6962
  | 7, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000f0f0f0fcccccccc00000000ccccccccaaaaaaaa00000000aaaaaaaaffff000000000000ffff0000f0f0f0f000000000f0f0f0f0cc00cc0000000000cc00cc00888888880000000088888888ffffffff0000000000000000
  | 0, 1 => 0x3333333300000000333333330000000000000000ffffffffff00000000000000ff00000000ff00ff0000000000ff00ffff00ff0000000000ff00ff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0x4835c064836506b4836564a36506436590648657064362506
  | 7, 0, 0 => 0x4836506
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 96 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc1c107000f31f1c7e7cc8d8d36d7ffc000fff8003e3ef8ff0031c0c7060c018106c7ffffff0000
  | 0, 1 => 0xf0ce0e3818000000fffff00000ff000fc03f00f9f03fc0ff06
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5a014005005f35f5d7e7cc9d9d76d7ffeb6afffaa5febffaff5a35c0d7464c159556c7ffffffadbd
  | 0, 1 => 0xa0ca0a28180000005242fa2b40ff4205c03f00b9fa3fc0ff46
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 40 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 40 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_95 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_95 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_95 == dom_95) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_95 goalM u ys) : RunD dom_95 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_95 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z6 : ∀ i, 0 ≤ i → i < 7 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 0 = true)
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
  scr dom_95 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_95 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_95 roots_95 goal_95 8 := by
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

theorem low_95 : Lower dom_95 roots_95 goal_95 8 := S_95.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(20, 84), (22, 86), (24, 56), (26, 58), (26, 90), (28, 60), (28, 92), (30, 62), (30, 94), (32, 96), (34, 98), (36, 100), (38, 102), (40, 56), (40, 104), (42, 58), (42, 106), (44, 60), (44, 108), (46, 62), (46, 110), (48, 56), (48, 112), (50, 58), (50, 114), (52, 60), (52, 116), (54, 62), (54, 118), (64, 96), (66, 98), (68, 84), (68, 100), (70, 86), (70, 102), (72, 104), (74, 90), (74, 106), (76, 92), (76, 108), (78, 94), (78, 110), (80, 84), (80, 112), (82, 86), (82, 90), (82, 114), (88, 90), (88, 92), (88, 120)]
def r1sG : List Nat := [20, 22, 24, 26, 26, 28, 28, 30, 30, 32, 34, 36, 38, 40, 40, 42, 42, 44, 44, 46, 46, 48, 48, 50, 50, 52, 52, 54, 54, 64, 66, 68, 68, 70, 70, 72, 74, 74, 76, 76, 78, 78, 80, 80, 82, 82, 82, 88, 88, 88]
def r2sG : List Nat := [84, 86, 56, 58, 90, 60, 92, 62, 94, 96, 98, 100, 102, 56, 104, 58, 106, 60, 108, 62, 110, 56, 112, 58, 114, 60, 116, 62, 118, 96, 98, 84, 100, 86, 102, 104, 90, 106, 92, 108, 94, 110, 84, 112, 86, 90, 114, 90, 92, 120]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [85959984298080, 59503858573368, 90289713985626, 96955905892408, 83752371239520, 81544756352096, 85891531432020]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 1
  | 6 => 7
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x7c9c242
  | 6, 0 => 0xfb022fceef1d8f74ade52d5477c76deb74fd9582606222844900c2cb
  | 7, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaaaaaaaab54015401540154015401540154015402222222222222222222222222222222255555555000000005555555500000000aaaa0000aaaa0000aaaa0000aaaa000154015401100110015401540110011002828282828282828282828282828282855555555555555550000000000000000
  | 0, 1 => 0x2a802a802a802a802a802a802a802a80005555000055550000555500005555aaaaaaaa88888888aaaaaaaa8888888800000001555555540000000155555556a8000002a8000002a8000002a80000055555555505050505555555550505050
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0x4315d064615c06b4361063615a06439150684365067436156
  | 7, 0, 0 => 0x4361506
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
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
  | 0, 0 => 0x7fffffff83f8001fe1fc1ccd96666566800001ffffe00ff0007f8007fc0330001fe19800f1e7878678fffffe0000000
  | 0, 1 => 0x1f01fff80780c03ffe01ffe001ccd97ffffe6bffffe00001ffe0000000007f003c79fffffe3
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2aaa82b3a3f80abfe1fc3ccd96666566a4aad7ffffeacff54a7faa87fea3b80abfe1bc45f1e7878678ffffff5555f53
  | 0, 1 => 0x1701fd500780c02ad60155e00beefdfffffef9b55280000153e85402aaa87f35fefffffffef
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 1
  | 6 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xa757f69b
  | 6, 0 => 0xd37497c9c9dcc0d1b75da4bba2731a4e989b570183f0f7ea47cb63083134806914e06d24
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x184100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x1a665
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 1 => checkCutEntry dom_124 roots_124 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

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
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 7 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 0 = true)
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
def pairsG : List (Nat × Nat) := [(7, 71), (15, 31), (15, 79), (20, 84), (21, 85), (22, 86), (23, 31), (23, 87), (24, 56), (25, 57), (26, 58), (26, 90), (27, 31), (27, 59), (27, 91), (28, 60), (28, 92), (29, 31), (29, 61), (29, 93), (30, 31), (30, 62), (30, 94), (32, 96), (33, 97), (34, 98), (35, 99), (36, 100), (37, 101), (38, 102), (39, 103), (40, 56), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 56), (48, 112), (49, 57), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (52, 60), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (64, 96), (65, 97), (66, 98), (67, 71), (67, 99), (68, 84), (68, 100), (69, 71), (69, 85), (69, 101), (70, 71), (70, 86), (70, 102), (72, 104), (73, 105), (74, 90), (74, 106), (75, 79), (75, 91), (75, 107), (76, 92), (76, 108), (77, 79), (77, 93), (77, 109), (78, 79), (78, 94), (78, 110), (80, 84), (80, 112), (81, 85), (81, 113), (82, 86), (82, 90), (82, 114), (83, 87), (83, 91), (83, 115), (88, 90), (88, 92), (88, 120), (89, 91), (89, 93), (89, 121)]
def r1sG : List Nat := [7, 15, 15, 20, 21, 22, 23, 23, 24, 25, 26, 26, 27, 27, 27, 28, 28, 29, 29, 29, 30, 30, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 64, 65, 66, 67, 67, 68, 68, 69, 69, 69, 70, 70, 70, 72, 73, 74, 74, 75, 75, 75, 76, 76, 77, 77, 77, 78, 78, 78, 80, 80, 81, 81, 82, 82, 82, 83, 83, 83, 88, 88, 88, 89, 89, 89]
def r2sG : List Nat := [71, 31, 79, 84, 85, 86, 31, 87, 56, 57, 58, 90, 31, 59, 91, 60, 92, 31, 61, 93, 31, 62, 94, 96, 97, 98, 99, 100, 101, 102, 103, 56, 104, 57, 105, 58, 106, 59, 107, 60, 108, 61, 109, 62, 110, 63, 111, 56, 112, 57, 113, 58, 114, 59, 115, 60, 116, 61, 117, 62, 118, 63, 119, 96, 97, 98, 71, 99, 84, 100, 71, 85, 101, 71, 86, 102, 104, 105, 90, 106, 79, 91, 107, 92, 108, 79, 93, 109, 79, 94, 110, 84, 112, 85, 113, 86, 90, 114, 87, 91, 115, 90, 92, 120, 91, 93, 121]
def mpG : Nat := 0x7ffffffffffffffffffffffffff
def pool6G : List Nat := [85964275799111, 29924435583032, 32003300414495, 32088998570040, 29924435579935, 85964275800647, 98179953939546, 91384474196564, 96955856019768, 91376355663962, 98094156505144, 84856160925792, 97973795509338, 59503875416376, 76094394481248, 29889991958584, 84865757493352, 97972987581530, 85891548275028, 97981543963192, 32089098707000, 32003097842719, 91591441794912, 29889974853688]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 1
  | 5 => 9
  | 6 => 196
  | 7 => 1307
  | 8 => 837
  | 9 => 50
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x8252cc3b
  | 5, 0 => 0xc4c3cf5ec4aa74227dabc4955a7ac78c491a98ed41f7c48628a95e4f1606e3c601fb11c6
  | 6, 0 => 0x5a84da6e5a56ee935a50880e5a22d7b25a20aa35591270ca5774f6bf517fe7f55016a4144fc08e324f77209e4ce7c78c4a722e71481c5d27480f9dc2480c93dd4422744241af5ba54149f1784118978c3dd02c443daf0b163d0ba5de3b5d79373ab1e57937cf0c973701c37134722c9b340ed70b324a02a82f9a6f3f2e344c0827feca57279412a92753a827259541ba22b822781fc407ce1b0c19351adf46721a90d5fc19be66e2188d9ff3177d525a1760e2c2172306f716f2dc5116e0b8ec16c1700a1553285d1476ceed1392437d11496e820f7a6dde0c04c1040bfc75700ab5dcc1078d835405467e1b04ff16db03eb20ac02c804d9010185fd005d736a
  | 6, 1 => 0xab90a10ea87b7224a7b42fdca73c0c18a5050fb3a48381f9a0f35fa5a03c5d079f99205e9e57dedd9d0b94359c44a614984c1bd19832420a97ec637e9784add5977e745297387d57968d29289511b55393a5e634928e005d91bcabd68ed6a7a98ec7f8698cf978fa8cdf4d178c88c9908c14a7be8b3a1f9889c7999089422a2988ba1412873cb01087242ec28519331584cf7e6a840586cc817311e67f54d1e87c0ea33f7906935b78d42ba9789afcba76bb5922736a73ad7236e4a3701c89ad6f54b3406e418c3f6d4d492d6cdcaaf96c4f95166b8dde2869aea2026656fdac6476afec632b27906274112c61f71ba25fdbc88a5f0bc4395d92e6ac5d5d4f48
  | 6, 2 => 0xfbae5de2fa451e10f80e2ce7f6b169a7f5d78a13f52de24af45489a7f4146649f3b5db85f1a06d5ef1802e07f0b0f64aee162806edfee4a9ed0d822ae8dffbfae8857db3e704dad0e6b45d14e5fb4132e4061119e34db345de242b59dc7fed51dbd89dc3da89fec7d80b8585d5dd5e82d4d10defd45a1a2ed39d8cf9d229d03ad12d4ba0d009a7f7cec4ab29ccc02295cc479dbccb36d258cab14746c9439cb4c8bad7b2c383600bc266e489c16fc4a6c11ed75abfd86ed2bfbe557abb48a983bb431585babf10c6baba114ab9ca7f72b96108cfb839e7b0b76b3982b4ec3902b4cb7c40b35b0179b3113b94b1c02771afe830eaaf516600adf4fb33ad561d3f
  | 6, 3 => 0xff8d8d43fd0ef31efc607739fc48e837
  | 7, 0 => 0xb27aa5a0b1cf3e20aef4fad0adefb450ac3c2f00a899ff40a6cb8d80a61ec200a35e04f0a16b86a0a15f3e709f56c9e09c352630959526e09451ef70908571508ff05a508b20ca8089a90f10891d3ec0858b50d0846faa1081f7bf40802870e07c502a8078d8fef072f7f9a072b8fbc06eb86ba06ea8bbd06e6a5af06c00467069ee059067ddc8706702c4b061fa530061b55f70609641005d95f5205cd0c79059a1c97053431580502542e04e506f904c8ed3704c274a2049e4094045ad5920453a71603b4ae7b03ab2eb5037b898703652a7202ff5ee202f6ee5302d6b59702af43b6029be8b6021f21580217f6ea0209e45301c0a2e701bf5ad500e34541
  | 7, 1 => 0x19a4fbc219a3b7971960133a194dd8bf19011df918e4ea4e18b6bc6618b177761874ded0185335d2184137a0182d10ee1813dd1217f369151795aadd1776e90c176dceee17643bc316f4d725166030cc165ad6cc15f327ca15e7beba15c96317154ba2b4153fddbe146ac20b1443a93313db80c413cca60e1385109f1335302c13208772125b67c512373fbc1217d2181209bffe1206bda911dd249b11dcad8f11af082f119c0cd8116af141111164b51101aadf10ffcc9c10fe772e10d0e7411090d493107ee1450fdcf1730fa5401f0f1efc4f0e68cf550e18e35e0e150fb00e02eb100dcd9cad0d65691d0d3044cc0d1cb5990d1898a10c5d4fda0bda7539
  | 7, 2 => 0x26df6f2a26c41248267a268c266ebc60265d7657259602d125771f2b24f5ea6824c6e285249ed5922457c97323daaaca23b65b90238fa2e9231151c22304fb0d22fe1ce922d29187227764612203a0be21fc1be72192358f2177fe5e20d44a1520b904b82086e9f0205b4efb203127332014f6c61ff503dc1f0aba111e8a09ba1e78be8a1e54eed61e15127d1d74b63d1d18c2e81d04ddf91cf51ab41cd19f961cbc460c1caf01861c98c68b1c1b4f211c0c404f1bf30c731be5404a1be0f1111bd7173a1bbca6341b637a221b5f839e1b5765041b56186d1b436b241b2429571ae869901ae3db291ae187861abab8251aba81ea1a95aa831a8af6b419f69888
  | 7, 3 => 0x347ab70e34646c673441319e343c0d4d33abf1fe33a0c5fd338ca3333352c396334882123315346132d8423c32b82aad328181fc327dfa053245056c3204fa4d31d1db6931b8a78d3164e7e83154b121311bb3873109063e30ea050630e893b330c187483096061d3029bc5c2fa77c282f4f3ae72f3605002ee22eff2ea2529b2e2d98992dcef4e22d8fa4172d6d37de2d0b30972cd3970b2cc663a72cb0f75e2c89e7172c0bc31d2b895bc02b57f9062b40d7532b2ee6b12b1e33142ae907422a6b02b42a5c92ff2a23f4e029c92c4f28e7344628d519c92891e9e2287bff5628453d97279c0d67278b7ca52772f3992763609f275bfc032755dd07274327e3
  | 7, 4 => 0x4128b85840e77b5b406732c9404389863f8ec7693f66c3a93f5a3a443f1eecde3f0ca2f23f0028873ec585cf3ea6761b3e9ab4e33e5784fc3e43a00d3e358df33df1af803dc54e1d3d889c443d6d90453d2edc593cd24bcf3cc63f523cc33cfd3cabcc2d3c766e513c763adf3c338dad3c1464d73bdd40a63b997b553b8dcaae3b8ab2743b8014423b71b4d33af7f12a3ae77a163a8a57803a64419f3a12801f39c9e25339566fbc390d6cb538e40d9c38cb147138b4604b386169bc38153caa37ffac0337c08119373c43c5371bbcba36b8760236ae2358367e9fd23621d65035e429ae35d9d3b035d31eca35541c58352c5bc134ceb49e34b1ebf2349c32e3
  | 7, 5 => 0x4f594f494f475a144f1479844ee0a3f94e50438c4e04f6154deb8f024deb255e4dd8066a4d4ed7674cdeec904cb89b3b4cb0d6d94cafc42b4c5cf5284c574a4d4c44d5cc4c0ef5b44bcddd2b4bbfcb114ba9c4c84b96cca04b0072974ad913654abd17144aa28d594a77870c4a50ca2948fb6fdc48d96bda485aadf0484b38dc48471d16483e998a481ce815481a5d4d47fa249147608f3a472c79c2470a627b46b64bf346a7880d467018b64640145346189aea46168c2a45cf858c45a7772f4598f8e7455f45b6446036eb44390ab243fcd50743bbf7bb436df6ca434e2aa44344ee5a43207535428bfec14286ca78424ae69e42482ee841774a69413f7441
  | 7, 6 => 0x5af9d14a5af582115ae63bb05adb56825a659f515a3f1ea55a25d20559e7324659a76ea1599be48f599b44fb5994d05459571cb4593c8cc258c271c258bb8305582e95fb5801f3c357e9e98357c7afeb57c60876577b60b0575895045710b56957105f8756cf2e8f56b5173b569d4a9c56650c99563011c7560b190655e5f96d55db901b55d15a34558beff5556ef3b35542dcad54ff352254c5c3a15490727553e2c52953b74a9a5359c2aa53387eaa5336fdd752e892b352dc176d528bda6c5288d81752351872522f72ed51ea0e2251d60f3151390d625091884c508fed59507963dd505c8c79502950cc50163bdf50145d9c4f9b58fd4f9ad1f84f6d14b6
  | 7, 7 => 0x69157ae76903158268fe19c468f20d4768c8a28a67f50e0767cdcc3e677f8e6c673f4c2866fc8cd36672b20866028f3c65f834e665d8a34865a3f96a6546d6d4653b971b64e4a61b645d12ab6401096263da6966630f399962edcbef62d1bbfe62b8b0a9629bc29f627e365562551a036236c44d622ef63a620cfb8261f799d661e3510b61dfb50661c4ca09614187b860fa863460da198d60b4ef9f60b0a06660ae44c5607aee0f606f4e12602d75d85fe8db155fc39fa05fbd65735f57bf115f0410315e7a70745e3190c55e248cf35e21f32a5e1f4b115e0501665dfd2e695d9bce225d8126cb5d448e255d2a089a5c6f7e7f5c09abb45beec3b25bc1c96e
  | 7, 8 => 0x75d8b59375cef48f75ae762f75ad674975a0e3a9756ed074754e146e7536d6c275220ce47480cfe8747e9d50744c28c07431295d7429f334736600f473528da17318b35072dac8d272cc7d5d725d13127199e6aa716dfdb3715f0c5470e66c6970b1481870abd6ca709007b3708c04e0705255ab703d20ac702138a7701d973e6fc74e8e6fb1d58c6f81f2e56f0d31046edfc3786edb41df6ec677196eae43416e93a4626d95e93e6d8d4b056cfe8d256cf2dada6ce4a5b76c9e0db56c8ffb9b6c8e4d4f6c895a616c3955c36c11d7556b93c19d6b7f01cc6b7413c26b4ae2e26b47c2456b12ba756af45aa56ac05b686ab70fe66a9942516a5d6d8d6a556853
  | 7, 9 => 0x81df1af981ab1ba08159c9f08119be0181141d2980980f6f807220478021e1647f6643967f61f45d7f570ff07f1603c37f0d5c5f7f01dd537ec7e80d7ea358697e991f327e3f99827e1641fe7e0913087e01dd267d89fc987d58310d7d4a1ef37d475ee27d1f84c27cff4c067cfc958b7c69a8ba7c09507f7bf58cb67be6b32d7bc7bc8f7b9c8d817b92d5907b6994847b4e4f277b4e07a07b3c80897b0c71ee7af61b537ab762d07a9af9cf79f31e18795538f87911f3f078d5104f78ce81dc78975718785591a878183167776d562d77353d237713c9a176f60c5376f2570576b79a6b76a18abe768856e2768628ac767c4a6576547652761b003275eb62dc
  | 7, 10 => 0x8d5841f38d4523778d44168d8d40570f8d32f1478d1c1ad58ce575f98cd964bb8c7cc56f8c6ed1b08c41e57f8bbf66068b8c1a448b7186288b4ec28a8b2d17828b10407b8aaf606e8a9f34e18a4515948a36db31898c180c897c40698951777288dc4f8288db1f0e8896af0c8858d341884a06e7883da61f883a1e28880cee8687ef607b87bd0df287bc1b07875bae168754db4c873df43686e9adc286c2390086a4b7d68698f625867f203585d9911b85ad787d84e4168c84a25f638496e31e845e76be84514fa8842f35f483b3d1098395fa12836a643883631c42836042e58327345183134f6283053d4882f8317e82be7317828287ca82649a208211b842
  | 7, 11 => 0x991a769d9886f9ef98840e31987a64f9984822e49811da3697be88cd97bb0c79979656a2975b89c19758876c974c7aef97332a1496ec295d96e4dc7b96c9855e968962f2966adc71965f42d8965daa89963086bf962dd88495ffada995faf2c595e0fb97957ed42b95738f3a9537cc9694e3145094cd206b94b35c5a949cb6d393dbdd1893da54a193d1fa3b934564309329b4689305119f92ec62f192cbdb9a926503fb91eef7d391bb27d091a06b6c91945fd9916844c6913362cd912ca47d9113a2ba90c20f4b9079741d907799548ff2cada8fee5acd8f7be49c8f4736618ec54b3f8eb62a0d8e7adc4b8e56dac58e2367cb8e112fb38dcebdaf8d5e7dd9
  | 7, 12 => 0xa6b9f95aa699e0a7a69833a6a5df2d46a5bae45ca5577d20a544fc09a5037e37a4d55030a476667ba474ba55a4711767a450281ba443ff5ca3d3bf86a3b43106a38b0130a31ddd0da2d4b0bba2836283a1ff49c0a1d88848a1d49452a1c4a359a17cfcbda17419bfa153eff1a1237ddaa08d7b9ca01d4044a018f10ba01590729ff356169fe06cda9f7e5b969f73db939ef5815a9eecf1c19ee672889ed39f909ed2da6d9e88e1079e4535ad9e2688a59e18a1319e0341399dede79d9dbfc3e49db3b2ca9d80c7c49d1992669ca0039b9c1426b59c00885b9bada4e99bab27c59b0985389a3e72399a16eac299ffa31e99f3d26399a96ef6999572f6993a6305
  | 7, 13 => 0xb096b845b09456f8b0040d53afdf39f1afddf874afbaf1aeafa095e0af7c2f46af5c0aa0af36190aaf311aadaf30a67baf2ac814aec80526ae322b3fae1cc239adf88a58ade2d942adcb1738adc1bc9cadc0bf04adbefb81adbe34a5ad3a037dad121609ad0898b4acf33ba9acc4bd5cac9d4b7eac82173dac5c4aceac5bd2c7ac131e25abf6a317aba3318faba21d90aba17a17ab983b43ab915a7fab74cbc3ab443c5aab392a54aafc1242aa858678aa5056b2aa1d5a1caa0b4670a9f54c86a9be5ca7a999d69aa9979555a966df96a95088d8a92d13a9a92cf8e1a90c9d16a8dbced6a8472532a818ec37a8069e47a7a34756a74de5aaa7361ce3a710465b
  | 7, 14 => 0xbf198673bf16cc31bec49acdbea16afebe642babbdcc3961bda6d551bd67066dbd166e26bcb8b0f6bc7dd573bc53f60abb83c426bb3418a8bace1b3bbab69fccba7e2584ba4cdd92ba2102eeba0d184db9509c4ab94cd0e8b9375b9fb8c36772b8adcae5b89a4bd5b88b3d03b84bc6d0b846c6edb82e4e91b7a1f54db78e6097b780820cb754e947b739b4d9b72c1aa2b6a0808bb63c00ebb5f18713b5e996d6b5e07078b5b8f130b5a4d64fb57b861fb5663557b55bb435b5582c3eb4ac0da2b41d8dc3b4098ec8b2df2d80b2b65ccfb299d111b27856c8b27258d5b25f9167b25cfa5ab2115aa0b20a6775b1e2dbb3b1d7143db1ce3c7ab1af93efb09778ca
  | 7, 15 => 0xcd12cf75cce34eafcc478247cbedf5bbcbaf31f0cb80df74cb761153cb56767fcb37e1d1cb214f4fcb1f7bcccae30c34ca8794b4ca3cf40bca078586c945605bc8df6f7dc8bc9a67c8a1028ac8863ca7c83d4718c81f2730c7d6f5bac78493fdc7560acdc71ad989c66d6c3bc61fa058c5ff39a1c5fd51b4c5c6048cc59b4121c58749a2c56630fac5469705c5464492c4e94653c45e17b7c4198dc8c3eaac78c3e25d53c38757b6c3246cf4c31dbbbfc2f96f19c2f55353c2d18c7bc28f84f6c285137dc27ba007c27469e5c244f79fc1ef4465c1ae50e5c18604b2c16f202fc1275bc5c1065cbbc0b38eddc047c27ebfdddbd3bfdc2143bf83f7c1bf40bc43
  | 7, 16 => 0xd6751751d654ba97d633f60ad600bbaed600ba5dd5f297e5d57f5945d5723b89d56132d8d52267b9d511be73d4e71ac7d4d97a80d46da0e1d46a395dd42cda16d4279a42d4149cced40d082cd3c5372bd3a9dd76d39c51fed3984e2ad2f06e18d2d081b0d2c617f7d29e6d04d28a48fcd275bea4d2218c4dd202a09cd1d3190cd1a91410d1a23c66d17678aed14c61b5d14ba1afd130158dd126340dd120e6c4d11194d4d10e4e51d0f9b3c2d0f8e240d0cfb8d0d094f522d07f9071d07db22ed0563805d0457926d02fd559d02833bad008803ecfe1c4c2cf007eb0cefcf6b9ceaf8706ce860bb7ce2d735acdd8c93ecdd53e1bcd96c8f0cd679067cd37f8cb
  | 7, 17 => 0xdf7e4a35df565032dee69a17deb3187cdeafbc18de92ec96de889fa3de842ec3de5dd1ffde02e232dda7b50cdd749ccbdd53bd86dd4c2fc8dd455094dd191330dd18b4c9dd17d239dcc2863adc9f5b07dc8abbcedc730046dc3e8f5edc3b4458dc3a1f75dc33cd8bdc185a64dbef145fdbbbd8b2dbb49797db8b9fa6db6325dcdb5ed6a3db57c61adb2d59dedb2135bedaa84752da7d8061da706628da05f54ed9ec8cf9d9c529f5d99397fcd9653f2fd9521e35d95125ffd92b7bc2d8fdc39bd8f9e9eed8efed87d8c49050d8c02ba6d8ab8c6dd860e58bd7f2c462d7afbafdd79fc674d7989f31d74b9fccd739dc77d6ecf6dfd6cf9d79d6b70195d68ad725
  | 7, 18 => 0xefc10a88ef189e53ee9f484bee6744aaee187179edb5ee6dedb1d2a7edaa811fed8889f2ed853575ed755617ecda214aecb0f16ceca9b022ec953893ec649995ec26a709ec1a5c24ec1a55b1ebf182b8ebc656c8eb8d1f50eaf3ab7dea58daf6ea4dbb54ea4cc358e9d6bf0ce9d2a346e99abfefe9739715e95de944e892bc86e8314373e7ed8c62e776ca17e73c13c8e641f7dae5dd8716e5d3c32de5abbc3ae575d4bfe4d7559fe4d3fea7e4802607e4687303e44e0aebe3fe676ce3ac5001e358905ce33c102be3006fe2e2a5312be23d0160e23cc773e2326e0de2279065e13de105e10476d7e0f8803fe0c2e06ae098282be0277a65e01c9ac7dfa703da
  | 7, 19 => 0xf97bbcf7f9494da8f93ef24ef8e4b3acf8d869e2f8744e11f8652d4af8534844f8333437f8029c7af7aedcd5f79fce03f78595cbf780c77cf77d9447f75ce064f75b0221f6be1b59f6316362f62f1631f617cac1f5fc8564f5a78aebf53c2b1cf523689cf4e3d6c4f4d3bca8f4c404daf496d472f494a606f47a0e00f47418e3f47355f1f3d3abcaf3c09ea2f3a0b23af38df48bf38b7a51f3643e79f342bbfbf33ec79ef2cf0fadf2840f3ff264f621f25056e8f2467e6df21c923ff2127e9af1e1c55ef1c54afff1a46b17f19ff405f14fc0fbf1368d1ff0b3f493f0999919f0980234f086ebd0f0771b39f06eead0f05a6807f043c8f6f008d9a9efd58197
  | 7, 20 => 0xffcb5020ff797c13ff15095eff0cacfbfedb5971fed634b2fe204b9ffe189a75fdd56a8efdd433f4fd9c6aa0fd5aec58fccf5712fc6db308fc09642efb9fd784fb5e3d05fb4c1dc1fb3c0fc5fb3a3182faa06856fa88a085fa7ade33fa6d2ca9fa0eb0fff9deadd5f99d1572
  | 8, 0 => 0x18f6971718d249fc1827512417beeb92179e92531783eafc15ecdf7b15c9f8f4155b231b1526407d14e4c63814a557e013e066d313e03d4013b9b299139e092c13741cbf136e7e0313172ba712859ef0127e0843120d0f3e12034bf411f2fca411afeca811aa665d11a74fbc1134d98b10cf47f7100ddd37100673930fd78a7a0ebf39420c5d09e50c51f0e90c3965cf0bfe0a830a944c7d0a7c280e0a7b81a90a79ceff0a6e173a0a1fa6d609de22d1091c800907a4118e072f7f9a072b442106a7e25c06313f63052a6dd70430c5bf03a207df0335e21d030b9f2e02c61e3b029f3d0302794b7801dbcf080163536b011ae94c0067243900274461001a2430
  | 8, 1 => 0x2a4383fa2a23fcd82a134ad9299e18fb292cd5a028e43b1e28d33cda28c93b4a285ea28a27fb74ab27b71d742770017726e769e826516308263c19f42629e4ba2617efd525eb3ab625cf8ed225050bbd24c6e285248ae7172472386924582c8423d66c0123c8f7f1237cdf7522e5603922643afd224ab55921d1e5fa216a7a5e213adaef211ed87820d53b2f20d44a15209f677720413c611fdf7d941f62a8161f5f298b1f598dcd1f233dd11e4a28f41dc4a91f1da0ad9c1d6cc1251d6b14241d29cf891cf51ab41c8ec7671c4397801bfa5e071b7a5e6c1afe2ed51ab0bdc01a8e34071a8a871e1a69146e19cec22119adf713194af0fa191da05119056fde
  | 8, 2 => 0x3ab9038339c157c73958a0f338b59803379bce513799a41a37839df33758d8c136703f89366502913621d650360b263135d682b2352c5bc1351f4ba5351f28e734a6bbf3348ca9593415ef49340a2dc333fa8a6f33c660013380ffa7335439d73271372f326090e2321af59831e4c1ee31caa44b316461b03158e5f73157935130ef0df930bd704130ba657c2fa0f73f2f2788eb2efa42272eeb9d9e2ee480802ecb0af82e8161812e5e87332e5ad0f42e4ff8b42de250752dc2dfc42d9c2f0a2d8fa4172d85324f2d137bb42d0125432cb507312c07c3d52c05ae5b2be60a062b7606152b6edaf12b61d0852b1fd4852adb030f2ad6a3842a92cbe42a7f57d2
  | 8, 3 => 0x4ef8d9b44ee79c974d8b8bdc4d2c78994c976bcf4c5c6bea4c3413564c197ce34beff0934b53c2cf4b4f885c4a3e124249f9435049e3d24e4982a83a48812873485d335648262bfc47aeab8247aa86504747e7a84729fcca4719203d46a7880d467d24f3462e36a1460f7327454ab35b451b37f9451304ac44a1f9124464ac9d4424224d43ce3f7143b590c34328eb01423aaae84210a9cf41bedf38416b83fa41579f7d4129e34b40bb7374404bf199403b100f3fa2db913f6bf1183f3c68383ea9d6383e8e344a3e70b6583d6ce5633d421e443d0801793ceb48163c82caf53c5548163c47a3c83c1a0eb13bef7fd43b20111c3ae77a163acd677c3ac24054
  | 8, 4 => 0x5ed814615ec4e5225e7a70745e76f40d5e46c38d5e10b92b5dfdfb1f5df314645d2578a05d220a4f5d17cb925cf92bd15cc31b125c09abb45be9bf4c5b104e755abc8ed05ab1743c5aa50f235aa362225a85d80d5a659f515a3189ca5a2ad2705a10bfd65998ce0d58afec955843cc14583a9aa157f54dac57d4acff57897d1857273c3756dcfc7456d70d6f56cab36256bc14ea5627727b55b5695755b0691a555817c954e22ead54b439e8546fb41b54645100544945c953af9a6d536d36bc52f4ce4052d9dbb352c74340529792315288adbf5287781551e8ca485193eedc5148bef54ff417044fd860234fb656414f47666b4f3dc68f4f2eb7bd4f23b3f5
  | 8, 5 => 0x739aba4d737e3fee736600f4733d97b772f0848b72b08f16723112c2712eded3709007b3702538916f08a1796efb5b9c6def1a866ddf9bf86ddf391b6d0443e06ce1db266ccba2d86c9c95426c6fb5386c3fb0cc6c2af9786c0355d96be59fe46bd100ab6ba28d866aad1ab56a971b2969a020e9698745fb68cac957689a8b93687693c667faecc967c38335679d2e7c66b03c9966a00faf66849277661c891c65c297b665a9e55465a3f96a65a071736589e6d0657e3cb165386bc5650d018564f452d764981988640b0b2163c0dad36341849a6256236e6252acaa623d59bb61c4ca0961ba2ea661aab76f60de9ed76068b1075fe8db155fdbcaf95f9c88fb
  | 8, 6 => 0x82bdd06b82912c538269d1828245fc6c81a96b4a81825f1681609163815e91d780f8674380bf2f2980761e008059a2527ee8f9c37eb1fcf27e66cd0b7e439ce07e3282a17e29b6107e29734e7dd906fd7dbe67387c5b23ec7be224367be06ce07b71e4607b6994847b560a617b4f81ea7b34b1e67b0410d47a915ed17a72d5957a4fcabb7a4a86af79eed83c79eac4a479e8677d796de2c7789c2ad6781bbe88775fe21d771805597703944876f5200b76ccd572768099a47665f6b47656ba3b763302ef7610422375ae762f75a3384475846a72757993917546e97a7506df3b74a65cec744b2fc67433b9e77432ac4a73f2d57473effae773d6544573c806ee
  | 8, 7 => 0x95f6170295a94f0e9575775e94ba15be93ef512a93808039936e5d7d92e0a5cc92b76c1d926d21cf925f47ca92251e76916cbbed913ca0a890f3b9b090bb5efa904481bd9016997d8f7e85b78ea617348d8d8c8c8d3fc2168cf9d90f8cf5db518cbb457b8ca131358c2c63ac8bfe1f158bf9ac1f8bd5dd3d8b46ae338af104c38abc432d8a80765f8a59084f8a31c0758a2e6d01896c6154896abc1d891d8b73890870db88f3d1a288d9bf08887fc3178836d17687d44ae6878f7c00873e4523873abcfc86b0ee8f869920c38679d8ee863e8dca85e9baae85a5fba685618e77855fe1768529b7e684a4eb0984554d618418d0d18379858d8338b34d83197923
  | 8, 8 => 0xa9dcb0daa9c4022ca9a9ef92a9167427a8fc6209a8b166afa8836763a87d0737a7a52599a7a34756a7325707a69ea38aa6762c30a5e1048ba5979a20a54897d8a50c4a0fa4c18116a4bc5e18a46d1040a408e3d7a3d3bf86a3bc95ada34e479da2dc573ea2856c09a230c1eda22ad984a1798e48a12d1aaea1227608a0cdf1f5a01ea3699fe86e8d9fdffdca9fabd1cf9f7083209ee876949e7fde839ddc40279d99e6009d5b548d9d4346a79cacdeca9c8471599c702a6a9b2729919ac5a49b9a6fb1559a24df759a1f04419a1ae87b99f3538199e605dd999d40fd9917c93398a02c339856c76d980b978697ac1cb997a08bf0973ed5bb971b78fa96bfd52d
  | 8, 9 => 0xbf05185fbe91cc00be3cff8dbdadf2e6bd678d02bd29a123bceb6dddbc61b383bbec2fc5bb73ec4ebaf6b536bad1e529bac7e909ba9d028bba7e2584ba6412eaba5dd02cba193071ba0fad65b9a197a3b95728e1b94a71c2b91eec95b917cd8fb91526ddb8a6039ab7f3667ab777c4cfb7304f88b6e81122b6cc9902b6b87180b5ae34cbb54ee1f2b428e0a8b398956eb359fd8cb3491b5db2eae545b2de2e72b2c3d893b288bb04b2846bcbb1b9b89cb1b07a29b12b8a76afe6373aaf54f230af262ccdaec42586ae97cbcaadeac070ada8e087ac857047ac6a2aeaac0707d9aba938e9aba80171aba72f48ab8343f3aaab0016aa913bfaaa3c91deaa2928b5
  | 8, 10 => 0xd54d50f2d53e2f9dd513ef94d4f91132d4e71ac7d4d908add4950c5cd4289873d4029aa7d35e22d2d3261dd9d303e22ad2f20251d2ef3c3dd2e7ae7fd18f0176d170931fd0a58c92cfe6e6c3cf7e006acf2a06eacf1e1ca8ce791111ce077de0cd75390ecd3d5fe9ccb1442ecc5e2bf6cb9ed109cb61fcc4cb56f0a8caada87dcaa8a944ca6f605dca247a61c9ebfcccc9819739c93813c2c88e04d1c8755623c85c2247c7bf2e41c7ac80f8c749d4ecc6b13515c5abd254c4fea445c4d96a24c4c3a943c4724e40c35c2706c31a71ffc2e1d632c267a10bc25b793ec249bed2c2054b3fc1e4520dc1c7c6d9c1905420c1162fb5c0b1d38bc0277fcec01f313f
  | 8, 11 => 0xe9b0e5b2e98d012ee955a311e945017fe92f5526e92c52d1e90c618ae7b46f4be7a23e5ee7919837e6ede709e646e807e5b3348ae548998ee5439b84e5427ecae4ee52bee4c69a9de48b24f7e3e7eb29e3db6be9e39c45fae3006fe2e28d7487e27ec387e2699555e24d3f82e1b418c1e11b01c6e0ad28e6e06c94e1e02ff8c6dffc3c88dff6d8e6df7e4a35df632782df333469deea97d0ded08536dec9a6b6ddcd7784dd836026dd2676c2dcdb46dbdcae7700dc730046db9cc1d4db22e5a3db1011a3dadfddefda3bba91da117184d980a4dad92f797bd909a4cbd8bf007fd8a058a1d86244efd76b586dd7575791d744e4e4d6324223d5a17579d56ac50d
  | 8, 12 => 0xfe9888c1fe27bbcafe1aa226fe02d276fdcbb131fdae81a5fd95197efcfd74c7fcd07d12fc566e63fc53be82fc481500fbdf11d5fbd7cab9fbb7c077fba678c4fb8c9ad2fb6d6566faea3f8cfa3b72c5fa15893bf9305a69f921b10ff80e543ff7e6fda7f7705476f65a6128f617cac1f5fca222f5e2e823f5d284e5f5a78aebf52ca743f50052a3f4ea3e47f4ae1d67f4a87c20f49d0e79f43ab31cf2d80fa1f2cdd8a2f2355aabf16dda4df1551f9cf0fa02bdf0ca0198f0c94cbff09436ceefd70c9eefa22a00ef8f5aa1ef56e089ef463ff4ee9ef714ee5c5056ee48f08aee43f5cfee40ed3bed529dd5ed4cb68cec02065ceb9a0147eb6e52dfeb693e5b
  | 8, 13 => 0xffa1947eff958801ff8781e4ff42f187fea82cdd
  | 9, 0 => 0xfbb07c3ffb97cd91f4ea3e47f1b3c92fdec9a6b6ddcd7784dac79d07d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2be137c31b777c4cfb398956eac905a35abfe9dd5aa83b7faaa179779a11191f4904481bd8cbb457b867a875885e9baae7be7163e6aa615616992b6f763e0daa35c4f4d0e51755fe34d8b8bdc4328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf12402a92cbe4227957f712859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfffffffff0f0f0f0fffffffff0f0f0f0ffffffff88888888ffffffff88888888ffff0000fcfc0000ffff0000fcfc0000ff00ff00ff00ff00ff00ff00ff00ff00fffffffff0f08080ffffffff80808080ff000000ff000000ff000000ff000000ccccccccccccccccccccccccccccccccffffffffffffffff0000000000000000
  | 0, 1 => 0xffffffff00000000ffffffff00000000f0f08080f0f080808080808080808080fffffffffcfcfcfc0000000000000000fffffffff0f0a0a0ffffffffa0a0a0a0ffff0000ffff0000ffff0000ffff0000ffffffffccccccccffffffffccccccccffffffffa0a0a0a0ffffffffa0a0a0a0f0f00000f0f00000f0f00000f0f00000
  | 0, 2 => 0xff00ff00aa00aa00ff00ff00aa00aa00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0cc88cc88cc88cc88cc88cc88cc88cc88ffffaaaaf0f0a0a0aaaaaaaaa0a0a0a0ffffffffcccc8888ffffffff88888888ff00ff00fc00fc00ff00ff00fc00fc00000000000f0f0f0f000000000f0f0f0fffffffff8c8c8c8cffffffff8c8c8c8c
  | 0, 3 => 0xcccc8888cccc88888888888888888888ffff0000f0f00000ffff0000f0f00000fffffffffffff0f00000000000000000cc33cc33cc33cc33cc33cc33cc33cc33aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00ff00ff00ff00ff00ff00ff00ff00ff
  | 0, 4 => 0xfff00000fff00000fff00000fff00000f000f000f000f000f000f000f000f000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a000000000ffffffff00000000ffffffffffffffff00000000ff00ff0000000000cc00cc00cc00cc00cc00cc00cc00cc0088888888888888888888888888888888
  | 0, 5 => 0xf0f0f0f0f0f0f0f00000000000000000000fffff000fffff00ffffff00ffffffff000000cc000000ff000000cc0000000000000000000000fffffffffffffffff0f0a0a0f0f0a0a0a0a0a0a0a0a0a0a0ccc0c0c0ccc0c0c0ccc0c0c0ccc0c0c0ffff0000aaaa0000ffff0000aaaa0000ffffffffffffaaaa0000000000000000
  | 0, 6 => 0xcccc0000cccc0000cccc0000cccc0000ffff0000cccc0000ffff0000cccc0000f0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0ff00ff00cc00cc00ff00ff00cc00cc00f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0fffffffff0f0f0f0ff00ff00f000f000ff00ff00ff00ff00000000000000000000000000333333330000000033333333
  | 0, 7 => 0xccccccccccccc0c0ccccccccccccc0c08c8c8c8c8c8c8c8c8888888888888888ffffffffffffffffffff0000ffff0000ffff0000ffff00000000000000000000ffff0000ffff0000ff000000ff000000f0f0f0f0f0f0f0f0f000f000f000f000cc00cc00cc00cc00ff00ff00ff00ff0000ff00ff33ff33ff00ff00ff33ff33ff
  | 0, 8 => 0xf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0ffffffffcccccccc0000000000000000ff00ff00ee00ee00ff00ff00ee00ee00cccccccc88888888cccccccc88888888ff00ffffcc00ccccff00ffffcc00ccccffff0000ffff00000000ffff0000ffffccccccccccccccccccccccccc0c0c0c0fffffffff0f0f0f00000000000000000
  | 0, 9 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c000ff00ff00ff00ffff00ff00ff00ff00ffff8888ffff88888888888888888888fffffffffcfcfcfcfffffffffcfcfcfcaaaaaaaa88888888aaaaaaaa88888888fffff0f0ccccc0c0fffff0f0ccccc0c00000ffff0000ffff0000ffff0000ffff33333333333333333333333333333333
  | 0, 10 => 0xcccccccccccccccc8888888888888888aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a08c888c888c888c888c888c888c888c88f00ff00ff00ff00ff00ff00ff00ff00ffff00000fff00000ff000000ff000000ffff0000ffff0000ffff0000f0f00000ccccc0c0ccccc0c0ccccc0c0ccccc0c0fcfc0000fcfc0000fcfc0000fcfc0000
  | 0, 11 => 0xffffffffaaaaaaaa0000000000000000aaaa8888aaaa8888aaaa8888aaaa8888fff0fff0ccc0ccc0ff00ff00cc00cc00ffffffffccccccccf0f0f0f0c0c0c0c0aa88aa88aa88aa88aa88aa88aa88aa88afafafaf8c8c8c8cafafafaf8c8c8c8cf0f0f000f0f0f000f0f0f000f0f0f000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0
  | 0, 12 => 0xffff0000fff00000ff000000ff000000ccccccccccccccccc0c0c0c0c0c0c0c0ffffffffffffcccc0000000000000000ffffffff00000000ffff000000000000cccccccccccccccccccc0000cccc0000cccc3333cccc3333cccc3333cccc3333cc000000cc000000cc000000cc000000ffff0000ffff0000ffff0000aaaa0000
  | 0, 13 => 0xffffffffffff0000ffffffff00000000ffffffffccccccccffff0000cccc0000f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0f0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f0f0f0f0f00000f0f0f0f0f0f00000ccccccccc0c0c0c0ccccccccc0c0c0c0cccccccccc88cc88cccccccccc88cc88
  | 0, 14 => 0xfffffffff0f0f0f0ccccccccc0c0c0c0cccccccccccccccc0000000000000000ccc0ccc0ccc0ccc0cc00cc00cc00cc00ffffffffaaaaaaaaffff0000aaaa0000aaaaaaaaaaaa8888aaaaaaaaaaaa8888ff00f000ff00f000ff00f000ff00f00073737373737373737373737373737373ffffccccf0f0c0c0ffffccccf0f0c0c0
  | 0, 15 => 0xaaaaaaaaaa88aa88aaaaaaaaaa88aa88fffffffff0f00000fffffffff0f00000cc888888cc8888888888888888888888ffffffffc0c0c0c0ffffffffc0c0c0c0fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfccccccccccccccccc3333333333333333c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3ffffffffaaaaaaaaffffffffaaaaaaaa
  | 1, 0 => 0x888888888c8c8c8c888888888c8c8c8cf0f0f0f0f0f0f0f0f0f00000f0f00000ffccffccaa88aa88ffccffccaa88aa88ff00ff00f000f000ff00ff00f000f000fffffffffff0fff00000000000000000000000005f5f5f5f000000005f5f5f5fffffaaaacccc8888aaaaaaaa88888888ff00ff00ff00ff0000ff00ff00ff00ff
  | 1, 1 => 0xaaaaaaaaaaaaaaaaaaaa0000aaaa000000ffffff00ffffff00ffffff00ffffffff0000ffff0000ffff0000ffff0000ffcccc8888cccc8888cccc8888cccc8888f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0ff00cc00ff00cc00ff00cc00ff00cc00f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f00ffff0000ffff0000ffff0000ffff00
  | 1, 2 => 0xfffffffffffffffff0f0f0f0f0f0f0f0fffffffff0f0f0f0ffff0000f0f00000ffff0000ffff0000ffff0000cccc0000000000007777777700000000777777770000ffff0000ffffffff0000ffff0000ff00ff00cc000000ff00ff00cc0000008c8c88888c8c88888c8c88888c8c8888ff00ff00ff00ff00ff00ff00f000f000
  | 1, 3 => 0xafafafafafafafafafafafafafafafafcccccccccccccccccc00cc00cc00cc00ffffcc00ffffcc00ffffcc00ffffcc000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0affffffffffffffffff00ff00ff00ff00ffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000fff0fff0fff0fff0ff00ff00ff00ff00
  | 1, 4 => 0xffffffff00000000ffffffff0000ffff44444444444444444444444444444444ffffffffcc00cc00ffffffffcc00cc00fff0fff0fff0fff0fff0fff0fff0fff033333333333333332222222222222222afaaafaaafaaafaaafaaafaaafaaafaaaaaaaaaabbbbbbbbaaaaaaaabbbbbbbbff00ff00ff000000ff00ff00ff000000
  | 1, 5 => 0x8888aaaa8888aaaa8888aaaa8888aaaaaa888888aa888888aa888888aa888888bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbaaaaaaaaafafafafaaaaaaaaafafafafffffff00ffffff00ffffff00ffffff00ffff0000ffff0000ffffffffffffffffffffaaaaffffaaaaaaaaaaaaaaaaaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaa
  | 1, 6 => 0xfffff0f0fffff0f0fffff0f0fffff0f0ff00cc00ff00cc00ff000000ff000000ff00ffffff00ffffff00ffffff00fffff0f0f5f5f0f0f5f5f0f0f5f5f0f0f5f55550555055505550555055505550555050505050505050505050505050505050ccffccccccffccccccffccccccffcccc00000000555555550000000055555555
  | 1, 7 => 0xff00ff00ff00ff00ffffff00ffffffffffccccffffccccffffccccffffccccf0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f055555555555555555555555555555555ffffffffffffffffaaaaaaaaaaaaaaaaf0f0f0f0f0f0f0f0f0000000f0000000ffffffffffff0000ffffffffffff0000
  | 1, 8 => 0xaaaaaaaaaaaaaaaa8888888888888888ffffffff00000000ff000000000000000000ffff0000ffffffffffffffffffffffffffffffff00000000000000000000ff00ff0fff00ff0fff00ff0fff00ff0fff00ffffff00ffffff00ff00ff00ff00ccccffffccccffffccccffffccccffff0000cccc0000cccc0000cccc0000cccc
  | 1, 9 => 0xffccffccffccffccffccffccffccffccf0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a055555555505050505555555550505050ffffffffffffffffccccccccccccccccff00ff00ff00ff00ff000000ff00000000ff0fff00ff0fff00ff0fff00ff0fff55555555444444445555555544444444bbbbaaaabbbbaaaabbbbaaaabbbbaaaa
  | 1, 10 => 0x33003300330033003300330033003300f0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f0ff00ff00ff00ff00ff00cc00ff00cc00aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0ff00aa00ff00aa00ff00aa00ff00aa00f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0fcfcfcfca8a8a8a8fcfcfcfca8a8a8a8
  | 1, 11 => 0xff00ff00ff00cc00ff00ff00ff00cc0055554444555544445555444455554444ff33ff33ff33ff33ff00ff00ff00ff00f0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0cccccccccccc8888cccccccccccc8888ffffffff0f0f0f0fffffffff0f0f0f0fafafaaaaafafaaaaafafaaaaafafaaaa
  | 1, 12 => 0xff00ff00ffffff00ff00ff00ffffffffffffffccccccccaaaaaaaa88888888ffffffff33333333ffffffff33333333a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a80f0f0f0f0f0f0f0f0f0f00000f0f0000ffff0000ffff0000fff00000fff00000ffffffffffffffffff000000ff00000033333030333330303333303033333030
  | 1, 13 => 0xffffffffffffaaaaffffffffaaaaaaaacccccccccccccccccc000000cc000000aaffaaaaaaffaaaaaaffaaaaaaffaaaa000000000000000000ff00ff00ff00ffaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a033333333333333333030303030303030ff00ffccff00ffccff00ffccff00ffccaaaaaaaaaaaaaaaaaa00aa00aa00aa00
  | 1, 14 => 0xfff0f0f0fff0f0f0fff0f0f0fff0f0f0f0000000f0000000f0000000f000000055555555555555555500550055005500cc888888cc888888cc888888cc888888ffff0000fff00000ffff0000fff00000fff0ff00fff0ff00fff0ff00fff0ff00ffffffffccccccccffffffff888888880000ffff0000ffff0000000000000000
  | 1, 15 => 0x3030303030303030303030303030303ff00fa00ff00fa00ff00fa00ff00fa00ff00ff00ff00f000ff00ff00ff00f000ccccccccccccccccccccffffccccffffff00ff00ff33ff33ff00ff00ff33ff33aaaaaaaaa8a8a8a8aaaaaaaaa8a8a8a8ffffaaaaffffaaaa0000000000000000aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0
  | 2, 0 => 0xffffffff00000000ffff0000ff00ff00ff00ffffff00ff00ff00ffffffffffffaaaaaaaaf0f0f0f0a0a0a0a0ffaaffaaffaaffaaffaaffaaffaaffaa0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c00ff00f000ff00f000ff00f000ff00f000005555000055555555555555555555babababababababababababababababa
  | 2, 1 => 0x3333000033330000333300003333fff0fff0ccc0ccc0fff0fff0ccc0ccc0cccccfcfcccccfcfcccccfcfcccccfcfcc00cccccc00cccccc00cccccc00ccccffffffff50505050ffffffff50505050aaaaaaaaaaaaaaaaaaffaaffaaffaaffbbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaaffffffff0000ffffffffffff0000ffff
  | 2, 2 => 0xafafafafafafafafaaaaaaaaaaaaaaaaaaaaafafaaaaafafaaaaafafaaaaafafffffaaaaffffaaaaffffaaaaffffaaaafffc0000fffc0000fffc0000fffc0000fcfcfcfcfcfcfcfc0000000000000000fffffffffffffffffffffffff0f0f0f0ffff0000ffff0000cccc0000cccc0000ffffffffffaaffaaffffffffffaaffaa
  | 2, 3 => 0xfff0f0f0fff0f0f0ff000000ff000000ffccccccffccccccffccccccffcccccc00000000000000003333333333333333000f000f000f000f00ff00ff00ff00ffffffffffcccc0000ffffffffcccc0000fffffffff0f0a0a0fffffffff0f0a0a0ffffffffcc88cc88ffffffffcc88cc88ffffffffffffccccffffffffffffcccc
  | 2, 4 => 0xccccccccccccccccccffccffccffccff0000ff000000ff000000ff000000ff0055555555555555554444444444444444aaa0a0a0aaa0a0a0aaa0a0a0aaa0a0a0fffffffffff0fff0fffffffffff0fff0fc00fc00fc00fc00fc00fc00fc00fc00ffffffffccccccccffffffffcccc0000fffffffffff0fff0ff00ff00ff00ff00
  | 2, 5 => 0xffff0000ffff0000ff000000ff00aa00aaaaaa00aaaaaa00aaaaaa00aaaa33330000333300003333000033330000aaaaaaaaaaaaaaaaaaaaffffaaaaffffff00ff00ff00ff00ff00aa00ff00aa00fffff000fffff000fffff000fffff000ffff0000ffff0000ffff0000ff000000ff00ff55ff00ff55ff00ff55ff00ff55
  | 2, 6 => 0xffffffffaaaaaaaacccccccc88888888f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0cccccccccccccccccccccccc8888888800000f0f00000f0f00000f0f00000f0fff00fff0ff00fff0ff00fff0ff00fff00f0f0f0f0f0f0f0f0f000f000f000f0000ff00aa00ff00aa00ff00aa00ff00aaffffffffccccccccffffffffc0c0c0c0
  | 2, 7 => 0x33333333333333333300330033003300333322223333222233332222333322220000fff00000fff00000fff00000fff0ffffffffccc0ccc0ffffffffccc0ccc0333333333333333333330000333300008888888888888888aaaaaaaaaaaaaaaafffffffff0f0f0f0ffffffffa0a0a0a0ffffaaaaf0f0a0a0ffffaaaaf0f0a0a0
  | 2, 8 => 0xffffffffccccccccffffffffcc00cc00ffffffffff00ff000000000000000000ccffccffccffccffccffccffccffccffffffaaaaffffaaaaffffaaaaaaaaaaaaffffffffaaaaaaaaff00ff00aa00aa00ff00f000ff00f000ff000000ff000000ffffffffccccc0c0ffffffffccccc0c0ff00ee00ff00ee00ff00ee00ff00ee00
  | 2, 9 => 0xffaaaaaaffaaaaaaaaaaaaaaaaaaaaaaffff0000ffff0000f0f00000f0f0000000ff00ff00ff00ffffffffffffffffff3322332233223322332233223322332200cc00cc00cc00cc00cc00cc00cc00cc00ff00ff00cc00cc00ff00ff00cc00ccffff0000ffff0000aaaa0000aaaa00000000000000000000ffff0000ffff0000
  | 2, 10 => 0xffff000000000000ffffffff0000ffff0000ffaa0000ffaa0000b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0aaaaaaaaaaa0aaa0aaaaaaaaaaa0aaa0f0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ffff0000ffff0000ffff00ffffff00ffaaafaaafaaafaaafaaafaaafaaafaaaff0f0f0f0f0f0f0f0f0fff0fff0fff0ff
  | 2, 11 => 0xff000000ff000000ff00ff00ff00ff0088aa88aa88aa88aa88aa88aa88aa88aaff00c000ff00c000ff00c000ff00c000f0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5a0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaafcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ccccccccccccccccffffffffffffffffff00fc00ff00fc00ff00fc00ff00fc00
  | 2, 12 => 0x330033003300330033003300330033ff00ff00ff00ff00ff00ff00cc00cc00a0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aa00000000ffffffff00000000ff00ff000f0f0f0f0f0f0f0f0000000000000000fffa0000fffa0000fffa0000fffa0000ffaaffaacc88cc88ffaaffaacc88cc88ccccccccccc0ccc0ccccccccccc0ccc0
  | 2, 13 => 0xfffffffff0f0f0f0ffffffffc0c0c0c0ffffccccaaaa8888ffffccccaaaa88880f0f00000f0f00000f0f00000f0f00000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cffffaaaacccc8888ffffaaaacccc8888aeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeffffffffffffffffffffffffccccccccfffffffff0f0c0c0fffffffff0f0c0c0
  | 2, 14 => 0xff000000ff000000ff000000ffffffffffffffffffffffffffaaaaaaaaffffffffff00ff00ffffffffff00ff00fffff0f0aaaaa0a0fffff0f0aaaaa0a0ffff000fffff000fffff000fffff000fbbaabbaabbaabbaabbaabbaabbaabbaaaaaaaaaaaaaaaaaaaaaaaaaa88888888ffffff00ffffff00ff00ff00ff00ff00
  | 2, 15 => 0xfcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0ccccccccccccccccdddddddddddddddd5544554455445544554455445544554455555555555555555050505050505050ccccddddccccddddccccddddccccddddffffffffccccccccffffffff00000000fffffffff0f0f0f0aaaaaaaaa0a0a0a0aaaaaaaaaaaaaaaaaaaaaaaaa0a0a0a0
  | 3, 0 => 0xfff0fff0aaa0aaa0fff0fff0aaa0aaa0ff00ff00ff00ff00ff00ffffff00ffffffffffff00000000ffffffff00ff00ffff00ff00ff00ff00ff00f000ff00f000ffff0000ffff0000ffff000000000000cccccccccccccccccfcfcfcfcfcfcfcfffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff0000000000000000
  | 3, 1 => 0xaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbb000f000f000f000f000f000f000f000fffffffffeeeeeeeeffffffffeeeeeeeeffffffffcccc8888ffffffffcccc8888fffffffffafafafafffffffffafafafaffffff00ffffff000000000000000000ff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00
  | 3, 2 => 0xff00ff00ff00ff00ff000000ff0000aabbaabbaabbaabbaabbaabbaabbaabbffff0000ffff0000ffcc0000ffcc0000ff00ff00ff00aa00ff00ff00ff00aa00fffffffff0f0f0f0ffffffff00000000fffffffff0f0f0f0fffffffff000f000fff0fff0fff0fff00000000000000000ff00ff33ff00ff33ff00ff33ff00ff33
  | 3, 3 => 0xff00ff00ff000000ff00ff00ff000000000000000000000f0f0f0f0f0f0f0fffffffffffccffccffffffffffccffccaaaaaaaaaaaaa0a0aaaaaaaaaaaaa0a0ff00ff00ff00ff00ff00ff00aa00aa00ffffff00ffffff00ffff0000ffff0000ccddccddccddccddccddccddccddccddff000000ff0000000000000000000000
  | 3, 4 => 0xcccccccccccccccc55555050555550505555505055555050fffffffffffff0f0fffffffffffff0f0f0f0f0f0f0f0f0f0f0f0fffff0f0ffffffffffffffffff00ffffffffffffff0054545454545454545454545454545454ff00ff00ff00ff00ff00ff00ff000000ffffffffffffaaaaaaaaaaaaaaaaaaaa
  | 3, 5 => 0xffffffffffffaaaaffffffffffffaaaaf0fff0fff0fff0ff00ff00ff00ff00ff00000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafaf000fffff000fffff000fffff000fffffabababababababababababababababab0000ffff0000ffff00ffffff00ffffff00ff00cc00ff00cc00ff00cc00ff00cc
  | 3, 6 => 0xffffffff44444444ffffffff44444444333333333333333300000000000000000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0acccfcccfcccfcccfcccfcccfcccfcccf00ff55ff00ff55ff00ff55ff00ff55ffffffa0a0ffffa0a0a0a0a0a0a0a0a0a000ff33ff00ff33ff00ff33ff00ff33ff33303330333033303330333033303330
  | 3, 7 => 0xfffffffff0f0f0f0fffffffff0f00000f0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3aaaaaaaaaaaaaaaaaa000000aa000000ffffffffffffffff0000ffff0000ffffaaaabbbbaaaabbbbaaaabbbbaaaabbbb55555555555555555555000055550000fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0ffffffffccccccccff00ff00cc00cc00
  | 3, 8 => 0x5555555555555555ffffffccffffffccffffffccffffffccfffcfffcfffcfffcfffcfffcfffcfffcfafafafafafafafafafafafafafafafafcccfcccfcccfcccfcccfcccfcccfccceeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffaaaaaaffaaaaaaffaaaaaaffaaaaaaaaaaffffaaaaffffaaaaffffaaaaffff
  | 3, 9 => 0xffffffffffffffffffffaaaaffffaaaaffffffffffffffffeeeeeeeeeeeeeeeeffffccccffffccccccccccccccccccccffffffffffffffffc0c0c0c0c0c0c0c0ffffffffff000000ffffffffff000000ffaaffaaffaaffaa0000000000000000ffccffccffccffcc0000000000000000ffffffffffffffffffffffff00000000
  | 3, 10 => 0xffeeffeeffeeffeeffeeffeeffeeffeeffffccccffffcccc0000000000000000ff00ff00ff00ff00aa00aa00aa00aa00aaaaaaaaaaaaaaaaffffffffffffffffffaa0000ffaa0000ffaa0000ffaa0000ff00ff00ff00ff00ff00ff0000000000ffffffff00000000ffffffffffffffffffffffaaffffffaaffffffaaffffffaa
  | 3, 11 => 0xfefefefefefefefefefefefefefefefeffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cffffccccffffccccffff0000ffff0000fffffffffffffffffafafafafafafafa000000000000000000000000ffffffffffff0000ff000000ffff0000ff0000000f000f000f000f000f000f000f000f00
  | 3, 12 => 0x550055005500550055005500550055ffffffffffffffffffaaffaaffaaffaaffffffffffffffffcccc0000cccc0000ffffffffff00ff00ffffffff00000000fcfcccccfcfcccccfcfcccccfcfcccccfffffcfcfffffcfcfffffcfcfffffcfcff00ff00ff00ff00cc00cc00cc00cc00ffffffffffffffffffffffffff00ff00
  | 3, 13 => 0xfffffffff000f000fffffffff000f0000000000000ff00ff0000000000ff00ff00005555000055550000555500005555fffffafafffffafafffffafafffffafaffffffffffffffffffffccccffffccccffccffccffccffccff00ff00ff00ff00fffffffffffffffffcfcfcfcfcfcfcfcfffffffffffffffff0f00000f0f00000
  | 3, 14 => 0xfffffff0fffffff0fffffff0fffffff0ffccff00ffccff00ffccff00ffccff00fcfcfcfcfcfcfcfcccccccccccccccccffffffffffffffffffccffccffccffccffffffff00ff00ffffffffff00ff00ffaaffaaffaaffaaffaaffaaffaaffaaffffccffccffccffccccccccccccccccccffffc0c0ffffc0c0ffffc0c0ffffc0c0
  | 3, 15 => 0xffaaffaaffaaffaaaaaaaaaaaaaaaaaafffffffffffffffffff0fff0fff0fff0ffffffffffffffffffffffffffff0000ffffeeeeffffeeeeffffeeeeffffeeeeff00ff00ff00ff00f000f000f000f000fffffffffffffffffffff0f0fffff0f0fff0fff0fff0fff0f0f0f0f0f0f0f0f0ffffffffffffffffcc00cc00cc00cc00
  | 4, 0 => 0x30303030303030303030303030303030fffff0f0fffff0f0ffff0000ffff0000ffffffffffffffffffffff00ffffff00ffcc0000ffcc0000ffcc0000ffcc0000fffafffafffafffafffafffafffafffafffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0fffff0f00000000000000000fffffffffffffffff000f000f000f000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc02004004
  | 5, 0, 0 => 0x704c0b01000501c0602c1200141002c0404400501c1002c0400140f0080103800501c0602c0403540a0300b010005028090080800140701805010005
  | 6, 0, 0 => 0xf02c2d058200018000b00f02c040042b60000f008080a81b00180003c29010160042860000602c040041100180003c05010160800060000f09c260941b001800008080042408c0060000b088160842000180003c0b0081607c0060000a0240b0581800180003c1e0100106c1d60000f02c160701b00180003c0b068190600060000f02c170581500180003c0b01001050006
  | 6, 0, 1 => 0xf02c040f81900180003c3d010010ac3c60000f0ec160842000180003c270e80106c0060000f02c390582000180003c0b058200e00060002c0280902c0405980001c0602c040dc0060000f0d8040d41b00180003c0b0d03306c0060002c03c0b0101a06580003c0b0c80106c3160000902c04058300018000280902c040002f6000070180b0080100180003c160041b0b8006
  | 6, 0, 2 => 0xf02c120584b00180001c0602c010600060000f128040201b00180003c3405820124006000070180b0104800180003c0b0104706c4660000703c0b0102003580003c0b0d0200640060000f02c450584400180003c0b10c1606c0060000f010160041b10980003c0b0104106c4060001003c0b0101600180003c0b0581f0600060000f02c020581a00180003c1e0103f06c006
  | 6, 0, 3 => 0xf02c041541900180003c0b0581a0600060000f0f4040581f0f180003c040042b1240060000a0240b0101900180003c0b1500106c0060002c01c0602c0400580014c160041b08c0060000f148040041b10180003c020205106c0060000f02c040582003580003c021404f06c0060000f02c4e0580106d80003c02058011340060002c03c0b0101607d800130070180b010006
  | 6, 0, 4 => 0xf0140413c1b0018000b00f02c340584b60000f180040580117d80003c020042b0003c60000f02c340585e00180f078040041b1003c70000f02c5d0581b00180003c0b0105c06c2f60000f02c340585b00180003c0b0105a0640060000a0240b0d01600180003c02164010900060000a024040584900180003c0b0105815c00601c0f00801158000f1c0003c0406819124006
  | 6, 0, 5 => 0xf02c2d0584b0018000280f008080900060000f02c0407c1900180001c0f19c0106c0060000f02c041981b10180003c0b0d01606c6560000f014040584b001800190040586306c3c60000b0101a0642300180003c360103306c0060000b010010ac2300180003c040586206c00603c0205861080000f1c0f00816084200003c70000703c530041b0018000b00f02c040581a6
  | 6, 0, 6 => 0xf02c041c41900180003c700103706c006000071bc020041b0018000240f008080040060000f1b8040581b0f180003c0b0106d06c4660000f02c1612c3800180003c02020241200060000f014041b01b00180003c041ac0106c0060000f0101607c4900180003c021a8010900060002c03c0b0e41608180003c050106906c0060000f02c170586800180703c02004240003c7
  | 6, 0, 7 => 0xb0101607c230018000b00f008080042460000c03c0b010010018001e00f14c16004006000070180b0102100180003c0b0107706c7660000f14c161d41b00180003c74010160043c60000f0081607c000f180004c0f02c0405800603c0b0080115800101c0001c06010011240060000f0ec160941b00180003c0b0d0161cc0060000f1c8081441b00180003c670580106c006
  | 6, 0, 8 => 0xf02c840041b20d8000280b010162080060000f02c040585a00180003c0b010162040060000f02c160041b20180003c0b0d0161fc0060007e03c020042400180003c040581a1240060000f02c020587d0018001f07802c041ec0060000f0d01612c4900180003c0b0101606c7a6000070180b010001d980003c0b0104f06c0d60000f02c041e41b00180003c0b0d04b064006
  | 6, 0, 9 => 0xf02c040041b2258000280902c040200060000f02c041b01b0358000280f14c1606c0060000703c0b0101f00180003c0b0106906c0d60000b0883a0041b0c580003c160041b22000603c0b0080109000101c0001c0f02c0421c0060000f078020045600180003c0b0101612c0d600064010860041b0f180003c0b214160840060000703c0b0482000180003c0b0d03506c006
  | 6, 0, 10 => 0xf020010908e00180003c8d0580106c0060000f02c0421c1100180003c430581b1240060000f02c042308b00180003c360101606c6560000f02c040ac1f0018000400f02c040640060000f228330dc1b0018000280902c020580060000f02c020681900180003c1e0105106c0060000f02c020042b00180003c530581b1200060000b010160682300180003c0b04816080006
  | 6, 0, 11 => 0xf02c040ac4800180003c950101606c4660000702c040049400180001c0602c041ec0060000f24c040580106d80003c020cc3706c0060000703c0b0101a0018000280f02c040ac0060000f02c920582000180903c02058010003c70000f02c042441900180003c0b2400106c4060000f07802004240018000b00f14c160041b60000f0085005820001800190040580123c3c6
  | 6, 0, 12 => 0xf02c010ac1800180001c0f014040800060000f258040041b0f18000b00f02c34058206
  | 7, 0, 0 => 0xf010160049f1240070007803c0b010162780070000f274020580106c0070002c03c0b0100111c1b70000f02c040041b2700070000b0580106c8e08c0070000f02c042301b0640070000f02c9b0041b0643170000f02c16004560600070000a03c0406c191240070000f02c04058011340070007803c3d010160043c70000b0080106c1908c0070000f268160041b2640070000a03c0b2601606c0070000f02c0425c1b1202f7
  | 7, 0, 1 => 0xb01016004a608c007000a503c0b010160800070000f02ca40981b1200070000f02c1606c570600070000f02c16084200600070002c01c0f02c040045670000f02c040581b28c0070000f1280b0101606c0070007803c0b058012640070000a03c0b0d01b0640070000703c1e0080106c0070000003c0b0d01612c0060000f02c04058012880070000f02c970041b0602f70000f02c04058a10c00070000f02ca00041b064007
  | 7, 0, 2 => 0xf0f4040580123c3c70000f010162301b1240070000f02c04058012b00070000f26c160041b1243170000f0f4020580106c3c70000f2ac02058010800070000703c0b0100106c1d7000aa03c020580106c007000020580106c4908c0070000f00816004a90003c70000f02c1606c480600070000f01016004a81240070000f0103b0041b0640070000f02c041404f06c007000a702c040580106c0070000003c0b01016068006
  | 7, 0, 3 => 0xf02c02058012c80070000f02c8a058010800070000a03c340581b1240070000f02c162c41b2640070000f02c04004192c00070002c01c0f02c0406c4870000f010530580106c0070000f01016004af1240070000f0101b120191240070000f02c02058012b80070000f280160041b1240070000f02c020589e06c0070000f02c040205106c0070000f02c980581b1200070000a03c0b0584b0600070002c03c0b010162b4487
  | 7, 0, 4 => 0xf2dc040205106c0070000f01016004492c00070000a03c0b0105806c0070000f02cb60580106c0070000f02c9b0582506c0070002c01c0f02c0106c1870002c03c0b0100106c8b70000f0041b064181240070007803c0b010161440070002c03c0b0e4160041b70002c03c0b010010801970002c03cb50580106c4970000f02c042d00106c0070000b01001090230002f70000f02c04004200440070000f02c04058012cc007
  | 7, 0, 5 => 0x2c03c04058010804970000703c020041b0003c70000f0107b13c1b1240070000f02c72058012ec0070000a03c0b008162ec0070000703c0b008010800070000f058080041b2380070000f02c040588c2e80070000f02c022e40106c007000b803c020581b1200070000703c0b0106306c0070000703c0b0102506c0070002c02c04058010902370002c03c27010160041b70000f02c16080180007670000f02c0425c0106c407
  | 7, 0, 6 => 0xf078020580106c0070000603c0b010161200070000f308160041b1240070000b010012ec1908c0070000f010163041b3000070000703c0b010370800070000f02c160041b2fc0070000f0103a0041b1240070000703cbe0103706c0070000a03c0b0101616c0070000f02cbd0041b2f00070000f02c020585106c0070000b190040580123c0070000f010860041b1240070000b01016004a908c0070000b190020580106c007
  | 7, 0, 7 => 0xb008c60580106c0070000f02c02058bb1200070000f02c04004ac0440070000a03c0b0101606c0d70000f2ac020041b064007000c503c020580106c0070000f02c040d0160800070002c1e00f02c020580170002c03c0b010160045670000f0f4040580106cc470007803c0b2d4160040070000b010160804808c0070000703c0b010241200070000f02cc30580106c00701c0f02c04004560003c80000f02c041601b120007
  | 7, 0, 8 => 0xf02c8a0041b0640070000f010160044b1240070000703c0b010013340070000f02c040584b0c00070000703c0b010cc06c7670000f02c580041b0600070000603c0b058010600070000703c0b32c0106c0070000f02c160041b3280070000a03c0b010163240070000f02c04058013200070000b01016004c708c0070000f2d416004241240070000703c0b0101506c0070000f02c040580106c1d70000f2ac160041b238007
  | 7, 0, 9 => 0x7803c0b348160040070000f02c340580112c0070007803c0b010d10040070000f02c04340160040070000a03c0b010161780070000a03c0b1c81606c0070002c03c0b0101606c4870000b01016004ad08c0070000f02ccf0841b0640070000f0f404058012ec3c70007803c0b010ce00400700004058012ec4908c0070000b058010801808c0070000703c0b004240600070002c03c0b0101606c5770002c03c0b01016084207
  | 7, 0, 10 => 0x2c03c0b260160041b70000f0100106c490440070000f33c160841b1240070000f02c04058c10800070000f02c02020010900070000f228160041b12400703c0400816004240003c80002c03c0b0580106c1870000f02c160045b0600070000f02cd40580106c0070000f01016004d31240070000f02c16004bb2640070002c03c0b290260041b70000703c0b0104106c0070002c0280f02c040584b70000f09c0405801090007
  | 7, 0, 11 => 0xf02c040042b0003c70002c03c0b010160807670000f02c04058013780070000f02cdd0581b120007000dc03c0b010db0041b70000f02c042186306c0070007803c0b01016368007000d903c0b0101b1200070000f008160041b0003c70000f02c720581b1200070000f02c04004d80640070002c03c040041b0644970000703c0b0041b2380070000f02c040582035c0070000f010d60041b3540070000b010160049f08c007
  | 7, 0, 12 => 0xa03c0b010162c80070000f010e10580106c3c70000f02c040581b3800070007803c0b058480600070000b0101b1201908c007000d903c0b0041b0600070000f02c160045e0600070000703c020041b1240070000a03c0b37c1606c0070000a03c3d0101606c3c70000b19004058012ec0070000f02c020049f0640070000b010162301b08c0070000f02c960100106c0070000703c0b010012980070000b26c160041b08c317
  | 7, 0, 13 => 0xf01016004e81240070000f02c04058013340070000f02ccb0580106c00703c0b01016084200003c80000f02c021ec160800070000f02c160041b39c0070000b0041b0641808c0070000f02c040581b398007000e503c0b0101b0640070000f01016004e41240070000f02c040041b38c007000040ec160041b08c0070002c2e00f008160041b70000f02c041981b0640070000a03c0b0581b2640070000f388040580106c007
  | 7, 0, 14 => 0x2c02c04058010802370002c01c0f02c040042470000f01001090191240070000703c0b0103f06c0070002c03c0b010580041b70002c0180f02c040580170000f010161981b1240070000b0107b13c1b08c0070000f02c160041b3b03170000f010330041b1240070000f02c02058013ac0070000f02c040581b3a80070000f02ccb2180106c0070000f0f4040581b1203c70000f3a4160041b124007000040581b1204908c007
  | 7, 0, 15 => 0xb0103a0041b08c007000f103c0b0101606c0070000f008160041b000f070000703c0b010012a4007000ef03c0b010160040070000f02c02058ee06c0070000f02ca42100106c0070000f02c04058013b40070002c03c0b00816004bb70000f0f4160041b0603c70000f02cb5058012ec0070000f02c1606c48264007000160041b0604908c0070000b010860041b08c007000e503c040581b1240070000f02c04058b2120007
  | 7, 1, 0 => 0xf2dc1e0100106c0070000f02c041ec161100070000f2f88a0583706c0070000a03c0b0106d06c0070000f02cf73d80106c0070000f02c04058013d40070002c03c0b010160045b70000f02c160041b2380070000f02c16004b20600070000f02c02058f406c0070000703cf30100106c00700002058080041b08c0070000f02c020041b0640070000a03c0b0101606c6570000f02c162781b0600070000f3c8020580106c007
  | 7, 1, 1 => 0xf2d416004201240070000703c0b3f40106c0070000703c0b0100131c0070000f02c04058fc06c0070000f008160041b1240070000f02c020581b0c00070000a03c0b3ec1606c0070000b190040581b1200070000f02c04058012080070000f02c040cc2106c0070000a03c0b010163e80070000703c0b01020120007000b803c02058010900070000f02c04058012e8f970000b26c220580106c3170000f02c02058013e0007
  | 7, 1, 2 => 0xb190160041b0600070000a03c0b2d41606c0070000703c0b010012b4007000ab008160041b08c0070000f02c040041b40c0070000703c04004bb1240070000a03c0b058bb0600070000703c0b004200600070000f02c160041b4080070000f02c0405801404007000040883b0580106c0070000f02c04059001200070000f02c0413c1b3fc0070000f02cfe0580106c0070000703c520100106c0070000f010160048f124007
  | 7, 1, 3 => 0xb33c160841b08c0070010803c020580106c0070000b010160041b41c0070000b228160041b08c0070002c1e00f02c040584870000f02d060580106c0070000f09c04058010800070000003c02020010900060000b01016004d308c0070000f02c161441b0600070000f02c04059050040070000f02d0405c160040070002c3640f02c040041b70002c03c0b010160045e70002c03c0b1c8160041b70002c0280f02c020581b7
  | 7, 1, 4 => 0xb010220e80106c0070000f02cb50581b1200070000f02c162ec480600070010b03c0b010160040070000a03c0b3481606c0070000703c0b0100127c0070002c1e00f02c160041870000f02c040580142800701c0f02c04004240003c80004c01c0f02c040800070002c02c040041b0642370000f02c04059091200070000f02c043580109000703c0400816004200003c80000703c0b0480106c0070000a03c0b01008090007
  | 7, 1, 5 => 0x2c010160041b1242370000f3cc040580106c0070000f02c042b4480640070000703c0b0108c06c0070000703c0b26c0106c3170007803c02058010003c70000f02c040590d06c0070000f02c360101612c0070000a03c0b0109f0640070000f02c04058012a40070007803c0b0101618c0070000f2f8040cc3706c0070000f02c04004a90ac0070007803c0b010160940070002c03c0b0081606c4870000f02cb50590c06c007
  | 7, 1, 6 => 0xf2d40106c191240070000703c040ec0106c0070000f02c72058010900070000a03c0b008160900070002c03c0b01016004b270000f02cd20581b1200070007c1e00b010160040070000703c04004561240070000b01016004e408c0070000f02d0e0101606c0070002c03c0b010162781b70007803cbe010160dc0070000a03c0b010161cc0070000f02c04020241200070000f180040580106c0070000f0100111c1b124007
  | 7, 1, 7 => 0x703c0406c481240070000b010330041b08c0070000903c0b010080040070000f02c04058bb0c00070000f02c0427c480640070000f148040580106c0070000f02cfd0580106c0070011003c0b05c160040070000f010162b4481240070000f1c00b0100106c0070000b01016004e808c0070000f02c08004240600070000f02c020586306c0070000f010160dc1b43c0070002c03c0b0580106c9970000f02c020582506c007
  | 7, 1, 8 => 0x2c01c0f02c040042070000f01001080191240070000f02c0127c190600070011203c0b0100106c4070000f02c34058012ec0070000f02c02058370800070000f2f8020583706c007000071bc0b0100106c0070000f008160051106c0070007803c0b010163307670007803c0b32c160040070000b010010901908c0070000f09c040041b0640070000b010161981b08c0070007803c0b010160540070000a03c0b010163ac007
  | 7, 1, 9 => 0xf02c020581506c00700004058010904908c0070004c03c0b010160800070000f02c04058014580070000f4540b0100122c0070000f26c3b0580106c3170002c03c0b010161441b70000f450040580106c0070000f02c120580106c0070002c02c64010160041b70000f02c02058241200070000703c0106c181240070000f384020580106c3c70000f0100106c8b1240070000f02c04058200011370002c0280f02c04058bb7
  | 7, 1, 10 => 0xf0580106c8e2640070000f02c02058011100070007c03c0b0107b06c0070000f02c7b058200600070007803c0b008010640070011803c360101606c0070000a03c0b010163e000701c0f078040041b0003c80000f02ccb0580123c0070000f02c04058012840070000f254040580106c0070000f02c02058cc06c7670000f0f404058010903c70000f02c04005170640070000703c020200106c007000b7010080041b08c007
  | 7, 1, 11 => 0xf02c0406c570640070000f02c04084200640070000f02c16004eb0600070000f02c160041b4700070000f02c9b0580106c3170000b010160048f08c0070002c03c0b010162ec4870000f02c16004242640070000f45429010160040070000f02c040581f0003c7000b803c02058010800070000903c0b008160040070011b03c0b010160800070011a03c0b0100106c0070011903c0b0101606c0070007803c0b05801238007
  | 7, 1, 12 => 0x2c03c0b2d4160041b70000f0103b0580106c0070000f02d1f0580106c0070000703cab0080106c0070000f02c9b0e80106c3170000a03c0b0104b0640070002c03c0b058012ec1870000b01022058013a00070000f008160041b000c470007803c02058011240070000f01016004561240070000f02d1e0582106c0070000f02c720585106c0070000f02c0406c480640070000f02c0411c1b0007670000f02c040581b474767
  | 7, 1, 13 => 0xf02c04488160800070000703c0b33c2106c0070000f0101606c481240070000b19004058010900070000703c0b2280106c007000dc0b00f02c040042470000f0101606c571240070000f01016084201240070012103c0b0101606c0070000f02d1e0586106c0070000703c0b4800106c0070000f260530580106c0070000f02c0106c190600070000703c0b0100134c0070000f02cd21600106c0070000f010970041b1242f7
  | 7, 1, 14 => 0x2c03c0b348160041b70000f290260041b1240070000f02c340581b1200070000f02c043304706c7670000a03c040584b1240070000f4540b0101615c0070000f02c02058014900070000f02c16004f8060007000b803ccb0580106c0070000f02c02058012980070002c03c0b010080042470012303c0b2100106c0070000f0103b0e80106c0070000f02c04058200004670000f010164301b1240070000f00816004bb0003c7
  | 7, 1, 15 => 0xf02c02004240002f70000a03c0b010161fc0070002c01c0f0100106c4970002c0280f02c1606c1870000f02cc20580106c0070002c03c0b0100127c1970000f260160041b1240070000f02c530580106c0070000f09c040582506c0070000b0100111c1b08c0070000a03c0b0d01612c0070000f02c04058014940070003d190040580106c3c70000f02c04080190007670000f0580106c181240070000f02c1606c180c0007
  | 7, 2, 0 => 0xf02cb5058010900070000b010162b44808c0070000f4a8020580106c0070000a03c0b0103506c0070000f01016080490007670000f4a4040580106c0070000703c0b01001390007000b803c160041b2380070000f02d280580106c0070000f02c040592706c0070007803c60010160040070000f02ccb058012ec0070000b088020580106c0070000f02c04058c81200070000f2d4160041b498007000b803c020041b064007
  | 7, 2, 1 => 0xf02c160041b4c40070013003c0b0101606c0070000f02c02058012a40070000f010160041b4bc0070000f2d4160052e1240070000f02c04058204b40070000f008500580106c00701c0f02c040041b1003c80000f02c04058014b00070000703c0b010013a00070002c03c0b0107b0582070002c03c0b008160042470000f02d2b0580106c0070000a03c020581b0003c70000f02c72058010800070000a03c0b00816080007
  | 7, 2, 2 => 0xf010080041b4d00070000f02d200580106c0070000f4cc160041b1240070000f02c02004bb0640070000b0100106c8b08c0070007e03c0b01001090007000aa0b00f008160041b70000b010010801908c007000b50580106c4908c0070002c03c0b01016004eb70000f2ac020580106c0070002c03c0b0581b1201870000703c0b0106606c0070000f02c040041b4c80070006f03c020580106c0070000603c0b01001064007
  | 7, 2, 3 => 0x603c04058011240070013903c0b0100106c0070002c03c0b0100106c1970000a03c0b32c1606c0070000f4e00b0100106c0070000f02c920580106c0070000f02c04058014dc0070000f02c02059360040070000f2f80b0d01606c00700027010160041b08c0070000f0081606c480003c70007803c0b010164d40070000f02c04004560004070000f02c02058201200070000f02c8a0580106c0070000f02c16004bb238007
  | 7, 2, 4 => 0x2c03c0b01016004f870000f02c72058013ac0070000f00816004bb1240070000f02c1618c1b0600070000f0f404058010803c70000f02c160941b0600070013c03c0b0101606c0070000f02c040581b4ec0070000f02c020580131c00700004058010804908c0070000703c04004241240070000f02c9b058013a03170000a03c0b058240600070000f02ca40982506c0070002c03c0b010160053a70000f010580041b124007
  | 7, 2, 5 => 0xf02d420580106c0070014103c0b0101606c0070000f02d400580106c0070002c03c040580106c4970000f010160045b1240070000f2f8160dc1b0600070000f02c340581b0004670002c03c0b0101606c3070000703c0b0100123c0070000f02c16004202640070000f0103b058013a00070000f02c040581b4fc0070000f02c040581b4f80070000f010160041b4f40070000f02c04058a907c0070000f02c02058012b4007
  | 7, 2, 6 => 0x603c0b010160840070000a03c0b0581b2380070000f02c16090480600070000b010970041b08c2f70002c03c0b0d0160041b70000f02c04059450800070000f02c720041b0640070000a03c0b0081b0640070000f02ccb0581b1200070007803c0b010162300070007803c0b26c160043170000f5100b010160040070000f02c1e010011580070000f02c0450c160040070000f02c160dc200600070000f02c0405801360007
  | 7, 2, 7 => 0xa03c0b010162980070000f3dc040200106c0070000f02c163301b06076703c0b010160041b1003c80007803c040ec160040070000f02c160541b0600070000903c0b010161200070014703c0b0101606c0070000b0101606c5708c0070000b010160842008c0070000f02c9b0580106d4670000f02c04160012e80070000b01022058012ec0070000f02c020580127c0070000703c050100106c0070007803c0b01048064007
  | 7, 2, 8 => 0x7803c04058481240070000903c0b05801060007000e502c040581b0c00070000f02c165141b52c0070000b290260041b08c007000d903c040041b1240070000f02c160041b5280070000f02c020588c06c0070000f010160045e1240070000f1c8160041b1240070000a03c020581b1240070000f45404058015240070000f02c16004440600070007803c0b00419060007000aa03d48010160041b70000b1900405801080007
  | 7, 2, 9 => 0xf0f4040041b0643c70000f02c040580153c0070000f008165380106c007000040041b0644908c0070000f0ec020580106c0070000703c0b0100106c8370000f02c16004ed0600070000f2903b0580106c0070007803c0b0107b13c0070014d03c0b26c160041b70000b260160041b08c0070000f02c1606c482380070000f02c040580106c2870000f02c0206c480640070000003c530580106c0060000f02c040581b530007
  | 7, 2, 10 => 0x7803c02058080040070000f02c040d01612c0070000f0081606c481240070000b01016080230007670007803c0b0103a0040070000f02c042781b0640070000603c0b010160007670000f02c0454c0106c0070000f548040580106c0070000f02c450580106c0070000f02c04058240c00070000a03c0b010240002f70000f02c04058015440070007803c16004181240070007803c0b010860040070000f02c045400106c007
  | 7, 2, 11 => 0xf02c16004a60600070000f008160041b55c0070000f558040580106c0070000703c0b010ad1200070002c03c0b0101618c1b70000f02c04059551200070000f02c021ec4f06c0070002c03c0b010160941b70000703c0b010015500070000b088160042106c0070002c0280f02c040582470000f02c04058b106c0070000f02c34058010900070000f02c0106c192640070000f008161640106c0070000f02c02058012c0007
  | 7, 2, 12 => 0x2c03cbe010160dc1b70002c03c0b010160055b70000f01016004b21240070000f02c020e80106c0070000f02c04090480002f70000f02c04568160800070015903c0b010160800070000f010162781b1240070000a03c0b010162a40070000f02c85010160040070000f02c022180106c007000070180b010160040070002c03c020580106c3c70000f02d580580106c0070002c03c0b008160042070000f02cb505801080007
  | 7, 2, 13 => 0x2c03c0b010160904870000f02c041441b0640070000f02c01090180002f70000f09c9b0580106c0070007803cab008160040070000f02c340584f06c0070000003c0b0d0160800060000b190040041b0640070000f02c040c80106c0070000f02c8a0cc0106c0070002c03c0b010160dc2070000a03c0b010bb0640070000b010220581b1200070000703cb50041b1240070000f014040580106c0070000f0580106c99124007
  | 7, 2, 14 => 0x3c0b078040041b0004080000f02c020580112c0070000f02c04058a91200070002c03c0b010160541b70000f02d610101606c0070000903c0b010010002f70007803c0b228160040070000a03c0b0101631c0070000703c0b0116006c0070000f02d5f0580106c0070000b088160041b0600070000703c270100106c0070000f02c160055e0600070000f02d5d0580106c0070000f02c045700106c0070000b010580041b08c007
  | 7, 2, 15 => 0xf02ca0058012ec00700064010160041b1240070002c03c0b010160044470000f02c2d0580106c0070002c1e00f02c040041970000a03c0b010162b40070000f02c04004240016370002c03c0b058010901870000f02c9b058012ec3170000a03c04058bb1240070000703c04004201240070000a03c0b058200600070000f588040580106c0070002c03c0b32c160041b70007803c0b33c160840070000b00816004bb08c007
  | 7, 3, 0 => 0xf02c16005650600070000f02c020041b0440070000f02c012ec190600070000b010160041b5900070000f02c04059361200070000a03c0b0481606c0070000f00816004240003c70000f0103b058012ec0070000f02c020580134c0070000f02c16004a90600070002c0240f02c040580170000b010160045b08c0070000a03c0b0d0162ec0070000f02c040580106c8370000f010161441b1240070000f02c042ec48064007
  | 7, 3, 1 => 0xf02c164d8010600070000f02c04004240004070002c03c0b0580106c8e70000f0f4040586306c3c70000f010162ec481240070000a03c0b010162840070000f02c16080480600070016803c0b0100106c0070000a03c950101606c0070002c03c0b0080106c1970000a03c0b0101627c0070000f02c9b058210800070000f02cb50041b0640070002c1e00f010160044970000f02c160841b59c0070000f02d660580106c007
  | 7, 3, 2 => 0xf02c16004ad0600070002c03c0b01016004a670000f058012ec181240070000a03c0b26c1606c3170000f02c04004245b40070000b010160045e08c0070000f02c040041b5b00070000b1c8160041b08c0070000f02c160041b0e00070000f02c16004c70600070000f5ac0b0101606c0070000f02c040056a0640070016903c0b0101606c4670000703c0b0101b15c0070000703c0b010210800070000f02cfb0581b0c0007
  | 7, 3, 3 => 0xf02c02058013900070000f0ec160041b0003170000a03c040ec1606c0070000f02c040589f1200070000f02c040047706c0070007803c0b010161980070000a03c0b010165c40070007803c0b010330040070000f5c0020580106c0070000f02ccb058010900070016f03c0b0100106c0070000f02c390580106c0070000f02cd20041b0640070002c03c020580106c4970000f2d4160041b1240070000f5b80b01016004007
  | 7, 3, 4 => 0xf02c160049f0600070000f5cc040580106c0070002c03c0b010010902f70000f02c04058200c00070000b0081606c4808c0070000f0f4cb0580106c3c70000f02c04058015c80070000f0ec160042106c0070000f02c02058013a00070007803c0b010160042870000f02c1e010010900070000a03c0b06c190600070000f09c040580106c0070000f01008004241240070000703c0b2600106c0070000f02c0414016080007
  | 7, 3, 5 => 0xf02c02004240640070000003c0b010010ac0060240f02c04058010003c80007803cb7010080040070000f02ca00581b1200070000f02c020586606c0070017503c3b0580106c0070007803c0b114160040070000f02c020cc0106c0070002c02c04088160041b70000703c0b010200007670000f3dc020200106c0070000b190040586306c0070000f02c9b0581b1203170000f348160041b1240070000f5d00b01016004007
  | 7, 3, 6 => 0xb010162781b08c0070000f02c040041b5e40070000703c0b010015e00070000a03c1606c181240070000f2ac02058012ec0070000f02c040580145c0070000a03c0b0108606c0070000f02c04004a20640070002c0280f02c040582070000f02c1600424238007000e503c0b0081606c0070000f0100127c191240070000f008160041b5dc0070017603c0b010160045f70000f02c34058010800070003d010160041b08c3c7
  | 7, 3, 7 => 0xf02c8a058012ec0070000a03c020580806c0070002c03c0b01016004a970000f02c04058015f40070000b0580106c9908c0070000a03c0b0103a06c0070000f02c1b120190600070000f02c04058015f00070000f02c040597b06c0070017a03c0b010160800070000003c0b0101a0640060000f02c040cc3706c0070000b01016004b208c0070000f008160041b2640070000f0103b0581b1200070000f02c162301b060007
  | 7, 3, 8 => 0xf02c045fc160800070000b190cb0580106c0070002c03c0b010012ec1970000f02c0413c1b00113701c0f008160041b0003c80000f02c340586c06c0070000f02c16004ed2640070000f02c040597e06c0070000f0107b058201240070000f0ec160041b0600070000f02c04058482c00070000f2dc020200106c0070000f02c04004bb0440070000f0081600424124007000000280902c040580060000f02c020580153c007
  | 7, 3, 9 => 0x703c0b008012ec0070000f02c040e81b1200070002c03c0b01016004c770000f60c020580106c0070000f02c040598206c0070000f02c020580123c0070000f09c040580134c0070000f02c16004182c00070000f008161a80106c0070002c03c0b010164d80170000f02c160041b6058070000f01016004eb1240070004c03c0b0104f06c0070000f0581b120181240070000f02c042181b1200070002c03c0b01016080487
  | 7, 3, 10 => 0xf0100106c191240070000a03c0b0101634c0070000f02c0406c190c00070000f02d87010160040070002c03c0b01016004ad70000f02d860580106c0070000f02c860041b0600070000b01022058010900070000a03cab0081606c0070002c03c04058012ec4970002c03c0b058010801870018502c040580106c0070000b010161441b08c0070000f008160201b1200070000f02c7b13c1b0600070000f02d840580106c007
  | 7, 3, 11 => 0xd902c040041b0440070000b010220589e06c0070000703c0b0100106c0d70000f02c6e0101606c0070000f02c041608c06c0070002c0280f02c0406c1970000b010162ec4808c0070000f01016004f81240070000f02c340041b0640070007803c0b0100111c0070000f00816004200003c70000f008160041b0018a70000a03c0b2281606c0070000f02c3a0041b0600070018903c0b620160041b70000703c0b0100116c007
  | 7, 3, 12 => 0xb2d4160041b08c0070000703c0b1c80106c0070000f02c340581b0c00070000f0f404058012a43c70000f02c260041b6380070018d03c0b010161100070000b058012ec1808c0070000f2d4020580106c0070000f02c160044b0600070018c03c0b0101606c0070000f02cb5058014b80070000f2ac020581b1200070000f02c04004560440070000f0101606c490c00070002c03c0b010160049f70018b03c0b01136004007
  | 7, 3, 13 => 0x703c0b008011580070002c03c0b0101b1201970000f02ccb058010800070002c03c0b280160041b70000f01002020010900070000f02c0406c480440070000f02d900580106c0070000f02c040585c06c0070002c03c0b010162301b70002c0280f0101606c4970000f02c040580163c0070000f02c8a0581b1200070000f02c020044706c0070002c02c020580106c2370000f0d0160041b1240070000703c0b01001178007
  | 7, 3, 14 => 0x19203c0b0100106c0070000b348160041b08c0070000f02c040041a0640070000f02c02058ad1200070000f02c0106c180440070000a03c0b010163a00070002c03c040ec160041b70004c03c0b0101612c0070007803c0b0100122c0070000f02c9b0580106d9170007803cb5058011240070002c0280f02c340581b70000b010080042408c0070000a03c0b010163900070000f02c16004d30600070000f32c160041b0003c7
  | 7, 3, 15 => 0x703c3d0100106c3c70000f02c02004200640070000f02c0418c1b0640070000f02c040941b0640070002c03c0b01016004b070000a03c0b0581b5280070000b0100127c1908c0070000a03c0b010240640070000f02c74010160040070002c03c040581b1204970000a0240b010160040070019303c0b010010900070000a03c0b0103306c0070007803c27010160040070000703c0b0081b1200070002c03c0b0041b064187
  | 7, 4, 0 => 0xf02c04058016580070000603c0b0107b0580070000f01016304201240070000f2f8040dc1b0640070000f02c0425c6606c2f70000703c0b010012c80070002c03c160041b0604970002c03c0b010860041b70000703c0b0109e06c0070000f654040580106c0070000f0580106c8e0003c70000f02c16004202380070000f02d940580106c0070000f02c020041b22c0070002c03c0b0107b13c1b70000f0080106c190003c7
  | 7, 4, 1 => 0xf010160941b1240070000f02c04058012500070000f02c16004e40600070000f02c9b058010903170004c03c0b0106906c0070000f02c040580106c0d70000a03cb70100806c0070000f02c16514200600070000a03c04058241240070000b0107b0582008c0070002c03c0b0103a0041b70000a03c0b1141606c0070000f02c040dc200640070000703c0b0041b2640070000b008160042408c0070000f09c020580106c007
  | 7, 4, 2 => 0xf02c040584b0004670000f02ce10580106d9870000b0581b1201808c0070007803c0b010970042f70000a03c0b0d016090007000c503c3d010160041b70000f02c16004e80600070000f02c04090480640070000f02ca0058010900070000f02c04058013240070000f00816004201240070000f02c04058cc06c4670000f02c160041b65c0070000f02c040cc1b1200070000f0101618c1b1240070002c03c02058080041b7
  | 7, 4, 3 => 0xf02c340581b0007670000f02c161981b0600070000f02c043301b0647670000f02c330041b0600070000f02ccb0041b0640070000f02c980587506c0070000a03c0b0101623c0070000f02c040541b0640070000f0103b058010900070007803c0b0101615c0070000f02c36010160800070000f02c720580106c0070004c03c0b0106c06c0070000f02c040599906c0070000f2f8360101606c0070000b01016004eb08c007
  | 7, 4, 4 => 0xf02c020582a06c0070000703c0b010016700070000f02d9b0580106c0070000f2dc040201b1200070000f01016090481240070007803c0b010161a00070000f02c0205801158007000e503c0b0581b0600070000f02c9b0589e06c3170000f02c04004440640070002c02c04058012ec2370000f668020580106c0070002c03c0b010160044b70000f02c01090190600070000f02cdd0580106c0070000f010160dc20124007
  | 7, 4, 5 => 0xf02c02058210800070000f02da10580106c0070000f010160541b1240070000f02c04058016800070000f02c160041b67c0070000f02ccf0d01606c0070000f02ce10580106c3170000f02c0225c0106c2f70002c03cab008160041b70000f02c040041b6782f70000b01022058010800070019d03c0b0d01606c0070007803c0b290260040070000a03c050101606c0070000903c0b010010640070000703c0b0105106c007
  | 7, 4, 6 => 0x1a303c020580106c0070007803c04004191240070002c03c0b228160041b70000f2dc080041b0600070000f05801090181240070000f02c020581b1200070000f02c04058016880070007803c0b260160040070000f02c04058203fc0070000703c0b2400106c0070000b01016004f808c0070000f010163301b1247670000f32c160041b1240070000f0103b0589e06c0070002c03c0b01016004d370000f02c020581b15c007
  | 7, 4, 7 => 0xf0f4040580106c3c70000f02c162c41b0600070000903c04058011240070000003c0b0101607c0060000f02c02058610800070000f02c0106c192380070000a03c0b0081612c0070000703c0b010013e80070000703c0b010bb1200070002c03c0b0100106c1170002c03c0b33c160841b70000f02c04058016980070000f0101600444124007001a503c1e0100106c0070000f02c046900106c0070000f010160052e124007
  | 7, 4, 8 => 0xf0080106c191240070000703c0b2d40106c0070000f02c160041b2640070000f010160041b6a40070000703c0b004bb0600070000a03c0b0104706c0070000f02c04004a60640070000f02c160041b6a00070000f0f4042180106c3c70000f2d416004bb1240070000f02c160048f0600070007e03c020580106c0070000a03c0b0b41606c0070000f02cdf0580106c0070015903c0b0101669c1b701c0f02c020041b000408
  | 7, 4, 9 => 0xf02c041981b0002f70000f01016004a61240070000f2ac02058010900070002c03c0b01016004e470000f02c02058200007670000a03c0b5981606c0070000f010160041b6b43c70000f02c04058016b00070000f010160041b6ac0070000f02c040e89e06c0070000f09c04058012ec0070000f02c8a058011780070000f008160041b3540070000f0580106c8e1240070000f02c04058016a80070002c01c0f02c020041b7
  | 7, 4, 10 => 0xa03c0b010200640070000b190042180106c0070002c03c0b010161981b70000a03cb50581b1240070002c03c0b010330041b70000f02c04004240440070000f02cf70980106c0070007803c0b010580040070000b010220041b0640070000f02c8a058010900070000f02c0411c1b1200070002c02c040581b1202370000a03c0b0581b0e00070000703c0b3480106c0070002c03c0b01016004e870000f02c160041b6b8007
  | 7, 4, 11 => 0xa03c270101606c0070000f02c04004a90640070000f02c900580106c0070000f01001090490002f70000001c0602c040040060000f02c0111c1b0600070002c02c160041b0602370000f02c160041b6c40070000f02c040581b6c00070000f02ccb0586306c0070002c3940f02c040581b70000a03c0b0101b22c0070000f02c040580106c657001af03c29010160040070002c03c0b010010901970000703c0b01056120007
  | 7, 4, 12 => 0xa03c04058201240070000703c0b0107b080007000020580106c230003c70000f02c04059b406c0070000b008160042008c0070000703c0b008010900070000b0101618c1b08c0070000f02c021600106c0070000f02c160041b6cc0070000603c0b008160040070000f010d6004241240070007803c0b650160040070000b010160941b08c0070000703c0b0045606000700004088160041b1240070000f02c04058016c8007
  | 7, 4, 13 => 0x603c0b010160dc0070000f2d4164301b1240070000f02c04080480640070000f02ca0058010800070000f02c0405820001b670000f2d41606c481240070000f02c0406c8b15c0070000f02c162b4480600070000f02c040041b6d40070000f02c04058014240070000f02cd20588c06c0070002c03cb7010080041b70002c03c04058010904970000f02cfb0580106c0070000f02c9b0580108031703c0b008160041b000408
  | 7, 4, 14 => 0xf09c040581b1200070002c03c0b010160048f70000f0103b058010800070000703c0b010012b00070002c03c0b008160041b70000f02c020580116c0070000f02cb50580106c0070000b010160dc2008c00703c02058010841b0003c80000703c0b010013ac0070000f01016004a91240070000703c0b06c48060007001b703c0b01016004007000be010160dc1b08c0070000a03c0b0d0160800070000f02c0406c8b120007
  | 7, 4, 15 => 0xf01016080481240070000a03c0b0109706c2f70000f02c046e01606c0070000f02c0405972120007001590b00f02c0405820703c02058011841b0003c80000f02c04004ad0640070000f02c0106c8b0600070011803c0b0d01606c0070002c01c0f02c04004bb70000f010012ec191240070000f02c01080190600070000f02c04058012e85f70007803c0b1c816004007000dc03c0b010010900070000b010160904808c007
  | 7, 5, 0 => 0xf05801080181240070000703c0b010013e00070000f02c04058016ec0070000f01016004c71240070000f02c04058016e80070007803c0b66c160040070000f008160041b5240070000b058010901808c0070000f09c160041b0600070000b010163301b08c7670000f010164d8011240070000f290270980106c0070000b32c160041b08c0070000f2dc720200106c0070000b010160541b08c0070000f02c046e416080007
  | 7, 5, 1 => 0x1bf03c0b0100106c0070000f02c046f80106c007000b803c02058012ec0070007803c0b008161200070002c03c0b57c160041b70000a03c0b2902606c0070000f01016004ad124007000d903c0b0080106c0070000f02c02058011780070000f02c02058016f40070000f010160041b6f0f07
  | 8, 0, 0 => 0xf2f80b008160041b0020000280f02c04059c206c0080000703c0b010011a41b0020000000f02c041ec160800070000003c0b0081600424001c0003c0b010160041b0005f80000f02dc1010160041b00200003c0b010160041b43c0080000a03c0b01016004bb00200001c0f02c040041b0440080000f01016005c006c490020001e00f02c04058010003c80000b010160042106c230020001e00f2f80b010160040080000f02c160041b0641800200001c0f02c040080106c008
  | 8, 0, 1 => 0xf02c0425c160041b00200003c0b714040580106c0080000003c0b0100106c19001c0003c3d02c042180106c0080000b010160041b08c001da00003cbe02c040583706c0080000f02c04058014441b00200003c04710160041b1240080000f0f40b010160041b0020000002c03c0b01016004bb70000b010160041b0602300200003c0b011c30580106c0080007803c0b010160044400200003c0b008160041b0003c80000003c0b0581b12018001c000b00f02c0405801090008
  | 8, 0, 2 => 0x2c03c0b010160043706e00003c0b010012e81b22c0080000f02d040100106c1900200003c0b010020580106c0080000f02c9b01016004bb0020000000f010160041b1240070000f7180b010160041b00200003c0b290040580106c0080000003c0b0101606c30001c0003c0b059c20041b0600080000f02c04568160041b0020005640f02c040580106c0080000f02c040580106dad00200001c0f02c040200106c0080000b33c040580106c230020006340f02c040580106c008
  | 8, 0, 3 => 0xf02c04058cc004c700200003d04010160041b1240080000703cab02c040041b00200003c040580106c490002f80000f02c040580106c003120001e00f02c04058011240080002c03c0b010160041b06600003c0b010160041b001c98000000b00a03c0b0101606dc000280f02c040581b1200080000f02c040580106c110020000000f02c340580106c0070000a03d1502c040581b0020000b1c803c0b010160041b80000f02c040580106dc70020002e00f02c0405801080008
  | 8, 0, 4 => 0xf02c040580106d8e0020000002c03c0b0101606c4870000703c0b010cc0041b00200001c0f02c040980106c0080000f02c04058012ec000f200003d1502c040581b1200080000f2f80b01016004bb0020000280f02c04058ba06c0080000703c0b008160041b00200003c0b010160041b001ca8000b702c040580106c2300200003c04358160041b1240080000f02c040580106cb000200003c0b010bd0580106c0080000f02c040580106dbc0020000280f02c160041b060008
  | 8, 0, 5 => 0xf02c04058ba06c5700200072c0f02c040580106c008000dc03c0b010160041b0020000002c03c0b0580106c1870000f02c160041b1201800200003c0b290040580134c0080000f02c9b058010841b0020001300a03c0b0101606c0080000703c0b0100106c000c600003d1502c160041b0600080000f02c04620160041b0020001e00f02c040580113c0080000f02c020580106c4900200003c0b0107b058010800080000f02c9b0580106c000c60000280f02c9b0101606c008
  | 8, 0, 6 => 0xf02c04058017301b0020000280f2f80b0101606c0080007803c0b010160040017e00003c0b26c040581b1200080000003c020580106c000f1c0003c0b008160044f06c0080000003c0b0081600420001c002e00f02c040041b0640080000003c0b0101618c1b001c0003c0b010160041b6040080000003c0b010160941b001c000000a03c0b010160900070017503c0b26c160041b00200003c0b010162e81b1200080000703c0b010010841b0020007200f02c0405801090008
  | 8, 0, 7 => 0xf02c04059ce0041b0020001bc0f02c040580106c008000b803c040580106c4900200003cb5010160041b1240080000b011c40580106c2300200003c0b26c160041b0600080000f02c04059cd0041b00200003c0b010500580106c0080000003c0b010160dc20001c000b00f02c04058010800080000003cbe010160dc1b001c000b00f02c04059c20041b80000a03c0b0101606c000f20001e00f02c04059360040080000f4a80b010160041b00200003c0b058012e81b060008
  | 8, 0, 8 => 0x3c0b32c160041b001c0003cbe02c040581b1200080007803c3d02c04058010020000000f02c040581506c0070000703c0b0100106c001da00003c0b478040580106c0080000a03c0b0101606c0011a00003c0b704020580106c0080000f7400b010160041b00200003c0b010160041b001988000aa0b00f02c040580106e00003c0b010160041b0c00080000f73c0b010160041b00200001c0f02c040041b0600080000f2ac0b010160041b0020000000f02c0405824120007
  | 8, 0, 9 => 0x17a03c0b010160041b00200001c0f02ccf0100106c008000000240f02c0405801001c0003d1502c041600106c0080000003c0b0101600444001c0003c0b010163300106c008000001e00f02c0400419001c0001c0f02c04058012ec0080002c0280f02c040580106e00003c0b0101606c480003c80000003c0b0580109018001c0003c0b0107b0041b0640080012301c0f02c040041b0020007440f02c040580106c0080000003c0b010163301b1d9c0003c0b010970586606c008
  | 8, 0, 10 => 0x1e00f0101600449001c001e00f02ca4010160040080000f0107b0580106c490020007502c03c0b010160041b80000f0f40b010160048f00200003c0b410040581506c0080002c03c0b520040580106e00003c3d02c020580106c0080018d1e00f02c040580100200003c0b0580106c180003c80000f02c04058012ec4900200003c0b74c040580106c0080000f02c040580106c000c600003cbe02c160041b0600080007803c0b010970580100200003c0b011d20580106c008
  | 8, 0, 11 => 0xf02c040580106c0075a0000000f02c04058012980070000f02c040580106dd50020000b00f02c040041b0640080000f02c040580106d3400200003c0b008970580106c0080000b410040580106c2300200003c0b010160041b6780080000b010160041b08c000be0000b00f02c040580106c4880000003c0b0580106c8e001c000b00f02c04058db0041b80000f02c045fc160041b0020000000f02c020041b0640070007803c0b01002058010020000b00f4540b010160041b8
  | 8, 0, 12 => 0x2c03c0b26c040580106e00003c0b010160041b0018080002c03c040580106c490020004480703c0b0100106c0080000f02c040580106c180020000280f02c040581b1240080000703c0b010160045600200003c0b290040980106c0080000a03c0b01016004240020001e00f02c04058012c00080000f02c040580106dd80020000b00f02c04058012e81b80000703cb702c040041b0020000000f008160041b1240070000f02ca4008160041b00200003c0b75c040580106c008
  | 8, 0, 13 => 0xb00f02c0405801091c000280f02c040584f06c008000000280f02c0405820001c0003c0b33c040580106c008001c803c0b01016004200020006740f02c040580106c0080000f02c040594e0041b00200001c0f02c040581b1200080000f02c040ec160041b00200003c0b010160041b7680080012303c0b010160041b00200003c0b0101606c484b40080000003c0b01001090000bdc002e00f0f4040580106c0080000f02c98010160041b00200003c0b764040580106c008
  | 8, 0, 14 => 0x18903c0b010160041b0020000b00f02c040580106c3c8000b803c04008160041b00200003c3d02c04058012ec0080000f02c040580106d570020000b00f2f80b010160041b80000f02c040041b065dd0020000000f02c04058012a40070000f7700b010160041b00200003c0b3dc040580106c0080000f02c0476c160041b00200001c0f02c160041b060008001690280f02c040581b0020001e00f02c04058080040080000f02c040581b1204900200003c0b010160041b000f98
  | 8, 0, 15 => 0x1e003c0b010160041b00200003cbe02c04058011780080000f2dc0b010160041b0020001e00f2ac0b010160040080000f010160041b124d50020000000f02c04059360040070000f02c9b010160042400200003c0b011df0580106c0080000f02c0425c16004bb00200003c0b008160200106c0080000003c0b0101608048001c0003c0b778040580106c008001cb03c0b008160041b00200001c0f02c047100106c0080000003c0b010012ec19001c0003c0b0580106c18124008
  | 8, 1, 0 => 0x1c803c0b0100106c1900200003c0b059450041b0600080000b0107b0580106c230020000280f0f40b0101606c0080000f02c040043706c1900200003c0b26c040589e06c0080000f010163040106c490020001e00f02c04058cc0040080007803c0b01016098010020000000f02c04058012b40070011203c0b010160041b00200003c0b01002058012ec0080000f02c160044f06c180020000000f01016004bb1240070000003c0b0580108018001c0003c0b29004058012ec008
  | 8, 1, 1 => 0x703c0b0100106c000be0000280f02c0425c1606c0080007803c0b010160042100200003c0b0d8040580106c0080000f02c040580106c0051a0000000f02c040580127c0070000f29027010160041b00200003c0b01016004240003c80000f02c04384160041b00200003c0b478020580106c0080000f2f80b01016004240020000000a03c0b0101b0640070007803c0b01016004000c600003c0b008160041b0019880000f02c04058017001b00200003cab02c020580106c008
  | 8, 1, 2 => 0xf010160041b0644900200003c0b010720580106c0080000f02c020580106c000c60000280f02c040081606c0080000003c0b010162301b001c000000f02c9b0580106c3170000f0f40b0101606c480020000000a03c040581b1240070000a03c0b290040581b0020000000b008160041b08c007001c803c040580106c4900200003c04058010dc1b1240080000703c0b410040041b0020006340a03c0b0101606c0080000f02c02058cc0041b00200003c0b008160980106c008
  | 8, 1, 3 => 0xf02d70010160041b0020006bc0f02c040580106c0080000003c040ec160041b001c0003c0b010970581b1200080002c03c0b010160041b12600003c3d02c160041b0600080014d03c0b010160041b00200003c0b010160041b3fc0080000a03c0b01016004200020000b00b010160041b08c0080000f02c02058010841b00200003c0b010160041b474008000000280f02c340581b001c000000f02c0406c480640070000003c0b280160041b001c000b00703c0b010160041b8
  | 8, 1, 4 => 0xb00f02c0405801081c0062c0703c0b0100106c0080000003c0b0107b13c1b001c0003d1502cd20580106c0080000a03c0b010161b01b00200003c0b25c160041b0600080000003c0b01016004b0001c0003c0b010020581b1200080000003c040581b12049001c001e00f02c04058010007680000f02ca40101606c480020004600f02c040580106c0080000f02c02058011841b0020000000f02c0106c190600070007803c0b01016004180020005d40f02c020580106c008
  | 8, 1, 5 => 0x3c02058080041b001c0003c0b008160041b0007680000f2ac0b01016004bb0020000000f02c040e80106c0070007803c0b008160041b00200003c0b010160041b5dc0080000f02c047080106c1900200003c0b008160041b0600080007803c0b33c040580100200003c0b01016005e106c0080000003c160041b06049001c000000f02c042180106c0070000f02ca40580106c1800200003c9a02c040580106c0080000f02c043300111c1b0020000b00f02c040580113c1b8
  | 8, 1, 6 => 0xf02cbd0580106c1800200003c0b010160041b59c00801c0f02c040580106c000f240003c0b011e30580106c0080000f010167080106c4900200003c0b01016330012ec0080000f02ccf008160041b00200003cb702c040200106c0080000f02c04058010904900200003c0b010d60580106c0080000f7880b010160041b0020000280f02c040580806c0080000f010160041b1252600200003c0b0100106c190016380000f02c040580106c9900200001c0f02c0405801090008
  | 8, 1, 7 => 0xa03c040580106c4900200001c0f02c041ec0106c0080000003c0b228160041b001c000280f02c040581b0c00080000f02c04058017941b0020000280f2ac0b0101606c0080000f02c040580806c4800200003c0b60c040580106c0080000003cab008160041b001c001e00f2dc0b010160040080000f02cf7008160041b00200003c0b01016004bb0003180000002c04058012ec23001c000280f02c040041b064008001e403c0b010160041b00200003c0b26c0405801080008
  | 8, 1, 8 => 0xa03c0b0d0160041b00200003c0b058080041b060008000000b00f02c040041b065c0003c0b798040580106c0080000f2f80b010160042000200003c0b0100106c480640080000f02c040580106c006da00003c0b010170580106c0080000003c0b0100106c11001c000000f02ccf0582106c0070000f4540b0100106c1900200003c0b010970041b0002f80017503c0b01016004bb0020002e00f02ca00580106c0080002c03c3d02c040580106e00003c0b0100106c195b4008
  | 8, 1, 9 => 0x1c0f02c020041b001c0003cab02c040581b1200080000f454040580106c490020004400f02c040580106c0080000a03c0b0101606c000c600002c040580106c1908c0080002c03c0b01016005a706e0000b00f02c0425c160041b80000f02c160041b604180020000280f02c04058cc06c0080018b03c0b010160041b00200002c04058010dc1b08c0080000a03c0b010160981b00200003c0b01016004200003c80000f2dc0b008160041b00200003c0b010160041b0018a8
  | 8, 1, 10 => 0xf02ce1008160041b00200003cab02c160041b0600080000f02c04059e80041b0020000b00703c0b0100106c0080000f02c9b0100106c190020000280f02c040582106c0080002c03c0b010020580106e00003c0b010160041b79c0080000f02cb5010160041b0020000002c03c040580106c4970000f02c046e4160041b0020000b00f02ca4010160041b80000f010160041b1204900200003c0b010012e81b064008001590b00f02c040580106e00003c0b01016004bb060008
  | 8, 1, 11 => 0x3c0b010161981b001c0003c0b058cc0041b0600080000003c0b010330041b001c0003c0b058260041b0600080000f02c04348160041b00200003c0b0101606c480003180000f0f40b01016004240020006bc7803c0b010160040080000f010160041b124c000200003c04058012e81b1240080000002c040581b12023001c0003c0b33c04058012ec0080007803c0b011c40580100200003c0b010163301b1200080000f02c040582606c4800200003c0b011e90580106c008
  | 8, 1, 12 => 0xf02c040041b064000f200003c0b2d4160041b1240080000f7ac0b010160041b0020005d40f02c040581b1200080000f2f80b0100106c1900200003c0b0107b0580106c0080000f02c0425c160042400200003c0b0580106c180003180000a03c0b0101606c1800200003c0b009c40580106c0080000f02dea010160041b0020000000b0580106c1808c007000003940f02c040581b001c0003c9b010160041b1240080000003c0b0100109019001c0003d1502c04058012e8008
  | 8, 1, 13 => 0xf2dc0b01016004bb00200003c0b09c040580106c0080017503c0b0580106c180020003702c03c0b010160041b80019d0280f02c040581b00200003c0b01002058010900080000703c0b010160042000200003dec02c040580106c0080000003cb7010080041b001c000000f01016004241240070000f02ca401016004240020000b00f02c04620160041b8000a503c0b010160041b00200003c0b058010841b0600080017603c0b010160041b0020000280f02c040581b000768
  | 8, 1, 14 => 0x2c03c0b010160041b00200003c0b010160041b7b80080000f02c040580106ded0020000000703c0b010012ec0070007803c0b0101606c480020001e00f02d04010160040080000f02c040581b1201800200003c040580106c490003c80000003c0b008160041b001c0003c0b01016004201240080007803c0b01016004000be00003c0b0a4040580106c0080000f2f8040580106c490020000b00f02c04058080041b80000a03c0b33c040581b00200002c04059c20041b08c008
  | 8, 1, 15 => 0x1f303c0b010160041b0020000280f2dc0b0101606c0080000f02c04058017c81b00200003cbe02c040582106c0080002c03cab02c040580106e00003c0b410020580106c0080000f02c04059f10041b00200003c0b33c040581b1200080000f02c160041b060001da00003c0b008160041b0002f80000f7c00b010160041b00200003c0b0580106c180018080007803c0b0580106c1800200003d9a02c040580106c0080003d02c64010160041b0020007bc0f02c040580106c008
  | 8, 2, 0 => 0xf02c040d0160041b00200001c0f02c040041b0640080000003c0b0100111c1b001c000002c02c040580106c2370000f02df4010160041b00200002c040580106c4808c0080018b1e00f02c040580100200001c0f02c042100106c0080011502c040580106c230020000b00f02c04058cc0041b80002c03c0b010160980106e00001c0f02c040043706c0080007803c0b01017058010020007442c03c0b010160041b8001a303c0b010160041b00200003c0b33c160041b060008
  | 8, 2, 1 => 0x2c5d40f02c040580106e00003c0b0107b058013900080000703c040580106c490020000000f02c04058ad1200070000b01016004ba06c230020000280f02c360101606c0080000f02c040580106c0064600003c0b010167d40106c0080002c03c0b010160042106e00003c0b0100106c191240080000f2dc0b0101606c480020000000703c0b01001158007001101e00f02c040580100200003c040580106c49000f080002c03c0b010160041b0c60001f80f02c040580106c008
  | 8, 2, 2 => 0x1c0f02c0106c18001c002e00f02c020580106c0080000003c0b0100106c8b001c000280f02c047101606c0080000003c0b0100108019001c000000f2d4160041b1240070000f02c04058c10041b00200003c0b008163d80106c0080000f7dc0b010160041b00200003c3d010160041b0003c80000f0f40b010160042000200002c9b010160041b08c0080000f2ac0b01016004240020000000703c0b0101b1200070000f2dc0b0580106c1800200003c0b7d8040580106c008
  | 8, 2, 3 => 0xf010160044f06c490020000000f01016004201240070000f02ca401016004200020004200f010160041b124008001180280f02c040581b00200003c0b01016004240003180007803c0b0107b058010020000b00f02c040580106c7680000002c040580109023001c000000f09c040580106c0070002c1e00f02c040580106e0000b00f02c040580106c1880000f02c0425c160042000200003c0b01016330010900080000f02c04058017e01b00200003c0b010160041b35c008
  | 8, 2, 4 => 0x3c0b010160042106c000f240003c0b0087b0580106c0080007803c0b0a4040580100200003c0b011f90580106c0080017503c0b01016004240020000b00f02ccf010160041b80000f02ccf010160045b00200003c0b011c40581b1200080000f02c040580106cec00200001c0f02c047080106c0080000b010160041b08c000f200003c0b010840580106c008000be02c040580106c2300200003c04008160041b0003c80000f02c0400816004200020005d87803c0b01016004008
  | 8, 2, 5 => 0x280f02c040584b001c0003c0b010160041b5240080000f02c0405801090180020000000f02c040581b1200070000f02c0432c160041b00200002c9b010220580106c0080000f0f40b0100106c190020000b07803c0b010160040080000a03c0b410040581b0020000000f02c040581b15c0070000003c0b0101608420001c006242c03c0b010160041b80000a03c0b0101606c000be0000000f02c0425c0106c2f70000f02dc40580106c180020000007803c0b00816004007
  | 8, 2, 6 => 0xf02d040101606c4800200003c0b01097058013e00080000f02ccf01016004240020000000f02c980580106c0070000703d1502c040041b00200003c0b0101606c480002f80002c03c0b008160041b0020002e00f02c04058012ec0080000f2680b0580106c1800200003c3d010160041b1240080000f7e80b010160041b0020000000f02c160041b0600070000f02c0425c0106c190020000b00f2dc0b010160041b80000703c0b0100106c001020000000f02ca40980106c007
  | 8, 2, 7 => 0x703c0b078040041b00200003cb702c720580106c0080000f02d040580106c1800200003c9d02c040580106c0080000003c0b01016080001d9c0003c0b0580106c180002f80000f010970580106c4900200003c0b0580106c182640080000f02c040580106c8e00200003c0b010160041b4980080000f02c040080106c190020000002c01c0f02c040041b70000f02c04059fb0041b00200001c0f02c040041b1200080000003c040041b06449001c0003c0b290040041b064008
  | 8, 2, 8 => 0x1fd03c0b010160041b00200003cb702c04058010900080000f7f00b010160041b00200003c0b0107b058012ec0080000703c0b26c040041b00200003d1502c040588c06c0080000f0f40b010160041b0f200003cab02c0405801080008000aa03c0b010160041b002000000b803c020580106c0070000b010160041b1242300200003c0b01016004a90003c80000f02c040580106c0058e00003c04008160041b1240080000703c0b010012e81b00200003ca4010160041b124008
  | 8, 2, 9 => 0xf02dfe010160041b00200003c3d02c040586306c0080000f02d48010160041b0020000000f02c02058012ec0070000f02c0405801080000c600003c0b010160041b0004080000b010160044f06c230020000000b010160042008c0070000001c0f02c0400424001c000000f02c041600106c007000000180f02c0405801001c0003c040580106dbc1240080000f02c04058cc004200020000b00f02c04710160041b80000f02c040581b120006da0001300703c0b0100106c008
  | 8, 2, 10 => 0xf02c1e010160041b00200003c04058080041b1240080000f26c040ec160041b0020002e00f02c160041b0600080007803c0b01016004190020000280f02c040580112c0080017503c0b01016004200020000280f02c041ec1606c0080002c03c0b01016004bb0020000002c03c0b010160041b70007803c0b010160043700200001c0f02c040041b0003c8000b803c0b0101606c4800200001c0f2f80b0100106c0080000f02c040580106d6d0020007500f02c040580106c008
  | 8, 2, 11 => 0xf02c9b010160041b002000000d903c0b0100106c0070000f2dc0b010161441b00200003c0b01016004200600080000003c0b1c8160041b001c000000a03c0b0081606c0070000f02c040580106c0044e00003c3d02ccb0580106c0080002c03c0b410040580106e0007200f02c020580106c0080000f02c04058017fc1b00200003cab02c040041b0640080000f02c02058010dc1b0020000b00f02c040580106c2f8000c503c0b010160041b00200003c0b290040582506c008
  | 8, 2, 12 => 0x11b03c0b010160041b00200003c0b33c04058010800080000f02c040041b064000c60000007803c0b058010600070000f02c7b0580106c180020000000b0100106c1908c0070000f02c9b0103a0041b00200003cab010160041b1240080000f02c160041b060bc0020000b00a03c0b0101606c0080000f02c043300106c190020000f40b010160041b08c0080004c03c0b010160041b0020000007803c0b010161200070000f02c041ec1606c4800200003c0b008160041b064008
  | 8, 2, 13 => 0x2c03c0b0101606c4800200003c040580106c490003180000003c3d010160041b0f1c0002c04008160041b08c0080017503c0b0100106c19002000000040580106c4908c0070000b290040580106c2300200003c0b010160041b0003c80000f2f80b010160041b00200003c0b010168000106c0080000f010163300106c4900200003c04058260041b1240080000f02c040042106c190020000000f02c020581b1200070000b010970580106c2300200003c0b0580106c1852c008
  | 8, 2, 14 => 0x17503c040580106c4900200003c0b008160041b2380080000f02c040041b065d800200003c0b010160041b0004680002c03c0b0580106c1800200003c0b011220580106c0080000003c0b0580106c99001c000280f02c040d01606c0080000703c0b0100106c4900200003c04058010841b1240080000003c0b01016004b2001c0003c0b010a00580106c0080000003c0b010162781b001c001e00f02c04059c2004008001a501c0f02c040041b00200003c0b26c040580106c318
  | 8, 2, 15 => 0xf02e04010160041b0020007cc0f02c160041b0600080000f02e03010160041b00200001c0f02c040044f06c008000000280f02c04058bb001c000000703c0b010010800070000f02c16005f206c180020007200f02c04058012ec0080000f02c04808160041b00200003c0b0100106c190007680000f02c02059c20041b0020001e00f02c040041b0640080000f02c040041b0641800200003c0b010160041b0020180002c2e00f02c040580106e00003cb702c0405801080008
  | 8, 3, 0 => 0xb07803c0b01016005c001e00f02c04058011200080007c03c0b010160041b00200002c04058080041b08c0080002c03c0b0107b0580106e00003c0b3c8040580106c0080007803d1502c04058010020000280f02c020580106c0080000f02c040580106c003c200003c04008160200106c0080000f2f80b228160041b00200003c040580106c490007680007803c040580106c4900200003c0b33c040041b0640080000f010160041b060490020000000f02c040585106c007
  | 8, 3, 1 => 0x7803c0b01016004ba00200003c0b0101606c4835c0080000f02c040580106c490020000280f02c040581b0640080000003c0b058012ec18001c0003d1502c020580106c0080019303c0b010160041b0020006940f02c040580106c008000b803c0b01016004240020000280f02c040583706c0080000f02c9b01016004e800200003ccf010160041b1240080000f2dc0b01016004eb00200003c0b010163301b0007680000003c0b010162ec48001c0003c0b010160041b4b4008
  | 8, 3, 2 => 0xb010160980106c2300200003c0b00816004ba06c0080010803c0b010160041b0020007200f02c040581b1200080000f02ccf010160841b00200003c0b0108a0580106c0080000003c0b0100800424001c0001c0f0f40b0100106c0080007803c0b26c04058010020002ac0b010160041b08c0080000f2ac04008160041b0020000002c03c0b008160041b70000f2dc0b0100106c1900200003c0b008160041b1200080000f8140b010160041b0020000000f02cb50580106c007
  | 8, 3, 3 => 0x3c0b0100127c19001c0003c0b26c020580106c008001c803c0b0580106c1800200003c0b01016004a906c0080000f02c040581b1220700200003c0b058010dc1b0600080000f02ca426c160041b0020005a40f02c040580106c0080000f02c041ec160042400200003cbe02c040cc0106c0080000703c0b010970041b00200003c0b0101606c480640080000003c0b348160041b001c0002c04058cc0041b08c0080000f2dc040580106c4900200003e0602c040580106c008
  | 8, 3, 4 => 0x703c040041b124007000000280f02c1606c18001c0001c0f02ca40100106c0080000f02c04059450041b00200002c040580106c23000318
  | 9, 0, 0 => 0x1e00f02c040580106c00803c0b010160041b0600085d40f02c040580106c00803c0b010160042106c00803c0b010160041b0003180000b010160041b08c00703c0b010163300106c00803c0b010160980106c00803cab02c040580106c00803c0b010160200106c00803c0b010020580106c0080000f010160041b12400703c0b290040580106c00803c0b010970580106c0080000f02c040041b06400703c3d02c040580106c008
  | 9, 0, 1 => 0x7200f02c040580106c00803c0b010160043706c0080000f02c04058012ec0070b00f02c040580106c0080000f02c020580106c0070007803c0b0101600400703c0b0107b0580106c0082e00f02c040580106c00803c0b410040580106c00803c0b010160041b0002f80000f02c040580106c00703c0b011c40580106c0080000703c0b0100106c00703cb702c040580106c00803c0b33c040580106c00803c0b010160041b000768
  | 9, 0, 2 => 0x3c0b010160041b12400801c0f02c040580106c00803c0b010160041b0003c803cbe02c040580106c0080000f02c040580109000703c0b26c040580106c00803c0b01016004ba06c0080002c03c0b010160041b703c0b010160041b12000803d1502c040580106c0080280f02c040580106c00803c0b010167080106c0080000f02c160041b0600070000f02c040581b12000703c0b010160041b0640080000a03c0b0101606c007
  | 9, 0, 3 => 0x3c0b010160044f06c0080000f02c0405801080007
  | 10, 0, 0 => 0xf02c040580106c007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 44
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
  | 0, 0 => 0xff01fe0ffffffffffff01fe070001c0031fffffffffe01c31c0fc00000003fffc000003ffe7c7e007fff00000007fff807fff0600000000000ffffffffff00018ff80000000000000000001fffc000fc383e7073c3c3c3c33383e73fffffffffff8000000000000000
  | 0, 1 => 0xffffffffff00000000000000001800180010000031c0fc3ffe7ff000000000000000000000e001c07fffffffff8e00d7ffff0000000ffff000000fffff007e1c1f3839ffffffffffc1f39c00007000e03fffffffffc7006b800000000007f800000007f80f8
  | 0, 2 => 0xe0001ce40000000ffff001ce40c0001fe03fc1fe01fe01e1fe03fc0e0383e00630303c3c22383e6380000e001c066666666550e00d703f000e0018ffffffffff00e18e0001fff00000001fffe01fff01bfffc03f807c000000000003f8001f8007c00e7fffffffff807cc7
  | 0, 3 => 0x3f000e0018c0c0c0c08800e18e00000000001fffe000001fe03e3fffffc07f800000000000000000007f07c1f18787f87819f07c1ee38c1ce439accccccccaa1ce5ae07e001f003981e181e11801f31ffffc03f807c03fc03fc3c03f8001ff8000fffffff80007f8000f9
  | 0, 4 => 0xfc000000000ff00000000fffff00001fe000000001fe0001fe0018000383e7003c003c3c30383e7380000e001c066006600500e00d7fffffffffff0000000000fffffe000000000000001fffe00000000000383e00000003c3c00383e0301c0007000c60606060440070c7
  | 0, 5 => 0xff01fe0000000000000000007ffffffffffffffffffe0003fc00000000000000000000383e00000000000007fffffffffffffff00001c00380cc00cc00a01c01ae0001c003801e001e00181c1f39f8e300000003fffc000000739687fff8e721cd0000000000000000
  | 0, 6 => 0x3f00000000f0f0000000e0f9c007e00000001fffe000001c1f38000038007003fc03fc03c3fc07f8000707c00000007fff80707c060000e001c00ff00f000c0ff01fe0001fe03fc00001fffe01fe001bf003fff80000000000000000007e078f831f180000000000f8318
  | 0, 7 => 0x3f0e001c00f0f0f0f0cce0f9ce07e001f0039818181811001c31fffffffffffffffc000003ffffc7fff80000000000000000000000ffff00000000000000000fffe000001fe03fc00001fe0001fe0018000383e00000003fffc03fff837fff8f83fffffff80007f8f83f9
  | 0, 8 => 0xff01fe0f000f000c0e001ce07e1c1f383800000000000000038003f3f00000003fffc03f3f0301c0007000c78787878660070c70000e0f9c1c0000ffffffe0f80ffffe00000000001fffffe00001c0fc383e7073c3c3c3c3338007380007f80ff00000000000000000
  | 0, 9 => 0xe001c00f000f000c0e001ce07fe0003ffe0001fffe01fffc1bfffc038006303030302200386381f87ffcffe7ffffffffffffcff038000e0018ccccccccaa00e18e07e1c003801fffffe01e1c1f39c0003ffffffc0003fffffc00003fe078f831f187878787998f8318
  | 0, 10 => 0x3f0e0f9c1cc0c0c0c08800e18e00003800701999999995438035c0e0003e0063030303c22003e6381ffff8000f807fff8007ff8006fc0000000000000000000fffe01fffe0000001fffe000001fe03e00fc38007003c3c3c0030383e7381f800000007ff80000007ffcf8
  | 0, 11 => 0xe38c1ce439a0000000000000001c71801c0031999981811039cb5c000383e70000003fffc0383e0301f8707ce0e7f807f80787000e7e3801ce4018c0c0cccc881ce58e07e001f003999ff99ff5e01f31c0003fc00003fc03fc0003fc07f00000e001c07f806600507f80ff
  | 0, 12 => 0xfc0000000000000000000fffe0007e1c1f3839e001e00181c0039fffff83e7070000000000000000000000000007fff80000000000003f0e0f9c1cf0f0000000e0f9c007e03e0c7c7e1e01e1e67c1f38000000000000000000000383e007fff80000007fff8000000e72d0
  | 0, 13 => 0xffff0000000ffffffffff00000007e1c1f3839fffe000001c1f3800003fc07f83fc03fc03c38007380007000e007f807f80787000e7000000fe01fff0000ff0fff01f000000000001fe01fe01e1fe03e000038007003c3c3c3c3338007381c0707c00c7878787866707cc7
  | 0, 14 => 0xff01fe0f0f0f0f0cce001ce07e1c1f38380000000000000000000383e70000003c3c00383e0371c60e721cd7fff8000000e72d0e38c00e0018ccccccccaa1ce5aff801fe000000001fe0001fffc1bf03ffc1ff8cfc3cfc3dcffc19c00007000e007ffff878667f80ff
  | 0, 15 => 0xe3801ce4018ccccccccaa1ce58e00000000001fffffffffffe03e00e00038006303030302200386380007000e007ffffffffff000e703f0fff9ffcfff0fff0fcfff9fe07e1c1f38381e1e1e1e663e0c63f03f801f00fc03fc03f0f801f3f1c60e721cd7fffffffff8e72d7
  | 1, 0 => 0x3f000f801cc0c0c0c08800f98e0001fe03fc1fe00000001fe03e38e007390063c3c3ffff307396380007f8000000007fff807f8006fc00fffffe00000000000000001ffffc7ff8fe0000000001c7fca00fc0038006333333332a803863fe007fff0007fff80007f8000f9
  | 1, 1 => 0xe38c1ce439acccc0000001ce5a007ffffffffffffffffffe0003fff0000007ffc00000003fffff8081f8007000c7878606044707ce70000ff01fe0cc00cc00a01c01aff801c1f00000001e1e001fffc180003fc07f8003fc03fc3c03f8001ffffff0007fffffff800000fe
  | 1, 2 => 0xfffffffffffff00ff00f0ff01fe0001fe03fc1fffe000001fe03e3fffc0000003fffc00000383e707e3fff8fff380000000007f8f380000fffffffffff000000fffff0000000000000001fffe01c1f0000fc0038006303c303022003e63fe007fff00000007fff807f8006
  | 1, 3 => 0xffff1cfe39fccffccffaf1cffae07e1c1f38380001e1e001c1f01bffff83e0003ffffc3c003fffff7fff807f00f8066006605007200fffffffffff0000ffff00fffe0dfffe0003ffffffe0001ffffffe40ffc0000003fffc0000000007c7e007fffff000007fff807fff06
  | 1, 4 => 0xffffffffff00000e00e1c0338086060606089c03080000383e0003ffffffffff83e037e007fffff07f807ffff87ffffffc0f1f063e30c0c0c0c221c0421ff1839fc735999999ff5439ff5ffe3c7f98fef33333332a87f9effe00000000000007fff807fff00
  | 1, 5 => 0x3801ce439ac0c0ccccaa00e18fc70001c0031818181811039cb1ffe3c7f98fef3f3f3f3eec7f9efffff8e7f1cfe6666666550e7fd7fffffffe000ffffffff00fffffdfffe0000001fffffffffffffffffffc7390e6b33333332a87396b80000e721cd66006666550e00d7
  | 1, 6 => 0xffffff01fe0ffffff00f0fffffff801c1f00000000000001fffc03f003ffffffc0003fffffffff8380007f8dff2ff807f99faff80ff1c00e31bc603300333350e31a500001c6038c066006600a1c600a00fff83e7073ffffc3c33383e7f8e39f18de328000000000718d28
  | 1, 7 => 0x3ff0001fffffffffffff0001ffffffc1f3839ffffe1e199fffffc0ffffc07ffffffffc03fffc07f80000000ff07f800000780000f91c73e31bc653333333355e31a51fffffffffff999999995439cb5c0003fc07f800000000003fc0007fff80000007ffffffffffffff8
  | 1, 8 => 0xe38c1ce439ac0c0c0c08800e18e0000000000000000000000000000003ffffffffffffffffffffffffff80000000000000000000000fc00fffe01f0000ffff0ffffe0df801ffffffe0001fffe01fffc180fc3fffffffc3c3ffffff83e738000707ce0e0000787866000007
  | 1, 9 => 0xfff0ffffc1cf0f0ffffccffffce00003800701fe01fe01e1fe03fc00038c07180cccccccd578c0147fffffffffff878787866707ce7fc00fffe0000000000000fffe0007fe01ffffffffe01fffe0003e401c38067010cccccccd57806107fc78e721cd67e7e666550ff3df
  | 1, 10 => 0xfc001f0600000000f0f001f06000001ffffffffe01fffffffe03fc0003fc07f800003fc03c000003fe007fff00000007878007fff06e0001ce4380cc00cccca01ce5aff80039c80000001999801fffc180003fc07f83fc03fc03c07006b81c00e701cc7ff87ff87e0e70d7
  | 1, 11 => 0xfc00e0f80000000ffff00fffe0c38e7c0338086666606089c634a3f03ffff8f8c0003fffc03fff8300007f80ff07fffffffffffffff00000000000ff00ff00f0ff01fe07e001c0031e1e1e1e199c1f39ffffc03f807ffffffffffc03f807fff8e721cd667fe666550e7fd7
  | 1, 12 => 0x3fffffffffffff0000ff0001fe07e1c1f3839999999995401c31ff03c7c18f8ffffffffffc7c18c01c00e701cc66606660540e70d7ffff00fe01f00ff00000000fe01fffe0000001fe00000001ffffe3ffffffffffc0000000003fff807e078f801f007878780180f8318
  | 1, 13 => 0xffff1ce439affffffffff1ce5ae07e1c1f38380000000001c1f0038ffc7390e6bffff3332a87397f800000000007fff80007f8000f9e38c1c00380cccccc00a01ce5aff81e3e0c7c61e001e00603e0063f003ffff0700003ffff33fff83f1c60e721cd00006666000e7206
  | 1, 14 => 0xfc00ff01fe0ff00ff00f0fffffe000000000000000000001fe000071cf8c6f1940000cccc038c68001c0007000c6060606044707cc7fc000000000ffff000000fffff1f801fffc001fe01fffe01fffff80fc383e7073fffffffffc0386380007ffffff8000000000000000
  | 1, 15 => 0xfc0f0006003000f000f03000601f801ffc80000001ff9801fffc1bf003fc000000003fffc03fff8301f8707ce0e78787ffffff07ce7fc0ffffe3e30000ffff00fffe3c070039c0731999999995439c35ffffc7390e6800000000000000071c60e721cd66006600500e00d7
  | 2, 0 => 0xfffffffffff0000000000fffff1f801ffffffe0001fffe01fffc1f8e307390e6bfc03fc03c07006bffc67fff1cd66667fffd57fffd7ffff00f801c00ff00f00c00fe0007fe0003fc1fffe0001e00003e400038c6f194cccccccd578c69471c60ff21fd67e667e65d0ff2df
  | 2, 1 => 0x1f063e300000f0f330000000001c1f3801fe01ffffe1c1f39c0fc383ff07fc3c3c3ff3f83e738000707ce0e0000787866707c070000e301c60ffffffffffe30051c71839c8735ffff9999fe39cbfffe3c7f98fef33333332a87396b80007ffffffffffffffff800007
  | 2, 2 => 0xffff1cfe39fccccccccaa1ce5afc71839fc73f999999ff5e39cb5ffffc7390e6bffff3332abffffffff800000007ff80000007ffff803f0fff9ffc0000000000000001ffffffffffffffffffffffe03fffffc0000003c3c000000383e707fc67fff1cd7fffffffffffffd7
  | 2, 3 => 0xfc00ff01fe00000000000fffe01ffe1c1f3839e1e1e1e199ffff9c000000000003c3c3c3ccc7c18c01ff800000fffff80007f8000f903f00000000ffffffffffe0f9c000003800701fffffffffffe03fc0e0383e0063ffffffffff83e63fffff07ce0e7fffffffffffffff
  | 2, 4 => 0x3f0e0f9c1cfffff0f0ffe0f9fe0001fffc0000001fffe0000001871cf8c6f194c0c0c0c1138061070000e001c066006600500e72d7fc00fffffe0fffffffffffffffe0001fff00000001ffe001fff0180fc383e7073ffffffffff83e707e007fffff000007fff807fff06
  | 2, 5 => 0xfffffff0000ffff0000000dc00039c8734000199995439c81ff03c00000003c3c0000007c18c71c60e721cd66667fffff8e72d7fc00fffe0000000cccc00fffe0dfffffe00001fffffe0001fffffbfffc0000003fffc000003fff807e007fffe3280007fffaaffff06
  | 2, 6 => 0xe38c1ce439af0f0f0f0cc00e18e00003800701fe01fe01e038035c0fc383e7073c3c3c3c330038638000007f00f8000007f87800000fc00fffffe00000fffff0fffe0ffffe01fc03e000001fe0001fc000ffc0000e6bfffc0002a80007c81f8707ce0e7ffffffffff000e7
  | 2, 7 => 0xfc0f1f063e300000f0f001f0601f81e38087041e1e1818443e0c600003fffff800003ffffc0000038000707ce007ffffffffff07ce7fc0f1f063e30f0f0000001f0630070001c0031999999995439cb5c0003fc07f83fffffffffc7006b80000e001c07fffe666557f80ff
  | 2, 8 => 0x3f0e0f9c1cffffffffffe0f80df801fffc00000000000000000000fff83e7fffffffc3c3ff83e7fffff8e721cd7fffe666550e72d7e38c1ce439a0000ffff001ce40df801fe000000000000001fffc000fc38007003ffffffffff83e73fe007e7e00000007e7e007fff06
  | 2, 9 => 0xff8c1ce439accccccccaa1ce5affffe0000001fe00000001fe03e00ffc0007fffffffffffffffffffe060f831c106060787910f831003f00001c1cf0f00000cc0001c207e00003839fffe0001fe000387fffc0000003333000000073968000000000007fff8000007ffff8
  | 2, 10 => 0xfffffff000000000000000ffffe00000019998000001ffff4000007c00f833c033c02c07c06ff0000e721c066666666550e72d70000ff01fe0ff0fff0ff3ff07fffffe0000001fffe0001ffffffe78ffc7390e7f33ff3332bc7396b80007f80ff07fffff807fff80ff
  | 2, 11 => 0xfc0000000000000ffff00fffe0c071801c0735999981815401c35ff00380000000003c00003fff8300007f80ff07f99ff99faff8dff00001c00380ccccccccaa1ce5ae07e1fff3ff9fe01fe01e1fe03fc0fc383e7073ffffffffffffffffe007ffc00000007ff8007fff06
  | 2, 12 => 0xf00003e30f0f000033000031f801fffc0000001fffe01c1f0180e307000e6b33333002a87006bfffffffffff80000000007fff06ffff00fe01f0000000000000001ff180000001ff98000001ffffe00e0383e00633333fffeab83e638000707ce007878787866707ce7
  | 2, 13 => 0xff01fe0ffffffffffe001cfc71801c0031ffffe1e19839cb5ffffc000000003fc00000003f807fff807f00f8078007806007c0003f000e0018ffffccccaae0f9cfc7f839f873d99f999f95c39fb5ffffffffffffffffffffff83e7380007000e007fffffffffff80ff
  | 2, 14 => 0x1fff00000000ff000003ffffffffffffffffffffe39cb5ff003fff8003fffffffffffff8371c60e001c07fffff80780e72d7ffff000001fffff00000ffffff1ff183fcc73599999f9f543fcf5f8e307390e6b33333332a803863ffffffff00000007fff807fff06
  | 2, 15 => 0x3f0ff01fe0fff0ff00f0fff9fe07e1c1f3839e7e7e7e7bbc7f7bc71c38c6f010c0c0cccd138c6900e39f18de32998019802871802803f0e3fbc7df0f0f3f3dde0f9ce07e1c1f3839fffffffffe0000000003fc07f8333333332a87006bf1c60e721cd66666666550e00d7
  | 3, 0 => 0xe0001ce4380ff00fffff01ce5aff801fffc0000001fffffffffc1c00000000003fffffffffc0007cfe007fff00000007f80007fff06ffff0000000ffff00000000000007e1c1f3839e1ffe1ff9fc1ff9fffffffffffffffc0003fc0007c81ff8000fff8000000000000000
  | 3, 1 => 0xe38c1ce439acfcfcfcfbb1fe7be07fe000003e01fe00001e0000038ff3f3f7e7bfffffffffff3f7b81f8007000c7ffffffffff07ce7e38cffe5ffaffffffffffffe5fffffffffc0000000000000000003f003fff8003fffffffffffffff8000000000000007fff807fff06
  | 3, 2 => 0x3ff0001fffffff0000000001f1c71e39c87f79f9f99997639cb7ffffc0000003c3c0000003ffff07e000e7200000007fff807fff060000ff01fe0ffffffffff0000000001fe03fc1fffffffffffe001bf003fffff800000000000000007e007fff1f180007fff99ffff06
  | 3, 3 => 0x3ff0000000ffff0000ff0001f00000000000001fe01fe1e01fc03ffc3ffff073ffffffffffffff3f1c60e001c066666666550e72d7fc00fffe0000000ffff001ce40dfffffffc001fffe000001ffffe00fcf83e71f7cfcfc3c37783e77fe0000000000000000000000000
  | 3, 4 => 0xf0f0f0f0cce0f9ce38e7c6038c066666600a1c634a3fffffc07f83fffffffffffffff80007f80ff07f807fffffff80fffffffffe000fffffffffffffffc00e1c6338c866606660a9c630a3f003fff80000003fffc03fff807fff8e721cd66666666550e72d7
  | 3, 5 => 0xffff1ce439afffffffffffffffe07fffe03ffffffe0001fe0003e4000000000000003fffffc00003f1c60e721cd667fe67fd78e7fd703fffffffff00ffffffff00000fff1e39cc737999f999f5639cf5c0003ffffffffffffffffc0007f81ff8000e0e7fff8000660000f9
  | 3, 6 => 0x70e019c04ffffffffffe01841f81e3e0c7c60000000000000003fffc039006803fc03302803f8001fff07ce0ff87ff87867f07ce703ffe31bfffffff3333ff0001f3fffe3800701980198014038035c0ffc7c1fffffffc3c3ffc0007cfe000f831f007800787980f8318
  | 3, 7 => 0xff01fe0ffffffffffff01f00001fe0ffc7fe01fe1fe7fe03ff8e307390e680000000000739007ffffffffff80007fffff800007e38c1fe63fbcccccfcfbb1ce5ae38e7c6378ca6666000001c634a00003ffe7f83fc03ffc3c3ffe7f81f8707ce0e00007fff80707c06
  | 3, 8 => 0x3333333355e31a51ffffffff839ffffffff99ffffffffc3ffffff3ffc3fffff3ffffff1c67ff2ffd7fe67fe67d7ff2ff03f0fff9c1cf0f0fff0ccfff9cfc7f9f9fbf3df9f9f9f9ddf9fbdffe307390e6b33333332abfffebf1c67ffffffe6667fffff8e72d7
  | 3, 9 => 0xfffffffffffffffccccaaffffffffffffffffff9f9f9f9ddf9fbdfffff83e7073c3c3c3c33383e73ffffffffffff8007800607000e7fc000000000fffffffffffffe01ff19fffc7340000000000000003ffc3ffff0700000000000000007ffffffffffffffffffff800000
  | 3, 10 => 0xfffcfffff9efcfcffffeeffffefffffc1f38380000000000000003f003fff800000033330007390371c60e721cd7fffffffffffffffff8c0000000cccc000000ffffa1f801fffc0000001fffe0000000000000000003fffffffffffffffffffffff1cd7fffffffd57fffff
  | 3, 11 => 0xe3fcfffdffefffcfffcfefffdfff801ffff801e001ffff81ffff9c0fc003e007003c003c03003e007ffff07ce0e7fff8000007ffff8fffffffffffffccffccfaffe5fe000000000000000000001fffffff0000000003fffc000003fff807e00007f0000000007f80007f00
  | 3, 12 => 0x730001c653333000055000051fffffffffff9999ffff55ffff5ffffffffffffc3c000000383e707e007fff0007fffffffff80000003f0e0f9c1cfff0f0f0ccfff9fffffffff3ff9ffffffe1f9fffffff003fff80000003c3c00383e037ffffffffffffffffffffffff06
  | 3, 13 => 0xff00000ffffffffffff000c07fe0003ffe00000000000003e400038c6f1940000cccd54000007ffffff2ffd7fffffe67d7fffffffffffffffffffff0f0ccffffffffe1ffff8380001fffe01fffc1bfffffffffffffc3ffc3f3ffe7ffffffffffffff800000007f80f8
  | 3, 14 => 0xfffffffffe0fffffffff0ffffffffe1fffc001e1e1fffe01ffff980fc3ffe7ff3c3c3c3c33383e73ffffffffffff8787fffe67fffe703ff0001fffffffffffff0001f3c7fe39cbfffffff9999fe39cbffffc3ffff073c3c3c3c33383e73fffff000e007ffff800607fffff
  | 3, 15 => 0xff8cfffe39accccccccaa1ce5afffffffffffffe01ffffe1fffffffffffffffffffffffffffffffc7ffffe7efcf7ffffe7e777ffffffc00fffe0000000ff0000ff000dffffffffffffffffe01e1fffffff003fffff83fc03fc03c3fc07ffffffffffff8000787800707c06
  | 4, 0 => 0x1f003e00f000f00301f0031fffffe03fc1fffe000001ffffe3ffffffffffffffffffc03fffff7ff8000000078780000007fffe0ff8cffffffaffccfffffafffffffffffe03fc1fe01fe01e1fe03fffffffc07f800000000000000007ffffffffff80007f80007f8006
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xdadfffb7fffffffffffffff6fff67956deedbffffffffffedbdf1ffffd2522483fffd555403ffffd7e907fff0002aaaffff807fff46dadfffb7fffffffffffffff6ffffa409290000aaaaaaaa01fffd089fc393e7273c3c3c3c33393e73fffffffffffd55555557fc948bd
  | 0, 1 => 0x924a9297257ffffffffff494e00912ada41b51d4018001016c43ffffffffffffeaaaaaaabfe4a45eed6fffdbfffffffffffffffb7ffffff4948920ffff555500fffff56ff5edffdbfffffffffffdbff9f4b3afaddf7ffffffffffdf5beba44aa4804907f802a80007f90fa
  | 0, 2 => 0xf100bef60005555ffff007dee8c912bfe43fd1fe01fe01e1fe43fc9e8393e12634343c3c22393e63ed6fbed27dd77776666555f32ffb7faf6ffedfffffffffffedffcffa41fffc000aaabfffe01fffd18948001200000000000000024005bf55b7fb6fffffffffffb6ffc7
  | 0, 3 => 0x27f064e8c98e0e0c0c088a4f1cfb5be9201241fffeaaaa01fedfebffffffffffeaaaaaaabfe4a45e9297f27c1b1ad2d787819f27c5ee38c3ce479accccccccaa3ce5ae4fc049f093981e181e11849f31edda8037805c03fc03fc3c03780016f8000fffd55500007f8000b9
  | 0, 4 => 0xfdb54948920ff55555500fffff49001fe40000aa01fe0001fe411896c393e7223c143c3c30393e73a0421e103c466006600501e10d76db56d68da80000000000b6b1ff2495252e4affffffffffe929c00948393e00014143c3c00393e2311c0127024c60606060441270c7
  | 0, 5 => 0x4895ff21fe8aa00aa00f092017a04956d6edbe01555555fe000016d48101200015555555403b7fa1000000000002aaaaaaa8036b74248957d20fa8ee00cc00a0be21fe4b61c8d3911e0a1e0a181c9f39fcf382100403fffd555401f7be97ffffffffffd55555557fc948bd
  | 0, 6 => 0x27f04048800f0f0505000e4f9c56ff48091001fffeaaaa01dbff892257fc87fa3fc03fc03c3fc87fda907b7f0002aaaffff8076ff464895ed21da8ff00f500c0ff21ffb5bfff6fffffffffffffffedffff483fff80000002aaa8024a402240284800900000000000090018
  | 0, 7 => 0x27f0e4f9c9cf0f0f0f0cce4f9ce4fc049f093981c181c11849e31fffffffffffffffffffffffffffffffa4a449055550000004948b8ffff4948920ffff555500fffff4912bfe43fd1fe01fe01e1fe43fc948393e00015557d7d403b7fa3256f8480fffd55500007f8900b9
  | 0, 8 => 0x4895ff21fe8fa00fa00f0f621ff6ff5edffdbf55555555ff012297d483fbf80015557fffc03f7fa311e05278a4e78787878663274c7b520f6ff6df5555ffffffedfe8ffffe929124155540000012522e09fc393e7273c3c3c3c33393e73ed6fffdbfffd55555557fc900bd
  | 0, 9 => 0x90e421c88f000f000c0e421ce05be0003ffffffeaaabfedadfeffffdb7a36e3abab030222dbc7ffffffffffffffffffffffffffffa38834e469accccccccaa2ce58f6ff5ecd3d91fffffeabe1dbff9c0002daddb7c0002aaabfc00002ec078d831b187878787998d8318
  | 0, 10 => 0x27f0e4f9c9ce0e0e0e0cca4f1cf85187948f35999999995478cb5c9e8093e1263034303c22093e63a5257f9000baad57f8007ff9046fdb54948920ff55555500fffff5fffe9291241fffeaaaa01ffffe89fc391a7223c3c3c1430393e73b7faa4a44907ff82aa8007ffcfa
  | 0, 11 => 0xf3cebef77dfaaaaaaaaff10812bc71859c0b31999989891079cb5ed6c3dbffb23fd57ffffc3b7ff3dbfd7b7ff6fffd57fd57ff6d8e7e3803ce4498c4c4cccc883ce58f6fd469fcd3f99ff99ff5e59ff1d2257fc82483fc03fc0003fc87f244abe907d47f806e80507f90ff
  | 0, 12 => 0xffff4948920ffff555500fffff44fe1c9f3939e141e14199c9639fffffffffffeaaaaaaabfe4a45ec925494b92bffffffffffa4a70027f0e4f9c9cf0f0f0f0cce4f9ce4fe0a49d487e1e0b4b467c9f38894810120001414141400393e217fffa4a44907fffaaaa807ffffa
  | 0, 13 => 0xffffdbdfb77ffffffffffdbdf716ff5edffdbfffffffffffdbff9d2257fc87fa3fc03fc03c3fc87f80487b10f647f807f80787690e748954996937ff0055aa0fff21f4912bb6036c1fe01fe01e1fe43e80b4392c7273c3c3c3c33391a7393f0727ca4e7878787866727cc7
  | 0, 14 => 0xdadfffb7ffffafafafafff669fe4fe1c9f3939414141419901229496c393e7223c143c3c30393e73f9e75f7bbefffffffffffbef7d7e38c3ce479accccccccaa3ce5affa41fed0000aaabfeaa01fffd1b607f6c1ed8cfc3cfc3dcf6c19c6d6ff6d8ede7ffffafae67fb7ff
  | 0, 15 => 0xe3883ce469accccccccaa3ce58fb5bfb72f6effffffffffffedfe89e8193a1263030303022293c63c96d7b5bf6ffffffffffff6b7e76ff5fff9ffcfff0fff0fcfff9fe4fe1c9f39394b4b4b4b99132e96426b909f22fc03fc03f0f909f3f9e75f7bbefffffffffffbef7d7
  | 1, 0 => 0x27a024e8498c0c0c0c08824f18e912bfe43fd1fe01fe01e1fe43ffcf02fbdd273d7d7ffff31f7be3ec007fdb0002aaaffff807fb746fffffffffffaaaaaaaaff92917a5a62829104000000000010520a2dfe9d3b3a6bbbbb3332aab3d73fe907fff0000000555500494804
  | 1, 1 => 0xe38c3ce479accccccccaa3ce5ae05bf6d6ffff55555555fe0002f7f4812525b7d55555557fffffa193f8327464c7878686844727ce74895ff21fe8ee00ee00f0be21fffa41dbf0000aaabebea01fffd192257fc87fa2a956a957c2493de816fdb5b49055555555000000bc
  | 1, 2 => 0xfffffffffffffaaffaaffffb1ffb5bfff6fffffffffffffffedffffffd2522483fffd555403ffffd261aa48449000000000004908380000b6b76df5555ffffff6d6e8f6a41a5bc000aaabfffe01dbfd089f8093a126303c303422093e63fe907fff0002aaaffff807fff46
  | 1, 3 => 0xf7ee3cfe79fccffccffaf3cffae4fe1c9f3939e1e1e1e199c9f39fffffb7e2483ffffd7d403fffff5bb5006f00b8077007707806a00ffffffffffffffffffffffffffffffe9293ffffffeaaabffffffec0b7c0002482aaa80000000005c7edaffffff47faafffff87fffff
  | 1, 4 => 0x924a9297257ffffffffff494e0008e180330086060606089803082ddabdbfc95fffffffffffb7fa37edaffffff47faafffff87fffffd80f1b063630e0e0e0e331a0431ef5879fcf3599bb99ff5479ff5fae34f791eeb33333332a8fb96ffe906def0002aaaffff807fff42
  | 1, 5 => 0x238034e469ac0c0c8c8aa24e18fc70059c0931898989891079cb1fee3cff99fef3f3f3f3eecff9eff3d61e763cd66666666551e7ad7fffffffe920ffffffff00fffffdfffe9291241fffeaaaa01ffffebfffdf7b3eebbbbb3332aafbd7fa0421e523cd66006644551e10d7
  | 1, 6 => 0xffffff69fe8ffffff55f0fffffffa41dbf0000aaabebea01fffd1bf483fffdb7d5557fffffffffa3a44aff99ff6ff807f917aff90ff1c31c31b8603311333350c31a50102386030c066006600a18600a09fff93e76f3ebebc3c33393e7f8618a0844100000000000410828
  | 1, 7 => 0x2df0001fffaaaa0000ff000173ffffdbf3b79ffffebeb99fffffd2b7ffc87ffffeabfc03fffc87f804a8000ff455000000780000b91c73c31b8653333333355c31a51fffffffffffddddddddff7debfd2257fc87fa3fc03fc03c3fc87fffffedefdbbfffffffffffffffa
  | 1, 8 => 0xe38c3ce479ac8c8c8c8aa34e1af2495252e4affffffffffe929c000002daddb7d5557fffffdb5ba3ffffedefdbbd55555557fc948b8fd20fffe0175555ffff0ffffe8dfa41fffedbeaaabfffffffffd1c9fc3dbffb7fc3c3ebebff93e7380005258a4e0000505066000005
  | 1, 9 => 0xfff0ffffc9cf5f5ffffccffffce912bfe43fd1fe01fe01e1fe43fc614f0c4e194cccccccd570c2947fffffffffffd7d7d7d7ffb7cfffd20fffe0005555ffff00fffe8c05be012ffff55540155fe0002e451cb086e114cccccccd57046907dc79ef23dd67e7e6e6d51ff3df
  | 1, 10 => 0xd8001b0600005050f0f001b0600912bff6fffffe01ff55fffe43fc0002d885b200002a803c000002fe907fff0002aaaffff807fff46e1843ce4788cc44cccca03ce5affa40fbd8000aaabbbba01fffd192257fc87fa3fc03fc03c3fc87fb1e25f78bee7ff87ff87e3ef4d7
  | 1, 11 => 0xfd20fffe0005555ffff00fffe8c38e7823304866666262898634a3f4bffff8d8d7d7ffffccffffaf244aff90ff47faaffaaf87fb7ff0000000000055005500006d20844fe1c9f3939e1e1e1e199c9f39eddaa4b7c95ffffffffffd277807bf71e763cd667fe66ed51e7fd7
  | 1, 12 => 0x2df2421fffaaaa0000ff00017b6ff5edffdbfddddddddff59eb9f693e6e5cddffffffffffd6d38c31c21e703cc66606660541e70d7b76a00de01700ff00ff0f00de01fffe9291241fffeaaaa01ffffebffffffffffffffffffffffffffec078d801b007878782980d8318
  | 1, 13 => 0xffffffffffffffffffffffffffe4fe1c9f3939e1e1e1e199c9f39f8f7cf393eebbbbb3332a8f397f800000000000000000000000000e38c3c60788cccccc44a03ce5afb01e360c6c61e141e1466360063f483fffd2715557ffff33fffa3f1c61e723cd66666666551e72d7
  | 1, 14 => 0xfdb5ff69fe8ff55ff55f0fffffe90009200000aa00aa0001fe410871cf0c6e194cccccccd570c69413d0327424c6868686844727cc7ffff4948920ffff555500fffff5fb6bfffd241feabfffe01fffffadfebdbffb7fffffffffffb7ff380005b5bb6f800055557f800005
  | 1, 15 => 0x900a0006003000f000f03000601fa41ffd8000aaabffba01fffd1bf483fff80015557fffc03fffa313f8727ce4e7878787866727ce7fd25fffe1205555ffff00fffebdc71879c8f35999999995479cb5ffffdf7b3eeaaaaa2222aa4a45ef1c61e723cd66446644551e50d7
  | 2, 0 => 0x6db56d68da80000000000b6b1fffa41fffc910aaabfffe01fffd1fcf3afbddf7ffeabfeabfdf686bffd67fff3cd6eeeffffd57fffd7b76a00d801400ff00f50c00de0005be0003fd155540001e00002e40002084c1144444cccd550428075c69ff23fd67e667e65d1ff2df
  | 2, 1 => 0x120624300000a0a330000016b61edffd91feabffffe1dbff9c9fc393ff27fc3c3c3eb3f93e739290727ca4e2828787866727c479a5bd397a77ffffffffffcb4e51c71879c8f35999999995479cb5fee3cff99fef3b3b3b3aecfb96fc9255b5bb6fffffffffffa4a705
  | 2, 2 => 0xf7ee3cfe79fcceecceeaf3cf5afc71879ecf3f999999dd5e79cb5ffffdf7b3eebffff7776abffffffffaa4a44907ffaaaaa807ffffa6ff5fff9ffcaaa0aaa0fc92917bffffffffffffffffffffffffffffffd2522483ebe9414003dbe7d7ff77fffbefffffffffffffffd7
  | 2, 3 => 0xfdb5ff69fe8ff55ff55f0ffffffffe1dbf3939ebebebeb99ffff9c000000000001414141400241800125000000b8055000007800000b7fad2dfa57ffffffffffedffc5b5bfff6fffffffffffffffedffedfabdbfdb7fffffffffffb7fe3fffffffffffffffffffffffffff
  | 2, 4 => 0x27f0e4f9c9cf0f0f0f0cce4f9ce00016d6c000000155540000001071cf0c6e194c8c8c8c9570861470c21e303c466226622501e72d7ffffffffffffffffffffffffffeda41fff0000aaa1ffe001fff11adfebdbffb7fffffffffffb7ff3fffffffffffffffffffffffffff
  | 2, 5 => 0xb6b76df0000aaaaff00000bc20079c8d34888999995479c91f603c24004803c3c1414006c18c71c61e723cd66666666551e72d7fd20fffe0005555ffff00fffe8dfffffed1241fffffeaa01fffffbfffd2522483fffd555403ffffd7e907fff822aaaaffffaaffff46
  | 2, 6 => 0xf3cebef77dffafafafaff74e9ae81097c42f91fe01fe01e0fa435c9fc393e7273c3c3c3c33393e738000004b00b8000005507800000fd20ffff6c85555fffff0fffe8f6ed401bc02e01fe01fe1e01bc000b7c0003eeaaaa80002a80005cdbfd7b7ff6ffffffffffff6ffe7
  | 2, 7 => 0xd80f1b063630f0f0f0f331b0631b01e32086441e1e1a1a44360c600002daddb200002aaabc000002dbfd7b7ff6ffffffffffff6ffe7d80f1b063630f0f0f0f331b0630470049c0931898989891059cb1f6b7ffedfffffffffffffffdbffed6fbed27dd7fffeeeed57fb7ff
  | 2, 8 => 0xb7faf6ffedfffffffffffedffcffed5fffe4af55555555ff2520109fff93e7fffebebc3c3ff93e7fffffbef67dd7fffeeeed57ffffff3cebef77dfffffffffff7defaffa41fed0000aaabfeaa01fffd1adfebdbffb7fffffffffffb7ff3fe907efe0002aaafefe807fff46
  | 2, 9 => 0xffac7dec79accccccccaabef5affffe9291241ff54aa0001ff63e80b7c0007ffffffd5557fdb5bfdec060d8318106868787910d831002d00001c9ca0a00000cc00014205b40003dbf55540001fe000287fffd2522483bbb9111002fbd7d000000000002aaaaaaa8036b742
  | 2, 10 => 0x2420488000000000000000bfffe9291241fffeaaaa01ffffe92214fc81fa33c033c02c0fc86ff1c61e723cd66666666551e72d74895ff21fe8ff05ff05f0ff27fffffe9291241fffeaaaa01ffffeb8f38f391e7f33bb3332bcf396ba44aff90ff47f807f80787f90ff
  | 2, 11 => 0xfd2049480005555555500fffe84471849c0f35919181815449c35ff483b5a00015557d55403fffa3244aff90ff47f88ff88f87f95ff40843c20788cc44cc44a03c65aedfebfff3ff9ff41ff41f9ff63fc9fc393e7273d7d7d7d733b7ff3fe907ffc0002aaafffa807fff46
  | 2, 12 => 0xf00003630a0a000033000031fa41fffc000aaabfffe01fffd190a30f081e6b32233002a8f086bb6dab6b46d400000000005b58ffb76a00de01700aa00aa0f009001ff7a9291241ffbaaaaa01ffffeadea3dbf9a6b7777fffeabb7fe393f8727ce4e7878787866727ce7
  | 2, 13 => 0xdadfffb7fffffffffffffff6fffe79d59e2b39ffffebeb98fbdf5edda8012000003fc015400037805bb5006f00b807d007d07806c00b7fa74ece9affffddddaaedffcfcfd879f8f3d99f999f95c79fb5fffffffffffffffffffffffffffed6fffdbfffffffffffffffb7ff
  | 2, 14 => 0x16df00000000ff000003ffffffffffffffffffffffffffffdabfffc95ffffffffffffffa379e75f30be47fffffaaf83ef7d7ffff4948937ffff55550ffffff5f7187fccf359b9b9f9f547fcf5f8e30f391e6b33333332a8f396bffffffff4907fffffff807ffffe
  | 2, 15 => 0x6ff5ff69fe8fff0ff50f0fff9fe4fe1c9f3939e3e3e3e399cbf79c71c30c6e010c4c4cccd130c6900e39e18dc32999119912ae1882827f0e6fbcddf0f0f2f2dde4f9cf6ff5edffdbfffffffffff93be976b7ffedffffbbbbbbbbfef997ff1c61e723cd66666666551e72d7
  | 3, 0 => 0xf184bef77c8ff55fffff07defaffa41fffc000aaabfffe01fffd1a492a4a5c95ffffffffffd253807e907fff0002aaaffff807fff46ffff4948920ffff555500dbdf704fe1c9f3939e1ebe1eb99c9ff9fffffffffffeaaaaaaabfe4a45e816f8000fffd55500007f8000b9
  | 3, 1 => 0xe38c3ce479acdcdcdcdaa3de7ae0494000002e015400001e000003dffbfbfff7ffffffffffff7ffbdbfd7b7ff6ffffffffffff6ffe7fbdffff7fffffffffffffffeffffffffffd24155555554012522f3f483fff80015557fffc03fffa3000000000002aaaaaaa8036b742
  | 3, 2 => 0x2df0001fffaaaa0000ff000173c71e79c8ff79d9d99997679cb7ffffd2522483fffd555403ffffd7e907fff0002aaaffff807fff46dadfffb7fffffffffffffdb4f7bb5bfff6fffffffffffffffedffff6d7fffffa2a802aaabc24a45efe907fff121aaaaffff99ffff46
  | 3, 3 => 0x2df0001b77aaaa0000ff0001700000000000000aa00aa00009c03ffebffffb7fffffffffffffff3f1c61e723cd66666666551e72d7fd20fffe0005555ffff00fffe8dfffffffd241fffffffe01fffff89fcf93e73f7cbcbc3c37793e77fe9024a40000000000000494800
  | 3, 4 => 0x505050500064688438e786130c066666622a18634a3ffffffffffffffffffffffffffa44aff90ff47f807f80787f90ffffffffffb77fffffffffffffffc18e386330c866606660a98630a3f483fff80015557fffc03fffa37fffffffffff77777777fdf7aff
  | 3, 5 => 0xffffffffffffffffffffffffffe95bffe43fff55555401ff2402f40000000000000000000000000071c61e723cd666ee66ed51e77d7024ab6b76df00aaaaaaff00000be71c79ccf37999f999f5679cf5c0002daddb7c0002aaabfc00002816f8000ede55550000660000b9
  | 3, 6 => 0x967ad29fa57ffffffffffc95e41b01e360c6c61414141466240062dda8033004803fc0374280378013fd727ce4ff87d787867f27ce702df8213fffaaaa2222ff000173fffefad1f51dd559801417d63fc0b7c481fffeaaa8282bfc0005cec028d831b007828787980d8318
  | 3, 7 => 0xdadfffb7fffffffffffffff6ffe912bfe4ffd7fe01fe15e7fe43ff8e30f391e6b33333332a8f396bfffffffffffd55555557fc948bde38c3ee67dbcccccecebb3ce5ae38e786370ca66666666ab8634a1b6d7ffe7fa3fd43ffc3c3ffe7fdbfd7b7ff6ffffffffffff6ffe7
  | 3, 8 => 0x1111111100410a01ffffffffb79ffffffff99ffffffffd7ffffff3ffd7fffff3ffffff5cefff2ffd7fe67fe67d7ff2ff6ff0fff9c9cf5f0fff0ccfff9cfcff9f9fbf3df9f9f9f9ddf9fbdffeb1f7b1e6b77777776abfffebf1c65f7bbefe66677777f9e72d7
  | 3, 9 => 0xfffffffffffffffffffffffffffffffffffffffdfdfdfdfffdfbffffffb7e76f3ebebc3c333dbe7fffffffffffffd557d557ffb58ffff6adbdf257fffffffffffffe85ff59fffcf351111555555252257ffc3ffff2728282aaab324a452fffffffffffffffffffffedefbd
  | 3, 10 => 0xfffcfffff9efdfdffffeeffffefffffdbf3b7955554141992522f7f483fff80011113bbb802fbd2371c61e723cd6eeeeeeed53ef7d7ffac4948100dddd555500ffffa5fa41fffc000aaabfffe01b7bc12492a4a5c95ffffffffffdb5ba17fffffff7dd7fffffffd57fffff
  | 3, 11 => 0xeffdfffdffefffcfffcfefffdfffb61ffff911eaabffff81ffff9c9d80036005003c003c030036007ffff6fcede7ffffafae67ffffffffffffffffffeeffeefffff5fe00000000000000000000048410bfda92520003fffd555403fffa15a90006f000002a807f80006f00
  | 3, 12 => 0x5300018652222000055000051ffffffffffffffffffffffffffffffffffffffebebebebffdbe7fffb57fff92bffffffffffedef046ff5edf9dbcfff0f5f0ccfff9fffffffff3ff9ffffffebf9fffffff483fff80014143ebe803dbe237ffffffffffffffffffffffffff
  | 3, 13 => 0xda4affb7257ffffffffffff6e8c012a0001b5000000000000002e40002084c1140000888954000007ffffff6ffd7fffffeefd7ffffffffffffffffffffffffffffffffffe1ffff939ebebffff99ffff9ffffffffffffffebffebffffe7ffffffffffffffd57fd57fffd8ff
  | 3, 14 => 0xfffffffffe8fffffffff0ffffffffe1fffd001ebebfffe01ffff99bfd7ffe7ff3ebc3ebc3f3dbe7ffffffffffffffffffffffffffff92df9297fffffffffffff494f73c7be79cbfffdddd9999fe79cbffffc3ffff273c3c3ebeb33dbe73fffff6b4ed47ffffaaae07fffff
  | 3, 15 => 0xffacfffe79acccceeeeaabef5afffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefefdf7ffffefef77ffffffd20fffe0005500ffaa00ffb08dffffffffffffffffffffffffffff6d7fffffa3fc03feabc3fec7fffffffffffffd7d7d7d7ffb7cff
  | 4, 0 => 0x48051b003600f000f00301b0031fffffed3fd1fffffeabe1fffffffffffffffffffffffffffffffffff824a44007afaaaaa807fffe2ffbdffffffaffddfffffafffffffffffed3fd1ff55fe01e1ff63fffffffda7fa2aaaaa803c24a45efffffffffffffd57fd57fffd8ff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 107 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 107 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 520 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 520 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 520 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 520 then wireAt i else 0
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
  | 5 => 1
  | 6 => 67
  | 7 => 837
  | 8 => 551
  | 9 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xa1014a96
  | 6, 0 => 0xf01c8a0af00b7391efe26b5cef0d5e0cdeb3187cdaef25b7d5eedacbd3ff745fd1c28f8bc3623d29c34f7e96c1d316b4c08f8a83b3d276a7b213c428b0b3bbc1af311aadabf6a3179f44192f9e6ab0ee99ae75c4959aff4492ec62f18f69427f8bf11168885eb33c874ac22a84a25f638176ef8d8080e8317f8db411791ace27781d5961777dbebf72e286156ba6a15b5fc9eb835f0116585aecfd9b5ab6fbef581fcdba54ebdcaf51ca7868490f17c143c462a94045dc703fe5408c3a522b143954cf4a363634ab2d1375a92b5b0c0020bbe2671c595251136fa9610d70d6310cf5cb980aff9b5f09acb53607222a1f06c0046705c5db8a04becb9e031d5d1e
  | 6, 1 => 0xfb8921c7f7413a76f2798c39
  | 7, 0 => 0x13b0aa69137d159a126ee6ee1234443f12244500122291eb120d0f3e1105c6a510e7aa0c109319551079e579105fae6e0fca442a0facef040f951dac0f3ad1d20e657e930db22c3a0d69f8b30d3721ed0cff68d80cf472090cbe7aec0c51f0e90c0222b40b20270b0ac65b250a6e173a0a02153f0988679109380fd408c240fe0854c5ae077c0398074f5184074862a90703f3cf06ec477605f79f4605adbcb605809f57057cac940508f76c04efe59204bc7839046c664304685b8d04597f0c0430c5bf03a207df02efa85b02dd727602bc34270285c8da0239dd200218019b01c1d4af0184448501701e9d01520e1400ddacaa005fcfe3002d86b400173993
  | 7, 1 => 0x2650a4c82619d54a260f2fa52604191425a9658c255ab8c624e08d7224b2ba81247d0fd32472386923f4142323d66c0123abb3e7237cdf7522ee679722e83225223b4133222f34b621fca9e321d7624f218e6eda214d3cad2141864720e5525020cdd00120bf63c92095c482202fec44200418631f83d1e61e7de7211e4eeabc1e4bb9171daf3f791d5bf2cf1cd9d5571cbc0e2b1c9b82401c76082a1c234b381bf9dfd31bf5e1041bcfc3bf1ba3207c1b8667f21aa030a61a74c3591a20c47019d9ebef19a37236195e111b1939f47c193520121931313f17bf34b416d9da46161547e0160187df155b231b153e33c314a557e0148bcc9213f7d32513ecef13
  | 7, 2 => 0x35d2ac5934a6bbf3347febe23449995d342ef2dd341521d833a2557d335a973e32e4f5e43278888632607e9c31e4291431d5f72f31cb1f32314a160330be633530ba657c309f5c5330885a073061e1e030166e862f712a4e2f60310a2f30353c2f2ce4cc2f2788eb2f24dae12eecde952eeb9d9e2e5e87332e17c79a2dc2dfc42dc2b55f2d9f33e42d3c4e342cc7021e2c76e7bc2be875e42ba14e5f2b6264c42b46e2812b45ab802b41ce8e2a9d14172a7f57d22a3f643f29ef0c8229e3487529d8b8d129a0a3a4296f7d6829018c1128c747de28a985ec2899f5ac28727a4428124cda27b71d74279a93582792ed33278a8ea827658a0527085b0226bde4b6
  | 7, 3 => 0x4c76b6584c5c6bea4c350c634c24f2014a9105ab4a57a0524a47ad5a4a4638e34a3fadf24a1cc89e49dd75b749d14abc4982a83a497e448c48eba98648e27d6448d1af4748a074f047bf57b0472d534d468b8dc145f9c48845d30e8d45c7f0564543d72d44ea75fb449cab7f4424224d43c02be143b590c341f503d841e1cfe041dca50e4195e4594183e57e414c2a24410163bd4062af313f9a5c103ea5f0a53e87bd2c3e06d4c33dda2b833da1925e3d64600a3d2aaed03c7351063b7ba0d23aa6996f3a7021c33a13611739f0f12a39c157c7399419c3395d73d239170b0e390fc92637f4cfd03757743e375409f4373f049537235dc336e9b4de36c87d19
  | 7, 4 => 0x62ccf2c4625000bf6212ade96107235260ad96c66007cc165f76212f5ef28c9d5e588f0c5d81b6995d2738d75cc31b125c8581a55c35b7855bee5de45be9bf4c5bd210fe5b839fc65b5bdba75ac5551e5ab41cee5aa9b1995a2ad27059d3124059b2f5d35998ce0d59775ad458ff5b2158d2fcee5801c42a57896fd0577cac4657070c4f56d2ddef566cd1dc5627727b551f4622546fb41b53b5266e52d7e4e851fe637951b27c0b51755fe351588a9150f6596350d6549e508cb8124ff417044fe731ea4fe2b4ad4f9dc3754f794c924f3dc68f4f2eb7bd4f29e0d14e6f646e4ddd2f934dabed604d5727714d3320ad4d0eb2024cf7253d4cc975b84c9f7292
  | 7, 5 => 0x7bd969347b694c667b6057077b35cfc17b1569587a4fcabb78d828ae78d1f4b478273e6277dab3ce77454c1d770960d07684d74776689af4762969c775b65fd3759330d2758df98c755bd4ce74ae44da744b2fc674262cd67340ec5072c5d439722f1a6071e9d2a171b9222871ad5611702c0d326fea429c6e295eb96e0aa3406e0351376cf5228b6cf2899a6cd6c8606c15e9156af397156ab67ff26a31dc946a2a681b69da8a64698a675c6971b3f868c27bcd687693c6679e9220679d2e7c67690736669befb86643be0665a07173658549d76534f21a6522b22b64f452d764e7d4c5647651c3646f49c6640b0b2163e67dd563e0daa363d7187c6351ed80
  | 7, 6 => 0x89fa684089ba255089b83b1389a81592897912928955c375890870db88f3d1a288252de2880948ff87e6404787e5582a87af6dbb868e9052867a875885966c7e85820d0485325e8684c8a231848f9194847892e4846045eb84554d61842ce847841b59318418d0d1840eb8c683ff06fb83bdb7d783b5fb24837e504a8320314982bdd06b82b9ab5582af60f1828bbd5d8269d18281f9df8781f16497817774a280b0623380761e008031dae5800163fe7ff077797fefb15a7f7740317f5cc7c77f4cf4837f16c98d7edf43b67ebd748f7e836c017e36f1407e09bf007ddf8e827d95f3627d6c15fc7d65015a7d3698b97cc47f257c327ac27c23b9497bfd909a
  | 7, 7 => 0x9ce977709c797e4c9c542b6c9befbc849be8896a9b69b2ca9abd2e659a8f70539a63a1d99a5746929a552cae9a1f04419a1ae87b99e8769b999e74a498ede31198d1428798b731ef97b68f5e97acbdb197457b0a974009a196a4174196673857962b3474960e62e595fbcd0f956f33f79539aad99537d78c94f65d60948a098a947a2f1c9458c1d9940676a0939604c3927a8eef90faa97290e1406c9066cae39041c92b8ff1716e8fe4f7088fcb74758f212ce38ef38f198ed7b53c8ec1da9f8e2cdb3d8e1e958b8df3f5888deb1aab8da4a5348da15e9c8d6196138d03730c8cbb457b8c6299ca8c5bedf68be79df08abe55c88aa6c8a88a6c67b38a543bd9
  | 7, 8 => 0xb03607c1b01f7f16affadb47afc067caaf78d74daf54f230aec2a81dae68b58cae532b4aaca1dc05ac52b293abfe9dd5ab6b9f0daafa63baaac1d3c5aa706fdca9de97f6a9c4022ca89574a1a86b7947a84c7657a7df69cca7d3d57ba728b084a6eefa16a6b27d86a6076445a5b70c88a5a74b17a53e5d47a50c4a0fa4dddfcfa4cde5cda4a9a228a48c7509a46037bda454e127a408e3d7a407827ea3e7e7a7a357bc29a342ba0ba30fcab5a2d128c4a21bb82fa20951b7a1bba7cca1b6913fa13bc272a12d1aaea11191f4a0d8e4b1a0ab992e9fe8fbb19fabd1cf9f9ed0dc9ee8402f9e9ddfd89d94ea5e9d693aad9d5db0269d577f529d3f32d69cf576d9
  | 7, 9 => 0xc46b04dbc45af3f8c3c6c763c2cd0c77c26d8dedc2589c56c1e6d52bc1e4520dc19e8ce4c16ce0f6c1609695c1498822c11c134cc07bc497c03691f8bfee87bcbf9a88d3bf96f89dbf6e1062bdb64b1ebdb05b7abd816734bd5deb7cbd482c64bcc4201ebcb49530bc9c0c5fbc405162bbc864ccbb8d5eefbb8c09eebb33d263bad1e529b9a197a3b9012b50b8e1ccfeb7ae08a2b7abe818b7a087e6b777c4cfb7599c14b6b87180b678c9cab60cddb8b609db63b5f12616b5d55140b5c738d6b5c72fceb5410638b4c678f3b490b807b3e0c6e7b3dc40a1b398956eb30c7f63b2de4f3db2a1d77eb2547671b1cfdef2b17be717b12b8a76b0a26912b061e6a8
  | 7, 10 => 0xdb640746db126aabdaf1cd85dae8fa02dac79d07da208f12da117184d969bdaed92f797bd7eff94dd7ef4a94d74fbb92d743ead6d72631afd6fc854ad6c3da66d6324223d53e2f9dd53a5323d4faffb6d4f9c91cd4d908add4a27a0dd4a25d6ad16c9a71d108534dcfb91ec9cf1008b0ce1c219ece143b7dcdf784aecdea06cecddc2cc9cd97494dcd88a925cd726d92cd3d5fe9cd221a8ccd09af41cc7f1d10cc731093ca6087f4ca3cff01c9ebfcccc92275f5c8af9a56c8844109c8677298c861f688c85c2247c7ac80f8c7a5f6c4c784c775c7739a62c6ac3bd8c639282cc5c05a0ac579d2b2c5602b4ec55a2346c506b13dc4b81831c47e605ac47709d4
  | 7, 11 => 0xeefdf988ee5c41c7ee587d50ee573222ee232b98ed2a0d41eca7257eec3446d8ec171f70eb693e5beb5b6847eb31f22aead7139aeab87239eab6c049ea86bbddea5ac554e8d49d57e804970ae6142725e604c103e51bf545e4d89e58e4cb9d88e4caa1fce4b06ecde485ba91e47dfec2e43165f4e42b15fce426e8e3e4107ca4e3d9d697e2646d41e24db8d6e24d3f82e238abade1ed1569e182e072e182da1be13cfe9de13c4d92e123dac1e11b01c6e0c3e70de0316550e02ea024dff1a0bcdf5e8ecfdf5d562adeea97d0de8d753ade83f0e0dd8c6fafdd6b91dedd1950dedca5f28adc8733d7dc71d6f2dc48edbadc3ecb7bdc2439d2dbb82133db89aee9
  | 7, 12 => 0xff958801ff54216aff4471e8ff26c921fed01455fe9888c1fe7a9e70fd97ee0efd576461fd3b8b21fcef2995fcead502fcd4e632fc792c06fc5978d2fc05117dfbdf11d5fbc92630fbc1fe0ffbb3eaeffb97cd91fb7b65c8faff9335fa98be21f9ff19d6f9e804bdf9b12052f9a492cff95093e6f92eead1f905cab7f8230059f7d7dc52f772b562f72cb833f6e9a8adf6d24ef4f6d1ef86f6819ca5f67a3747f64e45d9f55976bbf55246cef4e6690cf4d944e9f4cd8230f4a87c20f48dc47df473714bf3e928d1f3977d39f383f695f23ccafbf16413b5f0f7485cf0efa983f0ca90eaf0c94cbff0af8180efd70c9eefc8a02fefc2e8cbefb97255ef20aaee
  | 7, 13 => 0xffef333fffe094c3ffd52eb8ffa51c9effa1947e
  | 8, 0 => 0x1a0a904719d937851795e89716bebe4f168f19c1165c071915d59321144d75e413d5d67113753dcd12afea601203cd3d11f56dd81133706110fb98ac0fccaf800fc3b1df0f3fa5900f3ad1d20f0eb80d0ebc67fb0e0815b50dd52f760dcb36fc0d82bce40c773f860c0d30c80b15f2c70b0609310ab35a530a39349c09d68ccf09cffd8209b19a3509362f25090539cd08f35af20833f08107db97c807c4f17b076dbcc5074f616d074f5184069910f8068a022605dedabf0542e9eb053879fc04d9263804c063540449746d03b7b653039fa6b5036a186102aad2c5025d084f02364b0c017be39a0149a9e50109c30d00e490f200e34df100ddf2a30028e6e6
  | 8, 1 => 0x3a5d6d8d39def1f939d18c61394fb8b438e13390386f3fd6378e462f375cae6736c21e2336b8da2f36749073360eea8235758c3a353ad8eb351a71ab3517af4534fa3e9534f24128343d60ba32f7a62631cd2cc231a9088330f8a76830be63352eaf12402e4d59812e1d54c32dbc729b2d8692982c54b4db2b6a57012aa02e0c2a709c1529c1469029bd37e2298a64c92946da2728775138281f543527dc96a02603f20d254a64ef24ebbc022456a3632406283b23771c992337f35b22a83ace227957f722628db620fe59dd20e76f1520c162cc1f3737ef1f1de2f31e52e8751dedaf2f1cca14431cb620801c4f9d401c21cf931b5837d81b23c1681a80a4a9
  | 8, 2 => 0x55ca6f1f54faa4b6547a381d5408293353a138d553580fea5259d3f651755fe35169f3c25146eedb4fd5168d4ea4dd984ddd2f934d654bd94d60ad1d4d1f0d0a4b8bd0864b7de2204b68370a4979bcf2493fdda948c49ed0479eb2bf475dbbe84732c7a146710d20465f83814601619d455186bb4518904744fac76444bce07c44474d2343ef3faf43baff444319324343007ac442b3a25d42a966054273a13c426ce24241dca50e41ce8a6741a5e6104127055141063c8740fbaa51404f1c0b4004bb263ff68f7c3f2081f13ef803273eaffdf93e95daab3dd5d1c13d5b38783d4653de3cecc7523caadeff3c72e43a3c5a87423c4fa8a53b7a38d33a93fdb6
  | 8, 3 => 0x6ff842d26fe334a96ecdba586ecbe70b6e9f6f316dc9ac696db13d6a6d9071996d7021b16d097f346be756ea6bdfc9916b6945db6aa615616a49ed7c69f7689d69dfb6346992b6f76990f250697b9b7e696c7d4d692997356905f1de686b79bd67fd978d670c27f96673a3f36633c4bb658d4dec653f837664fe0ced64bf703963e0daa36379968f632cf89862e4a824628e8b8f61f6fab761ea5a3f619d587e615fcb7161437d3a6123ef47611f4c9560e28372606bdc575faa0f485f0aed525f0070025efc72495df356535cd9d4965ccd19515c4f4d0e5b9300ff5b642e405aaf2283595bcad858d9d417586cdc5d582c6ced5709eed657071c3856f6dacc
  | 8, 4 => 0x8e6174548dbb17a38d7050208d6196138d4cfa1f8ca08ee28c564a1f8bbd1c568b44b64e8b313f3787eccaff878bfb7786ca8c49867a875885f394f385096e75848e7339847d64f584515c6283f51b858335bccb81474735805cdfa1800163fe7fd0a08c7fb76cb07f4e6f717f3218677edfe1557df89e587ddf8e827d7af2fe7cd1c3137c5139427c29ac4f7bf5a68f7be7163e7ba151157b9511f57b0689127a7d51517a73dcc578dc266778bbf1df77cb53567761408c769239d8763fb6b175835276757c98e974c2d76b740f0c9873f5bfea735d9251731551ac72973ea3722f1a60716e180b7124643070c409cc709f29e0706ee542703826c06ffb47d6
  | 8, 5 => 0xad2b887fac905a35ac03c689abfe9dd5ab24231eaa8f5ebaaa83b7faaa179779a854886da8249728a7d6ccb2a7b45779a787170ba7451c10a6c36e48a641cd3da6132c8fa595d4a4a58c2264a46f7ccda4219285a390573ea31aba40a1f93924a11191f4a08a9f8fa0879d3aa0580e3aa02f27be9f665d639ed6f20d9ea809f79e80c2f39e6b37349e2ebeaa9d88b8ae9d7dd3be9d74f3089cf9dcd99c2db8489af4a614999323159980045f99601a5b9953801d988a940b98183d3a971576b396d0746a95a5e4029422854893ed392e93676f2d92e93b1e924c0e4492271bc39222e770913f15cc90bff9e990bdf75290af3f808f9deae28f7b7f1a8ed83cbc
  | 8, 6 => 0xcacc134fc8056c20c7b2b977c78ef939c74fc98cc6961c3bc666052ec65c11b6c5d12534c5b466f5c56e85b2c404d970c401c7bcc3c94e1ec3b2d527c397ce49c2f82f95c28895cfc2838668c24a4dcbc23db30dc1c961a3c1a17268bffa6377bf932072bf5373f7bf203be4bf043721beaa9bedbe9151c1be46a967be447e4cbe137c31bd803bb0bca76cc7bc493651bbfe3380bbe65413bb8c1028bafd5248ba304ae5b91bb9acb8d96746b87c35b6b6074455b5f3d32ab4bc9425b3f98d29b3a73663b36f1e86b3030af2b2f317fab29d1a79b1c03c6db1902a73b1835a13b0ba412eb08cb4d5b07cfb78afb0ccd5af18598aae13f666adb40031ad5b52d7
  | 8, 7 => 0xea5ac554ea52f08fe9c11186e8083267e7484ecae71ca81ee6c5ad87e682d354e5b9d19ce591dc4ae57b7d34e4f1973be2b31bb3e1daa23be18cd7c5e079795be052c65fdfdc66f4dfb9ecf3df752a01df14aed6de2301cddd4e61d9dccf8335dbe4cf51dbcd82d2db8df0b5dac79d07da40aaa2da3e4308d9ce1a0cd8a178c2d85ec19bd7202886d70629ebd6d9413cd6d774dfd64c5e49d58cc4afd5785759d56e1b5dd4faffb6d3803890d3360f72d2ef6187d2cc32a8d292fa8ed12c9509cf2bfc21cee4c0d7ce984a8acdfdc547cdf784aecd221a8ccd1d64afcd087d4bccaea0ebcbf8a2e1cbf52518cbf453a8cbc2a3a1cb4cccc0caea6e3dcad798a1
  | 8, 8 => 0xff4ee851ff1600c5fd3f6a72fbb07c3ffba4bd59fb97cd91fb7f6cb6fb443382fb10db2cfad91c3efa8ae9a3f9cf5244f98822def8213c27f7e6f7f4f7965a78f6b1a46cf60d202bf589f083f4d53b27f4063ffcf3f7ad9df3b5d1abf3481209f2d76f2bf2d2750bf2a17b2cf2721ab8f1b3c92ff1585dc2f110d2ecf0fd7c3cf0cb414aefced22eed407379ec49cb77ebd29a6deb937f53eb387d72
  | 9, 0 => 0xf98822def7e6f7f4c2f82f95b2f317faa31aba409222e7707b9511f5586cdc5d475dbbe819d9378515d5932113753dcd0542e9eb
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xa82000002040c0062081800021030001c2060003840000050818001610000218206003004000003080000121000018820000104400006408000016103000982060004840c000000180105100001002064c10080d8820101801011002c9004000010040c00420810000000000000002c8310800000000162101200
  | 1 => 0xa080000801000000c20600028400000108000004103
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x4300528a2451432030410831c61400c51451401000c1081
  | 6, 1 => 0x410030c10c02821450c50c50412c51422430c51450ca0c0
  | 6, 2 => 0x530a
  | 7, 0 => 0x5951043411431940d31034414914030c33cb0ce34d103148
  | 7, 1 => 0x35c0460413811462cd1836c434405a0cd1190c40d85d4511
  | 7, 2 => 0xe164380304104e0df6410c104105e5410c32014017410c3
  | 7, 3 => 0x571230500c30d104320364639b30389938410104334d0cb
  | 7, 4 => 0x1010e40540d80613e284c31b0cf9575ce0c10439081043a1
  | 7, 5 => 0x4e6a33436412cd0c404318d11104d0cd0dc8468846620c3
  | 7, 6 => 0x3436447d80d30c30d404c7c445c11e10d3814501183c1105
  | 7, 7 => 0x10b04104f00494438d55760161f39704334d4981180c8065
  | 7, 8 => 0xc494159918d0c33418db0c37084c36a20c110c0cb2e334c
  | 7, 9 => 0x1030430c54c330110f0440d745c8844c33970570c4043061
  | 7, 10 => 0x1814040430643832d63050415900414513580cd6430c4341
  | 7, 11 => 0x430c12172c30d18193d504d0570410cb11111b0e30c3723
  | 7, 12 => 0xc18460440c58e30c40c154f5c30d95c10c40c14c4397681
  | 7, 13 => 0x35a4440c405a04d55142212111a21b3846c60630d5043043
  | 7, 14 => 0x7831119195038a204104d0d710804159a1035e10c304d103
  | 7, 15 => 0x5c16170410c40c340140444d0c35840595cd1830442cd186
  | 7, 16 => 0x430430555e45c68c16413570e310320c0c31030c494111f
  | 7, 17 => 0x5431015d784510150d39c95c05a9140cb0c86e361814d6cd
  | 7, 18 => 0x4012c870111b10169c19a0c30c63430cd8cd5221010c1141
  | 7, 19 => 0x628e35d30d71416c30e110304d0c45e3043650500343303
  | 7, 20 => 0x4304140430e6d235130605870c11b0416c134304d0647cd
  | 7, 21 => 0x1040e31186d96433410d00dc8d90c41175135810c125b105
  | 7, 22 => 0x4160c441f3c40446831038c80c53a30434037414031080c4
  | 7, 23 => 0x416cd0db1440c310368305a3411030d55d52cb6d7055483
  | 7, 24 => 0x6570c305104204c8810c189010190158b0c43618900cb94d
  | 7, 25 => 0x6c18d70c194b04310d1103a04590c11010df05334305c043
  | 7, 26 => 0x145410e
  | 8, 0 => 0x10d34d10304434311a8813440c104134c84435104c10455c
  | 8, 1 => 0x4d0c46cd10d3448c10cd34310311a0cd1030580cd38d0c3
  | 8, 2 => 0x51a0c404310d41410d5410c10570cd5c434d04405834104d
  | 8, 3 => 0x4b34d0c40c435c10410411c10d0c410334d0445c4110344
  | 8, 4 => 0x4310405711c0cd0cd0c405a34d0c44411010c310d111055
  | 8, 5 => 0x12388c10d34d05a74110d35b55b0c48cd8cd0c30cc044044
  | 8, 6 => 0x10485010d0cd0d005a10404450420d6c421518d6c411c0c1
  | 8, 7 => 0x5012cd40d0c46c80c164410d9018cd88c34106210d844103
  | 8, 8 => 0x6032cd34110434134d10d0d710194d0c33431033848cb5cd
  | 8, 9 => 0x10334410d1040cd04310d34170410341134450c358344103
  | 8, 10 => 0x34110334d1836cd10134136310304d0c43411062e1306343
  | 8, 11 => 0x10188d0cd34362110e04d041381111043119108319041043
  | 8, 12 => 0x10334d3554910430c30c110434e3440c418d40d4c3101644
  | 8, 13 => 0x10e0d934404404434d68120d34d1190d86810c110110d54b
  | 8, 14 => 0xc11040cd1013440c410310388d34d104343043443121044
  | 8, 15 => 0x34404d0cd10388d35852110150d58418d344111104215104
  | 8, 16 => 0x1080c30cd34d7e20ce1041040cd84d10d3440416433570c8
  | 8, 17 => 0x304d0c4118
  | 9, 0 => 0xd34d10410410d34410d
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 1 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 2 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 3 => checkCutEntry dom_95 roots_95 8 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 9 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 0 = true)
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
private theorem z6_192 : ∀ i, 192 ≤ i → i < 196 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 192 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 196 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192))))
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
private theorem z7_1296 : ∀ i, 1296 ≤ i → i < 1307 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 11 1296 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1307 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 z7_256) (range_split z7_272 (range_split z7_288 z7_304))))) (range_split (range_split (range_split (range_split z7_320 z7_336) (range_split z7_352 (range_split z7_368 z7_384))) (range_split (range_split z7_400 z7_416) (range_split z7_432 (range_split z7_448 z7_464)))) (range_split (range_split (range_split z7_480 z7_496) (range_split z7_512 (range_split z7_528 z7_544))) (range_split (range_split z7_560 (range_split z7_576 z7_592)) (range_split z7_608 (range_split z7_624 z7_640)))))) (range_split (range_split (range_split (range_split (range_split z7_656 z7_672) (range_split z7_688 (range_split z7_704 z7_720))) (range_split (range_split z7_736 z7_752) (range_split z7_768 (range_split z7_784 z7_800)))) (range_split (range_split (range_split z7_816 z7_832) (range_split z7_848 (range_split z7_864 z7_880))) (range_split (range_split z7_896 z7_912) (range_split z7_928 (range_split z7_944 z7_960))))) (range_split (range_split (range_split (range_split z7_976 z7_992) (range_split z7_1008 (range_split z7_1024 z7_1040))) (range_split (range_split z7_1056 z7_1072) (range_split z7_1088 (range_split z7_1104 z7_1120)))) (range_split (range_split (range_split z7_1136 z7_1152) (range_split z7_1168 (range_split z7_1184 z7_1200))) (range_split (range_split z7_1216 (range_split z7_1232 z7_1248)) (range_split z7_1264 (range_split z7_1280 z7_1296)))))))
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
private theorem z8_832 : ∀ i, 832 ≤ i → i < 837 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 5 832 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 837 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)))) (range_split (range_split (range_split z8_208 (range_split z8_224 z8_240)) (range_split z8_256 (range_split z8_272 z8_288))) (range_split (range_split z8_304 (range_split z8_320 z8_336)) (range_split (range_split z8_352 z8_368) (range_split z8_384 z8_400))))) (range_split (range_split (range_split (range_split z8_416 (range_split z8_432 z8_448)) (range_split z8_464 (range_split z8_480 z8_496))) (range_split (range_split z8_512 (range_split z8_528 z8_544)) (range_split (range_split z8_560 z8_576) (range_split z8_592 z8_608)))) (range_split (range_split (range_split z8_624 (range_split z8_640 z8_656)) (range_split (range_split z8_672 z8_688) (range_split z8_704 z8_720))) (range_split (range_split z8_736 (range_split z8_752 z8_768)) (range_split (range_split z8_784 z8_800) (range_split z8_816 z8_832))))))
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
private theorem z9_48 : ∀ i, 48 ≤ i → i < 50 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 2 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 50 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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

def target (x : Fin 7 → Bool) : Bool := (340282366919991272463264473390027636736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [2, 0]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [5, 11]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [1, 13]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [15, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_105534__k11_aux

theorem PEqualNP.Outside.V_meta_105534__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366919991272463264473390027636736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366919991272463264473390027636736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_105534__k11_aux.upper, PEqualNP.Outside.V_meta_105534__k11_aux.lower⟩
