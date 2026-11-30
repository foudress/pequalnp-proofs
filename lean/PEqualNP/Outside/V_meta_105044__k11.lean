import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_105044__k11_aux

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

def dom_121 : Nat := 0x3030303030303030303030303030303
def goal_121 : Nat := 0xffffff00aa0000000000000000000000ffffff00aa0000000000000000000000
def roots_121 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xffffff00f0000000f000000000000000ffffff00f0000000f000000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffffccaa0000000000000000000000ffffffccaa0000000000000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffff00fa000000f000000000000000ffffff00fa000000f000000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffffccf0000000f000000000000000ffffffccf0000000f000000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffccfa000000f000000000000000ffffffccfa000000f000000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_121
def pairsG : List (Nat × Nat) := [(25, 89), (40, 104), (41, 105), (48, 112), (49, 113), (56, 120), (57, 121), (72, 104), (73, 89), (73, 105), (80, 112), (81, 89), (81, 113), (88, 89), (88, 120), (96, 104), (96, 112), (97, 105), (97, 113)]
def r1sG : List Nat := [25, 40, 41, 48, 49, 56, 57, 72, 73, 73, 80, 81, 81, 88, 88, 96, 96, 97, 97]
def r2sG : List Nat := [89, 104, 105, 112, 113, 120, 121, 104, 89, 105, 112, 89, 113, 89, 120, 104, 112, 105, 113]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [106967525322856, 107001750841456]
def xsM : List Nat := roots_121.map (· &&& dom_121)
def goalM : Nat := goal_121 &&& dom_121
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xd5ba44c8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3030303000000000303030300000000c0c00000c0c00000c0c00000c0c0003000300030003000300030003000300808080808080808080808080808080b030303030303030000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 122 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_121 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_121 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_121 == dom_121) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_121 goalM u ys) : RunD dom_121 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_121 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_121 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_121 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_121 roots_121 goal_121 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_121 goal_121 := by
    have h0 : isConstB dom_121 goal_121 = false := by decide +kernel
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

end S_121

theorem low_121 : Lower dom_121 roots_121 goal_121 6 := S_121.noCircuit

namespace S_124
def pairsG : List (Nat × Nat) := [(28, 60), (28, 92), (40, 104), (44, 60), (44, 108), (48, 112), (52, 60), (52, 116), (56, 60), (56, 120), (72, 104), (76, 92), (76, 108), (80, 112), (84, 92), (84, 116), (88, 92), (88, 120), (96, 104), (96, 112), (100, 108), (100, 116)]
def r1sG : List Nat := [28, 28, 40, 44, 44, 48, 52, 52, 56, 56, 72, 76, 76, 80, 84, 84, 88, 88, 96, 96, 100, 100]
def r2sG : List Nat := [60, 92, 104, 60, 108, 112, 60, 116, 60, 120, 104, 92, 108, 112, 92, 116, 92, 120, 104, 112, 108, 116]
def mpG : Nat := 0x3fffff
def pool6G : List Nat := [83752338078824]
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
  | 0, 0 => 0x3c03fc0f8f8c31f1fc3636fffc00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3eb7fdafafad75f5fc7676fffeb6
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 22 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 22 (i % 8)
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

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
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
    [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 96, 98)] (by decide +kernel) (by decide +kernel) low_121

namespace S_125
def pairsG : List (Nat × Nat) := [(25, 89), (28, 60), (28, 92), (29, 61), (29, 93), (40, 104), (41, 105), (44, 60), (44, 108), (45, 61), (45, 109), (48, 112), (49, 113), (52, 60), (52, 116), (53, 61), (53, 117), (56, 60), (56, 120), (57, 61), (57, 121), (72, 104), (73, 89), (73, 105), (76, 92), (76, 108), (77, 93), (77, 109), (80, 112), (81, 89), (81, 113), (84, 92), (84, 116), (85, 93), (85, 117), (88, 89), (88, 92), (88, 120), (96, 104), (96, 112), (97, 105), (97, 113), (100, 108), (100, 116), (101, 109), (101, 117)]
def r1sG : List Nat := [25, 28, 28, 29, 29, 40, 41, 44, 44, 45, 45, 48, 49, 52, 52, 53, 53, 56, 56, 57, 57, 72, 73, 73, 76, 76, 77, 77, 80, 81, 81, 84, 84, 85, 85, 88, 88, 88, 96, 96, 97, 97, 100, 100, 101, 101]
def r2sG : List Nat := [89, 60, 92, 61, 93, 104, 105, 60, 108, 61, 109, 112, 113, 60, 116, 61, 117, 60, 120, 61, 121, 104, 89, 105, 92, 108, 93, 109, 112, 89, 113, 92, 116, 93, 117, 89, 92, 120, 104, 112, 105, 113, 108, 116, 109, 117]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [84856161451112, 111279066605680, 111382818812008, 96882539445340, 62798199285820, 49603875006524, 110141034557800, 58469091665980, 83752352831848, 80509654547560, 111244841087080, 96998033800296]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 4 => 2
  | 5 => 21
  | 6 => 81
  | 7 => 29
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x53e1620d145258af
  | 5, 0 => 0xd88e62e1c77c6957b6df1553ac8bdd5fa3867fb388d7030881e3472a7b7aec1357394eda559b9cbb3edfc387331579a228cb8c88230fedf81e4f9b8e1cb9d80a1c32fd6a1651f09212e6424b0bc63bec03b9631a
  | 6, 0 => 0xa8e289be9d952cbd9b8a75cc9aceb855974c2026959baac09596530e8c700fe18b6345507f1985df7df7bdbe7d69107978ff1152742122b77330ab09731587a7731430b7706a28d46f868d20683d6be9668cf683663b838f62fb93fc5b719aa55ae2ed60554b3152530e53734b63374b47b1187f470e2b1245c5aa0344bcb20b4406d36a43459c034022414e3e73a5743cc3300e3c5dacc63beb15943b42634e3ab3b609397ce6d234ca3c1f2c07dfb32a0e0a4f29605de028894ab4252af56623d79c13230fc9072253daa81a3d0cf51818d50e171a684411f60a43102099030c33af110aa630da0a89ffb006a8ad4205e6eda104fbbe0f00cc62f9005fa0ab
  | 6, 1 => 0xff39a440f23c4207e269e89cdad52ea2da017a96d87c20aecf57856ece189fc0cc8fa5d9ca9b78eabd54db6ebbf9d0d5b77b577db5cae217b0dc558fab927ca7aa2f3cf5
  | 7, 0 => 0xf2c48082f0619e8fcfc91526ce189fc0cdd223a0c3e03a50bcf88b7eb31c75feab927ca7a916c3b290b8d5e98b6345508b1f34327f48a6dc73bf584e7330ab097225d74b68cbee9b66f7d17c62c57de85c5491135588ceb150560ced459f7b623d78b30f328aca9e3012a4f71a9e14f313fcf838
  | 8, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc00000000cccccccf3003300330033003300330033003300cccccccc00000000c0c0c0c0000000032323232323232320000000000000000cccccccc00000000cccccccc000000033330000333300003333000033330000cc00cc00c800c800c000c000c000c0033333333333333330000000000000000
  | 0, 1 => 0xcc00cc00cc00cc00c000c000c000c003232323232323232303030303030303000cc00cc00cc00cc00cc00cc00cc00cf3330000000000003333000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c22222222222222222222222222222222cccccccccccc000000000000000000030303030323232323030303032323232
  | 0, 2 => 0xcc000000cc000000cc000000cc0000033333300333333000000000000000000ccccccccc8c8c8c800000000000000032320000323200003030000030300000cc00cc00cc000000cc00cc00cc0000033003300330033003300000033000000cccc0000cccc000000000000000000032323232323232323232323232323232
  | 0, 3 => 0xccccccccccccccccc0c0c0c0c0c0c0c33003300330033003300330000000000cccccccc0000000000000000000000033003300220022003300330022002200c000c000c000c000c000c000c000c0033333333000000003333000000000000cccccc0000000000cccccc00000000000000000000000003333333333333333
  | 0, 4 => 0xcccc0000cccc0000cccc0000ccce2223333222233332222333322223333cccc0000cccc0000cccc000000000002222000022220000222200002222000004040404040404040c0c0c0c0c0c0c0f2223222322232223000300030003000ccccccccc8c8c8c8c0c0c0c0c0c0c0c33003300320032003300330032003200
  | 0, 5 => 0x444444444444444444444444444444470333033303330333033303330333033c0c00000c0c00000c0c00000c0c0000330033003300330000000000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0e2222222222222220000000000000000cccccccc88880000cccccccc888800022222222222222223333333333333333
  | 0, 6 => 0xc0c0ccccc0c0ccccc0c0ccccc0c0cccd10011001100110011001100110011000000000088888888000000008888888b3333333222222222222222222222222cccccccccccccccccccccccc000000033333333000000003300330000000000cccccccc88888888cccccccc8888888b3333333333333333300330033003300
  | 0, 7 => 0xcccccccc8888888800000000000000033003300000000003300330000000000cccccccc88888888cccccccc000000033333333333300003333333333330000880088008800880088008800880088033330000222200003333000022220000040404040404040404040404040404043000300030003000300030003000300
  | 0, 8 => 0xcccc888888888888cccc88888888888b3333300333333003333330033333300ccccccccc8c8c8c8ccccccccc8c8c8cb2003200320032003200320032003200444444444444444400000000000000033330000333300003030000030300000000000004444444400000000444444472323030323230303232303032323030
  | 0, 9 => 0x33332222333322223333222233332222cccccccccccccccccccc0000cccc00033333333333333332222222222222222ccccccccc0c0c0c0ccccccccc0c0c0c33303330333033303330333033303330cccccccccc00cc00cccccccccc00cc033333333303030303030303030303030
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x418284406080804
  | 5, 0, 0 => 0x60831f08a08f0b14754182386c029a0c2c5115041870700a64b8b14014c03041872832e2c5165060830b2aa0c1062801461316280283242c5115060880f00a0c10e1a01460616284a820c203805
  | 5, 0, 1 => 0x304191805060832200a0c10642014182402c02820c402805
  | 6, 0, 0 => 0xc10b1a015300620c1065601800304c058a58c00c0304185af6000c30b4c9c0300060970a1a01800304196a400c00182362802c6000c10656015300520c10616018028060830b00c0018616913806000c10616980300060880b1a0180034a1858a00c001820c6d2006
  | 6, 0, 1 => 0x601820c2d5300060830b6c018019041858a00c001820c6d7806000830b5e1c030004185876a01800304185b400c0018214ac680600c418216340300060898b14018003044858a00c019820c2c51d6000c1061628b300041990b14018003041858a12c00c03041880b6
  | 6, 0, 2 => 0xc1061601fb0304f858a00b1c03d060830b00c001820c6c02a6000830b0e015300783030b140180030419dab00c00c03041852b6006188304185b000609d061601800304185b900c00003041870050008310161c0300060830a700180030419b8a00c0018616bd3806
  | 6, 0, 3 => 0xc12d14340300062c50d4e0180030c2e10a00c00c0304185bb6000c11b14340300042c50d0e018003041870b00c001820c2e0806000c10b14340300620c106360180020c2958700c018820c2c3806000c106802c0300041858514018031060830b00c00c03042c50d6
  | 6, 0, 4 => 0xa0c0304185b00060832f56018003041a40a00c0010636283806000c106207c0300071c106160180020c2c50700c001c62e2c500601141820c2c030004185bb0e018003042d20d00c00c030418d8a6006010616283b00060834416018018060830b14c001820c2c0436
  | 6, 0, 5 => 0x1820c2c0046
  | 7, 0, 0 => 0x60830b98280380060830a56018031060830b00d2c1820c2c5007060830b1400eb83052830b1401c1820c2c52700e001820c2c02a6660c106162803b1060830b1401c1820c2c50058e001820c405806000c10616bc03030419f0b1401c1820c4058a00f241820c2c5007
  | 7, 0, 1 => 0xe7020c2c5007073410616280380060831b140180020c2c50700c0e3020c2c5007000c10616280318060830b1401c00304185bb00c00c03041858a6060831f162803830418b8b1401c003042c50d00c0c10616283807
  | 8, 0, 0 => 0x1820c2c5006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 53
  | 7 => 53
  | 8 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffff80007c0380ffe07ffff0000079e03f07efc00000ff00007fff8003ff01ff81f00003f001e7bfffffe00000
  | 0, 1 => 0xe03f801e7bf07efc1e79eff1fc007e000000001ff800f01e3c079e7b3066cd99659ffffc0000003c07efc1e79f
  | 0, 2 => 0xe00078007c03fffe00000ff1fbf000000007e001e01e00e000781ffc0380ffe001f00ffc0000003f07efd9f7df
  | 0, 3 => 0xffffff879e780380ffe07e0ff00000000000000cde07f900003c001e7bfc0001ff8000000007fff80000001fffff
  | 0, 4 => 0xff003f801f83fc66ff997f900ffc07fe0000066019901903e040f861873066fc0079eff1fbf079e780000fde07ff
  | 0, 5 => 0x33e64c99a69bfc7ff01ff9e001e000780780380fe000000fe1c3f861873066cc00000ff19807fffe73066cdfffff
  | 0, 6 => 0xff1e3f879ff8038032601a60019b3000067fc66cd99659ffffffffff83fc0001e07e0ff19b37fffe7ffffffe07ff
  | 0, 7 => 0xff19b3000000000001e07e0ff19b37fff83ffff01fffff000033601964006601ff81903e04098208003800fe0061
  | 0, 8 => 0xcc19b37ff96403fffffffffff1fbf7ffffc0000fd807df33e64c80000003ff001e01e00e64c80001bc07ef19f79f
  | 0, 9 => 0x333ffcdffe5fffffffffe07fffffff99659ff1e3c7ffffbc3f8fffe7ffffe03ffffffffc78f01e79e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6a9500005557aaffea7ffff956affffabf1fefd15555ff956affffaaabff55ffa9f55eabffa9fffffffff55d75
  | 0, 1 => 0x55eabffa9ffff1fefdbf7dfaa1540056002aa5501ffa8af05e3c2f9e7b30e6cd99659ffffffd575d7c1faf4be79f
  | 0, 2 => 0xea957a8a7fffffff55d75ffffffd575d6a1fe55bf29f55eabffa9ffd57aaffea7ffaaffd5556057f1fefdbf7df
  | 0, 3 => 0xfffffffffffd57aaffea7ffff956ad5758156a2efea7fb504a3c2a9e7bfe55abfffeaff956affffa8000000aa28a
  | 0, 4 => 0x55002a80158374e6ef99779aaffd57fea7e20e6459921903804090208371eefdbb7dffffffffffffd57aaffea7ff
  | 0, 5 => 0x33c64c99a69be97df0bff9ea05e142f8a7957aaff405750fa1c3d0618730e6cd11451ffbdfbffffef30e6cdbb6db
  | 0, 6 => 0xf55e3eaf9ff8470832621a6002891000047fef7efddf79fffffffffffffe55abfffeaffbdfbffffeffffffffffff
  | 0, 7 => 0xffbdfbd575c55600abea7eaffbdfbffffeffffffffffff4428b3621966aaf745ffa9b03804090208016820f40061
  | 0, 8 => 0xeebdf37ffb6fffffffffffffffffffffffd51aafdaa7df33c64c912492abff55ffa9f004204000013e1fef5bf79f
  | 0, 9 => 0x3bbffddffedfffffffffffffffffffddf7dffdf7efffffbd7fafffe7ffffffffffffffff7dfbffffe
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 46 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 46 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 79 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 79 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 79 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 79 then wireAt i else 0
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
  | 5 => 1
  | 6 => 40
  | 7 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x4b63374b
  | 6, 0 => 0xed57d10dd5ff1043cfc91526c3e03a50c3c59946c0fceff2b71e4c67b598b56bb31c75fe9e5154bd96a7afdc954d41449307779c904020af8ceefa457e417bfd7d9a8d127d33b5df73bf584e6f59a2026f40ec786307640c5c54911353a46f215323d7064feaa6fa49618de5488d192b3d78b30f328aca9e322547563178ef1d251607302034d4b712a98a23111bbd090b3484ef0656eec804b6b3e704958a0f
  | 7, 0 => 0xbdf274119b78a8689041d7e28bf79fb687b8ef6b5d899d493979f2f719fc30e90fb02c82
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x6fcb983
  | 6, 1 => 0xa0
  | 7, 0 => 0x18a
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 1 => checkCutEntry dom_121 roots_121 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_125 == dom_125) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 21 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 21 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_80 : ∀ i, 80 ≤ i → i < 81 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 80 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 81 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 29 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 29 → Z 7 i = true := (range_split z7_0 z7_16)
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
def pairsG : List (Nat × Nat) := [(28, 60), (28, 92), (30, 62), (30, 94), (34, 98), (38, 102), (40, 104), (42, 106), (44, 60), (44, 108), (46, 62), (46, 110), (48, 112), (50, 114), (52, 60), (52, 116), (54, 62), (54, 118), (56, 60), (56, 120), (58, 62), (58, 122), (66, 98), (70, 102), (72, 104), (74, 106), (76, 92), (76, 108), (78, 94), (78, 110), (80, 112), (82, 114), (84, 92), (84, 116), (86, 94), (86, 118), (88, 92), (88, 120), (90, 94), (90, 122), (96, 98), (96, 104), (96, 112), (100, 102), (100, 108), (100, 116)]
def r1sG : List Nat := [28, 28, 30, 30, 34, 38, 40, 42, 44, 44, 46, 46, 48, 50, 52, 52, 54, 54, 56, 56, 58, 58, 66, 70, 72, 74, 76, 76, 78, 78, 80, 82, 84, 84, 86, 86, 88, 88, 90, 90, 96, 96, 96, 100, 100, 100]
def r2sG : List Nat := [60, 92, 62, 94, 98, 102, 104, 106, 60, 108, 62, 110, 112, 114, 60, 116, 62, 118, 60, 120, 62, 122, 98, 102, 104, 106, 92, 108, 94, 110, 112, 114, 92, 116, 94, 118, 92, 120, 94, 122, 98, 104, 112, 102, 108, 116]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [94790437583984, 110149641200232, 63902039433788, 110321844642416, 99085872554588, 59572881483836, 110183866720880, 85959984954978, 110287619121768, 48714028432488, 50708068983356, 94688533570140, 85892441072220, 59504161481276]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 3 => 1
  | 4 => 3
  | 5 => 22
  | 6 => 69
  | 7 => 24
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x7df5e004
  | 4, 0 => 0x587d536e57e86d97344aac18
  | 5, 0 => 0xd804597fcec36a16a4dad1299ebdf9f17e48c8ce6813f2a950a142be4bebb97d3b0374f13ad6ed7134382ca733f39d022c37fbd42bd967e828668725258e0c7e21a5e9bc1d2308b31259be7e11b1269b103d8c380a5cef3c
  | 6, 0 => 0xc12f648fadb1ba19abe7c392a5fb77a3a44baa91a419e321989b570190c14e0790015a5789e759d38870eb768329b9df7ebd19ab7bbcf7f872d87951721a0e6b712ef397712011f869bb4c4a6806fd8b67de397b67b02c5966e4770a653b719e63a15aab609abe92572f81a6567c29554b190a204900c2cb4233ab163ffaa2fb3e29456d37c11af035b99190355bd1d233f39d02336b24153238b51c31349e7b2cc3c1982a39445f25e0acf825ce1c62253abf8524ddc689233de51b20b6c2f51f376cbd1ef183e11d503e85199158641640bcab10878fbf0eb9392b0e5f896b0bd32a630b71c0cb0794ed70055a1b150466d66f01e0ab3201993be90114de3f
  | 6, 1 => 0xf696dadaef1d8f74e90c0443d53f521ec9dcc0d1
  | 7, 0 => 0xffa47019ef1d8f74d37497c9c9dcc0d1c4b9451aafb03a38a6db6515a17fd5a8989b57017d9312506b3ea21163fab46e635d6ed14900c2cb45cf79b544996c483b20f4e134e3af232cdfff6127880699183a16db17d70c3014e06d2401993be9
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a00000a0a00000a0a00000a0a0000155555554000000015555555400000002a8000002a8000002a8000002a80000050505050505050505050505050505050aaaaaa88aaaaaa88000000000000000155555510000000015555551000000002800000028000000280000002800000055555555555555550000000000000000
  | 0, 1 => 0xa000a000a000a000a000a000a000a00000015554000155540001555400015556aaa80002aaa80002aaa80002aaa8000550055000000000055005500000000008888888888888888888888888888888955555555540154000000000000000002aaaaaa22aaaaaa22aaaaaa22aaaaaa255005500550055005500550055005500
  | 0, 2 => 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa0154015511540155115401551154015512aa22aa22a802a802aa22aa22a802a8055445544554455444444444444444444a0aa0000a0aa0000a0aa0000a0aa000001540154015401540154015401540156aaaa2222aaaa222000000000000000055445544554455445544554455445544
  | 0, 3 => 0xaaaaaaaaaaaaaaab41414140000000014141414000000002aaaaaaaa82828280000000000000000000011110000111100001111000011110aaa0aaa0aaa0aaa0aaa0aaa0aaa0aab41414141414141414141414000000002aaaaaaa80000000000000000000000055554444555544445555444455554444
  | 0, 4 => 0x2222222222222222222222222222222311111111111111100000000000000002222222200000000222222220000000000000000555555550000000055555555a8a88888a8a88888a8a88888a8a8888955555555555555555555555400000002aaa80002aaa80002aaa80000000000055550000505000005050000050500000
  | 0, 5 => 0xaaaaaaaaaaaaaaaaaaaa0000aaaa000155540001555400000000000000000002aa82aa82aa82aa82aa82aa82aa82aa850504040505040405050404050504040aaaa8888aaaa8888aaaa0000aaaa000154015401540154000000000000000002aaa80002aaa8000282800002828000050505555505055555050555550505555
  | 0, 6 => 0xa0a0a0a0a0a00000a0a0a0a0a0a0000044444444444444440000000000000002aaaa222222222222aaaa2222222222244444444444444445555555555555555aa88aa8800000000aa88aa88000000001414141414141414141414141414141622222222aaaaaaaa22222222aaaaaaad5555555000000005555000000000000
  | 0, 7 => 0xaa888888aa888888aa888888aa888889555400015400000155540001540000028282800282828002828280028282800555555555050505050505050505050500a000a000a000a000a000a000a000a0155555555414141415555555541414142a222a222a222a222a222a222a222a2200004444000044440000444400004444
  | 0, 8 => 0x50505050505050500000000000000000aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a151515151515151515151515151515152aaaaaaaa22222222aaaaaaaa222222255555555555555555050505050505050
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x80803
  | 4, 0, 0 => 0xc2408040c2038340c142034
  | 5, 0, 0 => 0x3441e16754006101ce005001848d1e0140061a40d805003441a16654006302038050018413160140062e0458050018b041c0140061a20203500186951e0140061a3ca005001898b24014006101c0115001880f1c01400d181058a5
  | 5, 0, 1 => 0x8440416654318101c01960018690020140061214200500184201601401f0c604075
  | 6, 0, 0 => 0x186ad1e2c03000c6068858018006563440400c0030d1010e006001868f160153000c20229160180061a4040700c003171a3c58060019088082c03000c2140b1c01801f0c344044ec006880890026600344044a9003000c344230e018006303440400c0110d10105996
  | 6, 0, 1 => 0x19a8d1010030068186880801801f0c6068808c0030d662020060000318101c02861a2038b0065c0061a2160b00c0030d10a05806003440b649003001a202314801801f0c3440f16c186901010019700186880e9403001ac04041601801f0c2020b1cc0032f10105ae6
  | 6, 0, 2 => 0x18688721003000c3480424018006302020700c0030d106858060018690103c03000c2020e700180061a21b8b00c00310101070060018688082ceb000c34401160180061a203a700c0030d1095900600186880801b3003e18688082d8006302028400c0030d20219006
  | 6, 0, 3 => 0x18c080e2c03000c202271c01801f1a2020b48c0033e1010580600186887a2c03000c205b21c0180061a2038b00c0030d10f05806001848d101003000c3440b760180061a213b200c01d0d107858060018687164803000c202251c018006101c58e00c003170a105806
  | 6, 0, 4 => 0x30d102cd8060018404163803000c35f8808018006082c90e00c0030d102d9006
  | 7, 0, 0 => 0x186880e2c03061a2020b0111c30d101058054e1978d101058070c5c688082c03803e18688082d83431a2020b00e18688841058078218688082c03a20c344041601c30d101059200e18688083c58070c34808082c03861a220041601c0061a2020b00c003181a202006
  | 7, 0, 1 => 0xc3440416c803800c2020b1c0180061a2022700c0030d102d90063e18688082c03861a2020b0065c30d101420b00e0030d10112806
  | 8, 0, 0 => 0x30d10105806
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 46
  | 6 => 53
  | 7 => 53
  | 8 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3c000f003ff00003ffff003c000f0003f80f3c83cf2f03ffff000000000003ffff000000000003ffffffc00000
  | 0, 1 => 0xf0003c3ff003fc00ff003ff00ffc03c000003c0fc00332cbccb2f3ff03f00000003fffffffffc0f03f3c0fcf
  | 0, 2 => 0x3fffcffff3c0f03ffc0fff03c0fcfcbffc0fcbff32cbc003f000fc03ff0fc0c3f03003ffcb0000000fcbfff2fff
  | 0, 3 => 0xffffff8000003cf20fc3cf2000003f000d000340ffff0fffc3c380f3c83cf20fc00000000000fff2fffcbf
  | 0, 4 => 0xfccd34334d0c0ccb2c00000000000ccb2c00ffffc0000f033ecbcfb2ffffffffffff003ff00ffc00000f0003c00f
  | 0, 5 => 0xffffffffc03c0ffc0000000e3fcfeff3fbc00f3083cc2f03ffcbffc03c0f03f00000003ff000f003ff0f3fc3cfff
  | 0, 6 => 0xe03c000f3cbff334d0000000332cbfff2f00ccb2ffffff000000fcbfc07f0c37c30d003ffffccb2fff00003ff000
  | 0, 7 => 0x3f2cbfcb2fc0f0003ff00f003cf00f3c3ff0f3c83cf2f03c00cf00303f0f3cbfffff0332fbccbefc00032c00cb0
  | 0, 8 => 0x380f3c800000e3fff2fffcbf8cfbef3efbfff32cbfffff3fffffc3cf2f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x817c505f143ffaaebfffff503d450f5143f85f3c97cf2fffffffaaebebfaaebfffff501545055143ffffffeabafa
  | 0, 1 => 0x4154f0553c3db002bc00af093ff50ffd43d2a02b3d4fc52732cbccb2f3fffffeabafafffffffffffd2f53f3d4fcf
  | 0, 2 => 0xdbfffcffff3dbf53ffd4fff6ff6fffdbffdbfdbffb2efe917f505fd43ed0ac0c2b030b7ffdbaae2e9bfdbfff6fff
  | 0, 3 => 0x55141780a2897cf25ffffffaaebe920009000240beab0faac3c385f3c97cf2ffeabafaaebc2dfff6fffdbf
  | 0, 4 => 0xd8cd34334d0c9ccb2e228b826228bccb2d00551400000aa77edbdfb6fffffffffffff93ff50ffd43e4ffd43ff50f
  | 0, 5 => 0xfffffffffffe4ffd42ab00aebfcfeff3fbe85f3497cd2fb7ffdbfff6fd2f53f280aca93ff50ffd43fb5f3fd7cfff
  | 0, 6 => 0xe17cf25f3cbf6334d089242b7bbcbfff6f49ccb2f76dbd6ea2affdbfd47a0c36830d02776dbccb2fbfaaebfffff5
  | 0, 7 => 0x27f6dbfdb6fe4ffd43ff50fc17cf05f3c3ffffffffffff0a800ca00303fffffffffff6776fbddbefc90022c008b0
  | 0, 8 => 0x385f3c828a2af3fff2fffcbf9dfbef7efbfffbbeffffff7fffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 46 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 46 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 69 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 69 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 69 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 69 then wireAt i else 0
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
  | 6 => 13
  | 7 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xd37497c9cbfa0de6a17fd5a88d4c6ee478a8109f74da41bc556cd20e4b8d866229bc49471d37a65c1c041e2e14e06d240ab64e8b
  | 7, 0 => 0x60b05f565f4485972ebb9d35112cbf77
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | 7, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 6 s ws hint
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
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_126 == dom_126) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 69 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 69 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 24 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 8 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 24 → Z 7 i = true := (range_split z7_0 z7_16)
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
def pairsG : List (Nat × Nat) := [(25, 89), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (34, 98), (35, 99), (38, 102), (39, 103), (40, 104), (41, 105), (42, 106), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 112), (49, 113), (50, 114), (51, 115), (52, 60), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 60), (56, 120), (57, 61), (57, 121), (58, 62), (58, 122), (59, 63), (59, 123), (66, 98), (67, 99), (70, 102), (71, 103), (72, 104), (73, 89), (73, 105), (74, 106), (75, 91), (75, 107), (76, 92), (76, 108), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (80, 112), (81, 89), (81, 113), (82, 114), (83, 91), (83, 115), (84, 92), (84, 116), (85, 93), (85, 117), (86, 94), (86, 118), (87, 95), (87, 119), (88, 89), (88, 92), (88, 120), (90, 91), (90, 94), (90, 122), (96, 98), (96, 104), (96, 112), (97, 99), (97, 105), (97, 113), (100, 102), (100, 108), (100, 116), (101, 103), (101, 109), (101, 117)]
def r1sG : List Nat := [25, 27, 28, 28, 29, 29, 30, 30, 31, 31, 34, 35, 38, 39, 40, 41, 42, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 49, 50, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 58, 58, 59, 59, 66, 67, 70, 71, 72, 73, 73, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 81, 81, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 88, 88, 88, 90, 90, 90, 96, 96, 96, 97, 97, 97, 100, 100, 100, 101, 101, 101]
def r2sG : List Nat := [89, 91, 60, 92, 61, 93, 62, 94, 63, 95, 98, 99, 102, 103, 104, 105, 106, 107, 60, 108, 61, 109, 62, 110, 63, 111, 112, 113, 114, 115, 60, 116, 61, 117, 62, 118, 63, 119, 60, 120, 61, 121, 62, 122, 63, 123, 98, 99, 102, 103, 104, 89, 105, 106, 91, 107, 92, 108, 93, 109, 94, 110, 95, 111, 112, 89, 113, 114, 91, 115, 92, 116, 93, 117, 94, 118, 95, 119, 89, 92, 120, 91, 94, 122, 98, 104, 112, 99, 105, 113, 102, 108, 116, 103, 109, 117]
def mpG : Nat := 0xffffffffffffffffffffffff
def pool6G : List Nat := [95894260759664, 111425667818096, 99090186189916, 111244874769000, 65005846030396, 51811522599996, 87115614151257, 59572898326844, 110287636355432, 95791582310492, 111279100289648, 60607748989500, 99205680807266, 95998515898457, 95911841391193, 60676705119292, 82717301423714, 51811892355644, 99090184299100, 111391442297448, 86996264444508, 110183883563888, 60607799321148, 95792356942428, 87063807999080, 65005846028860, 58469091665980, 95997740740697, 51811706298940, 60676334250044, 34219000158562, 111424862698608, 111390502960232, 87115748368985, 95997606520921, 95911707173465, 60676468469820]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 4
  | 5 => 82
  | 6 => 369
  | 7 => 1005
  | 8 => 406
  | 9 => 26
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xc988f691a0726e7135a5a4d10c8f1cb1
  | 5, 0 => 0xae1a2f56add05398abbe430aa9e0914b9a8f4005996e2c949259b71f8a03373e89fb7e3b85a6111e8586f65481b6f4a47f36e4477d6e05247bfe8f83797aab727430c84172c3d84c7044e16c6ff6b7426e7e0e5a6cbd8d7869bbea0068b57c0d670d7b0764961c4f62fcc53162cde25a6093347a59f70d67590192d8555fd8275367951f51c5567b4f942c46498d8adf4324acff424e762d38a0fd5b2f9a006e2f60067f2c34774728122fb2280e4d1726e5156825d2a4e62304200920ca3b0020451db11fe44a8b1cff08371c7a02d9141f37f50f57c5760e96e45a0cdcd9970b4701c109ed43000975b7e607a4ceeb061aa81203d2d50801b119820193c9ba
  | 5, 1 => 0xfac2f122f1c2bf5ef1a3a494ef275aa2edda5f27ece4e498da9abc9ad9de4b43d32a2947cf197371ceea909ac5964acec1bc6e4ebf372c31bac86728b2073f12b0907c92ae28d11d
  | 6, 0 => 0x1cff89621cd0a68b1c5c44e01ae8091f1ad932991a970b1d1a6ab61f19b228fa18eb6fc418bf755e1869082d1852e55717f6bf5a17c7785a174eb9ae147059701456b3041392437d130457091303e24f12f62ab612b3e27b11f9625711cc76e7109d3e490fd13aff0f3de03e0ec315390e72def10dfdc9e40dfbb8d40db140450d861cc90cd500610c6637660baa1cff0b9c63110b6e28780b25bf930abdc0df0a2f024c09b8570609a901a909556f9f093a4ec708f5c68b08a866bd07a236cc067e28320513977f0504ba1d04ba3bf0049e205003bd58e303904f1003706d3b0243897001e5ae7c01c6b55201b1e6520121aaf601219ede0072688c003fdc58
  | 6, 1 => 0x3bb9b8d53b4982753ae28ad93a0aeec539e0c05139492d1c39299cc43909b27a38e52c1538707dc437d2952f3770c955370f3d933701c37136bac117365ad607364f034e361414ea343dad4b33dcda2533c1bfb83381a1b43232051d305f99e92fc403472f4e92402f40cafe2f1d73d62ed93d622d9f12ff2d5c8c3d2d384d3a2c970c382ab338072a7d19732a47a59d2a3aba8429373c2c28e1ac612880d28b2849322f28362d3527f0c3462771a8712750fd5b272e7a41269d7fb32699aa2d255462ca23bbdeb0237276cb236bc69423689d0421735bec214cac5421103f38206e01051fdbf58e1fc4ce791fc1a72d1f9cf31b1e98e0801db758761d657a65
  | 6, 2 => 0x5ed28d295eb2ede35dc6a3485d89965d5d3febd55d1996c55ceab3ee5b8c226b5a9b867c5a2a278659d0994f597edc38594311d4591270ca58f88df558d8095658c1b4b258b5a4415878937557ab8be2560bde6d55fdc9af5543065853e0ec3d53da3f9b5367951f534d591152f78a6b52933dc1528f388952846438522f3092520d7caf4f9235b74e5d17a64e5898a24da2997d4d9adf064bc307854afe44584a7f7bc34a722e714a219f004a03939149d2efa248ec213a48a0c92e4844e700473bc06945dfce384473ce52439d12e6439649954223cac24071bab43fdc1ef93fa8d54f3f89ba853f8918453f3926f23f2ed3903eda6e273e30c4b93dde15e7
  | 6, 3 => 0x88bd2a1288b0dc6886eebc19853c02a483a23af982eb176c82e159dd82374813818b75dd7ff59cbb7fc2e2b27fa3c7e87e5a35e57df962bf7ba544237a8fb110797c3ef179271edd790245a6789ab80a78843b8e7883073977426dd3768759c7761b611775fb8f0575e2df49756cf2637542c41574421917742aa81e73979e66738f891b73831f23727f42f77228ff4971cea78f714cac377121512a700aef377009635a6d4d492d6c20245a6ae1bae46a807d786a4fb5046a25b6ad69ea25df689adfee682b954e681a3e7967d317c967d056d067b553d0674e50bf6642c81d6446224c642585a56371d025628b6c5f61ae67ef612a4c9b606e8386603323e9
  | 6, 4 => 0xbcc4bd4fbc40bd9fbaf70ee5ba1a5619b9ff4ad2b7845ef3b6e375cfb4e538bcb484353cb37d4853b3444b07b1c2b708b17cad53b169cf96b10a740eb0907c92aebf6d90ae920e1bae1a2f56abc5838faba668c5ab51d177a8cd4008a7ed252ca6e7a8c9a688a1c1a5785833a4a607bba4416bbaa2afd6dca038174b9fd610819ed118a69e5410939d8eae4e9bb1eca19b58ef5f9b044ea299cd5d7a989d5044975c59ae967fb1fa95f84813957c76d3949d80cb9493d54594649e1393e10f7493db887f93a05638923e31a791cedee590952a70907af8e18ee06ca18de7ab6e8d2ced788a9ae1d28a1bf4e2896a1809891fb5de891c37a2890e09fe88ed54cb
  | 6, 5 => 0xfed15c3dfe769283f42767d3f2963fa3f0b15c8af0910a82ef422d6beefe69ffedb54ce0eca4063aea1b5f7de99cc49fe810966fe7f730bbe704dad0e701b62ce54f0775e4aa246ae2113404e1f8ed3fe131d703df4548b4deda0943dea2c776ddb95492dd004ea5dcb402ced6e2333dd5d24e4ad3b9cb05d152c2a7d12d4ba0d0f13856d0d323d6cff7b1a3cd198198cc8ea7d2cbc5fe40c9439cb4c827ded4c7dcd9bdc6fcd68cc34a0c9cc2edbeb2c11ed75ac06e2319bf5f408abe3edb35bda66f66
  | 7, 0 => 0x7392e7e072df15d06f1647006eb86ba06e6a5af06d5343206d3820c06cb4f9006a7373d06a58873067fba650679bdc106287a7605cb050505bb124b05b5f86d05b0d54a058fd2730580333b055b9fab055a94d3055150640542912705382aab05356f3f052e909a04daee2e04c274a204a13fd5049854cd0489a5ac046b9328045ad592044f8bc20430e60a03d7999b03d1490503bc41f30397bbd8036ac188032ae2240313303702e6c1d802d6b59702c3a51a02c36ffb02af72fa02750610027217340247ab310217f6ea0217769f01db182601cb171101c0a2e70187ef9601844485012c01f600dc2c9a00bfa29700bd337000b2724200a6187500a4a32e
  | 7, 1 => 0x10d0e74110c2f50510b1f34d1092fa65107ee1451058ad20101fb9ab1010acfc100cd41a0fa9733d0f69e99c0f4dab8f0ebad8e80e9ae28d0e977a600e6fa2b50e3a65150e3120a60e262e370e226fa30e150fb00db699dc0d4d055b0d37c6c30d1c85c60cf472090cd464e30c774c3c0c52c6710c09eee00befe3130bb538790b9faaee0b802fe30b37ca880b30fd1d0af6d4f80ac3c2f00a606dbb0a16031a0a15f3e70a0e188609cbe13e09a901a909928d3a097a662109657e6d0935c21c090bc32608b4d95c08a9fb460891d3ec085d631f081ffc5a08188a6807f0224907df2d3d07dca6b807b4cd8f07b3f6a507b04a66079bf50807847ea50752c675
  | 7, 2 => 0x1a5e9e631a42a17d1a3cd7d11a1c587a19f6988819d173c119a027c1197966591973fc4e195744361930386b19011df918f85fc118f07d3e18b8204618b5b2141815c0da17f82e6017e0b04117e0636a17dcf0d817a34129175f864b175e0d31175132011749637517352684171c5af616ed781f16e500d916aed34e16a5f85a161f05b615f2029c15e7beba15e1007b15d0503915c96317158ea45c157da31b15432df715192c5f14f09fbe14ea93a514e9bf22146edd03146ac20b143a56b4141078c913fbf5b413e604af13cca60e13870ab2133f340b133d416c1307e7a911b2c03511a83f7a11870aad11427efe113ef7131129b4bb11212c48111ba5e1
  | 7, 3 => 0x24b9d8b0246cacb8245298f523f9ae8823daaaca23cacbb1233bb589231f235d231abb2222cbbd57229da41f229214d4226f8be62264a4d92254e3ac223761b021c1e7cd21c1a0cc21af3d442174f911216dceef21501ecc21265a0720dbf52020c57e8d20c4880820917237203dc7d22039438d2024fee32014f6c6200418631ffdbfd21fdd55ed1f8615fe1f72cf5a1f70f68e1f4709081efe32041efb0e661ef3bdcc1ed15e401ec9a6f71e2d3a7e1e2849d61e15127d1e0a49531dd8b0441dd46e5c1d73a4101c98c68b1c8e841f1c71e4881c4519d01c159b971bf5e1041bd8fca61baa94c31b2d10cc1afada881ad317441ab4251f1a8af6b41a6f9900
  | 7, 4 => 0x2f4f3ae72f40cafe2f3496002f1cdf502efc0c8a2eb9c2762e62bb862dfeff862de73c532dcc5da52dbd69052da28bf22d9a62972d8fa4172d7556fd2d2026de2cfe0c6a2cc663a72caa9bf32c6000622c4f33532c2bc37a2c2916912be0d93e2bd16bc02b895bc02b7c21eb2b7899f42b6ded562b57f9062b32fe982b18875c2ae907422adb17f52a71b0ff2a695e602a5c92ff29e3487529c0dace29bb752129aa786a290b1ed12904cf2529018c1128e1ac6128c747de285d88612839bed8282ad52b282aaa3b27e6ad5c27af3d692757fe68274327e327081a1826e9df68267858ab26668a43265d7657264359e625347bef251ff9a024d9ce6d24c2bbb0
  | 7, 5 => 0x3a8e268839f3234e39f0b0df39c5a6e339ac2e7f39a68c19398bb5c039732b50395d73d239137249390ca173390150a338d819b038963b31386169bc3846089137a9b3b8370cce2b36c9134d36c2c61036b4acd836683034365c1b0335fff72035ad2d64359605a0353188ad352a8716351f89b034fd8f9434d6c16c34c0a98033f4f10c33d7b72333a2557d33a1d4ea339b8a6f337549813352c39633476c9132f95b2332b48d08328181fc327dfa05320abe7131fd01b231db9e1631ac721c318250eb3148b4343145320430f34d8830f1f00030c18748307aa7fa3073ff603067234630218061300085fa2ffe65202fd2803f2f8cd8d72f8cbdb42f634744
  | 7, 6 => 0x45553f88454df6fc44c5664a444248e844422726442856a043ed5e4243c390384391f8bf4387f5ca436df6ca434e2aa442e5da05428bfec142870bdb42844824427d6d00427afdc5426384a34234e40241e127b141dd505641dca50e41ba6c9041b9b3a14141bd05412de94d4126724d40d2088b40a42f69406732c93ff49df23fec9e6d3f674cd43f2e5e1d3ec585cf3ebef24e3e96e1f93e909fe63e3769f53e16d9033df1af803dc59a353dbcd7213d97b5fa3d9558c63d7378153d6d90453d6d39193cf674173ce0386a3c763adf3c6ac7813c6600cc3c2e3a943c26095c3c09677a3bc964ca3b869eb03b4982753b48865e3af7f12a3aef7cbf3ab2287d
  | 7, 7 => 0x515586d5510967b850d1b4cd50767cff5053c1a2502950cc500b2b294ff0fb434fdc9dd44f6337d84f52bb704f3b394e4f2706004ed3e7264ebf7f264e8201fd4e04f6154deb255e4db234114daf738d4d7ce0cc4d6c88044d5c95d24d32f97f4d2da6704cfc35ac4cbf4ce24ca055284c83a5fa4c430bcc4c2a4e434c1428f54be9b81f4be803844b6418664b5bdbda4b4d97c54b26f3ae4a3d53c24a07da0049dd75b749db5121498c6bec49680422496638ed4950925948af2fa248a0f85a485b9b8f48471d16483e998a483633aa4819dac647eb3247478b049c46eb99b446dcc42c46dbfe3246b6f1a6466de16745ea10404598f8e7458405e84575c7ca
  | 7, 8 => 0x606b45c5604cec405ff310fc5fd8ab745fa4a91b5f8d5de55f368a445ed23b835e46352d5e21f32a5de5ef405dd449385d21bbb05d2039a05cea680c5c6564045c40e5725be9bf4c5b9ca7bf5b8875b95b7166095b2f385c5a18f8a059cac03a59b96e7759b0721d598d1b97594ce299593190ac58fc3f3e58bae3485849e33e5843081a581f726857eebc4c57d39ac257cb3d6257973c4957542c31567f2d7855eca32755e5f96d55c2cce9556ef3b354ff352254adaf955497707f5476faa353d021ab53c3432c53b93c0053b74a9a53ab03fa5392541d5357a39c533f520a532dee84530a146a52f73cc452bede4352b2bba451f3d5ae51bb169f518effe4
  | 7, 9 => 0x71f0a60171bb686171b223f27188028c7170b8117165625d713c407e70ed820470833a4e705a60a26f6568216f307cc56f0d31046ed9ebf36ecd3cef6ea2cc196e843f0f6e3e6d736e3170506dee6d9f6ddd75e16dd475796d9e203b6cf2899a6cb71cf26c4a3ae16c2baf5e6b9178b06b7f01cc6b40a50a6b34f9f16af45aa56a9340c36a6573196a34abbc6a2fa1c4694e60a86931d89668d99ab168b92df7685f1858681960256747949566e94840662ec624661cab1865b6965d6566451d6526cf0a64e4a61b642f99e064271bc163f6989a63bca968637cb3906309a56b62f2ad8e629c57616227006461efe95d61e7721761b3cde661b055376113f808
  | 7, 10 => 0x82483f6781e30ec3816145a28142ead881039ef480dfd2ba80b0ace980acc0b280564e057f7b8afc7f6653577f273ed07ebd748f7eb5b3787e89b94e7e836c017e0913087dadb6747d3ebbd87d233c4d7d2177ed7d0d2faf7c909a017c71808a7c3625d37c0960437c09507f7bf4613e7b87862a7b643d287b3c52347acfa6757ac340b97ab94d377a43d3547a3e638e79945916798cf91f792b006d790c87ae790245a678bfda4378804a3378632f6477f6ef0277311d347610b796758df98c75464230752d1ab174e005d2746f70fc742d5f6d73e68f5273cf1318739859d4737288607318b35072f18487729d4aaf728b6a4472562a0c721be5d9720bcf6a
  | 7, 11 => 0x93a695fe9329b46892cbdb9a929de29c927b9a5b91f26ddc91d10b0191c74ca491bbdcff913c4cbb91238f3e9112bb21910866ae90faa97290f6c0a690e3d84a9063591e902b9f3f8f6852a28eea1bbb8ebddac68e8552348e51afca8dc931fe8d3c171e8d2739828c85d2718c4661908c24ff4b8bcf62858b71a4718b4beb2f8a891d6489f3052f8973e9a4897095a788fddb6d88ec74ce88dc4f8288bb8eed883da61f883a1e28880cee86880948ff875cc5a78698f6258687d5498645f255861c2e0f85c8c27185c8c0fd8575eea385470bcc851f6b6784f56da28470c927845a8e8b8400712083fe0d7283bb23a9833ce7a0828287ca8266625e82649a20
  | 7, 12 => 0xa9f54c86a9f31830a7a959eca736751fa71f7285a712fc0ba6b7216ca699e0a7a5ecd2b1a56f79faa55672b6a4dddfcfa4d55030a4cb275da4c2c051a3f43a8ba3f25576a3a292e9a398e6b4a36da1b9a2feb719a2d8e078a2595a12a2349ef6a1e98882a1bba7cca1047a5da0fc0317a06a69f0a03607f49f7181e09f2dd7079e9a6f8f9e86ebbb9e5a14da9e176ecb9d6834e89cfce74e9cbd756f9c8253ef9c2a058a9bd8e9f99bb837259baa01589ba634639b0d9c679b08f7629a74c3bf9a71029c9a552cae99e19a3299d72d40984822e49743c19996ec295d96d73eeb95e6026195aa988195738f3a952370f794fe525c94a1bc9894a1765a946084ed
  | 7, 13 => 0xc2a30e25c24e5a2fc158cb21c1322c55c0f11e14bff2a1a9bf5f408abf5e6533bf40bc43bef72578be874e86bd8f8998bd13b98abd0e7074bcf52ed7bcd10156bcb49530bc53f60abc464da1bc21c0afbbeff342bbc40b66bbc3745abb7fb36cbb08f23ebaa00935ba1a5619b8f1c043b8e17e1bb8d4206eb8ced7c7b874fc83b6c19e31b6a0808bb5a4d64fb5a3a737b5371cfab5100330b39cec44b32dd002b2789a5bb2526df9b2115aa0b1c24a7fb1a32fb5b17cad53b0eb5c7fb08b28f8afbc9eafaf4ca8e9aee51bb2aeb1f0d4ae86b496ad3439d3acabc3d2ac9d4b7eac9903d4ac82173dac65e7a8ac564c50abbcdabeaba21d90ab2b35feaafd39a3
  | 7, 14 => 0xdb87ebc1db71c8ebdb357291db2e107dda880b28da222d67d9ec8cf9d9c529f5d944bbf7d844951ed82d9777d80e85afd80a149bd72631afd70242c1d6dfe4e7d5fe0f03d5d24e4ad43ee6d4d3ceed02d3c5372bd2bf91f9d295f810cfce2b98cf765337cf64d7cccf407144cf007eb0cefcf6b9cee5fbffce98c8f3cdbd0c68cd2dcdf1cbe243f8cbaf31f0caf61bb6ca483f32ca181264c9b8d592c9911ba5c96a27d9c93799a9c8c84686c813aa97c7adb006c7acca24c7a59af4c7778c84c6e41e55c628f1cdc5d810bac5d78b1bc5c9060fc59f2742c570eca9c5464492c537b917c52883c4c4f0cb8fc4a55fa2c4a27a40c47e3942c403ad38c398714f
  | 7, 15 => 0xffe836c7fe769283fccf202efc792c06fbc92630fb12168efa7f5c01f9f3480af9edf692f9867827f8e60afef68800fcf523895df44badfaf0f0afddf0ca90eaedc280a3ed22a832ebadf43beb50b2f4eab89a10e83b6323e7bf7392e76805c1e6e4a089e627e114e5f107d1e5abbc3ae56bc6ade485ba91e4205b86e36622a8e238f166e1a4f3d6e08e32fbe02fe6a6dfc005fcdf75648adf58acbdde50faa1de025de7dd777b33dc2743b2dc05a8dadbe64988
  | 8, 0 => 0x239cfdf32374e49921491ba6211ed87820d53b2f20d44a151fdcceb81f7a0c981f233dd11f1de2f31d6cc1251d29cf891afe09451a80a4a91a69146e1a468bb519cec221194af0fa191da05117f479d317beeb92179e92531783eafc168f19c1166078f416410bfc15ecdf7b14e4c638144d75e4143b447a13e03d4013b0aa691363b45d13525e141344524f1297dbf810fb98ac10cf47f7105fae6e100ddd370f6354fd0e5087eb0d35e4690d0d0f390cf90b1c0c3965cf0b0609310b006cfe0a1fa6d609c00ece0959750709362f25090539cd08132e7707e8d2500570b7a90455b239040b5797039fa6b5033360f9031a46c50163536b01203cb500274461
  | 8, 1 => 0x3c82caf53c72e43a3c47a3c83c1a0eb13b6409d339a231d3394fb8b4392c4c5d38fa1ff638b5980338334b8d3758d8c136703f89362d840b360b263135fd664935ca05f63539ee0d351f4ba535099d5034fd8f9434f2412834a6bbf3348ca9593380ffa732c6f13132a3cb59326090e231b117213158e5f73157935130f8a76830dfb2f830672346304d10ac2fd2b83c2f6adf782f407caf2eeb9d9e2e1d54c32de250752dba14ed2d8fa4172d5db3a82d194d4a2d137bb42c54b4db2b6edaf12b61d0852b18875c2a68cb132a23fcd82a134ad9299e18fb28e43b1e28d3e30727dc96a026516308263c19f42603f20d25cf8ed224bbdf5924582c84242898c8
  | 8, 2 => 0x59287c4758d9d41758afec955863acf857fc45db561caa3e555817c9551c322b5497707f5448d1755398c6f2536d36bc535bbafb53580fea53203740530624a652ffcd5b52f4ce4052936dfc526dcb4f5259d3f652307e334fd860234fd261444f18773d4ef8d9b44d7b386b4d654bd94d6518eb4d625a1e4d2c78994c976bcf4c52afd94bda97b44b7de22049d14abc48ecdfec48812873485d335648262bfc4813172c47e83f484747e7a8462e36a14553225e454ab35b451c491b451304ac431145a441dca50e41cdcf1041bf3ebf41bedf3841579f7d4129e34b40bb73743fb6052e3f6bf1183f465bba3f3c68383ea9d6383e8e344a3e70b6583c9cdd8f
  | 8, 3 => 0x7761408c775fe21d76ce82737656ba3b7610422375ae762f7432ac4a73c806ee730253f47289c442728000f871d18b37709007b36ffb47d66f3bee466dc9ac696d7021b16ccea5ed6c7230226bc50eb06ba5f3e66b6945db6af6840369f7689d69a020e9698745fb68cac9576722695266a00faf669636966633c4bb661c891c65bf9eef65a3f96a65a071736589e6d0657e3cb1648b31c762f4f7ad6285beb26256236e6252acaa619d587e6151ec7461437d3a612176f45ffebdc45fe8db155fcb7c025ed814615e46c38d5e10b92b5dfdfb1f5d220a4f5c5a729c5be9bf4c5b104e755aec5f875ad63cb15ab1743c5aa50f235a659f5159ad0f6d595bcad8
  | 8, 4 => 0xa0580e3aa01ea3699e7fde839e57715f9dbed3489d7dd3be9d74f3089d5b548d9c5450049b35b8879af4a6149a74c3bf9a24df759a1ae87b999d40fd99563c299953801d97a08bf09749932f973ed5bb971b78fa95f6170294c2039893ef512a9247594f92251e76913b183990f3b9b090bb5efa8fd5b8278fb8059a8f2bc7448e51afca8c2c63ac8bd5dd3d8b0f80e88a31c075890870db88da37c6873abcfc873a781287229b2985618e7784554d618335bccb82f60cfb8245fc6c815e91d7802bb5fe7f4e6f717e29b6107e29734e7dbe67387caee35a7c9d6db97be224367b4f81ea7a55ec89799058d5796de2c7790c87ae78684b4e781bbe8877d54625
  | 8, 5 => 0xd92f797bd64c5e49d4f48d21d33a43c5d303e22ad2ef3c3dd2093797d157a9bfcfe6e6c3cfa4cb5dcf7e006acf2a06eacdfdc547cd1d64afcb29cfb9c9a9074bc95ae30ec93813c2c8ddcc02c78ef939c74fc98cc44606acc34e16adc25b793ec24a4dcbc13ca045c1162fb5bfa849dfbf455558be9151c1bdab94d2bcb47917bca76cc7bbec2fc5baf6b536ba6412eab91fb8a3b816bc4ab7f3667ab7304f88b574d8fab2de2e72b270e6dfb1c7f7b8b12b8a76b0ba412eafdf0f0daf93f7f8ae9e95c5ae0840e0adeac070aba72f48ab8343f3aa8f5ebaaa2928b5a9167427a7451c10a53e5d47a5131d6fa4dddfcfa4d49b60a2dc573ea22ad984a1227608
  | 8, 6 => 0xfc53be82f8936417f7c4f1aef7705476f6028035f5d284e5f43ab31cefd70c9eef56e089eee682d4eb9773f1eb96dffce8975068e8327a9ee6b6c017e4fa4eb6df632782dc63cb42db9cc1d4dacbd15ada67937eda357379
  | 9, 0 => 0xf7e6f7f4f1b3c92fcd3d5fe9ac905a35aa83b7faa4f402a5904481bd867a8758823aeeab6992b6f7475dbbe83d421e4436c21e2331caa44b30be63352a92cbe429b90324227957f719d9378512859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffcc00000000ffffffcc00000000ffffffffffffffff0000000000000000f0000000f0000000f0000000f0000000aa000000aa000000aa000000aa000000ffffffff00000000ffffffff00000000fa000000fa000000fa000000fa000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffccffffffcc0000000000000000
  | 0, 1 => 0xffff0000fafa0000f0f00000f0f00000ffff0000ffff0000ffff0000ffff0000ffffffff00000000f0f0f0f00000000000ff00ff00ff00ff00ff00ff00ff00fffafafafafafafafa0000000000000000ff00ff00fa00fa00f000f000f000f000cccccccccccccccccccccccccccccccc0000ffff0000ffff0000ffff0000ffff
  | 0, 2 => 0xffccffccffccffccf0c0f0c0f0c0f0c0ffff000000000000ffff000000000000ffffffccffff00000000000000000000ffffffcc00000000ffff000000000000ff000000ff000000ff000000ff000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaff00ff00ff00ff00ff00ff00ff00ff00ffffccccfefeccccfcfcccccfcfccccc
  | 0, 3 => 0xff00ff00ff00ff00f000f00000000000ffffffff000000000000000000000000fffffffffafafafa0000000000000000ffffccccffffccccffffccccffffccccff00ff00fa00fa00fa00fa00fa00fa00ff000033ff000033ff000033ff000033ffffffccff00ff000000000000000000fa00fa00fa00fa00fa00fa00fa00fa00
  | 0, 4 => 0xff00ff00fa00fa00ff00ff0000000000ff00ff00ff000000ff000000ff000000ffffccccffffcccc0000000000000000ffffffcc00000000ff00ff0000000000ff00ff00ff00ff00000000000000000000000000ffffffff00000000ffffffff0000000000000000fffffffffffffffffafafafafafafafafafafafafafafafa
  | 0, 5 => 0xffffffccaaaaaa88ffffffccaaaaaa88ffccffccfac8fac8f0c0f0c0f0c0f0c0ffccffccffccffccfcccfcccfcccfcccfa00fa00fa00fa00f000f000f000f000ffffffff00000000f0f0000000000000fafaaaaafafaaaaa0000000000000000faaafaaafaaafaaafaaafaaafaaafaaaffffffff00000000f000f00000000000
  | 0, 6 => 0xffff0000faaa0000f0000000f0000000ffff0000ffff00000000000000000000ffffffeeaaaaaaaaffffffeeaaaaaaaaffff0000ff000000ff000000ff000000fa00ff00fa00ff00f000f000f000f000ffff0000ff000000ffff0000ff000000ffccffcc00000000ffccffcc00000000f000f000f000f000f000f000f000f000
  | 0, 7 => 0xf0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c00000ffff0505ffff0f0fffff0f0fffffffffffffaaaaaaaaffffffffaaaaaaaaf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f00000f0f00000f0f00000f0f0000000ffffcc00ffffcc00ffffcc00ffffcc00ffffff00ffffff00ffffff00ffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
  | 0, 8 => 0x33ffffffff00000033ffffffffffccffccffccffccffccffccffccffccff00ff0000000000ff00ff0000000000fffffffffa00fa000000000000000000fafa0000fafa0000fafa0000fafa0000ff00ff00ff00ff00f000f000f000f000ffffffccffccffcc0000000000000000ffffffffff00ff000000000000000000
  | 0, 9 => 0xfffffffffafaaaaaf0f00000f0f000000000003300000033fffffffffffffffffafafafafafafafaf0f0f0f000000000ffffffccffffffccffffffccffffffcc00000000ffffffff0f0f0f0fffffffffff00ff00fa00fa00ff00ff00fa00fa00ffff0000ffff0000f0f00000f0f00000f0f0f000f0f0f000f0f0f000f0f0f000
  | 0, 10 => 0xffffffffffff00000000000000000000ffffffffaaaaaaaaff00ff00aa00aa00ffffffff00000000ffff00000000000000000000ffffffffffffffffffffffffffff0000ffff0000ffff0000000000000505050505050505ffffffffffffffffffffffcc00000000ffffcccc00000000faff0000faff0000f0f00000f0f00000
  | 0, 11 => 0xffffffffffccffcc000000000000000000003333555577770000333355557777ff00ff00aa00aa000000000000000000fffffafafafafafaf0f0f0f0f0f0f0f0fffffffffffffffff000f000f000f000ffffffccffffffccccccccccccccccccff00ff00ff00ff00ff00ff0000000000ff00ff00ff000000ff00ff00ff000000
  | 0, 12 => 0xffffffff0000fffffffffffffafafffffafafffff0f0f0f0f0f0f0f0ffff0000ffcc0000ffff0000ffcc0000ff00ff00aa00aa00ff00ff00aa00aa000fff0fff0fff0fff0fff0fff0fff0fffffffccccfafac8c8ffffccccfafac8c8ffff0000faaa0000ffff0000faaa0000fffffffffafafafaf0f0f0f0f0f0f0f0
  | 0, 13 => 0xffff0000fafa0000ffff0000fafa0000fafaaaaafafaaaaafafaaaaafafaaaaaffffccccffffccccfcfcccccfcfcccccf0f0f0f0f0f0f0f00000000000000000ff00cc00ff00cc00ff00cc00ff00cc00ffcc0000ffcc0000ffcc0000ffcc0000fff0fff0fff0fff0f0f0f0f0f0f0f0f0ffffff00ffffff00ffffff00ffffff00
  | 0, 14 => 0xffffffff00000000ff00ff0000000000ffccffccffccffcc0000000000000000ffff0000ffaa0000ffff0000ffaa00000f0fcccc0f0fcccc0f0fcccc0f0fccccffff0000aaaa0000ffff0000aaaa0000ffffffffffffaaaa0000000000000000ffffffffff00ff00ffffffffff00ff00f0f0f0f0f0f0f0f0f0f0f0f000000000
  | 0, 15 => 0xffccffccaa88aa88ffccffccaa88aa88fffffffffffffffff0f0f0f0f0f0f0f0ff00ff00ff00ff00f0000000f0000000ff00ff00ff00ff00ff00cc00ff00cc00fffffffffafafafafffffffffafafafafffffffff0f0f0f0f0f0f0f0f0f0f0f0ff00ff0000ff00ffff00ff0000ff00ffffccffccaa88aa88cccccccc88888888
  | 1, 0 => 0xffffffccffffffccffff0000ffff0000ff00ff00ff00ff00ff000000ff000000ffffccccf0f0c0c0f0f0c0c0f0f0c0c0ffffccccffffccccff00cc00ff00cc00f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0ffffffffaaaaaaaa0000000000000000fafafafafafafafaaaaaaaaaaaaaaaaaffffffccffff0000ffff0000ffff0000
  | 1, 1 => 0xffffffccffffccccffffffccffffccccffffffffaaaaaaaaffffaaaaaaaaaaaaf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a005050505050505050505050505050505aaff0000aaff0000aaff0000aaff0000fffffffffaaafaaa0000000000000000ffffcccc00000000ffffcccc00000000ffffffffffff0000ffff0000ffff0000
  | 1, 2 => 0xffaaffaaaaaaaaaaffaaffaaaaaaaaaafafafafafafafafafafafafa00000000ffffccccaaaa8888ffffccccaaaa8888fffffffff0f0f0f00000000000000000ffff0000ffff00000000ffff0000ffffffffccccffffccccf0f0c0c0f0f0c0c0ffffccccff00cc00ffffccccff00cc00ffccffcceecceeccffccffcceecceecc
  | 1, 3 => 0xffcc0000ffcc0000ffcc0000ffccfffffffff0f00000f0f00000f0f00000fa00ff00fa00ff00fa00ff00fa00ff00f0f0fffff0f0fffff0f0fffff0f0ffffffff0000fafa0000ffff000000000000ffffffff00000000ffccffcc00000000fffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f000000000f0f0f0f000000000
  | 1, 4 => 0xff00ff00ff00ffff00ff00ff00ff00f0f0f0f00f0f0f0ff0f0f0f00f0f0f0fffccffccccccccccffccffccccccccccffffffccffffffccffffccccffffccccfaaafaaafaaafaaa0000000000000000f0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0aa88ffccaa88ffccaa88ffccaa88ffccff00ffffff00ffffff00ffffff00ffff
  | 1, 5 => 0xf0c0ffccf0c0ffccf0c0ffccf0c0ffcc00330033003300330033003300330033ffff0000ffff0000ff00000000000000ffccffccaa88aa880000000000000000ffffffffff0000000000000000000000f0f03333f0f03333f0f03333f0f0333305ff05ff05ff05ff05ff05ff05ff05ff00000000000000000f0f0f0f0f0f0f0f
  | 1, 6 => 0xfa00aa00fa00aa00fa00aa00fa00aa000000ffff5555ffff0000ffff5555ffff00000000ffffffffffffffff00000000f00ff00ff00ff00ff00ff00ff00ff00ff0ccf0ccf0ccf0ccf0ccf0ccf0ccf0cc0fff0ccc0fff0ccc0fff0ccc0fff0cccfaff0000faff0000faff0000faff0000ffffccccaaaa8888aaaa8888aaaa8888
  | 1, 7 => 0xfffffffffafa0000fffffffffafa0000ffffffffaaaaaaaaaaaaaaaaaaaaaaaaffffffccffff0000ffffffccffff000000000000050505050f0f0f0f0f0f0f0ff0f30033f0f30033f0f30033f0f30033fff0fff0aaa0aaa0fff0fff0aaa0aaa0ff00ff00fa000000ff00ff00fa000000f0f0f0f0f0f00000f0f0f0f0f0f00000
  | 1, 8 => 0xaaccaaccaaccaaccaaccaaccaaccaaccfafafafafafafafaf000f000f000f000ffffffff00000000fafafafa00000000f000f000f000f000f000f00000000000ffffccccffffccccffffcccccccccccc0000ffffffff00000000ffffffff0000ffff0000ffff0000ffff0000aaaa0000ffffccccffffcccccccccccccccccccc
  | 1, 9 => 0xffff0000aaaa0000aaaa0000aaaa0000fffffffffffffffff0f00000f0f000000000ffff0000ffff0f0fffff0f0ffffff0ffc0ccf0ffc0ccf0ffc0ccf0ffc0ccffccffccffccffccccccccccccccccccffffffccffffffccff00ff00ff00ff00ffffffff00000000ff00000000000000fffffffffaaafaaaf000f000f000f000
  | 1, 10 => 0xffffffccff00ff00ffffffccff00ff000f000f000f000f000f000f000f000f00ffffff00aaaaaa00ffffff00aaaaaa00fffffffffffffffff0f0f0f000000000ff00ff00fa00fa00ff00ff00aa00aa00ffffccccccccccccffffccccccccccccffffccccffffccccffffcccc000000000000000005050505ffffffffffffffff
  | 1, 11 => 0xffff0000ffffffffffffffffffff00ff00ffffffffff00ff00ffffffffff0000ffff0505ffff0000ffff0505fffffff0fff0faf0faf0f0f0f0f0f0f0f0f00000000000ff00ffffffffffffffffff00ff00ff00ff00ff00ff00fffffffffffffffffffafafafaffffffff00000000fffffffffafafafafafafafafafafafa
  | 1, 12 => 0xf0f0f0f0f0f0f0f0f0f00000f0f00000f0fff0fff0fff0fff0fff0fff0fff0ffaa00ff00aa00ff00aa00ff00aa00ff00f0f0f0f0fffffffff0f0f0f0ffffffff00000000fafafafa00000000fafafafafafafafa00000000fafafafa00000000fffff0f0fafaf0f0fffff0f0fafaf0f0ffff0000ff000000ffff000000000000
  | 1, 13 => 0xffccccccaa888888ffccccccaa888888ffffffffaaaaaaaaf0f0f0f0a0a0a0a0ffffffff0000000000000000ffffffffffffffffff00ff00ff00ff00ff00ff00ffffccccfefeccccffffccccfefeccccf0f0f0f0f0f0f0f00f0f0f0f0f0f0f0fffffffccccccccccffffffcccccccccc00ffff0000ffff0000ffff0000ffff00
  | 1, 14 => 0xff000000ff000000ff000000ff0000fcfcccccfcfcccccfcfcccccfcfcccccffffffffffffffffffffffff00000000fafffafffafffafffafffafffafffaff00000033000000330000003300000033fcccfcccfcccfcccfcccfcccfcccfcccccccccccaaaaaaaaccccccccaaaaaaaaff0000ffff0000ffff0000ffff0000ff
  | 1, 15 => 0xaaaaffffaaaaffffaaaaffffaaaafffffffcffccfffcffccfffcffccfffcffccff00ff00aa00aa00aa00aa00aa00aa00ffffffffffffffffff00ff00ff00ff0000ff00ff00ff00ffffffffffffffffffffffffffffffffffffff0000ffff0000fafafffffafafffffafafffffafaffffffff00ffffff00ffffff00ffffff00ff
  | 2, 0 => 0xfffffafafffffafafffffafafffffafaffffaaaaaaaaaaaaffffaaaaaaaaaaaaffffffffaaffaaffffffffffaaffaaffaaaa0000aaaa0000ffff0000ffff0000fafafafaaaaaaaaa00000000000000000f0fffff0f0fffff0f0fffff0f0ffffffaeafaeafaeafaeafaeafaeafaeafaea00000000550055000000000055005500
  | 2, 1 => 0xccccffccccccffccccccffccccccffcc00003333000033330000333300003333ffffeeeeaaaaaaaaffffeeeeaaaaaaaaccccccccffffffffccccccccffffffffffff0000ffff0000ff000000ff000000ffffffff00000000ffffffff0000ffff000000000000ffffffffffffffffffffffaaffaafaaafaaaffaaffaafaaafaaa
  | 2, 2 => 0x55555555000000005555555500ff00ff55ff55ff00ff00ff55ff55ffccccccccccccccccffffffffccccccccffffffffffff0000ffffffffffff0000ccccccccccccccccffffffffffffffffaaffaaffaaffaaffaaffaaffaaffaafffff00000fff00000fff00000fff00000fffffafaaaaaaaaafffffafaaaaaaaaa
  | 2, 3 => 0xffccffccffffffffffccffccfffffffff0f0fff0f0f0fff0f0f0fff0f0f0fff00000000055555555fffffffffffffffffffffcccfffffcccfffffcccfffffcccffffff0000000000ffffff0000000000ffccfcccffccfcccffccfcccffccfcccccccccccffffccccccccccccffffccccccccccccccccccccccccccccffffffff
  | 2, 4 => 0xf0f0fffff0f0fffff0f0f0f0f0f0f0f0ffffffffffffffff000000000000fffff0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0fff0fff0fff0fff0fff0fff0fff0fff0aaaaaaaaaaaaaaaafffffffffffffffffefeccccfefeccccfefeccccfefeccccfafafafaaaaaaaaafafafafaaaaaaaaaf0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3
  | 2, 5 => 0xffffccccffccccccffffccccffcccccc00ff00ff00ff00ff00ffffff00ffffff0f0f0f0f0f0f0f0f0f0f0f0f00000000f0f0f0f0f0f0f0f0f000f000f000f000aaaaffaaaaaaffaaaaaaffaaaaaaffaa00f000f000f000f000f000f000f000f0ffffcccc000000000000000000000000fa00fa00fa00fa000000000000000000
  | 2, 6 => 0xfffffffffffff0f00000000000000000ffffffffaaaaaaaaffaaffaaaaaaaaaa05050505050505050000000000000000faaa0000faaa0000faaa0000faaa0000ffffffffffffffffffff000000000000fafafafafafa0000fafafafafafa00000f00ff000f00ff000f00ff000f00ff00cfcccfcccfcccfcccfcccfcccfcccfcc
  | 2, 7 => 0xffccccccffccccccffccccccffcccccc0000ffff00ffffff0000ffff00ffffffffccffccffccffccffcc0000ffcc0000f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0ffff0000ffff00ffffff0000ffff00ffffffffff00000000ffffcccc00000000ffffcccceeeeccccffffcccceeeeccccaaffaaffaaffaaffaaaaaaaaaaaaaaaa
  | 2, 8 => 0xff00ff00ff00ff00fa00fa00fa00fa00aaaaaaaaaaaaaaaaffffffffaaaaaaaafffff0f0fffff0f0f0f0f0f0f0f0f0f0ffffaaaaaaaaaaaa0000000000000000f0f0f0f0f000f000f0f0f0f0f000f000fffff0f0fffff0f00000000000000000ffffffff00000000ffffff0000000000ffffccccfcfcccccffffccccfcfccccc
  | 2, 9 => 0xffffffffffffffffff000000ff0000000000ffff0000ffff0000000000000000ccccccccddddddddccccccccddddddddf0ff0000f0ff0000f0ff0000f0ff0000fffafffafafafafafffafffafafafafa0000ffff0000ff000000ffff0000ff00f0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0
  | 2, 10 => 0xfff0fff0faf0faf0fff0fff0faf0faf005050505555555550505050555555555f0fff0fff0fff0fff0f0f0f0f0f0f0f0fffcfffcfffcfffcfffcfffcfffcfffc0f0f0f0f0f0f0f0f0f0f00000f0f00000f0f00000f0f00000f0f00000f0f0000ffff0000ffff0000fff00000fff00000f0f000f0f0f000f0f0f000f0f0f000f0
  | 2, 11 => 0xf000fffff000fffff000fffff000ffff000000000000000000ff00ff00ff00ffcccccccc00000000ffffffff00000000ff00ff33ff00ff33ff00ff33ff00ff33ccccccccffccffccccccccccffccffccf0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0fafafafafafafafaffffffffffffffffffccffccffccffccffffffffffffffff
  | 2, 12 => 0xaaffaaffaaaaaaaaaaffaaffaaaaaaaa0f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0afafa0000fafa0000aaaa0000aaaa0000fafac8c8fafac8c8fafac8c8fafac8c8fffffffffafafafaaaaaaaaaaaaaaaaaaaffaaaaaaffaaaaaaffaaaaaaffaaaaffffff00ffff0000ffff0000ffff0000ccccccccccccccccffffccccffffcccc
  | 2, 13 => 0xff000000ff000000ff000000000000000f0f0f0f0f0f00000f0f0f0f0f0f0000ffccffccffccffccffccccccffccccccccccccccccccccccccccffffccccffffccccccccccccccccfcfcfcfcfcfcfcfcffffcccc00000000cccccccc000000000000ff000000ff000000ff000000ff0000333333003333330033333300333333
  | 2, 14 => 0xaaaaaaaaaaaaaaaaaaffaaffaaffaaffffccffcccccccccccccccccccccccccc000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3ffafafafafafafafafafa0000fafa0000aaaaffffaaaaffff0000000000000000ff00ff00ff00cc00ff00ff00ff00cc0000000000ffffffff00000000ffff0000
  | 2, 15 => 0xaaffaaffaaffaaffffffffffffffffffffffffaaaaaaaaaaffffffaaaaaaaaaaffffff00ff00ff00ffff000000000000ffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000ccccccccccccccccffccffccffccffcc00ff00ff00ff00ff0fff0fff0fff0fff00003333ffffffff00003333ffffffff
  | 3, 0 => 0xaaaaaaaaaaaaaaaaffaaffaaffaaffaa00000000555555555555555555555555f0ff00fff0ff00fff0ff00fff0ff00ffffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000ccccccccccffccffccccccccccffccffaaffaaffaaffaaff0000000000000000ffff0000fff00000ffff0000fff00000
  | 3, 1 => 0xf000c000f000c000f000c000f000c00000ff00cc00ff00cc00ff00cc00ff00ccffff0000ffff0000ffff0000f0f00000ffffffffffaaffaaffffffffffaaffaaffffffffaaaaaaaaffffffffffffffffffffffffaaaaaaaafafafafaaaaaaaaafa00fa00aa00aa00fa00fa00aa00aa00ffffffffffffcccc0000000000000000
  | 3, 2 => 0xccccccccffffffffffffffffffffffffffffff00ff00ff00ffffff00ff00ff0005000500050005000500050005000500ff00ff00ff00ff00ffffffffffffffffffffffffffff0000ffffffff00000000fffff0f0fffff0f0fffff0f0fffff0f0aaaaafafaaaaafafaaaaafafaaaaafafaaffffffaaffffffaaffffffaaffffff
  | 3, 3 => 0xffaaffaaaaaaaaaaaaaaaaaaaaaaaaaa00003333000033330000000000000000ffeeffeeaaaaaaaaffeeffeeaaaaaaaaccccccccffffffff0000000000000000aaaabbbbaaaabbbbaaaabbbbaaaabbbbffffffccffccffccffffffccffccffccaaaaaaaaaaaaaaaaffffaaaaffffaaaacfcfcccccfcfcccccfcfcccccfcfcccc
  | 3, 4 => 0xffffffffffff0000ffff0000ffff0000ff000000ffffffffffaaffaa0000000000000000f000f000f000f000f0000000f0000000afafafafaaaaaaaaafafafafaaaaaaaaffffcccccccccccc0000000000000000f000f000f0f0f0f0f000f000f0f0f0f00f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c
  | 3, 5 => 0xffffffffff000000ffffffffff000000fffffffffafaaaaafffffffffafaaaaa00000f0f00000f0f00000f0f00000f0faaaaaaffaaaaaaffaaaaaaffaaaaaaff0f0f0f000f0f0f000f0f0f000f0f0f00ffffffffffffffffffccffccffccffcc0000ffff0000ffff0000ff000000ff00fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 3, 6 => 0xff00aa00aa00aa00ff00aa00aa00aa00ccccccccfcfcfcfcccccccccfcfcfcfcffcccccc00000000ffcccccc00000000f0fff0fff0f0f0f0f0fff0fff0f0f0f000003333000033333333333333333333f0f0f0f0f0fff0fff0f0f0f0f0fff0ffffffffffffccffccffffffffffccffcc00003333333333330000333333333333
  | 3, 7 => 0xfeccfeccfeccfeccfeccfeccfeccfeccffff0000ffff0000ffff00ffffff00fff0f0f0f0f0f0f0f0f0fff0fff0fff0fff0f0f0fff0f0f0fff0f0f0fff0f0f0fff0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0ffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000ffffff00ffff0000ffffff00ffff0000
  | 3, 8 => 0xf0000000f0000000f0000000f000000f0f00000f0f00000f0f0f0f0f0f0f0f0ffff0000ffff0000ffff0000ffffffff05050505050505055555555555555555000000000f0f0f0f000000000f0f0f0faaaaaaaaaaaaaaaafafafafafafafafaf0fffffff0fffffff0fffffff0ffffffffff0000ffff0000ffff0f0fffff0f0f
  | 3, 9 => 0xaaaafafaaaaafafaaaaafafaaaaafafaff000000aa000000ff000000aa000000ffffffff00000000fffff0f00000000000000000ffffffff00000000f0f0f0f000330033000000000033003300000000fffffffffa00fa00fffffffffa00fa00f0f00000f0000000f0f00000f0000000ffccffccf0c0f0c0ffccffccf0c0f0c0
  | 3, 10 => 0xffffffffffffffff00000000ffffffff00000000ffffffff00000000000000000000ffff0000ffff0000f0f00000f0f0fffff0f0aaaaa0a0fffff0f0aaaaa0a0f0f0fffff0f0f0f0f0f0fffff0f0f0f0cccccccccfcfcfcfcccccccccfcfcfcf00000000555555550000000000000000ffffff00ffffff00ff00ff00ff00ff00
  | 3, 11 => 0xccccccccffffffffcccccccccccccccccccccccccccccccccfcfcfcfcfcfcfcfffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff0000000000000000aaaaaaaafafafafaaaaaaaaafafafafaff00ff00f000f000f000f000f000f000000000ff000000ff000000ff000000ffffffffffffffffffffffffffaaaaaaaa
  | 3, 12 => 0xffccccccccccccccffcccccccccccccc0000555555555555000055555555555505550555055505550555055505550555ffffffffff00ff00ffffffff000000000f0f0f0f000000000f0f0f0f00000000f0c0c0c0f0c0c0c0f0c0c0c0f0c0c0c00033003300330033ffffffffffffffffffffff00ffffff000000000000000000
  | 3, 13 => 0xffffffff00000000ffffffff0f0f0f0fffccccccffcccccc0000000000000000f0f0f0f0f0f0f0f0f0f0f0f0fffffffffafafa00fafafa00fafafa00fafafa00f000ff00f000ff00f000ff00f000ff00ffccccccffccccccccccccccccccccccffffffff05050505ffffffff05050505aaaaaaaaaaaaffffaaaaaaaaaaaaffff
  | 3, 14 => 0xff00ff0000000000ff00ff00000000f0f0f0f000000000f0f0f0f0fffffffffafafafaffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafffffffff0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5ffffffffffffff000000000000000000ffaaaaaaaaaaaaaaffaaaaaaaaaaaaaa00000000050505050000000005050505
  | 3, 15 => 0xff00ff0000000000ff00ff00000000ffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000fffffffffffffffffafafafafafafafa0000000000000000ffffffffff00ff0000ff00ff00ff00ff00ff00ff0000000005055555050555550505555505055555aaaaaaaaaaaaaaaaafafafafafafafaf
  | 4, 0 => 0xff000000ff0000000000000000000000fffafffafffafffafffafffafffafffafffff000fffff000fffff000fffff0000000000000000000ff00ff00ff00ff00000f000f000f000f000f000f000f000fffffffffffffffff0000ffff0000ffff00000000000000000000ffff0000fffffff0ff00fff0ff00fff0ff00fff0ff00
  | 4, 1 => 0xffffffffffffffffffffffffff00ff00ff00000000000000ff000000000000000000f0f00000f0f00000f0f00000f0f0000000000000ffff000000000000fffffff0f0f0fff0f0f0fff0f0f0fff0f0f0fffffffffff0fff0fffffffffff0fff0fff0fff0fff0fff0ff00ff00ff00ff00fff0fff0f0f0f0f0fff0fff0f0f0f0f0
  | 4, 2 => 0xffffffffffffaaaaffffffffffffaaaaff00ff00ffffffffff00ff00ffffffff0000ffffffffffff0000fffffffffffffff0fff000000000fff0fff0000000000f0f0f0f0f0f0f0f0000000000000000fffff0f0ffff0000fffff0f0ffff0000ff00f000ff00f000ff00f000ff00f000fffffffffffffffffffffffff0f0f0f0
  | 4, 3 => 0xfffffffffffffffffffff0f0fffff0f0ff00ff00f000f000ff00ff00f000f000ffff0000000000000000000000000000fffffff0fffffff0fffffff0fffffff0fff0fff0fff0fff00000000000000000ffffffffffffff00ffffffffffffff00ffffffff00ff00ffffffffff00ff00fffffffffff000f000fffffffff000f000
  | 4, 4 => 0xffffffffffffffffffffff00ffffff00fffffffff0f0f0f0ffffffff00000000fffffcfcfffffcfcfffffcfcfffffcfcfffffffff0f00000fffffffff0f00000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x1c0501006401c0200406400c0501000400c02004004
  | 5, 0, 0 => 0x380a024220194030380a0241d5084030440f02540e0801f0241e500c1c0440f01940e0440d0241d50700e0440d02d40e06c0d02406500c1a0041201940304c0104819500c0e060170194160440104815505013004120194030441003c0650380d0240c02d40302809020065
  | 5, 0, 1 => 0xc0e0280901940304437024065044200ac090d943501c130040650c43400412019403038330240650c8310c0120194030bc1300406500c0e0442e0194030382d0b0065038110ac090a940e0a42802423500c130141200140e09c010241e500c260041209540e09001048235
  | 5, 0, 2 => 0x3845004091114030704310806500c130041210540e0c43004840501c130fc12019403044090f806500c0e06001001403038300481950f40704c0101940704c0104800501c130f01201940704c3b04806500c010483a019403004120e400500c130483800140e044280240b5
  | 5, 0, 3 => 0x38110340902d42101c130041250381113409079403038420241d500c4c0080101940e0440912c0b500c0e1182c019403128490240650380d0280901940704c4804806501c13080010194130041211c0650380d1080902d4130041208800501c1110c010194031181103c065
  | 5, 0, 4 => 0xc13080010014520381103409501c010483901940704c120e006500c130fc1200145104c010480650f40304c0100140304c3c04800500c130ec1200140e1280d02406500c500240c01940e1181803406501c13014120194030444f02436500c130041200144e00c13004125
  | 5, 0, 5 => 0xc0f0280901940304c48048005
  | 6, 0, 0 => 0xe1143b0241210180000c0e180090300660000e0c4110041217d80000c0e0440117806600003038300240617580000c0e0445c0240660003501c0e0440101980000c0e0805b0242360000304c0116812019800038590c0090481e600053164010241207980005858004090485760000e118110800d01980000c0e158010242360005504420004090d98001505304401024126
  | 6, 0, 1 => 0x31a8110041200180000c0e060690240660000e0800d1080901980000c0e108090180b60000301c13004120198001301300412088066000071a013004120198000f40e114010244060001100409048670d980000c111980902006600016044010241215d800194310440104806600003038640246301980000c620381100406600c4504c0104806095c0000c6104401024066
  | 6, 0, 2 => 0x3038110487401980000c73044010247260000303811048380018001c40e0c43004806600055004090480c0d9800038450c009048406000030700e04460019800038591c0090481e600003190300240801980000c6f044090e00660000e0446e0ac090198000701110c01088066000030446d080490198000380d108090486c6000070386b0041201980014c01024120301e6
  | 6, 0, 3 => 0x7038110f01201980001c0e0443b04806600003038201f40901980000c0e1f0010482560002100c0e0446002580007053044010481e60007b00c111240901980000c0e0604202406600c310443b048060d9c0000c11004120200060000e1642000409079800038591e8090481e60000e1e4010241201980000c0e044011e00660000e04477004121d980000c7519001024066
  | 6, 0, 4 => 0x3038840041208d80001c4604c01048066000031fc11004080198030c4130041201836700003038420b00901980000c0e044090e01d60000303811004821d98000f40703811004066000030381120c09209800070550440104836600003038420248101980000c0e0440102444600003200110041201980001c0e04401048006000030387f0443801980000c111f8490240b6
  | 6, 0, 5 => 0x30ec0922c0c01980000c0e044010248a600003070130041200180000c0e04401048416000892201100412019800038450800102440600003038460600101980001c0e0443f04806600003038461903001980000c8704c010480660000303886004120958000700e1dc0104823600007038130041201980000c11004090201d60000e044200244b01980000c0e04485048066
  | 6, 0, 6 => 0x30700e080420198002440e114010480660006f044010242201980000c6f044010241d600003038901903001980000c0e118181f806600003184110c00901980000c32190010240660000323c1300412019800038640c009088066000030384a004090198002385504401024366000030384a2340901980003811034092300660003d00c0e0280901980000c6f11811004066
  | 6, 0, 7 => 0xe0440104847019800038110800d024066000030389d2700901980000c9b04401024066000030384a1f8090198000389a04401048766000990384a2600901980003897114010244060000e044960040907980000c95044010200660001c0385900412079800038110041208800600003038420241225180000c110040904893600003038110809201980000c1104c01048006
  | 6, 0, 8 => 0x3038460603b01980003811004090881d60000001c130041201940000c0e0445b024a360000304418124090198000387f04401088066000160c4130041201980000c0e190a202406600007038111201201980001c0e044200040660000303811004a101980000c110ec092083660002100c0e0804202580000c0e118110041d600003280010489f01980000c1127809048366
  | 6, 0, 9 => 0x7038010480c01980000c0e04401018ac60000e11401024122ad800038110040d0240b600003038112a81201980000c0e1283b0240660000303846004a901980000c0e044092a00b600c0e0c41100406209c0000c0e29c010241260000e044a602412019800038a5114010484060000e044980241e02d80000c1110c9c0240660001c038450041210180000ca404c01048066
  | 6, 0, 10 => 0x3038111e80902d80000c0e2cc120300660000303811048b201980000c112c401024066000032541104c010198001ec0e0440d02406600003038110c00922980000c110040f0240660000303811004b0019800000030380a02406500003080490240c01980000c1103c0901882600003038110041205580000c112bc120200660000303818004ae019800044ad004090481e6
  | 6, 0, 11 => 0x3038ba0c00901980000c4c04c0104800600003038b90040901980000c73044b802406600016004090480c15d80000c4c04c3c04806600003130130ec1201980000c0e044660240660000e044430340901980000c0e118b7004066000030384a0c00901980000c110ec092d8066000b5038110040904980000c0e2d0090480660000e0447e0340902d80000c111800f024066
  | 6, 0, 12 => 0x3130130fc120198001380303811004126000031cc110140901980008407038110041260005504409048380d980000c0e19001024406000032f4110ec1201980000c0e044092f006600003038112ec1201980000c1c190130040660005200c0e0447e02580014c11024120e01e60000303831060010198000f40313013004066000030701110c3c01980000c1c04420124066
  | 6, 0, 13 => 0x3038113180901980003811314010240b6000030384a2600901980000c1300412094236000032f4130041201980003859310090481e60000e0440d0240602d80030c53044010481e60001100409048c201980000cc10440102482600003038460609801980015411004c0048366000030386e108090198002fc16044010240660001c058110041215d80014c11004092f81e6
  | 6, 0, 14 => 0x2100c730443b02580000c0e0600132c06600003038110040907580000c0e0448d0241d600003038462dc3b01980000c0e32801048236000031a0130041200180000c0e06c01024066000031301110c0101980000c0e1f8090300b60000e324010241208d800058112e00904857600003038110340902d80000c0e044c8024066000030380131c0c01980000c1300412018006
  | 6, 0, 15 => 0x30443b024cf01980000c111b8ce0243660000304420024cd019800038110340920406600003038111f8090758002640e044980241d6000030700e0447e02d80000c0e044cc04806600003274010240801980000c0e0444d02406600003130131201201980000c4c04c200040660000e044600242201980000c0e044600241d60000e0041f02412079800038110802b024066
  | 6, 1, 0 => 0x320c4110041201980000c0e1fc110ec0660002100c0e1181800580000c0e044ce0240b60000e11409048381018002240e044010485760000e0800d0240c01980000cd2044430040660003d00c0e044010018003440e044010481e600c0e1140200409019c00340030381100409600003070260041201980000c0e0443c0480060005521801024120d980000c0e0443b048006
  | 6, 1, 1 => 0x304443004060958003640e044010241e60000e044d8034090198000381109001048066000d7038450041201980000c0e06009358066000033541300409019800084030384a00409600003038110ec0907580000c0e0440f0240660000e044203500907980000c1c10c0103006600003038110fc1200180000c0e34c01024066000030446e124090198001440e04401048066
  | 6, 1, 2 => 0x110042b024120d980000c0e1180200406600000038110340902d40000c0e0444804800600003038110800100180000c1100409374066000032540e0443c0198000840313013004126000070381104838019800038110800d0240b60000303811370090198000840e04420034096000db038450040904980003820108090880660000e00409048da07980000c0e1fc110c0066
  | 6, 1, 3 => 0xe044e20040907580000c0e044980241d6000031bc010240c01980014c11004090481e600003038111e80907580000c0e06c7a02406600003384110ec0901980000c4c04c05048066000e0044010241207980037c55044010241260000314c110040920980303811008980240670000303811180090198000380102412378406000030386e1f4090198000000304c01048005
  | 6, 1, 4 => 0x30804910809019800038111b80d024066000110ec2b024120d980000c6800801024066000033a4130041201980000c01024123a006600003038420248c01980000c1c1bc11004066000030c8460c01201980000c0e04470024826000030700e190300198001541139c09048366000032c4e60240c01980015411004090483660000303830024e5019800038113900938c066
  | 6, 1, 5 => 0x53044300241207980000c0e3bc110040660003d15411004090d980000c0e044ee0246c60000e04401024123b580303846060010181e70002100c0e1fc11005800154110ec0904836600003038113500902d8000f453044010241e600003038ec004121d980000c0e08042024066000033ac6f0440101980000c0e118180e00660000303811024123a980000c0e0c012094236
  | 6, 1, 6 => 0x7038110041201980000c0e044600246c60004c01c130041201980000c0e0801f02406600003070110ec1215d800038111f8090880b600003038643c83001980000c11004a10200660000e044013c42201980000c6f12801024066000030bc0e04401019800038111800d02406600003130010483901980000cf000409048066000031301304838019800038770ec09048236
  | 6, 1, 7 => 0xc13004123cc066
  | 7, 0, 0 => 0x3038110800d024067000032900e044010480670003d00cfa044010243670000e04409048630880670000e004420241208806700003044f900409020067000033e001024123dc0670000304401048ae0200670003d044010240808806700003044f600412020067000f5038110c0090481e7000031181300412020067000f514c11004090481e70000e04420314010240670002100c0e044010248c700003038113d001024067
  | 7, 0, 1 => 0x303858024120e00670000303811004094000670000307095038110040670000303811270093fc06700021038110040d02412700003038110040920836700003038fe044010480670007b038113880102406700003038201f8090300670000303811004093f40670007b00c0e0449802406700003038fc024120e0237000030440102412020577000fb00c0e0c00904806700003038640043002406700003118110c012020067
  | 7, 0, 2 => 0x2100c0e04401024ff7000030700e044480480670003d00c1c038110f006700003038110c0090180b7000030700e0447a0480670003d00c1c038110ec067000031306804c010480670002100c0e04409048d670002100c0e41011004097000030381100409019037000033e80e04401048257000030387e024120306c70003d00c0e0c0090300670002100c0e04409049027000030384604501004067000030384506001024067
  | 7, 0, 3 => 0x3038113600102406700003038110603b02406700003038110ed0c048067000030450b024120e00670010a03811004090480670009900c0e044010241d700003038a5044200040670010900c0e044010241270000303908044010240670000341c1110c010240670000e0446e00409088067000030701104c05048067000030446e0ec090200670000303864004090182370000307106038110040670010500c0e04401024067
  | 7, 0, 4 => 0xe0050c0480c0880670000e154110ec0904806700003038110c009448067000033f00102412020237000030389700409030067000030711104401048067000031300e1ac01048067000034400e0440102406700003038110f012438067000030440143c120200670000e118111dc010480670002100c0e0447002412700003038110ec12438067000034341c03811004067000030381110c980240670000304449024120e0067
  | 7, 0, 5 => 0xe04401464120880670000303826004090480670000303811005180480670003d00c0e044014300670000303831044120e006700003038110243845c0670000303811004094580670011500c0e04401048067000031600102412020067000033e8110c0090483670011400c7304401024067000000581100409048576001130840303811048387000110c0090480808806700003044f60ec120183670003d00c0e12801024067
  | 7, 0, 6 => 0x2100c0e0447a024127000210f403038110ec0970011d00c0e04401024067000034700e0443004806700003024120e00c0200670000303820398090300670000346c1300409048067000030443b024120783670000303811258010240670003d0385504401024067000030391a0440104806700003038110809c02406700003038ec00409048237000030700e164010480670003d00c0e044014380670000303811004092a4067
  | 7, 0, 7 => 0x3038111f809048947000f5038111c0090481e7000030c411004120200670011348c2100c0e04401700003044010240845c0670000311811004ff0200670000000c730443b024066000030700e044201f80670000303811488430040670000303846045210040670000303846045200480670011308403044010480870000e47c11004120880670002100d0603811004097000030451e024120200670002100c0e04448024127
  | 7, 0, 8 => 0x3038110041201929700003038110040901928700003038110c01243806700003044e7024120200670000304429004090200670007b00c0e004090300670000303846044200e00670003d00c0e044f2004067000030384604401018827000030700e0447e0486c70003d00c1c038110c0067000030386400409030067000030381149c09048067000030381100409049267000031181149412020067000030392406001024067
  | 7, 0, 9 => 0x11300c0e0443b048067000034bc32044010480670000303801024124b80670000303811024124b406700003038113d0e6024067000030452c0241202006700003044010252b0200670000303811004090182a7000030700e25c110040670000322411004120200670000e118110ec120880670000e154110c0090480670002100c0e1640102412700c0e0c4110041201876800003038e6024124a8067000030381100412078257
  | 7, 0, 10 => 0x34cc110040904836700003038114c8010240670011400c1c0443b0480670000303811024124c406700003038430040903006700003038200c009018237000f503811080010241e700011004093fc0808806700003038114c012358067000f5038111e8090481e7000030700e49030048067000031300e0443c048067000031300e0443b04806700003038200ec090300670000e045210040908806700003038a525c11004067
  | 7, 0, 11 => 0x1130f403038110040670000e044200243808806700003039360440102406700003038112dc01024067000031a001024120e40670000330c0e0440104806700003038110040901935700003038110040939406700003038114d03002406700003038a5004120300670003d0384604401088067000031a013024120e00670000311811080010200670002100c0e044201f80970000e0440102422018827000031300e04401048007
  | 7, 0, 12 => 0x3038460446e0ec067000034bc0e044010480670003d00c0e0453c024067000034ec1100409048067000543d40e044010241270001c4e80e04401048067000034e40e1cc110040670009904498024120200670005200c0e044010240670000303801025380300670003d00c4c0381100406700003070110483802006700003038110807e0240b700003038110ec12018767000030381100409049377000030384604401048577
  | 7, 0, 13 => 0x1108001024080880670000e044f60041208806700003044f60ec12020067000035000e044010480670000e1181300412088067000031a13f04c010480670000303811080ce024067000030389c024120300670003d00c0e0440101876700021038110050c0482270000304401024124f8067000030393d04401048067000030700e044640040670003d00c0e044830240670000303811260090180b7000031304604c01048067
  | 7, 0, 14 => 0x303846160010480670003d00c0e045430240670011405811004090485770000e0440102412088577000031300e04c010480670000303846080180040670000e118110c01208806700c161181100412018368000030443b0241201942700c0e11811080010181e8000033e8110800102436700003038463f0010482370000e04401048ae0880670007b00c1c038110040670002100c0e49030024127001410381100409048067
  | 7, 0, 15 => 0x311811004490480670014600c0e04401024067000031181142c01048067000030700e044200f00670002100c11024120e0087000030700e044200ec06700003038b80241203006700003045450ec0904806700003038200c009030067000030381100409019447000031300e0443f0480670009900c0e10809048067000030381132c120e00670000000c0e0447e0240b6000030380502412018237000030c84604401048067
  | 7, 1, 0 => 0x3038460440145c067000030440132c12020067000030394b04401024067000030384a080010240670000304401024125280670000e3f001024120882370002100c0e0446400409700003038110c012018767000710384550c0904806700003044ad004090480670014900c0e04548024127000030382051c010240670000303813004120187670012308403038110243870000e0446e0ec09088067000030700e04443004067
  | 7, 1, 1 => 0x35441100409048067001230840304401024087000030395002412030067000030381108001438067000030454f00409048367000f503801024120301e7000030443b024120194e7000031a00e0600102406700003038110800143006700003038110054d45c067000211ec03038110040970011405858004090480670000000c0e118180040660000e1600102412088067000030394c02412030067000030387300409030067
  | 7, 1, 2 => 0x303957044010240670000e024120e00c0880670002100c0e044200ec097000030381100409558067000030395502412030067000030381100412094237000030395404525048067000030700e0449c048067000032f40e0440104806700003038110241254c06700003118010480c0200670000303846044e70480670000e15411080010240670001142c0102412088067000030384604429004067000030381102412548067
  | 7, 1, 3 => 0x30388639c090480670000000c0e128010240660015908403038110040970002100c0e29411004127000030381150c09048407000033480e0443b04806700003038010240c0180b7001130840e044010482270015800c0e0440104806700003038050241203006700003038110ecc00480670002100c0e0444300409700003038110041201800700003038860040904806700003038460452c048067000030700e39812030067
  | 7, 1, 4 => 0x2100d6003811004127000030455f02412020067000031a00e04401048007000030381800409018237000030393f0443b048067000030380102412578237000035740e04401048067000030395c04401048067000030443b02412020067000030700e044b8048067000030700e044200c00670000300449108090480670000e118114941208806700003038110055b048067000030700e0455a0480670000e0c41100412088067
  | 7, 1, 5 => 0x3038110040959406700003038110ec090182a70007103845024120e0067000990384604498048067000030700e0456400406700003038110040958c0670000303811004095880670000304409049020183670003d00cd203811004067000032241104c010480670000102412030080880670000e044e70241208806700003038110ec092f80670003d00c0e044013000670000358411004090480670012300c0e0443b024067
  | 7, 1, 6 => 0xe1181108001088067000030700e0c012018237000f50700e044010481e70000314c11024120e006700003070f800412030067000031a04604c0104806700003038110040959c0670002100c0e398090480c70000303811024385980670000303811494120187670003d00c0e4fc110040670000e044010241219c067000030700e1cc1100406700003038011080904806700c8903811004120182380002100c0e0449c024127
  | 7, 1, 7 => 0x3d00c1c0380103006700003038110c0c00480670002100c0e0456b004127000031300e044480480670001c0381104838088067000031300e044200040670000307011004120e406700003038110056a0480670007111401024120200670000307011004125a40670000303811480122b80670002100c0e044b80241270011300c0e04420004067000030701104c120e00670000e3f077004090482370000303811004125a0067
  | 7, 1, 8 => 0x3038110800101876700c5304413004090480680003d00c110ec09018367000111dd0b004090480670000303818004090300670003d00c0e190300240670000303801430120300670000303811024120e04070000303811004090181d70000303820260090300670002100c0e1181104838700000038110800d024066000030700e044010180b700003038110056c048067000033480e04430048067000030700e04405048067
  | 7, 1, 9 => 0x2100c0e0c0090482370001c04401048080880670002100c0e0ec090480c70000303811004ee02406700003038110a45b024067000030700e044014480670000000c4c04c010480660000e044f60ec1208806700003044290c0090200670000e15401024120300670000303846045014940670000303811024125b80670003d00c0e044f20c0067000030396d2180104806700003044010480827c0670006804c0102412088067
  | 7, 1, 10 => 0x303801024810300670000303811005760480670007b00c0e128010240670000303811024125d4067000030440102412020407000030391f044010480670000e04477004090480670000e044010a009048067000030700e044125d00670002100c460440104808700003038115cc01024067000890381111401048067000030381100409019727000030700e5c4010480670000e04401024125c006700c0e0456f00409048068
  | 7, 1, 11 => 0x17c04401024125ec0670000e04498024120189470000303811024ff0e00670000330c530440104806700003038111b87e0240670002100c0e044010240b7000030397a044010480670000303801024125e40670002100c0e044050241270000303811004125e0067000210f403038010240c70000303811004095dc0670000e0440d024120e00670002103811024120e0227001230840303846044017000030700e0c012030067
  | 7, 1, 12 => 0x3038010240c01981700021044010241202022700003600110040904806700003038113607a0240670000e044203900908806700c0e05811060010240680017f00c0e04401024067000035f80e0440102406700003038e6025120300670000e0440132c1208806700c0e5f411004090480680001127009048080880670000e044e6024120880670000e044774b00904806700003038593100904806700003044010248c020067
  | 7, 1, 13 => 0x3038860ec090480670000303987044010240670002100c0e0c0090480c70011300c0e00412030067000030381100409618067000030381161409048067000030386f044010240670000304409048d602006700184044010241260c067000030384604401048007001230840e04401024227000030440904902020067000030381100582048067000030700e04418004067000030700e04420260067000110040d02412020067
  | 7, 1, 14 => 0x363411004090480670018c00c0e190010240670003d00c0e04409548067000034180e044090e00670018b08403038110040970000303811628010240670000303811624010240670003d00c0e04401534067000030700e0440104988700c0e044131c0090480680000e04477004090482370000303858004090485770000304470024120200670002100c1c038110f0127000031300e004120300670002100c1c038110ec127
  | 7, 1, 15 => 0xe0c411004120181e7000710384611401048067000030381118009018827000030381108001300067000210f4030700e0440170003d00c0e21801024067000030383b0251203006700003038010480c018767000030380107c09048067000030700e0440120406700114058110ec090480670003d00c0e1fc11004067000030700e0458f048067000030708804401048067000030381108069024067000030381100412638067
  | 7, 2, 0 => 0x33540e0440102406700003038460443f048067000030381100409640067000210385504401024127000030393f04420004067001140f41604401024067000030383b10809048067000030444802412020067000030440133809048367000030447a024120200670003d00c0e044010241d70000303943024120300670002100c0e044010490e70002100c0e044014301270000303811180010240670002100c0e04420260097
  | 7, 2, 1 => 0x2100c0e0440102481700003038860c009048067000036580e0c0090480670003d00c0e0440918c0670003d00c0e240110040670003d00c0e004420240670000303811004096540670019408403038300241270019303811004090481e7001920443b024120880670000303846044290c0067000030381100409644067000033f10b0040904823700003038111e8092f8067000030381100409048577000710380102412378067
  | 7, 2, 2 => 0x3038300251203006700003038580040904806700003038110804202406700114058110c00904806700c0e05811004120187680005304401024120880670008e03855044010240670002100c0e044f200412700003164010241202006700003038110050f0480670000303846044010484070010500c0e004090300670002100d99038110040970000303811660120e00670019700c0e044010480670002100c1c038110c0127
  | 7, 2, 3 => 0x303811478090480670000e118110040d0480670002103846044010482270000303811004090185d7000030700e0454304806700003038420c0090480670003d00c110c009020067000033440e04401048067000030399d0c41100406700003038fc4b0090482370000e0450c048380880670000e04401048220199c70000303846044012300670000e04459004090481e7000030700e0440166c067000036680e04401048067
  | 7, 2, 4 => 0x30381100412019a270000349030024120200670000303846044700480670000e044010248c088067000033480e0041203006700c0e04418004090183680000e045a1024120880670003d00c75044010240670000325c110040902006700003038460441268006700003038110040967c0670002100c4c038110041270002100c0e080010240c70000303846044123580670000303811004120199e7000030384604412408067
  | 7, 2, 5 => 0xc0e0440104800600c530456f0040904806800003038110ec090188270000303811080d402406700003044f9270090200670000e04401024ff0880670000303811278090480670000e04409048d60880670000303886690090480670007b00c0e044090e00670000303801024be0300670012300c0e00409030067000030393f004120300670000303811190090e00670002100c0e044010487670000303811025a30e0067
  | 7, 2, 6 => 0x3038110080102406700071038310440104806700003038a5044120e00670000e0444500409048407000030ec090480c01836700003038116a009048067000030446d004490480670000e044010241269c1e7000030381110c090e00670000e044300a0090480670000303811080095480670000e0040d108090480670000369811004090480670003d00c0e04401025a570000e04470024120880670003d00cc104401024067
  | 7, 2, 7 => 0xe04448024120880670000e0447a024120880670003d038110ec0908806700003044ce0ec090483670000303811080010241d70000303846164010480670000303811004096b0067000030384604c3b04806700003038fc004cb0482370000303811024126ac06700003039aa0440104876700c0e11413080010240680000304401024126a40670000e4cc11004090481e70002100c1c03811080017000030388608001024067
  | 7, 2, 8 => 0xc0e1fc110040660003d00c0e1181300406700003038010480c018257000030380102412368067000030700e044012f8067000030396d044010480670012300c1c03811004067001ae00c0e04401024067000214540303811004127000030443b024126b406700003038110ec0904857700003038111b401048067000d900c0e04401024067001144181604401024067001060381100409088067001140581108001024067
  | 7, 2, 9 => 0x3070110ec12018367000030c8110ec0904806700003038580ec0904806700c0e04443004090181e800003038116c809048067001b103831044010480670000e11401024120782370000303811398090480670000000c0e044010241d60002100c0e044013001270000303811004126c0067000070700e04401048067000030c845004090480670003d00c0e04401024577000030382000442024067001af0384500409048067
  | 7, 2, 10 => 0xe0447e024120886c700003038116d0090480670f4030381300409018238000030384604c300480670005304401024120181e70002100c0e04401024be70000303924118300480670000e044201f8090880670000303813004122b80670000303811004126cc0670000303811158010240670002100c0e4fc1100412700003038011f4090480670000e044010242238c0670000303811080e402406700003398090480c020067
  | 7, 2, 11 => 0x30387e108090486c700003038110059b438067000036e013004090480670000314c11004090481e7000030700e1f00104806700003038310443b04806700003038201f84202406700003038110ec0945c0670000311811048380200670011308403038110ec12700003038116dc0102406700003038110c009048577000f503811024120e01e70000e044016d81208806700003039b5044010480670003d00c0e16001024067
  | 7, 2, 12 => 0xf503811004092f81e7000033a40e044010480670000e044010241212c067000032240e0443c048067000032240e0443b0480670003d00c0e0c41100406700003038fc0c009048237000030700e045bb0480670002100c0e044f20c01270000e0458a0040d024067000030ec090480c020067001130843d00c0e0440170000303811024380180b70003d00c0e02438030067000550440102412018367001ba00db904401024127
  | 7, 2, 13 => 0xe044640040908806700003038010256703006700003700110040904806700c0e04413004090180b800003038116fc20004067000030393f04405048067000036f811004090480670000338011004090480670003d00c010240c0200670003d00c0e044e702406700003038116f40904806700099038110340904806700003038116f009048067000fb00c0e3f001024127000031541100409048367000880581100409048067
  | 7, 2, 14 => 0x990f40e044980240670000e044200ec090880670003d00c1c038110e0067000031a0130ec090480670002100c0e045c20040970000303811004092086c70000314c11004090480670002151803038110040970000303811004095980670000e04470024120181e70007b03811004090880670000304401025120200670007b00c0e044010241d7000030384604d250480670003d00c0e04460024067000030381170409048067
  | 7, 2, 15 => 0x30384604c200040670003d00c6804c010240670000e15411024120e00670000e2941100412088067000030384639812030067001ae00c0e0443b02406700003714110040904806700003038110483843806700003038110040971006700003038460449c0480670000e044430040908806700003070110f0120200670000303811430120e00670000e044980241270c0670000303811004120199c700003070110ec12020067
  | 7, 3, 0 => 0x303842024120186c7000214501604401024127000030383b1f4090480670002100d5d03811004127000210f403038110243870015808403038110041270002100c0e2180102412700c0e04413080980240680000303811004920480670000303811080010245770000e1dc01024120300670003d00c1c04401020067000030c8117240904806700003039c80440104806700003038110241271c0670002100c0e045c6024127
  | 7, 3, 1 => 0x3044f20041202006700003038110041272c0670002100c0e0044202412700003004093fc0c020067000030392100409030067000030385808001024067001ca00c0e044010240670000e044b8024120880670003d00c112700902006700003039040440102406700c0e04c200040901823800003038460ec120300670003d00c0e044e60240670002100c0e004094480c70012308403038110ec0970000e0440103409048067
  | 7, 3, 2 => 0x303846044014480670000303811738010240670000303831044200040670000e0c009048220182370002100c0e0446e0040970000303813004cb0480670001c038111dc0104806700113084030381108001700003038111f809230067001cd0381100409048067000031300e044120e0067000030382002438030067000031cc1104c010240670011300c0e044120e006700003038010240c0188270000e0440102412730067
  | 7, 3, 3 => 0x37500e0440102406700003045d3024120200670000e04401024220180b70011348c0303811004067000030449c0ec090480670000e044050241208806700003080010240c0200670000342c01024120182370000303811005d2048067000030381100409019d17000033e8460440104836700003038111e8090480670000374013004090480670000303811048380187670004604401048080880670000304401025cf020067
  | 7, 3, 4 => 0x30392c024120182370000303845004090484070000e0c0090480c0880670000e04401025db08806700003038110040938c0670000303811768090480670000314c110ec090480670000304c01024127640670004c01c0e04401048067001d800c0e044010248270000e044010241275dd67000030440102412754067000030704504c010480670003d00d920443b0240670000e11401024120184070000307011004ff020067
  | 7, 3, 5 => 0x2100c0e044200243870000303811005de048067000030380102412775dc700003038110ec092300670002100c0e044010248270000e04420260090880670000307011080010200670002100c0e0452100409700003004490241203006700c0e04401048060787680000342c0102412030067000031a01312009048067000031a013080010240670000000c0e044600240660003d00c5304401024067000030381100598048067
  | 7, 3, 6 => 0x210f40e044010242270000304c0102412019e0700003038110045a0480670000303811024be0e00670002100c0e118130041270000e04401024810880670012300c0e044090e0067000030384628001048067000030393f044120e00670000e0440177c120880670000014c11004090481e60000303829004090300670000314c110c0090480670000303811004123cc0670000e0440d0ec0904806700021038110ec09048227
  | 7, 3, 7 => 0x3038111f8010240b7001e403845004090480670002100c0e0446e0ec0970000e0447a260090480670003d00c0e0447002406700003038110800978c0670000015411004090483660000307011004490480670007b00c0e0448d024067000030701142c01048067000030393f045e20480670000304401300120200670009900c0e128010240670003d038110040d02406700003038110040968c067001e100c0e04401048067
  | 7, 3, 8 => 0x3038110c0093fc06700c4504c01024120183680015900c0e04401024067000030700e04429004067000030443b300120183670000301c0e044010480670004c03811004120880670002100c0e160010241270000303811004097a0067000071a00e0440104806700003038f60ec1203006700003039e704401048067001130381100412088067000030381100409798067000030381100409794067000034180e0443b024067
  | 7, 3, 9 => 0x3038117b4090480670002100c0e0c4110041270002100c0e0440102517700003038117b0010240670007b00c0e0447e02406700003038117ac090480670000303811005ea0480670007b2640e04498024067001e900c0e044010240670000e04401048220187670000314c111c0090480670000303811004094e006700003038582e0090480670003d00c0e044480240670000304401024e50200670003d00c0e0447a024067
  | 7, 3, 10 => 0x314c59004090480670000000c0e08042024066000030381100409049f270000e0443b430120880670003d00c0e0447e0246c700003039f1044010240670000303811004097c0067000034180e04430024067000f500c0e044010248270000314c1108001024067001ef03811004090480670002100c01024120300870002100c0e044e7024127000030381110c7e024067000030381100412019ee70000303811004090780b7
  | 7, 3, 11 => 0xe044200040d0240670000e0447a0340904806700003038117cc010240670002103811080010242270000303811260092300670000303809448380300670002100c6804c010241270000303811024122a06c70000304409049520200670000307013004120182370000303811080092a00670003d038110050c08806700003038290c009018237000212640e044980241270000e04420260090181e70002100c0e04420520097
  | 7, 3, 12 => 0xe11401024127dc0670018b00c0e044010240670000304409048630200670000321c0e04401048067000032440e044010480670000e04401024be0880670012303811004090880670000e044e4024127d80670000e4fc1100412088067001f500c0e044010240670000303811004097d00670007b00c0e0443b024067001143481604401048067000033481104c0104806700003038111903b0240670002100c1c04401048087
  | 7, 3, 13 => 0x303811024380188270000303846044125480670000e044c9004090480670000303811005df0480670019400c0e0c009048067000710700e11401048067001fb00c0e044010241270000303801024127e80670000303811190300240670000e0447e034090486c700003038110ec097e4067000031a013014090480670000e044201f80d02406700003038110807a0240670000303811004097e006700003038111f8090180b7
  | 7, 3, 14 => 0xe0440d024120186c70000001c0e044010480660003d00c0e04405024067001fe7f40e044010241270003d038110243808806700003038460441218c06700c0e044130040901882800003038117f0010240b7000030381100409048ab700003038111f8092040670003d3d40e044010241e70000e044200050c0880670000e04401350090481e7
  | 8, 0, 0 => 0xe04401024120302201a00000c111f8011240904806800003038110c009048060da00000c0e04401024127fc06800003038111dc010241201a00000c0e0445b0c009048068001b100c0e118110041201a000000030700e04420004067000034180e058110040901a00000c0e05811080010240680007103811004090482201a00000c0e11811005250480680000303846044010480c01a0000f4030381100409018368000030381100409049d701a00000c0e0040904838030068
  | 8, 0, 1 => 0x36480e118110041201a0000012300c0e0440102406700003038110ec090480801a000000030393f044010480670007103811114010241201a00000c0e04401024128040680000000cd20381100412019c0026403038110ec090480680000000c0e0440130012019c000002100c0e044200040970000303846044012601201a00000c1c03811004120e00680000303a000443b0241201a00000cfa0381139c090480680000304401024120218301a0003d4030700e04401048068
  | 8, 0, 2 => 0x30449c004090480801a00000c0e044e60040904806800003038110040904a0201a000000030700e00412030067000030440102412020061b200000c0e04401024120185780003d00c0e044010240801a00000c0e058010241203006800003038fc044200040901a00000c0e0443b024120880680002100c0e04401024120e200000c0e044010241270c068000990f403038110040901a000038110049802412088068000213d403038110040904a0000000303811004092f8067
  | 8, 0, 3 => 0x3038111143b0241201a00000c1c03816044010480680000000c0e0440104806095c006bc0303811004090480680014900c0e044010241201a0000002100c0e004090480c7000030381108001024060da00000c0e04430024120200680000303811810010241201a00000c0e044010241278c06800003038fc004090480608e00000c0e044010241280c0680000000c0e044f20c012019c000f40303811004090880680019203811004090482201a000000030443b02412018367
  | 8, 0, 4 => 0x1ba08403038110040904a0000000303811024125480670000303a06044200040901a00064c0303811004090480680011400c11004090480801a00000ca0044010241202006800003038fc004090480c01a00000cfa038110ec090480680003d00c0e044450040901a0000f403038110048d024068000038140e044010241201a000084037f40e044010241280003d00c0e044010240620a00000c0e04401024120782380011400c0e044090483801a00044c2100c0e04401048068
  | 8, 0, 5 => 0x30381104c3b0241201a000000030443b0241202006700003039240443b0241201a00000c0e044450c009048068000030384604401048061b20001c4030c81100409048068000000f4030381102438019c0000c0e1141300409048068001fe00c0e044010241201a0000002100c1c038110041270000000c0e2180102412019c0000c0e04401024ff02006800003038111f83b0241201a0000f4033e80e044010240680002100c0e058110040904a00000c0e044010241201a078
  | 8, 0, 6 => 0x30700e3f0110041201a00000003038110241218c0670003d00c0e044130040901a00000cfa038110c0090480680000000c0e0044202412019c00264030381126009048068000000f4030440102408019c000f40303924044010240680002100c0e6e4110040904a000264030381108001024068000030384604401048ae01a00000c0e004090480c0183680000000c0e004094480c019c000f403038111f8010240680000303811164010241201a000001140581100409048067
  | 8, 0, 7 => 0x303924044300241201a0000f40303811004090181e80003d00c0e044010251701a00000c0e0440102412358068000036e00e044010241201a00000003038111b8010240670000e04401024120897b01a00000c0e82011004090480680000303811080010242201a0000840303811024120e006800003038110ec090480607a00000c0e04401024122a00680000e0440102412088061b20000381100498024120181e80002100c0e044015200904a00000c0e0442000409020068
  | 8, 0, 8 => 0x303933044010241201a0000000e044770040904806700003038460c4110041201a0004500303846044010480680000303811004490241201a00000c0e0450b00409048068000030381100409049a701a0008280303811004090480680012308403038110040901a00000c0e8241100409048068000030700e04401048060da00000c0e0c811004090480680002100c0e3f0110040904a00000c0e0440102412019dc80002100c11004090480801a000000030443002412020067
  | 8, 0, 9 => 0xf4030384604401019c000000303811004090188270000303801024120302201a000000030381148401024067000031a00e0443b0241201a00000c0e004090480c0200680019400c0e044010241201a0000840303811004090483680000000c0e118110ec12019c0000c0e0440132c1201823800003038110040904a0c01a00000c0e82c11004090480680000e0447e0040d0241201a00026403038010241203006800003038111e8010241201a0000f403038110043b024068
  | 8, 0, 10 => 0xc0e044f600412019c003d40303811024120e00680000000c0e1181300412019c0000c0e044e6024120300680007100c0e114010241201a000264030700e044010480680021000c0e044010241201a00000c0e044201f80102406800000038110ec0904822019c0083c0303811004090480680007b26403038110040901a00000c0e0460e004090480680000000c0e0442002438019c0000c0e11401024120182380003d00c68038110040901a00000c110040904808834068
  | 8, 0, 11 => 0x3d4030381104c010241201a40000c0e1140102412030068000f500c11004090480801a00000c1c03811004120880680000000c0e0446e0ec09019c00084030384604401048068000030381153c010241201a0001c403038110ec090480680000000c0e044010241215dc00000030384604430048067000030381104c200040901a00000c6803813004090480680000000c0e04401048ae019c000003d03811004090880670000000c110800102408019c0000c0e4901108001024068
  | 8, 0, 12 => 0x3039aa118110041201a00000c0e74011004090480680002100c0e044010241202200000cfa0380102412030068000fb00c0e044010241201a0000840e044010241208806800003038110c0090480608e0000000303858004090480670002126403038110040904a00000c0e04420004090181e800003038111e8090480607a00000c0e04611004090480680000303813004090480608e00000003038fc00409048237000030700e0446b0041201a0001c43d00c0e04401024068
  | 8, 0, 13 => 0x30700e044450041201a00000003004090480c0200670000000c0e044e702412019c0000c0e4900102412030068000033e00e044010241201a00000e1203811004090480680000000c0e1181149412019c00000030383104401048067000030387e004090480c01a00000003038110040945c06700003038110040d0241201a0001c403038110c0090480680002100c0e044010241208a0000011308403038110041270005400c0e044010241201a000000030380904838030067
  | 8, 0, 14 => 0x303801024120300607a000000030700e044120e00670000303811004090497b01a00000c680381112009048068000031a00e044200040901a00000c0e05811024120e006800003070fa038110041201a0000f40303811004980240680000304401024120216901a00000c0e044090483801a138000030381100409048f701a00000c0e2941111401048068000030381100409049d901a0001c40303811004090484080000e04401024120880675a00000c0e04c0102412030068
  | 8, 0, 15 => 0xf503811004090482201a00000c0e00409049dd03006800003038010c0090480608e00000c0e0440102412019e0800003038010ec090480c01a0000002100c0e0440904838700003038111f809048061b200000c0e0440904838548068000030700e044130041201a000000030701100412020067000031301c038110041201a0000000e04420004090880670000000c6804c0102412019c0000c0e8501100409048068000030700e0447e0041201a000000990381126009048067
  | 8, 1, 0 => 0xc0e0444500409048060da40003a160440102412088068000031a00e004090480c01a00000c0e044013380904806800003038fc044090483801a00000123084030381100409700003038110050c0482201a000084030381104c010241280002100c0e490110040904a00000c1c03811004120181e80000000c112700904808019c000381100409048380880680000000c0e044e602412019c0000c0e04401024128540680002100c0e0447e0040904a0001c4030381108001024068
  | 8, 1, 1 => 0xc530440102412019c000f40303811004090186c80002100c0e044010ec0904a00000c680700e044010480680014908403038110040904a00000003648110ec09048067000030381104c050241201a00000c0e044090483801836800003038ec044010241201a00000c0e045fc080010240680000303801024120300608e0000000e004090480c0880670002100c0e044010241207a00000c1c038110043b04806800003038010c0090480c01a00085c3d00c0e04401024068
  | 8, 1, 2 => 0xf503811004090480607a0000f40303811190010240680000000c0e044010248c019c007f82100c0e044010241280021a00c0e044010241201a00086403038110040904806800c0e04401024120181e0da400084031a00e04401024128000030700e044010480608e00000c0e004090480c019dc8000000700e0440104822019c003e80e15411004090480680021800c0e044010241201a0000381604401024120880680000303811080010248c01a00000c1c0381100430048068
  | 8, 1, 3 => 0x303811024120e02201a0000847100c0e044010241280000303811004090480686e00000003038111c009048067000030700e044010480c01a0000381100409048227d8068000f500c0e044010241207a00000c0e04409048380200680000000c0e04401024ff019c0000c1c03811004120182580000303801260090480c01a0000000e04401034090480670009900c0e044090483801a0000002103811004090482270007b0f403038110040901a00000c0e0440102412019d68
  | 8, 1, 4 => 0x2100c0e0443b0241201a00000d920700e0440104806800003038111a4010241201a0000381100409048220183680000303811878010241201a00000c0e044010241201a1d8001d80f403038110040901a0006100304401024120200680000e044e4004090482201a000000034180e044010240670000000c0e0444802412019c0000003038111e809048067000000f403038110ec09019c0000e1c03811004090480680000e3f011004090482201a00000d920380102412030068
  | 8, 1, 5 => 0x37f40e044010241201a00000c0e04401024120e4068000030381104c090483801a00000c0e49011024120e00680022000c0e0443b0241201a0001ec0303811080010240680000387c0e044010241201a00000c0e0447e024120e006800000038110050c04822019c000843d00c0e044010240680000303a16044010241201a0000381604401024120181e80000000c0e0447e024121b1c000840303811004980241280000303811080e20040901a00000003038110807e024067
  | 8, 1, 6 => 0x303811004d40241201a00000c0e0440102412018948000f500c0e0443b0241201a00000c0e044090483878c0680000346c0e044010241201a000000030381110c010240670000000c0e044200ec09019c0000cfa03811004090483680000303811024120e00607a00000c0e4fc1104c010480680000303811004090480684e0000007b00c0e044010240670000313068038110041201a0002640e04401024120880680000000c0e0446400409019c0000c0e0442010c01024068
  | 8, 1, 7 => 0x3811024120e022019c00000f503811004090481e7000f500c53044010241201a00000c0e04420004090180b8000031a00e044090483801a0000840303811004090486c80007100c0e045430241201a000084030381108001024068000033f01142c010241201a00000003038112e0090480670011400c0e004090480c01a0000f40303811004090e00680000e044010241275c2201a0000f4f500c0e04401024068000038841c038110041201a00000c0e04401024be0181e8
  | 8, 1, 8 => 0x22200c0e044010241201a000000210f403038110040970000e044010ec090482201a0000000303811004092040670000008403038110ec09049c003d40303811080010240680000000c0e0440143012019c000000303811080980240670000e04401024120880607a0003d403038111c0090480680000e04413004090482201a000450030700e044010480680000e0447e004090482201a0000000303811004090180b70000303811390010241201a000000030381101409048067
  | 8, 1, 9 => 0x9900c0e0447e0241201a000000031300e044010480670000044c030381100412019c001a00e044010241208806800c0e04413004980241201a40000e230381100409048068
  | 9, 0, 0 => 0xc0e044012600904806800c0e04401024120300681c403038110040904806800c0e04401024120182380000e044010241208806700c68038110040904806800003038460440104806700c0e044010ec0904806800c0e04401024120181e800c0e044130040904806800003044010241202006700c0e490110040904806800c0e0447e004090480680000303811024120e006700cfa038110040904806800c0e0444500409048068
  | 9, 0, 1 => 0xc0e04401024120880682640303811004090480680002100c0e0440102412700c0e04401024120e00683d40303811004090480680000303811080010240670840303811004090480680003d00c0e0440102406700003038110ec0904806700c0e04401024120186c8
  | 10, 0, 0 => 0x30381100409048067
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
  | 0, 0 => 0x3ffffffffc00ffffffffffffc000000000000000000000000000000003fc000000000000330000000333fff0000000003ffffffffc000000000000003300000003fffc003fc0ff03003fc3fc33fc000fffffffffc00000000000
  | 0, 1 => 0x3ff60000003fc00003fc000fffff00003ffffc0003fffff000000000003fc3fc3000fff03fff0003c03ffc003c00ff803ff6ffdb80000000000000000000ffd8000003fc03fc000e3c38f0e3fc3c33c33fc2fff00000ffffc00003fffc00
  | 0, 2 => 0xffc38ffffc03c03fc33fc0000000000003ffffc000000000fffff00000000000000000000000000003ffffc000000000fc00000003fc0000003ffe3803336ccdab3332b32ab33000fc000fffc3fc003ffc3ff000e3ffef0e3fc3ff3c33ffe
  | 0, 3 => 0xfc000fffc000003fc0000fff000000000000000000000fff03ff6ffdb800000000000000ffffff0e3ffffffc33fff00000000ffd8330003fe83ffffffc00000003fc0000003ff000fc000fffc00000000000000000000ffd8330003fe83ff
  | 0, 4 => 0xffd83fc003ffc000000fc00000003fc0000003ff000ffffff0e3c000000000000000000000003fc003ffc000000fc000fffc000000000000000fffffffffc000000003ff0000000000003fffffffffffff803ff6ffdbb33febfebbff
  | 0, 5 => 0x3336ccdabfffffffff3300003c30ffdb803c03fc33fc000ffc38fffffc3c33ff3ffe00000000ffd8000003fc03fcfff000000000003fc0000000e3803ff6ccda800000000000e3803336ffdab3332bfeabfffff000000000000003fc0000
  | 0, 6 => 0x333600000000000003fc000fffff0000000000000000e3803336ccdabfffffffff33000fc00000003fc0000003ff00000000fffc000003fc03fc000fc00000003ffffc0003ff0000000000003ffc33fffc0000000000ff00000003fc03fc
  | 0, 7 => 0x3fc0ff03003fc3fc33fcffffc009ffffffc03ffffc03fff03336ccdabfffffffff3300003fc0f003003fc3c033fc00003fc00000003fc00003fc00003fffffffc03ffffffc00fff03fffffffc03ffffffc0003ffc03f00fcffc03c03cc03
  | 0, 8 => 0xffffffffffffc000000003ff000ffc38fffffffc33ffffff0000000000003fc003ffc000fff00000ffd800000000000000003ff60000333fe80003ff000fc000fffc000003fc03fc000ffc38ffffc00000000000ffffc000fffc000000000000
  | 0, 9 => 0xfff03ff6ccda803fc00003fcfff0000000003fffffffffffff803ff6ffdb803fc3fc3000000fffffffffffffffffffff000fffffffffffc03c03cfff00000000ffd83fc003ffc3ff000fffff0000003fc00003fc00003fc0ff00003fc3fc03fc
  | 0, 10 => 0xffffffff0000000000000000fff03336ccdabfc003ffc333fff0000000003ffffc000000000fffffffffffffffffffff000fffff00003ffffc000000007fc00900247fffffffffff0000000000003fffffc33c0000003fff0000003fc00003fc
  | 0, 11 => 0xfffffc38ffffc00000000000ffffccc93f3d4000003cc0cc00000000ccd8000000000000ff803ff6ffdb803fc3fc33fcffffffffffffc00003fc03fc000ffffffffffc3c33c33fc2000fc000fffc3fc003ffc000000fc00000003fc003ffc3ff
  | 0, 12 => 0xfffffffffc00003fffffffff03ff6ffffc03fc3fc33fc000ffc3800003ffffc0003ff00000000ccd83fc003ffc333ffffffff00fffffffc03fc0300003ff6f0c3bfffffc33fff0000333600003ffffc0003fffff03ff6ffdb803fc3fc33fc
  | 0, 13 => 0x3ff600003ffffc0003ffe3803ff6ccdab33feb32abff000ffffff0e3fc3ff3c33ffefc003fc0ff03000000000000000fc000f0e03fc003c303ff000ffc3800003ffc300003fffc0fffc0ffff003fc3fc33fc000ffffffffc3fffffffc3ff
  | 0, 14 => 0xfff0000000003fc003ffc000000ffc38ffffc00000000000000ff33600003ffffc0003ff000fc03ff0e3ffc03fc33c030000333600003ffffc000333ffffffffccda800000000000ffffc000fffc3ffffffffffffc003fc0ff03003fc3fc3000
  | 0, 15 => 0x3030ccdabffc33ffff33ffffffffffffc03fc3fc33fc000fc000fffc0000000003fc000fc000fffc3fc003c303fffff03ff6ffdbbffffffffffffff03fc0ff03003fc3fc33fc00003fff0003ffc003ffc00000003030ccdabc3c33c33f02
  | 1, 0 => 0xffffffffffffffc0003ff000fc000fffc3fc0000003ff00003fc0f003003fc3c033fc000ffffff0e3ffc003c303fffc003fc0ff03003fc3fc3330fff03336ccda800000000000ff803ff6ffdbb3332b32ab33000fffff00003ffffc0003ff
  | 1, 1 => 0xffffff0e3fffffffffffffff03336ccdabfffff32ab33fc003300cc02003fc3fc3330007fc00900244cc01401440000003fff0000333ffc000333fff03336ffda8000000000000000000000003fffffc33c00ffffffff00003ffffc0003ff
  | 1, 2 => 0xe3803336ccdabff32bffeb33ff803ff6ffdbb33febfeb80000003336c0c2bfffffc33f33fff03fc0ff03000000000000000fffff0000000003fffc00000ffffff0e3c03fc3c033fc000fc000f0e03fffffc33fff000e3c38fcfbfffc33fffff3
  | 1, 3 => 0xffffc00003fffc00fff03fc00000003fc00003fc00000000fffc330003ffc3fffff03fc0ffffc03fc3fffffc00003ff600003ffffc000000fff0000000003ffc33fffc00fff03fc0ff033ffffffffffcfc0000000000003fc3fc3000
  | 1, 4 => 0xfff03fff0003ffc003ffc3fffc0fc03f00fcc03fc3fc3003000e3c38f0e3fffc33ffffc2000fffffffffffffffc33fffe3803336ffda800000000000fc003300ff02003fc3fc33fc00003030fffff33023ffff33ffffc000ffffffc003ffffff
  | 1, 5 => 0x3c00ffffc03c03fffffcfff003c700000003cc000000000fffff00003fc00000000000003030ccda800000000000ffffc0000000000000000000fff03fc00f1c003fc03cc3fcffffffff0027ccfffc017c000000000000003fc03c03cc03
  | 1, 6 => 0xccd83300033283ffffffccc9ffffc00003fffccc000ffffffffffffffffffc0003f0003fff00c0003ffc0ffc00003c38ff03c03c33fc3ffc000fffff00e3fffffc033c0300003fff0000333ffc0003ff00003336c0c2b3332b022b33
  | 1, 7 => 0xfff03ff600003ffffffffffffff03336ccdab3332b32ab33000fffff00003fffffffffff000fc00900247fc03c03cc03fff03fc70000003fcc0003fcfc003300ccda3fffc3fff3330000000000003fc003ffc3fffc003fc00000003fc3fc33fc
  | 1, 8 => 0x3c38ccdbf33c3332bf33ff803ff6ffdb800003fc03fcfff000000000333febfeb80000000000ff00000003fc0000000ffffff0e3ffffffc33fc2ffffffff0000000003ffffff000fffff00003ffffc000333000ffffff0e3fc3c33c33fc2
  | 1, 9 => 0x33360000333328000333ffffffffffffc03fc00003fcfff00000ffffffc03ffffc0300003ffff003c03fffc03ffc000ffc38fffffc3c33c33fc2000fffffffffffc003ffc3fffff0000000003fc000000000fff03336ffda800003fc03fc
  | 1, 10 => 0xfc000fffc3fffffffffff000fc00000fc3fc00003c00300003336ccd83fffffffc333ffffffffffffc03fc3fc300000000000ffd83fc003ffc333000e3c38f0e3ffffffc33fc2000ffffff0e3ffffffc33c00000fc00900247fffffffffff
  | 1, 11 => 0xfff00000ffffffffffffffffffffffffffffc03ffc003fffffffc009ffffc00003fffc00fc003fc0ffdb003fc3fc33fc00003fff0003fffffffffffffff03fff0003c03ffc003ffffff03ff6ffdbbffffffffc00fff03ff6ffdbb33febfebbff
  | 1, 12 => 0xfc003fc0ff03003fc00003fcfff03fffff03c03ffffc3ffc00000000fffc330003ffc333fc0fffffffffc03fc3fc33ff00003ff6ffdb8000000003ffff8000000000333febfeb800fc003ff6ff033ffffffc33ff000fc00000003ffffc000000
  | 1, 13 => 0x3030c0c2bffc33c33f33fff03336ccda803fc3fc3330fff0000000000000000003ffffffc000fffc3fc003ffc3ff000e3ffef0e3ffffffc33ffffc003fc0ff033fc03c03cc03000e3c38f0e3ffffffffffc200003ffffffc003fffffc000
  | 1, 14 => 0x3fff0000003ffc000000000e3ff8f0e3fc3ff3c33ffefffffffffffffffffffffc00fff03fffffdbf33ffffebffffff000000000000000000000000e3c38ffe3fc3c33ff3ffe00003336ccdabc3c33c33f33ffffc0000003ffc000003fff
  | 1, 15 => 0xfff03336fffff3332bffff33000ffff8fffffffff3ffffff00000000ccd8330003328333ffffffffffffffc003ffc3fffff03fff0003fffffffffffffffffffffffffffffc0003fffff03ff6fffff33febffffffffffffff0003fffffc003fff
  | 2, 0 => 0xff8fffffffdbbffffffebbffe3803336ccdabfffff32ab33fff03fffccdbffffffffff330000333600003ffffc0003ffff803336ccda800000000000ffffc03fffffffc03ffffc03e3803f36ffdbb33f2bfebbff000fc00033240000000000cc
  | 2, 1 => 0xe3c38fffffc3c33ffffc2fff000000f1c0000003cc000e3803336ccdabffffff3bf33000ffffffffffc3c33c33fff000fffff00003fc0000003fffff0000000003ffffffffc0000000000ffffffffffffffffe3803336ffdabff32bffebff
  | 2, 2 => 0xfccc933254000000000ccffffffff3327c03ffc003ccc000e3c38f0e3ffffffffffc2ffffffff00003fffffffffff000e3c38f0e3fffffffffffffff03fffccdbf33fff32bf33000fffc000003fffc00003ffff803336ccdabffffffebb33
  | 2, 3 => 0xffffffffffffc33fffffffc003fc0ffff003fc3fff3fc000fccc933257fffffffffff000fffffffe3ffffffff3fff0000000000003fffffffc000000ffc38ffe3fffc33ff3fff000ffffff0e3fc3c33c33fff000e3c38f0e3fc3c33c33fff
  | 2, 4 => 0xfff03fc0ffffc03fc3fc33fcffffffffffffc0000000000000003c00ff03003c03fc33fcfc0fffc0ffff3fffc3fff3ffe3803336ccdabfffffffffff000e3ffef0e3ff3ffbc33fffff803336ccdab33febfebb33fff03fc7ff03003fcffc33fc
  | 2, 5 => 0xffc38f0e3ffffffc33ffffff03fff0003c03ffffffc0003ffc03f00fcffc03c03cc00fc003fc0ff03000003fc03fce3803336fffeb3332bffeb33fc003fc00003003fc000300000000000000000000000000000000000ffd8000000000000
  | 2, 6 => 0xffffffffff03000000000000fff03336ccdabff32bffeb33007fc00900244000000000000000333600003333280003fffffffffffffffffffc000000ff803ff60000333febfebbff000fc000fffc3fc003ffc003000ffc38f0fffffc33c3ffc3
  | 2, 7 => 0xffc38f0e3fffc33c33ffffff03fffffffc00003fffc00000ffc38fffffffc300003fffc003fc0cc02003fc3fc33fc000fffff0003fffffc0003fffff0000000003fffffc33c00000e3f3ef0e3ffffffc33ff3fff03fffccdbf3332b32ab33
  | 2, 8 => 0xfc000fffc330003fe83ffe3803336ccdabfffffffff33fc0fffffff03003fc3fc33fce3803336ccda800000000000fc000000ff00003fc3fc33fcfc0fffffff03000000000000fff0000000003fffffffc000000e3ff8f0e3ffffffc33ffe
  | 2, 9 => 0xffffffffffffffc0000003fffff00000ffffc00000000000000ffcf9f3e7fc3c33c33fce00003fff0000003ffc0003fcff803ff6ffdbbfffebfffbfffff00000fffc000003fffc00fc003fc0ff033fffffffffff000000000000003fc3fc33fc
  | 2, 10 => 0xfc003fc0ffdb3fffc3fff3ff007fccc933254cc0140144ccfff03fffff03c03fc3fc33fcfc0ffff8fffffffff3ffffff03ffc03f00fcffc03c000003000fc03f00003fc03c000003000fffff00003fffc00003fffc003fc00003003fc00033fc
  | 2, 11 => 0xfff00000ffffc00003fffffc000000000000003ffc003c000000000000003ffffffffc00ffffc000fffc3fc003ffc3ff000ffc38fffffc3c33c33ffffc003fc0ff03003fc3c033fcff803ff6ffdbbfffffffffff000ffc38ffffffffffffffff
  | 2, 12 => 0xfff03336ccdab33fff32bf3303f0003600d8bfc03c03cc0300003ff6000033332800033300003ff6f0c3b33febc23bfffff03ff6ffdbb3332b32ab33e3803fffccdab33fff32ab33000fffff00003ffffc0003ff000e3c38f0e3ffffffc33fff
  | 2, 13 => 0xfc00000003fc00000000003ffc03f00003fc03c03cc03000ffc38fffffffc33c33fff000e3c38f0e3fc3c33ffffc2000e3c38f0e3fc3ff3ff3ffe0000000000003c3c33c33c0000000000fffc000003ffc000fff003c70f1c0003cc3cc000
  | 2, 14 => 0xe3803336ccdab33fff32bf33000e3c38f0e3fc3c33c33fc2000fc03f00fcffc03c03cc03ffffc03f0ffcffc03c3fcc03ff803ff6ffdbb33fe80003fffff03336ffffc00000000000000fc000f0e03fc003ffc3ff000fffffffffc000000003ff
  | 2, 15 => 0xfff03fffccdbffffffffffffe3803336ccdabfffffffeb33000fc000fffc3ffffc000000000ffffffffffffffc0003ff000fffff00000000000003ff000e3c38f0e3fffc33fffffffff03fff0003fffffc03fc03ffffffffffffc000003cc3ff
  | 3, 0 => 0xe3803336ccdabff32bffebff000fccc933254cccd4cd54ccfff03fff0003c03ffc003ffcfff00000fffffffffffffc00fff000000000000003fffc00000e3ffff0e3fc3c33c33fc2fff03fffccdbc00000000000000fffc000003ffffc0003ff
  | 3, 1 => 0xf000000003c003fc00003fff0003c03ffc003c00000fffff00003ffffc0003fcfffff336fffebffffffffffffff03336ccdabffffffffffffff03336ccdab33febfebb3300000000ccd8330003fe8333fffffffff0e3c00000000000
  | 3, 2 => 0xfffffffffffffffffffff000fc000fffc3fffffffc3ff000fc00000240cc000014000000fc000fffc3fffffffffffffffffff00003ffffffffc00fc0fffffff033ffffffc33ffe3f03336ccfef3332b33ef33fff03ffffffff33fffffff33
  | 3, 3 => 0xe3803336ccdab3332b32ab33fff000000f1c000000000000e3803336ccdabfff3bffff33000fffffffffc00000000000fff03336cfdeb3332b3eeb33000ffc38ffffffffffffffffe3803336ccdabfffff32abff000ffc3ff0e3fffc3fc33fc3
  | 3, 4 => 0x3ff000fffff00003ffffc0003fffffff336fffe80000000000000000000ff000000000003fce3f03336ccdabff33f33ef33000e3c38f0e3c0000000000000003fc0ff03000003fc03fc000fc03800fcffc03003cc03
  | 3, 5 => 0xffffc00000003ffffffffffffff03ff6ccdabfffffffffff03f0000000fcc0000003cc00fff03336ccdbf3332b32bf33000fc03f00fc3fc03c03c003fffffffffffffffc33fffffffff00000ffffc00003ffc000fc003fc0ff03003fc3fc33fc
  | 3, 6 => 0xccd83fc003328333000e3ff8ffe3fc3c33c33ffe0000000000003ffc33c33c00fff03fc0ff03003ffffc3ffcfff000000f1c03c3cc3cc03dfc003fffff03c03fc3fc33fcfffffc38fffffffffffffffffff1c3c70f1c0000003cc03d
  | 3, 7 => 0xe3c38fffbff3c33ffbfff000fffff00003ffffc003ffffc003fc0ff03003ffffc3ffcfff03fc0ff03c03fc3fc3ffcfc003fc0f003003fc3fc33fc000fffff00003fffffffffff0000000000003ffffc0003ff000fffff00003fffffffc3ff
  | 3, 8 => 0xfc00000003fc00000000300003fc00000003fc3fc33fc000fffff00003ffffc0003ff007fc00900244cccd4cd54cc000fc03f00fcc00000000003e3803336ccdab33febfebbfffff03fffffffc03ffffffffc000fffff00003ffffc03cfff
  | 3, 9 => 0xff803336ffdbb3332bfebb330000000000003fc000000333fff0000000003ffffffc3000000fffffffffc000000003fcfff0000000000003cc000000fff00000ffd83fffffffffff000000000000003fc00003fc00003c00ff033ffc33fffffc
  | 3, 10 => 0xffffffffffffc000000003ff000fffffffffc00000000000fff00000ffffc00003fc3000fc003336cc023ffffffc3333fff03fc0ff03003fc3fffffc000ffc3ff0fffc3c33c33fc3000fccc93325400000000000000ffffffffc3fc003ffc3ff
  | 3, 11 => 0xffffffffffc3c33c33fc2000e3c38f0e3fffc3fc3ffc3ffffffffffffc03ffc003c00fff03fff0003c00000000000e3803ff6ffdbb3332b32abff00000000ff00000003fc03fcfff000000003c00000003c00ffffffffffffffffffffff33
  | 3, 12 => 0xe3c38f0e3fffc33c33fc21c7fccc93325400000cd54cc1c7fccc900254cccd4015400ffffc000fffc3ffffffffc0003f0000000003fc03c03cc0000003c00f003003c03c033fcfff003c700003fffffffffff000ffffffffc000000000000
  | 3, 13 => 0xfff0000000003ffffffffc03000ffc38f0e3c00000000000fc003fc0ff03003fc3fc33ff00003ff6ffd8333febfe83ff00000000fffc000003ffc3fc000ffc38f0e3fc3c33c33fc2ffffc00900247ffffffffc00e3803336fffff3332b32ab33
  | 3, 14 => 0x3fff0003c0000000000000003fc0ff030000000003fcfff03ff6ffdbbfffffffff33e3803336ccdab3332b32abfffc0fffc9ff27403fc3fc33fcfffffffffffc000000000000e3803336ccdabff32b32ab33000fc0090024400000000000
  | 3, 15 => 0xfff000000000003ffc003c00fff0000000003fffffffffff0000000000003ffffffffc00fffffffffffff33febfebbff0000000000003ffffffffffffff03fff0003c03ffc003c001c7fc00933254cc014cd5400e3803336ccdabff33f33ef33
  | 4, 0 => 0xfc0000000000000000000ff8ffff6ffffbfffebfffbff000fffffff003ffffffc03ff0000000000003fc003ffc3ff03f0003f0000c0003c000c00ffffffffffffc00003fffc00000000000000000003fffc00000fffc0fffc3fffc3ffc3ff
  | 4, 1 => 0xffffffffffffffffffffffff0000000000003fc000000000fc000000ff03000003fc300000000000ffffc00000000000fc0fffc0ff033fffc3fc33ffffffffc0ffff3ffffffffffffc0fffc0ffff3fc003ffc3fffc003fc0ff033fffc3fff3fc
  | 4, 2 => 0xffffffffccdabfffffffffff000fffffffffffc003ffc3ffffffffffffffc00003fffffffc00000000003fffc3fff00003ffc03f00fcc00000000000fc0fffff00003ffffffc33ff000fc000ff003fc003fc03fffffffffffffffffffffffffc
  | 4, 3 => 0xfffffffffffffffffffc33ff00000000ff003fc003ffc3fc000000000000000000000000fc0fffffffff3ffffffff3fffc0fffc0ffff000000000000fffffffffffc3ffffffffffffff03fff0003fffffffffc00fff00000ff003ffffffffffc
  | 4, 4 => 0xffffffffffffffffffffc3fffff03fc0ff033ffffffffc00fc0fffffffe3ffffffff3ffffff03fc000003ffffffffffc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff92aadaab7fffffffffd54ffffffffffffeaaabeabfeab0004954055001555415403fc000251124448331101100333fff92aadaab7fffffffffd540006d55255483755415403fffc04bfc0ff03157fc3fc33fcffffffffffffeaaabeabfeab
  | 0, 1 => 0x924fffff55483ffffd5403ff924fffff55483ffffd5403fffff92aadaab7fffffffffd54b6d02aad0003c02abc003c00ff86fff6ffdba22aaaaabaab492fd552fffc3fd543ffc3ff249e3c38f0e3fc3c33c33fc26db00000aab7c00002abfc00
  | 0, 2 => 0x6dbffd7afffffffd73ffffff92492aad00003ffffd540154ffffffffffffeaaabeabfeabfff92aadaab7fffffffffd54000fd55255483fd5415403ffe3827336ccdab3332b32ab33492fd552fffc3fd543ffc3ffb6dffffff5ebffffffd73fff
  | 0, 3 => 0x492fd552fffc3fd543ffc3fffff92aadaab7eaaabeabfc00ffffffffffffeaaabeabfeabb6dffffff5ebffffffd73fff492fd552fffc3fd543ffc3ff000fd55255483fd5415403ffffffffffffffeaaabeabfeab4906d552ffd8375543fe83ff
  | 0, 4 => 0x492fd552fffc3fd543ffc3ff492fd552fffc3fd543ffc3ffb6dffffff5ebeaaabe833eabfff92aadaab7fffffffffd54492fd552fffc2a8002abc2ab0006d55255480000000002ab000000000000155541540154ff86fff6ffdbb77febfebbff
  | 0, 5 => 0xfffb7bbfeeffffffffffff776dbffd7afffffffd73ffffff6dbffd7afffffffd73ffffff4906d552ffd8375543fe83fffff92aadaab7fffffffffd54f386fff6dddaa22aaa22aaabeb86f776ffdab7776bfeabfffff92aadaab7fffffffffd54
  | 0, 6 => 0x924fffff55483ffffd5403ff924fffff55482aaabc0002abfffb7bbfeeffffffffffff77924fffff55483ffffd5403ff4926d552fffc375543ffc3ff924fffff55483ffffd5403ff6db92828aab7fffd73fffd5448049540ff00155543fc03fc
  | 0, 7 => 0xfc04bfc0ff03157fc3fc33fc6db00000aab7c00002abfc00fffb7bbfeeffffffffffff77b404bfc0f503157fc3d433fc9004bfc05500157fc15403fcfff02aadaab7c02abeabfc00fff02aadaab7c02abeabfc0003fb403f00fcea803c03cc03
  | 0, 8 => 0x6d55255480000000002ab6dbffd7afffffffd73ffffff49290000aab43fd543ffc154ffffffffffffeaaabeabfeab9206fff65548377fe95403ff492fd552fffc3fd543ffc3ffffffffffffffeaaabeabfeabffffffffffffeaaabeabfeab
  | 0, 9 => 0xffffffffffffffffffffffff000000000000155541540154ff86fff6ffdbb77febfebbffffffffffffffffffffffffff0006d55255480000000002ab492fd552fffc3fd543ffc3ff924fffff55483ffffd5403ffd804bfc0ff00157fc3fc03fc
  | 0, 10 => 0xffffffffffffeaaabeabfeabfffb7bbfeeffffffffffff77fff92aadaab7fffffffffd540006d55255481555415403ff924fffff55483ffffd5403ff0079000900245dd555554554fff92aadaab7fffffffffd549246ffff5548377ffd5403ff
  | 0, 11 => 0xffffffffffffeaaabeabfeab492484401b1400000028c088492b5112eefc2a8002abc223ffcfffffffdbbffffffebbfffffffffffffffffffffffffffffffffffffffebebfebffeb492fd552fffc3fd543ffc3ff492fd552fffc3fd543ffc3ff
  | 0, 12 => 0x6d55255480000000002abffb6fff6fffff77febffffff924fffff55483ffffd5403ff492b5112eefc3fd543ffc377b7fb6abf00ffeaaabc03fc03b6dffffff5ebffffffd73fff924fffff55483ffffd5403ffffffffffffffffffffffffff
  | 0, 13 => 0x924fffff55483ffffd5403fff386fff6dddab77feb76abffb6dffffff5ebffffffd73ffffc04bfc0ff03002a82a832a8000fd552f5e83fd543d703ff000ffd7a55483ffd715403fffd2fffd2ffff3fffc3fff3ffdb6ffffffffc3fffffffc3ff
  | 0, 14 => 0xfff92aadaab7fffffffffd546dbffd7affffeaa832abfeab924fffff55483ffffd5403ff26db403fa0ebea803e833c03924b7bbf44483ffffd540377ffffffffffffeaaabeabfeabfffffffffffffffffffffffffc04bfc0ff03157fc3fc33fc
  | 0, 15 => 0x6dbb793aeefffffd73ffff77ffffffffffffffffffffffff492fd552fffc3fd543ffc3ff492fd552fffc3fd543ffc3fffffffffffffffffffffffffffffdbfedffb7fffffffffffc49290000aab43fd543ffc1546dbb793aeefffebc33ebff63
  | 1, 0 => 0xffffffffffffffffffffffff492fd552fffc3fd543ffc3ffb6ddbfedf5a3ffffffd73ffcb6dffffff5ebffffffd73ffffc04bfc0ff03157fc3fc33fcfffb7bbfeeffeaaabeabfe23ff86fff6ffdbb33babbabbbbffffffffffffffffffffffff
  | 1, 1 => 0xfffffffffffffffffffffffffffb7bbfeeffffffffffff77fc003b80ee03157fc3fc337400790009002448801401440092427bbf4448333bbd100333ffffffffffffeaaabeabfeabb6d92aada0a3ffffffd73d54ffffffffffffffffffffffff
  | 1, 2 => 0xebab7336eefebff76bffeb77ff86fff6ffdbb77febfebbffb6db7bbfe4ebffffffd73f77fffdbfedffb7eaaabeabfea8924fffff55482aaabc0002abb6dffffff5ebffffffd73fffb6dffffff5ebffffffd73fff6dbf7d3afefffffd73fffff7
  | 1, 3 => 0x6db00000aab7c00002abfc00fffdbfedffb7fffffffffffc4926d552fffc375543ffc3fffdb4bfc0ffb7d57fc3fffffc924fffff55483ffffd5403fffff92aadaab7fffffffffd54fffdbfedffb7fffffffffffcfc002a80aa03157fc3fc3154
  | 1, 4 => 0xb6d02aad0003d57ffd543d54fc026a92aa4b157fc3fc31576dbf3c38faf7fffd73ffffd6ffffffffffffffffffffffffeb86f776ffdaa2222aaaaaabfc04bfc0ff03157fc3fc33fc6db27132eefff33123bbff336dbfd552ffffffd543ffffff
  | 1, 5 => 0x6db4bd40ffb7d57d43fffffc92400285000000028c000000924fffff55483ffffd5403ff6dbb793aeeffeaa832abfe23ffffffffffffeaaabeabfeabd924bfc05f14157fc17cc3fcb6f92aad0027c8aabc017c00000000000000000000000000
  | 1, 6 => 0x4106d552ddd83755437683ff6db48440bbb7c00002abfc880006d55255481555415403ff4ad4956dff00d5557ffc0ffc6c94bd68ff03d57d73fc3ffcb6db6abf00ebeaaabc033c039246ffff5548377ffd5403ffb6db7bbfe4ebfbbbbf933f33
  | 1, 7 => 0xfffffffffffffffffffffffffffb7bbfeefffbbbbfbbff33ffffffffffffffffffffffff0000000000000000000000009244bfc55500157fcd5403fcfd2b7b92eeff3fffc3fff377492fd552fffc3fd543ffc3fffc04bfc0ff03157fc3fc33fc
  | 1, 8 => 0x6592793accdbf3393332bf33ff86fff6ffdbb77febfebbfffff92aadaab7fffffffffd5448049540ff00155543fc03fcb6dffffff5ebffffffd73fff6db6d552ffffc00002abfeab924fffff55483ffffd5403ffb6dffffff5ebfebebfc33feb
  | 1, 9 => 0x924b7bbf44483bbbbd100333ffffffffffffffffffffffff6db00000aab7c00002abfc00b6d4bfedf503d57fffd43ffc6dbffd7afffffebc33ebffebfffffffffffffffffffffffffff92aadaab7fffffffffd54ffffffffffffffffffffffff
  | 1, 10 => 0xffffffffffffffffffffffff012b401200fc2a800003c003db6b7bbfeefc3fffffffc377ffffffffffffffffffffffff492fd552fffc3fd543ffc3ffb6df3ebdf0e3ffffffd73fd6b6dffffff5ebffffffd73fff000000000000155541540154
  | 1, 11 => 0x6db00000aab7d55543fffd54b6d6ffff554bc02abc003eab6db00000aab7c00002abfc00fd2fffd2ffff3fffc3fff3ff000000000000155541540154b6d02aad0003c02abc003c00ffffffffffffffffffffffffffffffffffffffffffffffff
  | 1, 12 => 0xfc04bfc0ff03157fc3fc33fcfed4bfedff03d57ffffc3ffc49225112eefc331103bbc333fc06ffd2ff4b157fc3fc33ff0006d55255480000000002abff802aa4aa93b77febfeb954fe4fffffff4b3ffffffc33ff924fffff55483ffffd5403ff
  | 1, 13 => 0x249b793ae4ebfffd73d73f77fffb7bbfeeffffffffffff77fff92aadaab7eaaabeabfc00ffffffffffffffffffffffffb6dffffff5ebffffffd73ffffc04bfc0ff03002a82a832a8ffff3ebdfaf7ffffffffffd6db602aadaab4002abeabc000
  | 1, 14 => 0x92402aad0000002abc000000b49ebff8f5e3fd7ff3d73ffeffffffffffffffffffffffffffd6ffffffdbf77ffffebfff0000000000000000000000006c9ebd78ffe3fd7d73ff3ffe249a793ae4ebfc3c33c33f63249fd552554bffd541543fff
  | 1, 15 => 0xefb27336eefff3332bbbff33fdbffffafffffffff3ffffff492b5112eefc3b9103bbc333ffffffffffffffffffffffffb6d02aad0003d57ffd543d54ffffffffffffffffffffffffffb6fff6fffff77febffffffb6dfffff554bfffffd543fff
  | 2, 0 => 0xffcfffffffdbbffffffebbfff3cb7bbfccdabfffff76ab77fffb7bbfeeffffffffffff77820273364448377769540377ff827bb6eedba22aaaaaba236ffb403faaffea803eabfc03ef86ff76ffdbb77f6bfebbff000484401100000000000088
  | 2, 1 => 0x6dbe3c38faf7fc3c33ebffc2492000000a1400000028c000f7db7bbfecfbfffffff7bf77249efd7af5ebfc3c33c33feb924fffff55483ffffd5403fffff92aadaab7fffffffffd54000000000000155541540154ebaff776fffebff76bffebff
  | 2, 2 => 0x484401100000000000088b6d4aeed1103c02abc003c88249e3c38f0e3fd7d73d73fd6ffffffffffffffffffffffff249e3c38f0e3fd7d73d73fd6f7d27bbfccdbf33bbf32bf33900fffd255483fffc15403ffffcb7bbfeedbbffffffebb77
  | 2, 3 => 0x6dbffd7afffffffd73fffffffd24bfc0ffb7157fc3fff3fc0004844011001555415401dcfedfffffffebffffffff3fffdb692aadaab43fffffffc1546c9ffd7affebfffd73ff3fff249efd7af5ebfc3c33c33feb249e3c38f0e3fc3c33c33fc2
  | 2, 4 => 0xfdb4bfc0ffb7d57fc3fffffcffffffffffffeaaabeabfeab6c04bd40ff03157d43fc33fcfd2fffd2ffff3fffc3fff3ffe3827336ccdab7776b76ab77b69efffef5ebff7ffbd73fffff827bb6eedbb77febfebb77fe44bfc5ff03157fcffc33fc
  | 2, 5 => 0xb6dffffff5ebffffffd73fffb6d02aad0003c02abc003c0003fb403f00fcea803c03cc03fc04bfc0ff03157fc3fc33fceba27336eefeb3332bbbeb33b4002a800003002a80003000b6d92aada0a3eaaabe833c004906d552ffd8220002aa82ab
  | 2, 6 => 0xffffffffffffeaaabeabfeabfffb7bbfeeffffffffffff770079000900244880140144008206f77655483777695403ffffffffffffffffffffffffffff86fff6ffdbb77febfebbff492b4012aafc2a8002abc00325bf7c3af0fffebc33c3ffc3
  | 2, 7 => 0x249ffd7af5ebfffd73d73fff6db00000aab7c00002abfc006dbffd7afffffffd73fffffffc04bfc0ff03157fc3fc33fc924fffff55483ffffd5403fffff92aadaab7fffffffffd54b6df7fbff4ebffffffd73ff7f7d27bbfccdbf33bbf32bf33
  | 2, 8 => 0x492fd552fffc3fd543ffc3ffe3827336ccdab7776b76ab77fe4fffffff4b3ffffffc33fff3cb7bbfccdaaaaabe22aa23fc04bfc0ff03157fc3fc33fcfe4fffffff4b2aaabea832abfff92aadaab7fffffffffd54b6dfbffdf5e3ffffffd73ffe
  | 2, 9 => 0xffffffffffffffffffffffff6db00000aab7c00002abfc00249ebc78f1e3fc3c33c33fca9244bfed5500157ffd5403fcffaffff6ffffbfffebfffbff6db00000aab7c00002abfc00fc04bfc0ff03157fc3fc33fc000000000000155541540154
  | 2, 10 => 0xfd2fffd2ffff3fffc3fff3ff007d84491124488014014488fed4bfedff03d57ffffc3ffcfdbffffafffffffff3ffffff03fb403f00fcea803c03cc03024b403f00482a803c000003924fffff55483ffffd5403ffb404bfc05503157fc15433fc
  | 2, 11 => 0x6db49540ffb7d55543fffffc00000000000000000000000024982828a0a3fd7d73d73d54492fd552fffc3fd543ffc3ff249efd7af5ebfc3c33c33febfc04bfc0ff03157fc3fc33fcff86fff6ffdbb77febfebbff6dbffd7afffffffd73ffffff
  | 2, 12 => 0xf7d27bbfccdbf33bbf32bf3303fb403f00fcea803c03cc039206fff65548333ba91003bbb686fff6f5cbb77febd63bfffffffffffffffbbbbfbbffbbf3c27bbfccdab33bbf32ab33db6ffffffffc3fffffffc3ff249e3c38f0e3fd7d73d73fd6
  | 2, 13 => 0xfd55255483fd5415403ff03fb403f00fcea803c03cc036dbffd7afffffffd73ffffff249e3c38f0e3fc3c33c33fc2249e3c38f0e3fd7d73d73fd6b6d92aada0a3febebfc33d4049200000aab4000002abc000db6002850a1400028c28c000
  | 2, 14 => 0xe3827336ccdab3332b32ab336dbf3c38faf7febc33ebffc20002401200480000000000034bfb403f0afcea803c2bcc03ff86fff6ffdbb77febfebbffefb27336eeffe2222aabfe23492fd552fffc3fd543ffc3ff0006d55255480000000002ab
  | 2, 15 => 0xf7d27bbfccdbf77fff76bf77fbeb7bbfeefebfffffffeb77db6ffffffffc3fffffffc3ff924fffff55483ffffd5403ff0006d55255480000000002ab249e3c38f0e3fd7d73d73fd6b6d02aad0003c02abc003c004926d5525f5c00000028c2ab
  | 3, 0 => 0xe3827336ccdab7776b76ab770004844011000444404400ccb6d4bfed5503d57ffd543ffcfff92aadaab7fffffffffd546db00000aab7c00002abfc00249e3c38f0e3fc3c33c33fc2f7d27bbfccdbe22abe22be23924fffff55483ffffd5403ff
  | 3, 1 => 0x49540f500155543d403fcb6d02aad0003c02abc003c00924fffff55483ffffd5403fffffffffffffffffffffffffffffb7bbfeeffffffffffff77fffb7bbfeeffffffffffff7749025112eed8375543fe8377ffffffffffffeaaabeabfeab
  | 3, 2 => 0x249efd7af5ebfd7d73d73fffdb6ffffffffc3fffffffc3ff002900000024088000014000492fd552fffc3fd543ffc3fffffffffffffffffffffffffffe4fffffff4b3ffffffc33ffe3b27336ccfef3332b33ef33fff27bbfeefff33bbfbbff33
  | 3, 3 => 0xebab7336eefebbb32bbbeb33492000000a1400000028c000efbb7b3eeeffffff7bffff77249efd7af5ebe82832833eabeba27336cedeb3332b3aeb33ffffffffffffffffffffffffe3827336ccdab7776b76ab7726df7c3ff0ebfebc3fc33fc3
  | 3, 4 => 0x924fffff55483ffffd5403ffffffffffffffeaaabeabfeab48049540ff00155543fc03fce3fb733fccfefbb33f33ef33b6df3ebdf0e3eaaabe833e8248049540ff00155543fc03fc01bb403a00fcea803003cc03
  | 3, 5 => 0xffffffffffffffffffffffffffffffffffffffffffffffff01b0000000b4c0000003cc00e7927336ccdbf3332b32bf33036b403f00fc2a803c03c003ffffffffffffffffffffffff6db00000aab7c00002abfc00fe4dbfedff033ffffffc33fc
  | 3, 6 => 0x410b5112ccd83fd543768377249ebd78f5e3fc3c33c33fea24992828a0a3fffd73d73d54fed4bfedff03d57ffffc3ffc492000000a140141403cc014fc04bfc0ff03157fc3fc33fcffffffffffffffffffffffff4920c1420f1c00000028c029
  | 3, 7 => 0x6d9efd7afffbff7d73ffbfff924fffff55483ffffd5403fffc04bfc0ff03157fc3fc33fcfc94bfc0ff03d57fc3fc3ffcfc04bfc0ff03157fc3fc33fc924fffff55483ffffd5403ff000000000000155541540154db6ffffffffc3fffffffc3ff
  | 3, 8 => 0xb401200482a80000000039004bfc05500157fc15403fc924fffff55483ffffd5403ff0079000900244cc454454444000240120048000000000003e3827336ccdab7776b76ab77fff4bfedffb7d57ffffffffc924fffff55483ffffd5403ff
  | 3, 9 => 0xef827336eedbb3332bbabb33000b511244483fd541540377fff92aadaab7fffffffffd540006d55255480000000002ab92400285000000028c000000ffffffffffffffffffffffff9004bfc05500157fc15403fc6dbdbd68ffb7fffd73fffffc
  | 3, 10 => 0xffffffffffffeaaabeabfeab0006d55255480000000002ab6db00000aab7c00002abfc00fe4b7bbfee4b3ffffffc3377fdb4bfc0ffb7d57fc3fffffc249e7c3af0ebfc3c33c33fc3000484401100000000000088db6ffffffffc3fffffffc3ff
  | 3, 11 => 0x249efd7af5ebfc3c33c33feb249e3c38f0e3fc3c33c33fc2ffffffffffffeaaabeabfeabb6d02aad0003c02abc003c00e386f776dddab3332b32abbb492d9540ffb43fd543ffc3fc249000000003c00000003c00ffffffffffffffffffffffff
  | 3, 12 => 0x249f3c38f0e3fffd73d73fd60c3484403325400000895488147908890025488894015400ffffffffffffffffffffffff03f9002d00b4ea803c03cc002404bd40f503157d43d433fc9240028500001557cd540154db6ffffffffc2aaabeabc2ab
  | 3, 13 => 0xfff92aadaab7fffffffffd54249ffd7af5ebeaa832833eabfc04bfc0ff03157fc3fc33fcdb06fff6ffd8377febfe83ff49249540ffb4155543ffc3fc249ffd7af5ebfebc33c33febfff92aadaab7fffffffffd54e3827336ccdab3332b32ab33
  | 3, 14 => 0x4954055000000000002a8ffffffffffffffffffffffffe3827336ccdab3332b32ab33fc04bfc0ff03157fc3fc33fcffffffffffffeaaabeabfeabe38b7336ccdabff76b76ab77000000000000000000000000
  | 3, 15 => 0xb6d02aad0003c02abc003c00fff92aadaab7fffffffffd54000000000000155541540154ffffffffffffffffffffffff000000000000155541540154b6d02aad0003c02abc003c000c7900092225488014895400e3827336ccdab3332b32ab33
  | 4, 0 => 0xfd55255482a80000002abffaffff6ffffbfffebfffbffda4fffffff483ffffffc03ff00000000000015554154015402d0002d0000c0003c000c00ffffffffffffeaaabeabfeab000000000000000000000000d92fffd2fffc3fffc3ffc3ff
  | 4, 1 => 0xffffffffffffffffffffffff0009000000003fd5415401546c000000aa03000002a83000000000000000000000000000fc0fffd2ff4b3fffc3fc33fffffffffffffffffffffffffffd2fffd2ffff3fffc3fff3fffd2dbfc0ffb73fffc3fff3fc
  | 4, 2 => 0xffffffffffffffffffffffff492fd552fffc3fd543ffc3ff6db6d552ffffc00002abfeabfd292a80aab73fffc3fff15403fb403f00fcea803c03cc03fe4fffffff4b3ffffffc33ff480fd552ff483fd543fc03ffffffffffffffffffffffffff
  | 4, 3 => 0xffffffffffffffffffffffff492d9540ffb43fd543ffc3fc92492aad00002aaabc000000ff6fffffffff3ffffffff3fffd2fffd2ffff2aaa82abf2abfffffffffffffffffffffffffff92aadaab7fffffffffd54fffdbfedffb7fffffffffffc
  | 4, 4 => 0xfffffffffffffffffffffffffffdbfedffb7fffffffffffcfedfffffffebffffffff3ffffffdbfedffb7fffffffffffc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 96 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 96 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 548 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 548 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 548 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 548 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 30
  | 6 => 147
  | 7 => 950
  | 8 => 481
  | 9 => 27
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfdd1ea21edc133e3ccf7251ecac9e3c0c3a5c825adb50e3ba8c995539e96595a9dd57574914c4d6e90b5128a81a485a36fe9eec76df5d0485ead35804f0c6ad3467e332e4473ce523f0d3c673cace713386f11c62fd9e34f2a518fb4252f9f2e1cd493c519d1bc7b1537549009f223b4035a3dbc01d92208
  | 6, 0 => 0x44585d90442f1a9041f8eb4d41419aa13ee727043e909fe63d093e9e3ba749d43b96a0e83ad2051739dde4c1392a0dfb37ea9a4a37dbcef536d2d65a36c9b8a73651b677359eb862351a2db433354f0432746b5b2e9958512db40db12d05baa12bc5ac79295071f8292fe42a28c5a56a258a09152554cb7b2440c91f232f8d6f2264a4d922034e7321fe232b213c20d72093bdf21fc67da81f4c70c21e9364ad1aaebe271a17f572195d589118aff9b116ed646b15724722153a4d2a14dcb09a1486977c13476bbd101fb9ab0f16fb550ec8672109d210e409722efc051eba15047c4d1004426fbe0425aabe03b05eec01e4a1a301e21a6a01a54ad00134681e
  | 6, 1 => 0xb798594bb780e2d3b2536edaad218307acb1b091ab782b5caa5584b3a9f3d39ba7d1dfcfa7c3f814a6163386a5627e44a45325e0a348eb879f5518ec9e9c05379bb8f4089872dbd297f2470897a20dbb91f03c45918796dd8c571a098be3cbb68b013d40865527b784cca7f1812efffb7ef885c97bea158a7bc157377a7fede9799b9cfb7951ca7f77672ddd7761247377441ab075464230734c6cc4721c5fa46fe12b2e6a9340c368c12fd067b7d26c6746128765b0c13e652caed8651f3cfb645b748862cc598460cce5f65fd774765f34755f5a26783d58ca07145496926c53717ab2524be8135209aea84ed388a14b4f119f4ab7d6bb47672ce4473dd5be
  | 6, 2 => 0xfd1941e6fbf5f39cf6afab44f5a52ff2f539a604e83b0c22e434644ae3157cc8e234567adf32635fd3d480acd21db516cd5eee8cc8ba0071c25bd0fac259306fc1229f1bbdf8c20abb1c93a7
  | 7, 0 => 0xbaad0170ba10a2d0af91c830af567840ae507220ad222a80ad0f4b90ac65b250a91bd830a8910280a74d4000a448bfe0a3ba75e0a35e04f0a27a3d709d4292b0975d7d208ff991c08ff05a50898c72f0894db8b080ed28007c8a35407c3f6b6079c6dbe07778738076ca8b507689f9506d3d5a706b47e1e0693111506702c4b05f3d597056a15c80562d82e05433d89053fd139052e828404f27c6e04f1a1fe04db7f28047e33be0469870f03b4ae7b03ac647f039d8bc80352193f034829b802f1115b02c625c80285c8da02553d4c0230888001dfd2d501dd0ad401d9bbc6016eee090150beaa013f49fe00fe0bba00eb1ce200e3454100c21074008cadbf
  | 7, 1 => 0x16672ff0166030cc165248d9163044fe1597775a1536f5a01527cf5b1515ef1014eff6b114dff9ca14a2713213fdc17713db80c413c0d078139f8e6f1399e5af1380f38d137d159a1363aba613525e1413372206130fd46b1305d1781302902812f79db512cccb45128de7e8127fa476123adc0e12344f22120d0f3e11d316a811cfb3ee11bef23910f75cf310e836ae10e7060f10b7f35f1050cf87102d92940ffd77280ff995ac0ff8c1b20fec53740f944e600f6004aa0f5ad0bb0f34d85c0ec84efc0e06ac340dcbec5d0daa57250d9fcfca0d69f8b30d634f9d0d4096dc0d314a0d0cf334f70cd582ae0cd142340c51f0e90c5044100c33e2950c2204c6
  | 7, 2 => 0x2182218f21811b9d2175bda5214a7dcd21491ba6214186472115402d210bfbbe20df946220bfad6f20b16fa020ae55402095c482208cfc25205b4efb20525893204a2fe5203fc949202c095d20173dd71fe85b001fd4b6831f5c86281f384a711ea4bd111db97ebd1d2d173c1caf01861c8014c21c7804b91c5b2ca51c355ec21c1b4f211c026d8f1be289bb1b93884a1b8667f21b69c1021b489b7b1b1bdf051afe09451af41d9e1aa030a61a8ed1bd1a82b8fc19edad7f19cc054c19823467196f8b13195637951931313f1919ad6d190d62d618fa9369188bb06218780cfb181305c31803ba1f179f56e01775642817732fe517662aca16ac241d168d29e0
  | 7, 3 => 0x2b8dda0b2b2ee6b12b0f830c2b03ffa72b00915b2aee3edf2a838c252a6230c029ed2e4429c92c4f29b9032429aa2f7d2931c029292c36b028fb3b4428e7344628da5ab328c82b4228a03c07289e16f428727a44283e12892829122c27f77326278b7ca527848d532773b8db277030e4272a958826dda5a626cf67d32699e792268b58172686edaf2647d3f2263606932616ccf42604191425f32dae25c8bcd825c807b925b09a1425a9658c259602d1258993a225771f2b24a7126b24226c1b23e7ab3f23bd7fd623ba3a99236221852351a01d231a64bb22f80cc922e324e622e2f89f22b8d0112271615e225358f3222e29c8222cbc9921f97daf21b89a86
  | 7, 4 => 0x38ed7a2d3892a318380742e137ed4d1737ea3569377e35a037364ba437235dc336e9b4de36b585e236b3e9813652973f3649fda235c41b683539ee0d34f5a8ff34d5f65034b1ebf2346607f833c7430733b070ed33a14aa8336bcf1032607e9c325fc7243233e70f3224facd31fa49f931df1fd531bf4deb31b11721318162f630fdb59830ea050630d7469130be63352f996bda2f96fda92f3605002f30353c2eecde952ea2529b2e44bd4a2e30869a2e2d98992df55b692dd1e7c02dc2b55f2d9ef2452d94e5da2d7306ce2d72c6fd2d62ead42d3c4e342d3aff422d36a8552d0d3d162cf1b2a32cbc75032cb24ee02c76e7bc2c46766c2c1e15492bcb5856
  | 7, 5 => 0x4a386e6c49b1e552491384b748dad2384842a79c479b849847518ffe474f6aeb46250cd245d98c7f45cebaee45805f4b45639814453a4809452fd3f843f26a5243c02be1438657244345d1d14343825842ac8541425cbab84251943e41a98f12413e9ec7412677a840cce3ab407d670a404c2fed404a0ada3fbaa9753fa042613f8ec7693f85770b3f61959f3f3928bc3f341a963f1454433f0ca2f23eb9fe2e3e9e3d9f3e9706b43e7ea2cb3d53b7463d536e2e3d3953f53c7613233c3132a73bec50183bdfaa3d3b8dcaae3b6b59533b6018463b4f2ebc3af99c2c3adc471f3a15bdcf3a1361173a12801f39e2f530398ac868393070e13927368d390a1faa
  | 7, 6 => 0x57105f87570331b856f8a74456b3e7e056832d61566cd3d75648d1e255e79f9b5566d9d95506e36754ff0d665482070e5463fdb5545d04a75448d1755432c2115422d80d5400ab9953f4d42853da855c53d1c8c253ba1c8253877f185342b96e5339be9452c77985529eb81252936dfc5283bea75209393551bceae6512a4ed8511fbe8b50ffbcde50a69b45506bb8a350216f3b4fc893494f9b58fd4f29e0d14f24f7484f10b6a24ee23f8a4ea8df604e7779904e663a524df529104dd2f6ac4d993b704d029df44d00fea84cdeec904cd089404c940c4e4c81ea364bdef4fd4bdc2bbb4bda97b44b94d3bc4b38e61c4af7ca634ad8304c4acc86bd4a77870c
  | 7, 7 => 0x62d1bbfe62ccf2c46285beb262369c91621408ad61d4a40061b8fef3618665d9615a61ae612fa23b612176f4610e0eaf603d677f6039df88602730d06007830b5f739b2f5ec9c80b5e7a48b85e3ef37e5e2af37d5e240f755e0842b65e0501665ddd122b5dd98a345dab64d65d8e65c25d81b6995d1f2cc75d0b8ef85cbea7345c8581a55c75eba05c4483305c19f3645c1131475bf9ce315beaa7ec5bd7019d5bd404c65bbae5095bb5aa935ba40c035b72c7095b2e106e5abed7735a705b715a08ae9e59ed6ff6597b1e44595d7527595a8fb559489bb9591952a05913de8959091d72582ec0965821f3d6580f9c8b580087c357fc45db5788482b57836091
  | 7, 8 => 0x726aa55e722e46e571c97196719899b97163b7697145a06f70abd6ca708c04e07075e59c705096567047e4446fdf32616fb786d66e295eb96e1c139a6df22b9e6de78ef06d83f4d96d835fa16ce793366cd6c8606c543ca86c4f90426c0e6cfc6bf34f786bc734426b2975c86b1de3326aeacc3e6ac2dd036ac05b686a9dabb86a7398016938c57868c9207468c12fd06877ac1868631a7e68493ead682b5ec467ced44f679e922067887f66678286006770f194670e1cb866e2dce066dbb40166c92d0466c2d3ca66ad9f4066a45ad166991e53669225b26602c52a65a07173659b510065392d3d6507beae6469dafc6432002463e0daa363686534630a18df
  | 7, 9 => 0x8706894b868ac88b867a87588653a9c88615c61d85e2936e85caad4c851dd61e84f1a8d884b54a5f8422344c83bdb7d783b60a8a83b2da7b835fada382ef84a7823aeeab81c2e35d817809508168d1ec8141899c80b062338071f94b7fabc36e7fa386e27f7b54437f19fcc57f1933517f16c98d7ea358697e7520ea7d475ee27ce0a9cc7caee35a7c8e66227c7c8b577c5e952b7b3c6fc47b205a2c7ad04227799058d57897571878860f8277e95b65776d562d7679e2cb764d160f7603029975fda0f17567283f751f57d874dd188574c24d2f7497e3b5744c28c0743ee0ce73fad5ba73ae49c27378819a73760925731551ac72fb49e772f8aabc728f054a
  | 7, 10 => 0x99890587991a769d98df513a98abe1eb985fd898983e43a2981dae72981c1dba97a19848979ac72f97826af99757991a97457b0a970770f096dbb838969f2afe96908a209675137a960ed42695d53d9c9330eba192addc80928f37499254013c92184db791c827d0919a97cf91748ace916f65b491607a00915e5491913e8f9f9110daea90bc028e90b5c04f8ff34ee78fe80ac78fc4254d8f89be728f0d1f5a8eec82708e4e612b8de4625f8daef67f8d4c72af8d2d98b38c7627a28c492e8e8c3f7de58b4205528b05909f8af0edc38ac96ee18abe93008aa2b39f8a87e8498a6c67b38a5ac23f8a222c1b89a81592898c180c897430fa8959ec9e87b909da
  | 7, 11 => 0xaafa63baaa91324faa5056b2aa023a0fa9c70475a964a337a9430d46a93de178a927b0daa7d8b92da7b400a6a6b39975a6971700a637c91aa5577d20a5131d6fa4f402a5a454e127a44f2b4aa3d75291a32630bfa3120dc9a30fcab5a2d4b0bba2d128c4a294f7bea22520e9a117e473a113d58ea0c97d86a00a0aa49feabf7b9fd30f079fd19a899fc25e919fb676039f73db939f0c4dd99ee8402f9ed43a009ed032089eb04ee49e5b78069e57715f9e522e459e103f359df6a5c29d4c36309d1cd3b69d1992669d16f8909d0baa739c9b90cb9c7ff3d09c7455d99c5450049c0532ea9be130f59b92527f9aff38ec9a9ff5899a3a2cdd99eba47299d39a8b
  | 7, 12 => 0xc952a32ec811f812c7dde41ec6db6c58c639282cc608ab1ac57678aac56630fac53386e3c491dd22c47b72c3c44606acc3d0f86dc34e16adc21e179cc1894602c047c27ec03691f8c01cf1c7bfa849dfbf4c849dbdab94d2bd816734bd0f724abc9c0c5fbc8a20beb9b383c1b951b987b9113bbdb9042b79b88be143b845b87ab7abe818b730c5cfb71603e4b5d99231b57b861fb574d8fab55bb435b5582c3eb5179399b50ca888b3e0c6e7b3a760c3b2df2d80b20a6775b1a6cc0fb134eff2b0b64245aff6caa9afba7b93af2f3b9caedcd46badf88a58ade8777fadc0bf04adadf1bbada54cd5ad673362ad3c9579acf5c393ac701123aba17a17ab22fdfc
  | 7, 13 => 0xe0d06929e0c3e70de0183b01df6a9961dedfcd84deb647f1de8a0d08de635fcdde096a95dd7ff49bdc71d6f2dc2766a9dc185a64dbb49797db8828b0db640746db3a502fdade628fdacbd15ada357379da17b84ad94f34f3d8b3a6c1d8211faad7a57b10d786c149d74b9fccd58069dad5221d85d4f9c91cd4550fcad2f411f7d2a1eb78d26e8c3ad168923cd0dc7e4fd020475cd008803ecffd2faecff1ac60cfa4cb5dcf8f7048cf0bc8fdce9ae0cdce85770ace70edc0cdf784aecdf549fdcd3d5fe9cd277a05ccc3877fcc9ce5a2cc669e25cbc6fe9bcb84bd7ecb82671bcb4fd79bcb03894cca522ce2ca1b98ddc9f1aed5c9bb3a42c9b7449fc99c7949
  | 7, 14 => 0xffdf9f6aff4bb2c3fe6a0aaffb48ea22f905cab7f8e643b8f8a2bf48f8936417f7cbc771f7c4f1aef4cad83af4959a9af323f456f2a5904bf2a4ccdef2426102f23eb278f1e5d68df0cc7cd8f0bb5d0feffe0a6fefc08131ef55f99cee5ea42fee5c41c7ee23b6ebee0f2c2aee08eb95ed145c1aecc76811ec1a55b1eb502601ea2c7e8aea010cc7e9d2a346e95de944e8d49d57e8b96856e8975068e85565ece8327a9ee776c717e7014dfae67826b1e6264571e3d08cb2e3ce679fe3a3e955e243d4c0e2388e04e2269ec9e20e9720e1db59c8e1d7d1d1
  | 8, 0 => 0x100673930f5b4b4d0f5790440f3fa5900f3ad1d20f2555520f0eb80d0e1ba54d0e0815b50d82bce40d1f0d050ca67d530c96cc030c8c6ab90c7be21b0c773f860c5d09e50c0d30c80bfe0a830abeb7b10ab35a530aa809520a7b81a90a6e173a0a4627ff0a2c15650a1983df09de22d10958a757092d7b59091c8009089092cb085d45d5074f5184072f7f9a06f8520306eb5efe069910f8068a02260681adb405dedabf05133d1404d9263804c06354048b09aa03c5ab7203adfa4203976f44030b9f2e02b2e7c002b1e7b602364b0c0207384501dbcf08018e46f8012c9525011ae94c00e490f200e34df100ddf2a3009a68d5006724390028e6e6000825aa
  | 8, 1 => 0x2a709c152a03bd0c29cf964b29c14690298a64c9294880552946da27292cd5a028f77bf628d33cda28c7ba932770017726bb18582629e4ba254a64ef252c39f925050bbd245271392406283b23d66c0122e2f89f22cbe4a52272cfa32227758f21f21be521462e59212b6303209f67772073dbac20413c611f6c42e51ee09f861e4a28f41e4504de1dedaf2f1d12c60c1cf51ab41cb620801c4f9d401c21cf931bfa5e071b5837d81aea0a4d1ab270b81a0a904719056fde18d249fc182316f117e236e61795e897165c0719164f3e281472a59a1398ef5013741cbf13172ba712afea60127e0843121250461203cd3d12034bf411aa665d11984aaf1134d98b
  | 8, 2 => 0x4210a9cf41f729fd416d3a76416b83fa40fbaa5140656172404f1c0b3f96d4a93f2f8ff33ef803273e95daab3db6d5af3d4653de3d421e443cc3a4413bef7fd43bec44403b7a38d33a9b4ae03a93fdb63a3de66b39b5888337db8c59378e462f37839df3375cae673674907336650291357b37053577b4ba35758c3a351f28e73517af4534b61b21346eef69346df122342fa7293415ef49340a2dc333fa8a6f33af252d330faf923271372f32624d2e321af59831cf51d531cd2cc2316461b030290db42efb36e42ee480802ecb0af82e8161812e5ad0f42d9c2f0a2d4e2c012c6412602c3f58a52c07c3d52b7606152b745f432b6276682b57d14a2adb030f
  | 8, 3 => 0x650d0185642c250c63e0daa3638c7ff962e4a824623d59bb61cbcfb861ba2ea661aab76f5faa0f485f42f66a5f0070025ecd2f0b5ec4e5225e76f40d5d9313835d7a95f95c99a7b05c2fe5c95c09abb45b642e405b0107145843cc1457fb0ff15709eed656d70d6f551bf51d53af9a6d52c74340529774c25288adbf528778155214412e51e8ca485193eedc5184b1505169f3c25146eedb4fb656414f47666b4f3dc68f4f23b3f54d54562f4d1f0d0a4d0926484beff0934b8bd0864ad6c4c94a558d764982a83a4974c04748729a87484a46c94824f9f1479eb2bf477d573b4729fcca4719203d460f7327455186bb44cc331244a1f912440aae1c43007ac4
  | 8, 4 => 0x848e733984515c6282bdd06b82912c5380f8674380761e008033a9f3800163fe7fd0a08c7fc58d287e439ce07e1a41d17cd1c3137c35fc257b0410d47aa961167a915ed17a74076c7a73dcc57a71e2597a4a86af79eed83c79d6d6de79925e6379478440789c2ad67703944876c6f065769239d87680845375835276757c98e975799391755088bc741e585273f2d57473f1f2d1731551ac723112c271219ea5700d6a296ff842d26fe334a96fdeeb236e6019a66e1c139a6def1a866deb298d6ddf9bf86db8b9526c53776b6c0355d96990f25068f2e2c1687be4eb686b79bd67c3833567887f66670c27f966ef426166c3c216668492776673a3f365b7cff0
  | 8, 5 => 0xac905a35aaa5def9a8836763a87d0737a854886da787170ba7325707a6ca2c42a6c36e48a641cd3da637c91aa4c972f6a443ceb6a4219285a3bc95ada2bcd0bba1f93924a09966279f8dc5079f7083209eb0b8559ea809f79ddc40279c2db84899ef25fd99eba47299e605dd98cdf0cd988a940b9856c76d971d1063971576b3961097e39535e3b2943c37c092b76c1d92586433924c0e44919acc22916cbbed904481bd8f0d1f5a8ebcff4e8e2a5d028d2ca4e58d217f1f8c11d1b58bf9ac1f8bf8ef468af699a08af104c3891d8b738900296988895147887d9a7e8870e3ea87eccaff878f7c00878bfb77869920c38679d8ee863e8dca85096e7584c7ef06
  | 8, 6 => 0xe3693597e2699555e052c65fdffc3c88dd4e61d9dc6d9039dba8f6f6da3e4308d8a178c2d85ec19bd76b586dd744e4e4d6324223d56e1b5dd4555e61d3261dd9d1f2a976d14d2c02d0a04b2cd08ef8b3cfeaf2a6cee4c0d7ce21b05acd75390eccf611f9ccaea0ebcb0bf4d2caea6e3dcaada87dc88e04d1c7b2b977c6fce2b0c6961c3bc665ab70c5d12534c5abd254c57678aac520b378c401c7bcc3de79fcc3951c46c32161ebc28895cfc1c961a3bf932072bf6ba5fcbc493651bbe65413bb314856ba193071b9b6b765b9a9397fb94a71c2b8d96746b873dd03b6b9fdb8b5f3d32ab38388a0b2f97e81b1979858b07cfb78ae42d19aacf5c393acd12ef0
  | 8, 7 => 0xff1600c5fe2600bafcfd74c7fc481500fbd7cab9fb7f6cb6fa3b72c5f7e6f7f4f4e5aef1f4abbd70f4985f28f28e22a6f110d2ecf0ed0e96f02010b5efced22eefac982cefa22a00ef463ff4eda38237ec628b55ec49cb77eb629153e9ece1f0e9c11186e8083267e7b46f4be7919837e646e807e5ca1755e4f1973be4491768e3c899ba
  | 9, 0 => 0xfbb07c3ff98822dee0183b01d292fa8ecd087d4bc56e85b2be137c31b398956eb2f317faa11191f49222e77085e9baae7b9511f56aa6156163e0daa35e7a48b85c4f4d0e5c19f364586cdc5d4328eb013f2081f13dd5d1c1343d60ba2efa422725b09a1415d5932113753dcd
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x7511810455401850dd204c84007511810455401321d4604c9400804c9610c84002311c36481400850dd204c840075118104554014809d30484400850dd204c8400850dd204c8400480dd204c8400461d410455401850dd204c8400470c8604c94002805d651014013805d65101401000c8460c93013211c36481400480dd204c8400851c93048c4003805d651014018504146055401480dd204c84003805d65101401321d4364814002805d651014018509d304844003805d65101401480dd204c8400
  | 6, 0 => 0x154542000009c165143000010c6510d301000944609530000000000000020000000000002000dd204c830000041360553010005d651013010018c4511530100084064943000011c604c9300000001500e200000002600e201000c16108c30000098204c43000018845115300001d46050530100000430c4200000d4460d5301000d4460d53010018c451153010001d350c430000000000000030011463115301001944310d300000944609530000000164122000008446081300001944310d300001cc605053010005d65101301
  | 6, 1 => 0x5d6510130100094460953010018c45115300001d4104553010009c1640e30000000234c820100000000000000011c3648130000118350d5301001d4605053010000026055200001cd204c8300001944210930000194421093010000000000000000dd204c83000018c4511530100000048552000011c154543000018445115300000810588430000000204552000005d6510130100108631093010011810455301001884310d301001cc6050530100084250813000009810455301001944210930000084621013010011463115300
  | 6, 2 => 0x18c451153000018c311013010019442109301001c860505301000842040e30000000460812000005d65101301001d410455301000810688430000000650c920100000000000000011c3648130000000000000010000000000001001d43648130000084605083000010865109301001d4364813000009463095301000c46310130100188451153000011810455301000c8604c9300000c4048c13000000021081200000002105520000098104553010009446095300001d436481300001d436481300001d460505301000d4460d5300
  | 6, 3 => 0xd4460d530000041460553010018c451153000005d65101301000c4068c1300001c86050530100000310552000019442109301000dd204c8300001d436481300000004248420100094630953010010920484300000c5310c13000000046055200001d410455301001d420484300001c8615013010009d30484300000981045530100000650c42000010c6510d300000c46310130100084204c830000118104553010011c264c1300001d4604c9300000d4460d5301001c8605053010018c45115301000dd204c83000010465105300
  | 6, 4 => 0x11810455301000dd204c83000011c36481300000c9610c8300001d4605053010011c15454300001d4104553010009446095300001d4615013010011c36481300001d4364813000000015416200000dc1640a300001d460505301000c8460c93010018445115300001d4605053010010865109300000c8650c9301
  | 7, 0 => 0x6548420000000000000040000000000004000000640a20100000310c5201000002040a20000000000000000000045041201000001651420100000605082010000000000000000004049520100000460952010000000000001000002050d200000000580e20000000605082000000002841201000000000000100000048c1200000006210d200000000000000000000064942000000002915201000001640e2000000000000001000003048c2000000000000000000001640a200000001545420100000211012010000002812201
  | 7, 1 => 0x210952010000060504201000006050c20000000065142010000000000001000000000000300000604c82000000000000001000004310d20000000631152010000036481200000000000a1000000036055200000000180e2010000000000000000001640a2000000000000004000000000000000000350d5200000006050c200000001640e20000000411052010000060505201000000000000000000064d42000000000000001000006111520000000421092010000000000004000003041220000000049092000000021085201
  | 7, 2 => 0x2500a200000003110920100000048c420100000310c520000000000000040000026055200000003040a2000000000016101000000180e20100000204c8200000006510920100000048162000000060505201000000188120000000018412010000000000004000003110120100000000000040000065101201000004600e20100000000000040000062101201000000000000400000604c8200000000280e201000006110d20000000000000040000001816200000000640e201000000480a2000000060484201
  | 7, 3 => 0x6510d201000000480620000000048162010000063115200000006048420000000405092010000004901201000002040e200000000384120100000350c42000000062115200000003604120100000460d5200000002508420000000000551000000000000004000000684120100000451152000000000084100000000001610000000604842000000042109200000003104120100000028c4200000000000000000000604c9200000003040a20000000350c4200000000640e20100000000000000000003816200000006500a201
  | 7, 4 => 0x480e200000003608120000000650c12000000065109200000000480620000000260062000000000000004000001640e2010000060484200000002041620000000018852000000061115201000003640a201000004210920100000604c420100000650c120000000000000000000065101201000000000000400000048c120000000028162000000000000004000000640e20100000000000000000026006201000003048c2000000045416201000004500a20100000068c420100000610c82000000046055201000000180a201
  | 7, 5 => 0x460952010000000000000000006050c20100000610c920100000000d4101000000480e20000000165142010000031101201000001640e201000004050520100000360552010000045115201000000000000400000029152000000003885200000006210520000000630952010000000084100000000000000000000610c120000000304c42000000000000004000006110d201000000288420000000250c1200000006210d201000002110920100000350d520000000311052010000000000004000001640a2010000025095201
  | 7, 6 => 0x3240620000000068c12000000025084201000006111520000000000000010000045115201000003041620000000620d52000000006412200000000000000100000310c520000000610d520100000028c42010000063501201000000190d20100000069012010000000000003000000000000000000260062000000000000000000003600620000000068c4200000006510920100000000000010000000006100000000580e201000006510920100000460552000000010495201000000000a1010000004816200000000180a201
  | 7, 7 => 0x3648420000000018552010000002816201000000000000400000038c420000000064122000000065041201000000390d20100000610c8201000000290120100000048812000000000084101000004310d200000000000000300000624162000000004806201000006150120100000058c420000000038c4200000000180e2000000001895200000000000000000000620d520000000310c120000000460d52000000025016200000000280e20100000610d52010000060484201000006210120100000000000000000000000004
  | 7, 8 => 0x100000038552010000025084200000000480a2000000041105201000002605520000000350d520100000000121000000000000000000000480e2010000000000004000006510d200000000389520000000324c8200000000640a2010000000000000000006048420000000310552000000006884200000003051520000000154542010000000000001000004501620100000260552000000000000001000006108d2000000016514200000000000000100000310c5200000002340e20000000304842000000010455201
  | 7, 9 => 0x4881200000001640e2010000020485200000006309520000000105042010000001816201000000388420000000000000040000000000000000000180e20100000000000040000045416200000004511520100000364812000000000000004000006041620000000038842000000002895201000000480e2010000004881200000001050920100000048412010000062115200000000000000100000324c820100000631092000000000000004000000000a10000000210c52000000002884201000000000a1000000000000004
  | 7, 10 => 0x5901201000003104120100000451152000000010505201000000000000000000304c42000000004885200000000000000400000064542010000021085200000006041620100000000000000000006412200000000381620100000460952000000000000004000000640a201000006050520100000038d52000000001881200000001640e20100000058c4201000000480a201000001640a2010000046095200000000000000000000460d5201000006210120100000650812000000000000000000006540e2000000015454200
  | 7, 11 => 0x6148120000000048c4200000000490d201000001640a2010000002841201000001640e20100000048c42000000001812200000000480a2010000020495200000004605520000000000000040000006412200000000000000000000000000040000032481200000000000000100000000000010000000000004000000290120100000204c4200000000180e200000002604120100000360062000000000000004000002040e20000000350c4200000003604120100000204c420000000018812000000000006100000003108c200
  | 7, 12 => 0x1000001641220000000464842010000000000001000006311520100000604c8200000000485520100000000000010000006884200000000000000100000204842000000001812200000000000000300000210d52010000006881200000006311520000000604c4200000003508420000000421092010000004895200000006510d20000000064d420000000204842000000000000004000006110d2010000000114100000000688120000000604c4200000003241220000000310c520100000204c82000000005895201
  | 7, 13 => 0x620d5200000006504120100000631092000000001915201000006210d20000000610c8201000000290120100000048842000000001812201000004640e2010000025095200000001640a2000000003812200000000000000100000000841010000000000004000006210d20000000610c12000000000000000000002605520100000304c420000000000000040000000000001000001640e20000000204d52000000025084201000002509520000000000c8101000004511520100000028c42010000002905201000003640a200
  | 7, 14 => 0x154542000000000000001000004605520100000000000000000000000004000000590920100000048162010000000000001000003110d200000006041620000000350d5201000000000000400000000000040000061081200000004608120000000068c12000000001881200000006050520100000360552000000000000004000006041620000000000000040000006841201000006309520000000059012010000060484200000000180a200000003110920000000324c820100000000c41000000000000001000006110d200
  | 7, 15 => 0x2855200000000000000000000001081010000061095200000006108c2000000036481200000000000000400000460c120000000464c1200000000000000000000604162000000004806200000000380a20000000610d52000000061115201000003048420000000000000010000000000004000000000000000000028842010000045115200000000640e20100000104162010000002816200000000280e20000000610d5200000002600620100000610812000000000000004000004608120000000068c42010000000000004
  | 7, 16 => 0x100000064d420000000324c82000000000000000000006508120000000411052000000036006200000000000000400000058c42010000000000004000000000e10100000059052010000000000001000006050c20100000610c92010000000000001000000480e200000000000000400000165142010000031101201000002500620000000460d520100000411052000000000000004000006508120000000654c120000000018c120000000105042010000000000004000000000000000000065142010000060416201
  | 7, 17 => 0x68842000000026055200000001640e20000000000000040000010455201000001640a20000000058c52000000002816201000000641220000000000000040000001816200000000380a2010000030455200000004310d20000000000000010000000000004000000181620000000654c4201000000000000400000654122010000000000000000002500e2000000045006201000000590120100000604c4200000000000000400000324c820000000064542010000030416200000003040e20000000620d52000000000000000
  | 7, 18 => 0x40000000016100000000480a200000000000000100000460c9201000000000000000000049152010000036006201000001640e20000000154162000000006412200000002040a20000000028d5201000000180a200000000000000400000038162000000026012200000000191520000000650c920100000028c8200000000284120100000064942000000065501201000006210d20100000000000040000006514201000000000000400000058c420000000000121000000015454201000000000000000000450c1200
  | 7, 19 => 0x611092000000063115200000000000000000000430c4200000003604120100000038c42010000042109200000003104120100000068842010000026055201000000000000000000610952000000000006100000001640a20100000018c120000000350c12000000000000004000003048c2000000060505201000000640a20100000310c5200000004310d20100000264c1200000000588420000000604162000000062101201000006544120100000650c120000000000000010000001901201000000488120000000620d5201
  | 7, 20 => 0x290d2000000045012201000000290120100000604c8200000000651420100000204c82000000060416201000000001610100000000000000000065109200000006110920100000204162000000002909200000002605520000000028c420100000048c4200000000181620000000000000000000025012200000004605520100000324c8200000003048c20000000058c820000000104162010000000000000000000000000400000039012010000000000000000000189520100000048c120000000604c420100000304c4200
  | 7, 21 => 0x60504201000006210d200000000000000400000028842010000025084201000006050c2000000001901201000004511520100000028c420100000610c8200000000000e1010000000000004000000000000400000000541000000000000001000000000000400000611152000000026006200000006441620100000068c420000000360062000000046055200000000000000400000048162000000003884201000006510d2000000000016100000006110d20100000048c4200000000000000000000000000010000000000004
  | 7, 22 => 0x3040a20000000650122000000000000003000004608120000000350d520100000000000010000000000000000003041620000000048c4201000000000000400000310952000000000000004000006041620000000350d5200000003050d20000000610c92000000001841201000000180a200000001651420000000028162010000065041201000000000000400000324c4200000000000e10000000610c820100000029012010000065101201000000480620100000068842010000000000000000000000e1000000004915200
  | 7, 23 => 0x41105200000002109520000000460d5201000001050420100000620d520100000154542000000000000001000006110d20000000650c1200000001651420100000604c42010000000000004000000190520100000000000000000015501201000000000000400000000000000000000000004000006510d2010000002884201000000000000400000059092000000004901201000000280e20000000610d5200000000000000100000350c420000000310552010000065006200000000390920100000000000010000000000004
  | 7, 24 => 0x18552000000000000004000000001210100000604c420100000038c52000000006412200000000280e20100000610d5201000000180e200000006510120100000000000010000000000000000000181620000000069012010000040416201000002605520100000064542010000000000004000003040e200000001040a20100000000000040000004895201000000640a20100000324c8200000000641220000000000000010000031016201000000000000000000000121010000000000004000006210d2010000001901201
  | 7, 25 => 0x40000065101201000006110d200000003641220000000310c5200000006050420100000000161000000001816201000000001610100000048c4200000000388420000000000c4100000001045520100000000c4100000001640a201000000484120100000324c820100000000000000000000000004000000010510000000610c92000000000108100000004110520100000000000000000000012100000000490120100000000000040000046055201000006540e2010000000000000000000000000000000038c4200
  | 7, 26 => 0x610c8200000000480620000000455012010000010416201000001545420100000604c820000000204c420000000000000040000004901201000001640e201000006150120100000451152000000010455201000000000000000000064d4200000000281620000000204c5200000000188120000000454c4201000006041620100000460812000000006901201000006311520000000048c42010000004905201000000000000300000000000040000023484200000004609520000000018c82000000001841201
  | 7, 27 => 0x64122000000000000000000000000000100000000000040000000000004000006510120100000069012010000000000000000006311520100000610c1200000000481620000000204842000000004855200000006309520100000611152000000000000000000000688120000000604c42000000000054100000000000000400000350d520000000364812000000063115201000006210d2010000046055200000006510d200000000481620000000065142010000060416201000000000000000000000121010000000000000
  | 7, 28 => 0x105152010000065412200000001545420000000048c820000000611152010000010412201000004644120100000324c8201000001541620100000454c42000000046055201000004110520100000048162010000005895200000000000000400000611152010000006412200000000640a2010000000104100000003241620000000068412010000045101201000000000000400000310162000000001816200000003040e20000000610c920000000450c420100000019092000000016514200000000280e20100000610d5201
  | 7, 29 => 0x16100000001045520100000651052000000000000000000000000000400000604162010000000000000000000008d1010000006412200000006041620000000610c920100000165142010000000000001000000641220000000460552000000000000004000000000000400000018162010000036481200000000190120100000604162000000004806200
  | 8, 0 => 0x841010000000000000000000000a10100000000551000000000006100000000000e100000000000a1000000000041101000000000000400000000d5100000000000000100000000061000000000006100000000010d100000000008110000000000c110000000000c810000000000d5100000000010110100000000000010000000012101000000000e10000000000c11000000000104100000000001210100000000000000000000000000000000000610000000000811000000000101101000000010c1000000000000004
  | 8, 1 => 0x1210100000000c510100000000c4100000000000000100000000000000000000000004000000000e10000000000411010000000000004000000000610000000000c8100000000000e100000000010910000000000851000000000016101000000001610000000000851010000000000001000000001210100000000c810000000000121000000000084101000000000e1000000000016100000000000e100000000008510000000000c410000000000841010000000055100000000010410100000001011010000000000001
  | 8, 2 => 0x1011010000000081100000000000000400000000c4100000000001610100000000841000000000016100000000010110100000000d41000000000000004000000000000000000000c410000000000c4101000000000a101000000000e100000000001610000000000c41010000000000001000000000000400000000841000000000114100000000011510000000000161010000000006100000000010c10100000000951000000000114100000000000000400000000c9101000000000a10000000000000040000000016101
  | 8, 3 => 0x121000000000094100000000010c101000000000e1000000000000000000000008410000000000000040000000012100000000001210000000000d4101000000000610100000000161000000000115101000000000a100000000001210000000000c91000000000095101000000008110000000000061000000000000001000000000610000000000c910000000000000000000000081100000000008110000000000000000000000041101000000000a1010000000114101000000008510000000000121000000000041101
  | 8, 4 => 0x1210000000000000040000000006100000000008410100000000c4100000000000e101000000001610000000000d5100000000000a10100000000c110000000001011010000000115100000000000e10000000000c41000000000000000000000000a101000000000000400000001091000000000105100000000001610100000000d4101000000000610100000000551010000000000004000000009410000000000c110000000000c810100000000c910000000000841000000000054101000000001210000000000d5100
  | 8, 5 => 0x10910100000001041000000000081100000000010510100000000061010000000084100000000000e1000000000104100000000010c10100000000000000000000000004000000010d1010000000000001000000000a10000000000411010000000016100000000004110100000000000040000000041101000000000610000000000121000000000000000000000000a10000000000000010000000012100000000000000000000000000000000000016101000000000a10000000000c110000000000000000000000016100
  | 8, 6 => 0x16101000000000e101000000010110100000000951010000000000004000000000e10000000000c8100000000000a101000000000e100000000008510000000000c4101000000000a101000000000000400000000551000000000006100000000010c1000000000081100000000000610000000000161010000000012100000000010110100000000c51000000000012101000000000a101000000001610100000000061010000000055100000000000000400000000c9100000000000e10100000000c41010000000000004
  | 8, 7 => 0x16101000000005410000000000000000000000000004000000001610100000000c810100000000541000000000101101000000008510100000000c4100000000010410100000000121000000000084101000000010d1000000000055101000000000000000000000c4101000000010c10000000000c41000000000006101000000000610000000000d4101000000000e1010000000081100000000011410000000001011010000000016100000000000e100000000001210100000000c410100000000061010000000095101
  | 8, 8 => 0x610100000000411010000000012101000000010910000000000c1100000000001210000000000c4101000000000e1010000000041101000000001210000000000000040000000000000000000000610100000000000010000000012100000000010510100000000061010000000084101000000011510100000000c8101000000011410100000000811000000000000000000000000000400000000c9100000000000e101000000000a10000000000551000000000041101000000000610000000000000000000000000004
  | 8, 9 => 0x10410000000000000000000000000001000000000a101000000000e101000000001210100000000411010000000000000000000001210000000000121000000000055101000000000000000000000161000000000000001000000000610000000000c4100000000001610100000000c41000000000000004000000000000000000000c9101000000000e10000000001141010000000105100000000000a1010000000016101000000010510000000000c41000000000000001000000010d10000000000000000000000000004
  | 8, 10 => 0x1141010000000084100000000010d101000000000a10100000000d510000000000121010000000081100000000000a1000000000016100000000001610100000000c81010000000085101000000004110100000001081000000000094100000000000e10100000001051010000000055101000000001210000000000c510000000000c410000000000061010000000016100000000000000400000000000040000000115100000000000000100000000d5101000000010910100000000061010000000000004000000010c101
  | 8, 11 => 0x610000000000000040000000101101000000001610100000000161000000000000004000000001610000000000c9101000000005410000000000541000000000000000000000000610000000000c41010000000006101000000000e1010000000115100000000000610100000000d41010000000104100000000001210000000000c410100000000000010000000054101000000000000100000000c4100000000000e100000000001210100000000000040000000006101000000001610100000000951010000000104101
  | 8, 12 => 0x12101000000000000400000000161000000000016100000000000a100000000000e10000000000000010000000104101000000000610000000000000010000000016100000000000000100000000c410000000000000040000000006100000000010c100000000005510000000000121010000000094100000000005410100000000000010000000000004000000000e101000000000610000000001051010000000109101000000008110000000000c4100000000000000100000000121010000000000004
  | 8, 13 => 0x84101000000000e10100000000121000000000016101000000000000100000000c41000000000114101000000000610000000000000000000000000001000000000610100000001051010000000101101000000001210100000000c8101000000009410000000000c410100000000c41000000000000004000000005510100000000c810000000000121010000000006101000000001610000000000000000000000000004000000011410000000000000040000000016100000000001210100000000000010000000041101
  | 8, 14 => 0x10000000115101000000000610100000000121010000000016100000000011510100000000121000000000115101000000004110100000000000040000000012101000000000000000000000c410000000000121000000000000004000000010110100000001011010000000016101000000000000400000000c9101000000001210000000000c41010000000105100000000000610000000001011010000000115100000000000610100000000061000000000054101000000001610000000000c410100000000c4101
  | 8, 15 => 0x4
  | 9, 0 => 0x100000000000010000000000001000000000000000000000000010000000000001000000000000000000000000010000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000001000000000000000000000000010000000000001000000000000100000000000000000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 1 => checkCutEntry dom_125 roots_125 9 s ws hint
  | 2 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 3 => checkCutEntry dom_121 roots_121 6 s ws hint
  | 4 => checkCutEntry dom_123 roots_123 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_127 == dom_127) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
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
private theorem z5_80 : ∀ i, 80 ≤ i → i < 82 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 80 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 82 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80)))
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
private theorem z6_368 : ∀ i, 368 ≤ i → i < 369 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 368 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 369 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176)))) (range_split (range_split (range_split z6_192 (range_split z6_208 z6_224)) (range_split z6_240 (range_split z6_256 z6_272))) (range_split (range_split z6_288 (range_split z6_304 z6_320)) (range_split z6_336 (range_split z6_352 z6_368)))))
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
private theorem z7_992 : ∀ i, 992 ≤ i → i < 1005 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 992 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1005 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split (range_split z7_112 z7_128) (range_split z7_144 z7_160)) (range_split (range_split z7_176 z7_192) (range_split z7_208 z7_224)))) (range_split (range_split (range_split (range_split z7_240 z7_256) (range_split z7_272 z7_288)) (range_split (range_split z7_304 z7_320) (range_split z7_336 z7_352))) (range_split (range_split (range_split z7_368 z7_384) (range_split z7_400 z7_416)) (range_split (range_split z7_432 z7_448) (range_split z7_464 z7_480))))) (range_split (range_split (range_split (range_split (range_split z7_496 z7_512) (range_split z7_528 z7_544)) (range_split (range_split z7_560 z7_576) (range_split z7_592 z7_608))) (range_split (range_split (range_split z7_624 z7_640) (range_split z7_656 z7_672)) (range_split (range_split z7_688 z7_704) (range_split z7_720 z7_736)))) (range_split (range_split (range_split (range_split z7_752 z7_768) (range_split z7_784 z7_800)) (range_split (range_split z7_816 z7_832) (range_split z7_848 z7_864))) (range_split (range_split (range_split z7_880 z7_896) (range_split z7_912 z7_928)) (range_split (range_split z7_944 z7_960) (range_split z7_976 z7_992))))))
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
private theorem z8_400 : ∀ i, 400 ≤ i → i < 406 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 400 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 406 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)))) (range_split (range_split (range_split z8_208 (range_split z8_224 z8_240)) (range_split z8_256 (range_split z8_272 z8_288))) (range_split (range_split z8_304 (range_split z8_320 z8_336)) (range_split (range_split z8_352 z8_368) (range_split z8_384 z8_400)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 26 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 10 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 26 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 7 → Bool) : Bool := (340282362878445265194259142317780762624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [6, 5]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [4, 10]⟩, ⟨.and, [3, 11]⟩, ⟨.or, [4, 3]⟩, ⟨.or, [13, 1]⟩, ⟨.and, [6, 14]⟩, ⟨.and, [5, 15]⟩, ⟨.or, [12, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_105044__k11_aux

theorem PEqualNP.Outside.V_meta_105044__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282362878445265194259142317780762624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282362878445265194259142317780762624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_105044__k11_aux.upper, PEqualNP.Outside.V_meta_105044__k11_aux.lower⟩
