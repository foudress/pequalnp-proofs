import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_112494__k11_aux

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

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfff0fff000000000f000000000000000fff0fff000000000f000000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffafff000000000f000000000000000fffafff000000000f000000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfff0fff0cc000000f000000000000000fff0fff0cc000000f000000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffafff0cc880000f000000000000000fffafff0cc880000f000000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_124
def pairsG : List (Nat × Nat) := [(28, 60), (36, 100), (40, 104), (44, 60), (44, 108), (52, 60), (52, 116), (56, 60), (56, 120), (68, 100), (72, 104), (76, 108), (84, 116), (88, 120), (92, 124), (96, 100), (96, 104), (112, 116), (112, 120)]
def r1sG : List Nat := [28, 36, 40, 44, 44, 52, 52, 56, 56, 68, 72, 76, 84, 88, 92, 96, 96, 112, 112]
def r2sG : List Nat := [60, 100, 104, 60, 108, 60, 116, 60, 120, 100, 104, 108, 116, 120, 124, 100, 104, 116, 120]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [123369584093284, 123335157245032]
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
  | 0, 0 => 0x781fece3c21b6742d3dffe00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7ffffce3d35b6f56d7dfff56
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_124 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_124 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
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

namespace S_125
def pairsG : List (Nat × Nat) := [(28, 60), (29, 61), (36, 100), (37, 101), (40, 104), (41, 105), (44, 60), (44, 108), (45, 61), (45, 109), (49, 113), (52, 60), (52, 116), (53, 61), (53, 117), (56, 60), (56, 120), (57, 61), (57, 121), (68, 100), (69, 101), (72, 104), (73, 105), (76, 108), (77, 109), (81, 113), (84, 116), (85, 117), (88, 120), (89, 121), (92, 124), (93, 125), (96, 100), (96, 104), (97, 101), (97, 105), (97, 113), (112, 113), (112, 116), (112, 120)]
def r1sG : List Nat := [28, 29, 36, 37, 40, 41, 44, 44, 45, 45, 49, 52, 52, 53, 53, 56, 56, 57, 57, 68, 69, 72, 73, 76, 77, 81, 84, 85, 88, 89, 92, 93, 96, 96, 97, 97, 97, 112, 112, 112]
def r2sG : List Nat := [60, 61, 100, 101, 104, 105, 60, 108, 61, 109, 113, 60, 116, 61, 117, 60, 120, 61, 121, 100, 101, 104, 105, 108, 109, 113, 116, 117, 120, 121, 124, 125, 100, 104, 101, 105, 113, 113, 116, 120]
def mpG : Nat := 0xffffffffff
def pool6G : List Nat := [62901430281276, 106881020093553, 123335241197924, 106846798036072]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 5 => 3
  | 6 => 8
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xc529f8c43aa2d0fc29cb4fe7
  | 6, 0 => 0xd61221bdce189fc0ab927ca773bf584e6423bffa5765dfc420e0c8c413568186
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc000000000000cccc0000000000022222222222222222222222222222222cccccccc0000000000000000000000033333333000000003333333300000000cc00cc00cc00cc00cc00cc00cc00cc032320000323200003232000032320000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c33333333333333330000000000000000
  | 0, 1 => 0xcccc0000cccc0000cccc0000cccc00000003333333300000000333333330000000000000000cccccccccccccccc3030303030303030303030303030303cc88cc88cc88cc88cc88cc88cc88cc8b0303030000000003030303000000000cccc0000cccc0000cccc0000cccc00033003300000000003300330000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x981655731655432105
  | 6, 0, 0 => 0x4316f069316e06d4931664936c064731606493165649b3106493a606
  | 7, 0, 0 => 0x4931606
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
  | 0, 0 => 0xe00007fc001cab56672aff00000000ff0007fffc00f1e783f300ee067c0300cd987bcffffff80000
  | 0, 1 => 0x1f01f803fc00fff80003000007ffffff326784301cfbf7e7fb0000007bcce0fe07fc0300000783f0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf0fe07fd433cab56672afffffd56bcffffffffff8af1e7abf370ee06fd4345cd9afbcffffffd56bc
  | 0, 1 => 0xf01f802bc0000000000000002a943ba32650430befbf7effb45cd9afbcff0fe07fd438af1e7abf3
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 40 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 40 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 16 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 16 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 16 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 16 then wireAt i else 0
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
  | 6 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xf476c5d5c3e03a50aed23dd25c549113328aca9e
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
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

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 8 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 0 = true)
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
def pairsG : List (Nat × Nat) := [(26, 90), (28, 60), (30, 62), (30, 94), (36, 100), (38, 102), (40, 104), (42, 106), (44, 60), (44, 108), (46, 62), (46, 110), (52, 60), (52, 116), (54, 62), (54, 118), (56, 60), (56, 120), (58, 62), (58, 122), (68, 100), (70, 102), (72, 104), (74, 90), (74, 106), (76, 108), (78, 94), (78, 110), (82, 90), (84, 116), (86, 94), (86, 118), (88, 90), (88, 120), (92, 94), (92, 124), (96, 100), (96, 104), (98, 102), (98, 106), (112, 116), (112, 120), (114, 118), (114, 122)]
def r1sG : List Nat := [26, 28, 30, 30, 36, 38, 40, 42, 44, 44, 46, 46, 52, 52, 54, 54, 56, 56, 58, 58, 68, 70, 72, 74, 74, 76, 78, 78, 82, 84, 86, 86, 88, 88, 92, 92, 96, 96, 98, 98, 112, 112, 114, 114]
def r2sG : List Nat := [90, 60, 62, 94, 100, 102, 104, 106, 60, 108, 62, 110, 60, 116, 62, 118, 60, 120, 62, 122, 100, 102, 104, 90, 106, 108, 94, 110, 90, 116, 94, 118, 90, 120, 94, 124, 100, 104, 102, 106, 116, 120, 118, 122]
def mpG : Nat := 0xfffffffffff
def pool6G : List Nat := [125577230837860, 50707698443324, 85959984692328, 125542803989608, 64005522089020, 85891531696218, 123335258036836, 101404687088744, 125543441524836, 64004918109244, 63902442873916, 125680781780072, 101353952797756, 123343847843940, 83752371502180]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 4 => 7
  | 5 => 72
  | 6 => 157
  | 7 => 43
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xbd7af26bb29b1196a597a02b3412bf0b1fd9755f0611141b014369d7
  | 5, 0 => 0xe669e27ae567e784e4501ae2e206e492e199d510e11e374cdd4a9178dc18a124d966710fd804597fd5d083e3d38ba83fd0d5dd9ed07b0a58cd8a36ffca71dd8cc956e166c8a275f5bd6a4836bcc615efbc3a107bb9e14567b06a0fb3ae8a4d26a5158ca69a0a996f994c6e8f99128c70964f54f08c61d06a88bc72397eb6862d7c3e75436ede34e36ab0c30969adc0c36475378d638c565462f994895edc3e9e5b3cdecd59587bb9585027a350b4580b4caf8ab34864316f47afc5fe47371ba94712d6f83db8c5e63d8f64e13c7b0e5f3bea17e92abbe8f724361e9e21043b08187070890f6e5c8e0a5cef3c08e18ee408a71ec307c9c2420732898c062208d4
  | 5, 1 => 0xffa93624fe50f5cdfd03cc84fc4ea5c0f65c6782f286ca3defd1510aeba37300
  | 6, 0 => 0x6be170976b69b9de6a12ba946806fd8b6720197166e4770a6554d61063b46ff862e181015ef32e045e2e1a3a5de930955ce13a79576f6dfb557adc5154c670e05204903b4b190a204900c2cb47d0e34d46c0ecab3e29456d3b9c9efb3ae8338a39a791d538ed4b9737c11af0371963db365b989035b0a3a6321fc6b130d29d682f2285752f0393302eee3eef2e0a49ff2d59dd0c2cc3c1982c8154962863fb7d24ddc68924d1f13f233de51b20b6c2f51f376cbd1e7f40b41d3b26851756431315f839c6154a00fa140f06f6135a9b8510cc2e1b10878fbf0bd32a630b71a2b90a90a29f0a772ffe0882b91707c9c2420794ed70055a1b150474f4880114de3f
  | 6, 1 => 0xd277d193cf097fc5cdd96a53cb5bca6fc9dcc0d1c48b6717c3d6fba6c3a3c821c18a6513c0e5ddb8becd9765bd6a906fb9965a73b861dd18b815a493b8114d91b7ad71a7b6213bcdb1501e89b07a5041affe837baefcf9f6ae5a0ed7ade52d54adb1ba19ac59e2bfabe7c392ab24a5cda5fb77a3a419e321a1ad70199fe2d8ea9cefd9f09cb0224b995690ca9658ed0c9560e00d950589cf941b81309406effe93a27af19222c27190e8d0e18d5c9d228bcd310f8a55ecd6899b31f888e6c68788bc72398894dcf88870eb7688224fa48792b5568329b9df82f1f1bd8091dd527cb03c9e79fb41ab7829dace77c76deb721a0e6b71ceef96718be26f711a8425
  | 6, 2 => 0xfdfd1678fb022fcefaa842a3f8bc6304f77ddcf3f77c9c79f1baf8f2f14685faf142b664f04aa965ef1d8f74ee7f9c81edcb3110ed920626e6d7f8b1e68bc02ce630d416e4501ae2e42f692ee399ed5fe30d897be2591e0ae20582fbdf64ab5bdcd5ddacd7dcbb9cd6936ff5d53f521ed2f2f7e6
  | 7, 0 => 0xffa47019fb022fceef1d8f74dd5a9d66d37497c9ce630649ce5d6c26caad8994c9dcc0d1c4b9451aafb03a38ade52d54a95904f9a6db6515a2731a4e9f0900429eb586be9ea5623e9629d1cc91edaff88ed503768a8e202883f0f7ea7d93125077c76deb743552236b3ea21163fab46e635d6ed1557adc5154c670e04900c2cb45cf79b544996c48407e18383b20f4e134e3af23313480692cdfff6127880699183a16db17d70c3014e06d24
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa0000aaaa0000aaaa0000aaaa000154015400000000015401540000000002828282828282828282828282828282855555555440044000000000000000000aa000000aa000000aa000000aa00000155415540000000014141414000000002222222222222222222222222222222255555555555555550000000000000000
  | 0, 1 => 0xaa00aa0088000000aa00aa008800000155540001111000015554000000000002a802a80220022002a802a800000000055555555000000000000000000000000a0a0a0a000000000a0a0a0a00000000155540000000000015554000000000002a802a802a802a802a802a802a802a8055555555444400000000000000000000
  | 0, 2 => 0xaaaa2222aaaa0000aaaa2222aaab55555555540154000000000000000002aaaaaaaa2222222000000000000000000000000111111115555555555555555aa00aa0088008800aa00aa008800880155555555100110015555555510011002aaaaaaa800000002aaaaaaa8000000055550000440000005555000044000000
  | 0, 3 => 0xaaaaaaaa00000000aaaaaaaa14141414141414141414141414141416a800000220000002a80000022000000555555554444000055555555444400008888000088880000aaaa0000aaaa0001515000011110000151500001111000000000000000000002aaaaaaaaaaaaaaad5550000444400005555000044440000
  | 0, 4 => 0xa0a0a0a0a0a0a0a0000000000000000000015554000155540001555400015556828282820202020282828282020202055555555555500000000000000000000a0a0a0a0a0a0a0a0a0a00000a0a0000111100001111000011110000111100002800280028002800280028002800280055505550555055500000000000000000
  | 0, 5 => 0xaa00aa00aa00aa00aa000000aa0000011111111111111110000000000000000282828282828282828002800280028005544000044440000554400004444000000aa00aa00aa00aa00aa00aa00aa00ab55555554000000015401540000000002a802a802a802a80000000000000000055005500550055005000500050005000
  | 0, 6 => 0xaaaaaaaa00000000aaaa00000000000155540001555400000000000000000002a802a802a8000002a8000002a80000055550000555500005555000000000000880000008800000088000000880000011001100110011001100110011001100002a802a88aa88aa802a802a88aa88aad5505550555055505050505050505050
  | 0, 7 => 0xaaaa0000aaaa0000a0a00000a0a000015555555511111111555555551111111282828282aaaaaaaa82828282aaaaaaa91111111111111111111111111111111aaaaaaaaaaaaaaaaaaaaaaaa0000000154015401540154015401540000000002aaaaaaaa22222222aaaaaaa8000000055505550000000005550555000000000
  | 0, 8 => 0x22222222000000002222222355100001551000015510000155100002aa800002aa800002aa800002aa8000055555555555555555555000055550000aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa111115555111155551111555511115556aaa802aaaaa802aaaaa802aaaaa802a80000000444444440000000044444444
  | 0, 9 => 0xaaaaaa00aaaaaa00aaaaaa00aaaaab414141414140000141414141414000002828282aaaaaaaa82828282aaaaaaaa91111111111111110000000000000000aaaaaaaaaaaaaaaaaa00aa00aa00aa0155115511111111115511551111111112aaaa222222222222aaaa2222222222244444444444444445555555555555555
  | 0, 10 => 0xaaaaaaaaaaaa0000aaaa0000aaaa000000015400000154000001540000015400888800008888000088880000888800055555555505050505555555550505050aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a141400001414000014140000141400002aaaaa802aaaaa802aaaaa802aaaaa8050505050505050505050505000000000
  | 0, 11 => 0xa0a0a0a000000000a0a0a0a0000000151500001515000015150000151500002aaaaaaaaaaa80002aaaaaaaaaaa800055005500550000005500550055000000aaaaaaaaaa00aa00aaaaaaaaaa00aa0155540001540000015554000154000002aaaaaaa80000000282828280000000054545454444444445454545444444444
  | 0, 12 => 0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a955115511551155115511551155115512aaaaaaaa2222222222222222222222211001100110011001100110011001100a0a0a0a0a000a000a0a0a0a0a000a00111551155115511551155115511551156aaa80002aaa80002a8000002a80000055555555555555555050505050505050
  | 0, 13 => 0x2aaaaaaaaaaaaaaaa22222222222222255554444555544445555444455554444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe3c58041c2428c40e3428c40e245884142428840e18284406080804
  | 5, 0, 0 => 0x443890a2140110e24f155004499d0a01401c14242805006488726154011362428050044c0916014011126858050064898121540111214b805001c305025940110e4c29550050887121540110e4c280500483860a01401120242805
  | 5, 0, 1 => 0x456090a0140110e155955001c9853e01400754140a950044c130a0140110ea00a7500444854c554019226c48550044c094a01400a12140a4500444a34401401c0e24580500443a102814011260c28050044393160140181214f805
  | 5, 0, 2 => 0x444830a5540110e245955004449d0a0140110e4cf00500457854401488316040296004418502814007122c62e5001818b020143860a0462960044c093c0148830a046296220c2a200a580110eb40a9500443890a5540110e4d2805
  | 5, 0, 3 => 0x447090a014011302429550044c090a0140112615300500dc48502d9401112682805120c581003180116a140805004438d0a014034121408c5220c2b300a580070c2d90050044385620140110e3c280500441b00201401130155805
  | 5, 0, 4 => 0x443894a554007741408c500e43890a3140380614080500443890a1140071208080500dc485440140071214f955
  | 6, 0, 0 => 0x443890a04ab000e2429f80018011120c2bc00c00887122de00600f83890a7c030022242bf02018011682428100c008890a89300600f88981214030022241813c0180110e25e8100c000110e4c280500648871215e3000e2429f00b980110e242802ac01d87121408c6
  | 6, 0, 1 => 0x648870a055b0022245814c01801188242a200c01f110e4c280600443890b1c03000e2409e3e0180118c2428100c008c512140806001db890a0403007c443894a01801922242814cc008c412140b6600443c342040300221c4858401801182140ab00c008870a895806
  | 6, 0, 2 => 0x242814c7c0300221c48501318019221c48502c0088796140a9600443ca1214030023243890a01801106140ab00c0088716055806004438926140300221c4b23c018048221c48500c008c112140806001c485787c0300221cc090a0180110ee828100c01c910e242806
  | 6, 0, 3 => 0x120c910e242b000e25e813e0180110e1592b00c00887134008060044485033c0300221c4ce02018019221c48544c00e110e24280600f888712780300221c4819a018011121592600c0038502acf80600445090a880300221c49e00b98011120c28100c00887122c0806
  | 6, 0, 4 => 0x8871214aa80221c2ab00b980110e25e1e00c01f1112153006221c48544014b80a81c48b02018011860c28100c0088712140a4600444854c017300220c28100a58011a62690100c003890a04f80600468830a040300222418544018011302428100c00887122d1006
  | 6, 0, 5 => 0x44389b01403000e2458100318011121692200c003890c2c0806004448316040300221c98502018007121511f00c01f110e1558060046b890a0403002224281ac0180110e242d500c00887128c080600443894a0403110e2428118a5c019222418502c00c910e245816
  | 6, 0, 6 => 0x1c48b027c0300ba2848502018011120c2b300c00887b814080600443813cac03007c443890a55805b0e1828100c01f110e242806004448578980300221c2a8020180190e242813ec44389160402970046d090a040300222409e4c0180110e2428140c003890b640806
  | 6, 0, 7 => 0xe2428b02006380221c4e0029d88870c1408052e443830a0402970044389027803002224185640180110e245b200c008871206f80600443890a3173000e25505020180110e2580100c00889bc140806004438578ac0300120c2813e0180110c0c28100c00c910e242b26
  | 6, 0, 8 => 0x1dc090a0403000e242b23e0180110e182b200c008871288f006000089812140280221c485c80180110e2568100c00889061402e600443891601730032f8887121580110e2718100c00887136058060044385c4ac030032443890ab980110a055a600c00889c2140806
  | 6, 0, 9 => 0xc910e2409e6004438502ac0300221c48502598011121612600c009110e24280600443890b940300221c485c40180110ebc28100c1c4860a0400c722241850200638022242814c01803e222418500c01f110e245806
  | 7, 0, 0 => 0x23103890a040391a21c4850201c011120c28100c00887122c0806006488712140b11a61c4850201c887139c28100e443890a0530077c443890a0403bb221c4850201c0110e242a200c443890a055807221c485420403910f984850201c887138028100e0088712140806
  | 7, 0, 1 => 0xf8887121403110e243050201c887120c28100e00887121402e6221e5890a0403910e2428100d9ed910e2428100f5088712140807221c5090a040391d01c4850201c887121458100e0088712159006221c48502013b800e242813e018887862428100e443890a040297
  | 7, 0, 2 => 0x110e242813c01c0110e140ab00c008890a053006ba443890a040380221c48578018887121690100e443890ba40807221c485027c0380221c4813c018c910e2428100e443890a0400c7
  | 8, 0, 0 => 0x88712140806
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xf0ff00ff00f000000f0fc000cee30ff3eff00d80000000f000f000f0000000ff30cc0ddacccadffffff00000
  | 0, 1 => 0xf0fcdf00d00ff0000000d8f0fc0ff0000000000000000ff30f00000ff00000f0fcf0fcfff0d0000000
  | 0, 2 => 0xff2ff00ff2fff0fc00000ff0dda0000000f225fffff0000d8f0fcdff00d8ffffdff0000ffff0f00000ff00d
  | 0, 3 => 0xffff0000fff311cf00c1000000f000dff0d00ffffdc00d00ff00fc00d00cf00d000000ffffff00d00ff00d
  | 0, 4 => 0xcee3000000f00ff00ff0000cc20ff3cffff000000000cee30f00ec00d00cc00d00c0e000f0e00feff00000
  | 0, 5 => 0xf0fcf000fcc0dda0000000cee300f0ec00d00fc00dff0f030f030ff0000f0fc000f0fc0000000f0fc00f0e
  | 0, 6 => 0xff0000ff000f0ff000000000f000f000ff0ff00ff000000000c000d0000d8c0c8dffff270f03200feff0ff3e
  | 0, 7 => 0xf0ff000f00eff0ddaffffd00ffff0ff3f33f22533352ffffffffff000f0fcf0fc0ff0ddaffff0000000ffff0
  | 0, 8 => 0xf22500002c0fd00fc00f00fe00ff00fffffffff00f00fefffffffcf0dffccffdffff03ff03f000dda0000d
  | 0, 9 => 0xff0fff0fff000ce000ff3efffffff00cf33f22500000fffffff0fcfcc0ddafcfedfc0ddaffcadcc0ddafffff
  | 0, 10 => 0xffff00ff00f0000fc00fc030f20033002ffcee3ffffef0ffe3fff3f00ce000f00ef0fffcfffcf00cee30ff30
  | 0, 11 => 0xff0000f00c0c0cf00cf00fffff00fffff00f000f0fcffff0fcffffff0f000ff00fff00000ff30cc0ddacffbd
  | 0, 12 => 0xcccffbcffbfccfdfefcfefff0ddacccad00f0243034200c0e00ff3eff0fdbcfcbdf0ff00f000fffffff0ff3e
  | 0, 13 => 0xffffffcccadfcffdaffcaf
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf0ff48ff50faaa0b4f5fc655cee35ff3effffffaaaf9a0f548f550fffaab7ffff6cc5ddacccadffffffaaaf9
  | 0, 1 => 0xaaf5fcf5fcff0ff48ff50faaf5fcf5fcfffaab7aaaf0558aa35ff36f0aa00ff506aaf5fcf5fcfffffffaaaf9
  | 0, 2 => 0xf00b700af0ffffffaaaf9ffffffaaaf900000055506aaf5fcf5fcffffffffffffffaab7ffff6f0ff48ff50f
  | 0, 3 => 0x554800009aa311ca00c1a0f548f550ffffffffffffc05d48dd50fd0df48df50f00000055506f0ff48ff50f
  | 0, 4 => 0x55cee30aa380f00b700af055cee35ff3effffffaaaf955cee35ff3ec05d48cc40d00c4e055f0effffffaaaf9
  | 0, 5 => 0xaaf5fcf5fcfcc5dda888a955cee35ff3ee0fd48fd50f550a030a030ffaab7ffff6aaf5fca0ac9aaf5fcf5fcf
  | 0, 6 => 0xffaab7ffff6f0ff48aa009aaf5fcf5fcff0ff48ff50f805548c440d8855d8c4c8d550a030a030fffffffffff
  | 0, 7 => 0xf0ff48ff50ffffffffffff55dfeb5ff3f33a22533352fffffffffffaaf5fcf5fcffffffffffffffaab7ffff6
  | 0, 8 => 0xe0fd48fd50ff0ff48ff50fffffffffffffffffffffffcf5dffccefdf5ff4bff53f00554800009
  | 0, 9 => 0x5f0ab70aaf055cee35ff3eaa755ca00c933a22522250fffffffffffeefdfefdfeffcffdaffdafcc5ddadddaf
  | 0, 10 => 0xfffffffffff0a00b400ac030a20033102ffeef7ffffef5ffebfff3f50ce405f50efafffcfffcf55cee35ff3e
  | 0, 11 => 0xaa2014a00c0d0df48df50ffffffffffffaaf5fcf5fcfffffffffffff0ff48ff50fffaab7ffff6dddffbdffbf
  | 0, 12 => 0xdddffbdffbfeefdfefdfefffffffeeefd22a0243134255cee35ff3edd5fdbcecbdf0ff48ff50ffffffffffff
  | 0, 13 => 0xffffffeeefdfcffdaffdaf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 44 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 44 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 106 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 106 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 106 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 106 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 9 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 27
  | 7 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xe6641d04e0379701d3864eabd37497c9cbfa0de6b2630033aacef0f0a2731a4e97485f958eac80a883f0f7ea7cc3d59978a8109f74da41bc70b5af5c672c3e1659c88df7556cd20e4b8d86624541cdfd427ffe9d313480692c0bc92f28dd5a3c1c041e2e14e06d2411d0d488
  | 7, 0 => 0xbe7047f660b05f565f4485972faee1db2ebb9d35112cbf77
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | 7, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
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

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 7 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 0 = true)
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
private theorem z5_64 : ∀ i, 64 ≤ i → i < 72 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 64 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 72 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64)))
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
private theorem z6_144 : ∀ i, 144 ≤ i → i < 157 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 144 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 157 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 43 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 11 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 43 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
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
def pairsG : List (Nat × Nat) := [(19, 83), (23, 87), (26, 90), (27, 91), (28, 60), (29, 61), (30, 62), (30, 94), (31, 63), (31, 95), (36, 100), (37, 101), (38, 102), (39, 103), (40, 104), (41, 105), (42, 106), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (49, 113), (51, 115), (52, 60), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 60), (56, 120), (57, 61), (57, 121), (58, 62), (58, 122), (59, 63), (59, 123), (67, 83), (68, 100), (69, 101), (70, 102), (71, 87), (71, 103), (72, 104), (73, 105), (74, 90), (74, 106), (75, 91), (75, 107), (76, 108), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (81, 83), (81, 113), (82, 83), (82, 90), (84, 116), (85, 87), (85, 117), (86, 87), (86, 94), (86, 118), (88, 90), (88, 120), (89, 91), (89, 121), (92, 94), (92, 124), (93, 95), (93, 125), (96, 100), (96, 104), (97, 101), (97, 105), (97, 113), (98, 102), (98, 106), (99, 103), (99, 107), (99, 115), (112, 113), (112, 116), (112, 120), (114, 115), (114, 118), (114, 122)]
def r1sG : List Nat := [19, 23, 26, 27, 28, 29, 30, 30, 31, 31, 36, 37, 38, 39, 40, 41, 42, 43, 44, 44, 45, 45, 46, 46, 47, 47, 49, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 58, 58, 59, 59, 67, 68, 69, 70, 71, 71, 72, 73, 74, 74, 75, 75, 76, 77, 78, 78, 79, 79, 81, 81, 82, 82, 84, 85, 85, 86, 86, 86, 88, 88, 89, 89, 92, 92, 93, 93, 96, 96, 97, 97, 97, 98, 98, 99, 99, 99, 112, 112, 112, 114, 114, 114]
def r2sG : List Nat := [83, 87, 90, 91, 60, 61, 62, 94, 63, 95, 100, 101, 102, 103, 104, 105, 106, 107, 60, 108, 61, 109, 62, 110, 63, 111, 113, 115, 60, 116, 61, 117, 62, 118, 63, 119, 60, 120, 61, 121, 62, 122, 63, 123, 83, 100, 101, 102, 87, 103, 104, 105, 90, 106, 91, 107, 108, 109, 94, 110, 95, 111, 83, 113, 83, 90, 116, 87, 117, 87, 94, 118, 90, 120, 91, 121, 94, 124, 95, 125, 100, 104, 101, 105, 113, 102, 106, 103, 107, 115, 113, 116, 120, 115, 118, 122]
def mpG : Nat := 0xffffffffffffffffffffffff
def pool6G : List Nat := [65109077025852, 125745205830769, 86995355067482, 106846828254056, 109054509923429, 94898968815706, 63970910491452, 94692072176730, 109252413974641, 65109328684092, 106846895368804, 109088666838129, 78302075042916, 51811521816636, 62867103961916, 60676671367228, 125542820828008, 58674072408932, 109054441317481, 109054508427365, 87063807868004, 102508510002280]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 8
  | 5 => 77
  | 6 => 672
  | 7 => 1718
  | 8 => 775
  | 9 => 41
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe3b1371cd2e9e85ec8d2c9ea935374a5587c9cf44b813f9530d5dace08a31791
  | 5, 0 => 0xcfdbb5c8cf6b5c5bce9c645fcc7da1c9ca6b7783c8832635c74a1592c5e20657c2cd26d5bcc9388cbc380c2bbb0a9103b5602355aa183fb8a9d00804a44869d8a0dc640fa01b70019f9a883b9f8730f393eff7a58f4216088ed3397d88cbf2d7881e0e727e7ac74a7b8fa95b7aaf67117777a4bb77133a447682d56371817ad96c94da266b4cbbe8679b53e2675de011671fc2116330e63a63081b88623f757d59ec7c2457b2ab8b57056dde56d405245240ccca4c039e0f49d15fff419525de3b3c4f5133992c362ce9115a2943c78d27c27b722777205018e126a117ed46db16f65aee13c6f5e50d8656810a4613c6090a689c09038cc10819d7e306219b65
  | 5, 1 => 0xfda641d5f92295f2f6c4a4fbf474b455f21239a9eed3052eee886adaec00cc8ee8217587e55b9c65e3ad6597dcda7142dc66b9ba
  | 6, 0 => 0x14dc72eb148f918214820ea514200e8813c6f5e513b8a18013441217133958aa12f62ab6126795491250de421159b33e0f16fb550ed235900ec930df0db140450d9759d90cfae7540cd928c50cc7b08c0c082b380b2d35510aefbcca0a2f024c0a17cc2209ef1fed09d210e409a901a90984466e093da9620934003f0930784808eadcec0854200d08390eba07b98ee207b7a76207b1956e079f4f0a077d03bc071899bb06bf438a05cdd97705512a370528687205070668047c4d100453b61d044918fd03da5f810378e1ea0370393602fbb91a02f249fa02eeb2c2029db8830271b7040238194b020a774901ed1e3301c6b55201b1e652003fdc580000b916
  | 6, 1 => 0x2daa1bae2d51d2d42d4f83d52c9877b02c21d6a92b9a516d2b905f872b6cbf772b3cc78f2af82e322aa27b402a1157ed2924d8fd286b88f127e55436275b250e26f323172659907f260a110524f7cd0324e8d3fa24b9454f246d2b62242c65f023b85a5f23a67d19230883a722ec18c7226f807c224697322213b44f21fe232b21b7d722201d65b81ff755851f34ac341f22d1361e26332d1e197e5a1d7f29fc1d49efe21d07eda61cf960a11ca083951c3a51101b4ecf681b210be31adf22aa1ad65ae31ab99d9c1ab5e34c1a90d5fc1a07855a18cb16eb180a07a117f6bf5a17da146b17b5d1bc178ce203177a8a2e17710bee1590e6de15237db614e66f9f
  | 6, 2 => 0x4a722e714a219f0049cc231d492690f44870c5b94831c19c457b5a81450d039244f2c08544b7f95d448a8265444745bb442f1a90442b1c4744169499441104c842e3ecf7424d169e42018a0f41e7783441c4a7ca4177c4fd415d665b414fcab94149f178406e0c954024b60b3fe456d93eed76ce3e5fa2873e04ca943db60d003b9539c23b3c4f513afaed733ad2209d3acf61a8397f219439792a8f38cdd3ed387966e7386e5ce637fb2b2d37e1ea7f37683feb371564993701c371366fd6a2363b28ef34c369a2338eaeb53360f5da32f361f0326c268231e1b69f30c5ec0b309fc98a2f842f0e2f7f58c82ee0cd182ec1460c2e8208a72e81aaa12dcfa2bb
  | 6, 3 => 0x5f984d605e4ee0b65e39f0555e0e2c595d3febd55d3d6f455cc451b75c93bafc5c3d334c5bf797f05bbe0abb5bb514955b07cba45abc03275aac0a0e5a5471f15a48785559cbfe8e598458575960bc74594311d45912f1fe591270ca585d18a558567fc857dbbcbd57a1d9da579a9c4c578fa2d056f7f6d656f6aaae56dad1cd56859cee54f59ecb54ac372e549fb7ee53f0a15a52c8d8cd528681255258a317522f309251c6c4db515ad4dc5102612a50c0888d50b17fac4f4402d14f1f152f4f1d40b14e99625d4e8091b24e4b293b4dc2b6b64d70f50c4d6bf0684ce779a24c6d42fb4c62b9ec4c039e0f4c00e1904b4a93f54b3432584aaf59714a7f8702
  | 6, 4 => 0x7d1e12f17cbf80507caf134f7c89b9bb7c72662e7c6448ef7bea158a7bad63887af20f3a7aee6e397aa8287579ffde1b799e7c6677f58efe76c5156376b1baf075fc566f75f2642775a812e7757c3b80756cf263756927247513bdc074e069fd749e9eff747914a3739b446c734ba5337334d232727287a0720c491d71390a9b7126395e7009635a6f438bab6e9420496df4980b6ddf4f466ce433bb6c4b38086c0b924d6bc330e26b14755a6a999d0769d7c236692db5af68c8fd6d687d77146815294c67d056d067b615b966e77b8366b60cf1666193506656fdac657385ec64dd002d64666e42628b6c5f62757d32615b11f060a674fb6071fb435fd46b90
  | 6, 5 => 0x9150a607914cf72c9111859890edbfd490b7aa54908e88eb906f65dc8fd5198d8fb52d258fa26f768efcd9d08ee508bc8ec7f8698ec247828e310d2a8deacc298d303fb98d28d89a8d1ffd558d0170f18cf978fa8cdb9e198c8ddf9b8c8bdc988c1e10138befd71f8ae7ab308a7f65e5896d52aa890e09fe88c4b2de88b31ca38862de58883fb0c1883b21f487e71d438781bb3b8746529c86864464867256fd8666e3e185380cea8512e74785031fc383b7813a83ac848e8344ba6b82af8f3c827a9ea5822bfeee81ce0110812efffb81002d488086f014802186e17fd71a307f54d1e87f3341337e5740ad7e2ecd737e23e54c7e0761b57dee6e757d42ef56
  | 6, 6 => 0xaa8f98d7aa71bbf9a9f3d39ba9e78cd1a979e408a8f9dddaa8f82a4ba8301ef9a7c84c4fa7c84907a7129246a6f99325a6efb87ba698713aa67ddac3a4fe3e48a40b0b15a3e46ebaa3897502a2b7faeca2aace9ba229fbb5a213c672a1dd87d2a1951a42a186f455a169a27da139aed59fa72c189f6f74f09e46439d9dbc14759d588c439cc9fa609cba7fe69bd52b089b9fee829b8d004d9b689c559b5261589ace1ac99a2001169a1949c699e20642996bdf4c99259f9c986da3de985dfd749819be9697c3320896f40c9696deb69795d6854294f4333894ece4cd945c85bd93b448ee93a5e6349316273792f111dd92b1bcc0928e005d923040cf9155df4d
  | 6, 7 => 0xbf5ada45bf446e33bf191d62bf0f03abbefcad10be181ba9bcdcf45fbc7ae68bbbdce0babbc57a8cbb25b36fbb21e450ba20fd34ba1a5619b9f032e9b992f616b96108cfb86250f7b820bb3ab81ee1f6b7f43b08b7c8712ab78348fcb7374389b6e264e9b6893e44b627d574b59d1613b4dbd828b4c2b68fb4637d48b4418bd9b422a4b6b3b32fffb37d4853b36cc8c7b2aae780b2446f33b21a17efb13c5df9b0d1d555b0c8b524b02528b5b00169feafe1f7beaee4ef53aed3d023aecc2e1baebf6d90aeb0c5f5ae921970ae1486a8ad91491ead74c293ad553359ad2de453ad12f219aca79440ac925c55abb2c4e8abac9838ab633accab268cfcaa96b999
  | 6, 8 => 0xdaaa02f4daa93945d9bae8a8d97f1201d97ab649d90587f8d88d9669d81fa24bd6ce17b9d6c43c3ed697596ed5bc4a40d4a4528ad488ae3dd44e6a0ad44a7643d26ab654d2365afdd222df38d1eb11ffd12d4ba0d11faaeccfcc3b54cfba5a89cf39dc2ecf2e1a74cec4ab29ce403198cde65654cce92022cca1938ccb78c11aca569680ca5190c1ca48a51cca291862c9fbf498c9ba8898c9a55bdac9439cb4c90b5745c842086bc7e0b6acc7ccd766c7841af8c753d97cc695555cc6418d36c61bab45c5cf0c20c57f42a4c5190421c4252ca6c3da21c2c2d88d33c245fc2cc1ee32ecc18e893ec1694ce1c11ed75ac0ec2816c0ec0a4abfeea174bf5f408a
  | 6, 9 => 0xf3626676f1740106f152fea1f0c9e57ff0bf6621f06f9e0ef02e48aceffbf4fcefc9a159ef405b9aef36d8aeeefef565eee1e60cee99bb51ee108b74ed6d057ced615191ed2604caec261583ec24a08cebe2419bebb8e2b1eb52e783eb09ded7ea83df59ea50486ee9c7925ee992a6afe8e34046e84ea288e7fe4f96e7ac0757e74f12ace704dad0e6e12b12e5c28fe9e59abb61e56cabe3e508611de4f6f84fe45b13c0e421a8b1e3b82ad7e34db345e2c973d0e20e3f73e0f7872de0e979afe0d5293be052c37ce00e4036e00ad348dfbabc05df58a7b5df4548b4dede667bded53c56ded1a7a1ddb93107dd41c24ddaef8aa4dade9f3bdadd3e9bdabcf390
  | 6, 10 => 0xff79c621ff4be813feb0d464fe437125fda3749dfd7e76fdfd58ce12fce63e12fc4067e8fbde38dbfbae7a01fb73d6aefb61c181fb06e923fa6cf229fa5f3564fa451e10f98bc7e3f8db8e0cf7b270bbf772cbfef7611caff6ce8927f6a424eef6827648f5e8d7e1f5d9b9cff5d78a13f5c4b5f0f5b9d8f6f56b979ff490ecd5
  | 7, 0 => 0x8fed2030891d3ec088fbe7d085d631f07dca6b807ce088007c39a7007b3f6a50770e1780752c6750706b2c407053bda0703f3cf06eb86ba06e6a5af06cb4f9006a7373d06702c4b064eee3f062261d505f64e7405eac9b805cd0c7905b0d54a059368410562d82e055d1652055bfb1b05566afd05356f3f053431580531292b052e909a04dea1bf04c8ed3704c274a2049e4094047e33be046ea5ac045ad592044817e304311bd203d1490503ac647f031d5df9031333420312814e03037fac02eeb2c202d6b59702c3a51a02bd11b1029be8b6027d3c0501db182601d9bbc601c0a2e701520e14011690d80108cdc200e3454100bd337000957acb0078e0bf
  | 7, 1 => 0x124f981e1220f8c41218da5a11c0834111afeca81198e55d11949130116fa2cd115b71501129b4bb110a1a1b10c2f5051092fa651090d4931075f95e105fae6e0fc21ad20fa231b70f951dac0f4dab8f0f00e9b30f00e8f20eb4685e0e977a600e657e930e150fb00dcbec5d0db67b450dac57240d8014360d69f8b30d22bdcc0cd142340ca2e5a90c5044100c49e7480c451f2e0bb16cc90ba10a2d0ba052fb0b802fe30b7537e00b6823d50b54e87e0b4e86960b4219b90b37ca880aef4fad0a8682730a70612a0a3854170a35e04f0a16031a0a15f3e70a03363809e8b8d709e815d909a901a909928d3a098f4acd0975d7d2092260c90918becb090b87f8
  | 7, 2 => 0x1e0eed781df8bd821db97ebd1d8ba0af1d2110ea1c71e4881c5e9a9f1c355ec21bf5e1041b5a390f1a8af6b41a82b8fc1a62c6ea1a5d32e519f6e38119f6988819e1f3a119c309c4198ad64219574436194dd8bf1931313f191619d019011df9188ddd57183573b71815c0da17c28e8f179f56e0177d8b2e175e0d31172ac12217219a4d171b46a81706bbbc170043fd16db87d516aed34e16a5f85a169a057a16672ff016311527162398e115e7beba15e1007b15c9631715a62dff158ea45c156c1f63153713f2152a4a5f14e9bf2214e18047146ac20b145c0fbc143cdd4213cca60e13870ab21354b8f512cf258212b0971f129659da1295148f126d0ba3
  | 7, 3 => 0x2773b8db277030e4275b250e274327e3273d4b99272a958827085b02268e3f46267858ab26668a43265d76572604191425fe02b425b64e9e25970400259602d1257f37082567ccd125615580255ab8c6254bd4192523cb9b251ff9a024fefc2624dc2bde24b2019624a7126b246cacb8245979bf23f4142323daaaca23d79136235017ea2346bf04233bb589231f235d231151c222fa8dcb22bcc22e22290fc921bc965e21b89a8621af3d442174f911214d3cad212f8dbd20c57e8d20b16fa020ae55402095c4822086e9f0206c5824204a2fe52014f6c6200418631fd9acda1f771d131f5c86281f0ebbb21e9a3b961e755ef11e6a217b1e22fe391e21ba52
  | 7, 4 => 0x2f3605002f1cdf502ee83a8a2ea7b6542ea2529b2e5b0b2a2e5488252e44bd4a2e3c7fa42dfeff862de1a7bd2db7e2a62d993d4d2d8fa4172d5edffc2d4018832d0bae422cd3970b2cc663a72c6000622c5fa0942c4f87552beec9102bc37ea62bbf38c12bb265cd2ba9d5592b895bc02b7008e12b57f9062b2f50872b2ee6b12b00135a2afcaf0c2ae907422adb17f52abb391d2a974a332a79db8b2a71b0ff2a6230c02a5c92ff2a3660b52a23f4e029ffda8d29e3487529a0a3a42979c183296ceded29118cb729018c1128e7344628c747de28b5ac2028b48a2f28b46a21289969d02877ab412867662428453d9727e4ecb627e36329279c0d67277d11c1
  | 7, 5 => 0x3a292a323a12801f39f0b0df39db5d6439c5acda39c4b5a9395d73d2391233eb390e57c4390150a338b37c9b38ad6ba83878e26b38620156386169bc383f061137e546ce377e35a0377d25ba37628943373dbb2137235dc3371bbcba36c2c6103686c1fc3660c11a361b784d35dc151935cc9a9f3547af68352a87163511e8b534fd8f9434f621a834ceb49e34b1ebf2347ab70e33dee01d33d4889233cd87bd33a88a1d33a2557d3315346132bdc416328181fc327dfa0532788886325fc724325f22e732385ea931db9e16318250eb313f2de730ed730b30ea050630c2003230c1874830b353c13084f21b300cc5472ffe65202fa77c282f996bda2f4f3ae7
  | 7, 6 => 0x4433111844284db5441b4f5a43ed5e4243c3903843b758b843a9c2254365acc6434e2aa44347cc6b4345535f42e5da0542d3fffa42d1484942b7951a428bfec1428aa71b427afdc541f812fb41dca50e41ba6c90413e9ec740d2088b40cb0ceb40af39184080d437406732c94062e765401d5ec2401abcaa4019330d3fe56ccf3f66c3a93f1870c53f0028873ea706233e8a9b433e7ea2cb3e453cd83dffb82a3dfa7dc13df1af803dda4faf3dbcd7213db60d003d6d90453d5acb853d53f6a53d42acdb3d3953f53d0b30453c763adf3c5936f63bc6ce883b4893b73b3bf7503b1979d33b0369a73af7f12a3ad32eb03a732c1d3a6cd1d93a6769953a64419f
  | 7, 7 => 0x4eff78564edfaee24edf82264e91e46c4e6ece624e55f4f74e13becf4e04f6154deb8f024dd0c4fe4da4a55e4d9b1f0e4d00fea84ca055284c83a5fa4c37c6724c30b8a94be803844bd606374bd466e34bbd02394b5bdbda4b1ddb444ad8304c4aaf59714a797b8f4a77870c4a6df7934a426bc84a202d1d49dd75b7498c6bec496e2537494dc8ea49489e2a491384b748ee065148a0f85a4891a869488fdcb7486d089348471d1647c2e0ae476700174745b749472ee203472c79c246e2998046cafe81466d6ad04640fdbc46250cd2461875a545d30e8d45d1dfad45be6a7d4598f8e745901eb445805f4b45553f88454df6fc452fd3f844fc48b044c5664a
  | 7, 8 => 0x597c07ed593190ac58999b14588f44ed587d3034585f81d557e3cfd957beda30578fa2d0577b60b0572a366256dad1cd56d22b9056cf2e8f56be6d8f56b52cfd56b5173b56b3e7e056996fef5690d60d567d76b85670a319566de42456522feb5644c5d0562077c355ef0f1855eca32755e5f96d55ca1a565596417f5584b287556ef3b35517ad0b54ff352254ee64a154c5c3a15497707f5476faa35462dc16545f48fe53fe502253e2c52953da855c53ba1c8253b74a9a539e26675372abb0532dee8452bede4352b0354c5282debb5258715f510e3f3a510595cf50d863835025c54b50216f3b5020610a50204d7e4fdc9dd44fbbe0534f9b58fd4f2475f6
  | 7, 9 => 0x62c5b000629bae85627a80196236c44d6227006461c4648d617c70066160324b61434150612176f46119dcfd60d4b51860cc931c6078bfb1606b45c5605336e9604142ab603392ad602f78d0602730d05fe5c8375fc99ec35f57bf115f4173ee5f094b695ee1b02f5ec75b615ea710565e7a70745e5e39bd5e240f755e21f32a5dbf7c615d81b6995d6411ef5d378f395d1647795cd78c065cbea7345c6f06355c4bc5da5c4483305beaa7ec5be9bf4c5be04d1b5b72c7095b7021465b2f385c5b07cba45abd9e155a9e3d925a9d9cf05a9addfb5a9269665a7d9c7c5a5679105a5319465a4cc1585a0910cb59ed4b4759c1f92e59b96e7759b0721d598ee9f9
  | 7, 10 => 0x6cf2899a6cec92016ce793366ccfc4c86cba44456cb568e46c5f0b096c38bf4e6c1996f76c11d7556bcc5de36bc734426b9178b06b828e3b6b7f01cc6b4f0bcc6b34f9f16b1610486b12ba756a8d8bfc6a5d6d8d6a2a681b6a11400c6a09992e69f047d169d17f0b69944ca76937a9b76931d89668f20d476884795d680bc57767f8662167ed2e82679f640c679e9220679d2e7c6791cdda67626fc167480a986714e3fa66efff2b66e9484066e916716688366a65f834e665a07173659612246546d6d46526cf0a64e4a61b64ce292c64c513706489d10e647c5dd1646f49c6641f414e6412c20e640f483563f6989a63e896a263d7187c630a18df62f2ad8e
  | 7, 11 => 0x7728c0cc7708dc6a76f458da76f2570576b1baf076981fb5769638647684d7477678ce5c763e5acb75be4e0675ad67497591086a758df98c7522dad3748714507477b381746f70fc743ee0ce74371f617431651f73fcdb2e73ec8ea573c7988b73803e2a7372886073405c567318b35072fb49e772e9199272cc7d5d72b157127283d817718fe5f4718219f571483d0f713c407e712f4fe9710d8c1d70ff8aad70ec57cc70ce1c10708c04e07063380a7060791570509656704ab9aa703e3a6a703d20ac6fcc5e616f9e785b6f61bd9c6f0d31046f01f69f6ed9ebf36ea37a076e9fc14b6e93a4626e8dae2d6e6c0d696e3170506e026f156d5cf94d6cf638bd
  | 7, 12 => 0x8142ead8813bbc6e81123de180dbab6280b062338099437e806297bd80030a007fefb15a7f9565377ef675757edf79a77ec6f2887ebd748f7e36f1407e0913087e01dd267dd0fff87dbea5f77d7f39fa7d475ee27d2177ed7d1b52c67d0eb5667cf9946c7cb06cc97c867c877c674eb07c4de4f57c107dbf7bf2df207bdf8ad87bb75a647b87862a7b3c80897b2929c17b205a2c7b0c71ee7ad4ebb97a33cbf279f31e1879bc33b479a807f879945916796f7775796ca7a0791cc79979166a9a790b363d78dd57c778dc266778c7fc7178b9629278a437e7788830f178804a33787729be78756459786ac26e783c078d77e14ea9776d562d7753971177475998
  | 7, 13 => 0x8c1c911a8c0fcc978ba885288b41456d8af201d28ab5742a8a4cadd089fc154189fa684089e0e4fd89931a87898c180c8973e9a4892ffc6e89260e2888e8d01d88de689b88dc4f8288bc8d9a88b09445889e29b88882b637880cee8687ef607b87e2d2c087bd0df2875bae16872c744a871318c886e1439686cc72ee86c4cffe8698f6258687d549868151188654e1e88645f25585c8c27185c8c0fd857a9b808550838c852758b6851b1d0784b54a5f848f9194847892e484677fe983af0ef98395fa12837e504a83631c428266625e82649a208259ad8b82483f678246ed6482268c0182125c3081a401858191f8fd816145a2815e4578815d7e598156f9b5
  | 7, 14 => 0x97d5e8789791c13497558bde97457b0a96ffd3bf96ec295d96212d589596f3559575994b95738f3a9543d004953cfee294b7b85c94b5fc8c946403759457c2bf944ae95793eac5e893da54a193ce17f7937bc7e4931b15cd92f47ab592cbdb9a929e47d1929de29c928f3749926ace639267466c9248a4349246830f9221ab1092165aca91ef0dee91d10b0191945fd991748ace9162ab0991469563913362cd910c732e90faa97290f1b5b190b2403c8ff611ae8fe0a3e08fd9e90b8f5a87fa8f4736618eeeccbe8ebddac68e7db2588e51afca8e3dd48c8dd853868dc931fe8dc0145e8dbefc988da56d178d32f1478d2739828d1a424e8cc4bbda8cafb00e
  | 7, 15 => 0xa12079d3a0c3b027a0ba5741a08d7b9ca060c9f4a03607f4a0159072a00816c6a001930b9f73db939f473ef19f2dd7079f2837459f1579969eecf1c19ee33ce79ed2da6d9e5a14da9e57715f9e176ecb9e0b91d79ddcb58b9dbfc3e49dbc14759da4174a9d694a699d6834e89d5e24d09d56dcac9d4cdf899cf785229cc20a7c9cbc98229cb533b19ca0039b9c8b4a339c8253ef9c00885b9bd8e9f99bc0095d9b9fee829b76fec99b7673659b69b2ca9b680f909b33c62d9aff38ec9abc16a09a9081629a74c3bf9a71029c9a5d01ff9a552cae9a383f6a999572f6998905879969f8b9994f05359886f9ef987a451c98283c37981c1dba9810e8aa9802cb6b
  | 7, 16 => 0xaa9420a4aa5056b2aa3945d7aa1d5a1ca9f833afa9e78cd1a9cf8fa6a994c2c5a975b853a96ea61da92d2baba92d13a9a8e27163a8d2f0c0a8c8c70fa8994e10a89346d5a881cff4a8487c74a830697da82e5aaba82c6217a825fb50a8069e47a7beda6da7504c7ea736751fa6ff7361a6c37a86a6b750cba6a2b598a699e0a7a69833a6a66db4aea638dc61a616e4bfa5f12649a5d9f735a586cc79a5034202a4d55030a4b5778ca45feeeda454e127a44f2b4aa407827ea401d783a40160d4a3f43a8ba3d9a470a385af78a32d1c0ea2836283a2754b28a23c6f93a2202828a20951b7a1d567b1a1bba7cca1b8e86da17cfcbda16f16eaa14e09a6a1340ca8
  | 7, 17 => 0xb24f4017b2115aa0b1ea7882b1556ce9b140e70eb12eba5eb11c225ab0b93c27b0909555b08b6749b067c973b05ddf64afe1f7beafbdde2cafbc9eafafbc9d27afbaf1aeafb28417afabdab9afa095e0af750a15af6debc9af52cb6aaf2f93d3aee092f6ae996afaae4ba084ae322b3fae1486a8ae09d5d4adf88a58ade460c9adc1bc9cadbe34a5adb6327dadb20ffaad789949ad6f768bad5428b2ad49e388ad3a037dacef2883ac9d4b7eac8c4250ac65e7a8ac5bd2c7ac564c50ac3d0480ac2d1129ac2d0b67ac2c6002ac2a84c5ac262f19aba64ea0aba17a17ab8d39dcab739c09ab5dbfffab53afa1ab4cffe7ab42b1d2ab40f1f2ab392a54ab2b35fe
  | 7, 18 => 0xbb700a64bb45ae94bb3418a8bb1884c3bae7df74bace1b3bba2102eeba1a5619ba09390db9d697aeb9b52887b994f16eb951b987b94cd0e8b9375b9fb91d4ddfb9113bbdb908a40ab8f1c043b8d0c4b4b8adcae5b8a17599b8687cdcb8590262b84bc6d0b846c6edb8355eb5b8326cf4b7f81430b78e6097b754e947b72bfc52b710088cb7071ed1b6c626e1b6a0808bb615a5c5b5e76f9bb5cf45d4b5a4d64fb59d1613b5830379b55bb435b558a759b5582c3eb552ebcbb54488cab532e75fb530286ab51290e2b50de9bfb50cda0bb50c82ecb50a61c8b4b86120b486b508b422a4b6b4098ec8b3dd09e5b3ce7facb343fe4fb32dd002b2e6f780b2789a5b
  | 7, 19 => 0xc3eaac78c3da21c2c3b495f9c3a9469ec38757b6c366cb83c35774aec3246cf4c2d18c7bc2c02331c2b5efb8c2ac51bfc2a73ab7c27469e5c25b691bc251f13ec24e5a2fc1ef4465c1a7f180c17e92afc1609695c155e733c1322c55c112eb68c0f7b388c0c99b53c05b6139c047c27ebff9f808bff03c62bfeee4c2bfed5b53bfdc2143bfc3e58abfa98d91bf74741ebf5f408abf57f4fcbf3f0888bf16cc31bebb03bdbeb3c83dbea80c7dbea16afebe8be309be7db39cbe0edd4dbdcc3961bdc7ef7ebdb248eebd816734bd7c0a4ebd693e5abd339cbebd166e26bcd83151bc98177ebc9576b3bc85fc39bc53f60abc1a9e60bbd88bbfbbc864ccbbc3745a
  | 7, 20 => 0xcb80df74cb385833cb214f4fcb1e4658cadb7e9fcad384d9ca8bab1eca78034cca4f4871ca413250c9f7080bc9769057c952a32ec951df9bc945605bc91b24fdc8dcdd4bc8d67235c8c84686c8b17495c86f33eac84616bcc83e3575c825cba5c800b15fc7d6f5bac7adb006c793c55ac7846e85c73b98b8c6fd3cd9c6e1bd74c6ce09bdc67ed741c661a852c61fa058c6095eccc5fc4864c5c51ab3c5c05a0ac5ab5ab7c59b4121c5964ff1c568fa7dc56630fac55a2346c5464492c537b917c53386e3c5321e52c5186684c4cca68cc4a55fa2c4a27a40c4a048c2c48511e2c4731d75c465a25dc45d49c2c4552337c43be9b6c40fef96c403e281c403ad38
  | 7, 21 => 0xd2bf91f9d28a48fcd27663d3d275bea4d2514c02d24b9753d240b5b8d23f1915d227c0c0d202a09cd1d9204fd1acd37cd1a54692d19027c3d130158dd126340dd124e644d11d97c3d0f9b3c2d0d19668d0942b99d045cd86d02cc86ad008803ed001ffc4cff31f13cfe00e55cfcce651cfa4cb5dcf7c1695cf407144cf1008b0cf0cfdf0cf007eb0cefcf6b9ceb75b5dceafdb5ace9f144ace973472ce860bb7ce7c4248ce6fb730ce4969fcce22d2b9ce2061b1cde1a6bdcd8b25c9cd88a925cd886acdcd2dcdf1ccc662e4ccb0237dcc9c318dcc8bc1fbcc731093cc6737a0cc669e25cc478247cc057ca9cbea12cbcbdca1b1cbc5e90bcba5110dcb9fec7a
  | 7, 22 => 0xdc198727dc16dd87dc14a0fedbbbd8b2dbb49797dba99926db57c61adb264698daeac075dae8fa02daa84752da9b2f8cda89dfb6da84ad02da7d8061da706628da5224f8da341dfcda053328d9ec8cf9d9c529f5d9bf5e17d9baf25ad9bae8a8d9b69e25d969bdaed9653f2fd95125ffd8d56b4ed8c02ba6d8b3a6c1d8a943e7d87b76dbd8726130d8540ed5d79fc674d739dc77d72631afd6dac6d3d6cee20ad682427ad66f72fcd654ba97d600ba5dd5fe0f03d5cdfea4d566688fd55aab20d52d85e7d5221d85d4d97a80d47f14ced46a395dd44e6a0ad43ee6d4d40d082cd400d373d3e17c61d3bf3db6d39c51fed34f0269d32e1f97d30fc504d2d5c605
  | 7, 23 => 0xe4a4eb30e485ba91e4721336e45caeaee441dd62e43165f4e3e5fccbe3c57f71e37f4679e329c42fe2e37376e2e25028e2a5312be2a40986e29286f1e238abade1e899f6e1affb33e18d4dece182e072e17c80c5e13de105e0e9f8b1e0d22519e0a6ace1e05bc80ee02fe6a6e0277a65e01cd84adfca0baedfc005fcdf92c7fddf358e02df1f8867df12aa53dedfcd84ded53c56dec90c15de8d753ade770fafde6f68a2de50faa1de4f25d3de0cddf1de096a95ddf4764cddf25f6fdde397fcddbba01fddb33bb8dd9a92e1dd8dea65dd777b33dd6ea5dadd596074dd4a099fdd455094dd3d3700dcc77d80dcae06e2dca870b2dc9f5b07dc9b34e1dc68ac89
  | 7, 24 => 0xed853575ed565736ed4a3ecaed10be9eecdf4bdaecb0f16cec8630b2ec581153ec44e646ec1a5c24ec1a55b1ec0c0acfeb870020eb477ce2eb4332a8eaedc2bdeab89a10ea5ac554ea4dbb54ea2c7e8ae9f30323e9deb414e9d2a346e99abfefe98604ebe984d8d0e913cc9ce8d49d57e8b96856e8a85c02e8555ecde8508b08e83bfeede83190e8e7fe4f96e7f9ecdfe7d97a98e7bf7392e7911db5e7640347e744fa7de6b8f1d6e69d1a69e68f466ce6753491e668c321e6422b07e619fd63e618b202e603d098e5dd8716e5d3c32de5cbe1cbe5c79adee5abbc3ae5a6d58ae5a0b0a4e59a7714e592816be57f5db4e55f3bdfe5590b14e512fc49e4d7559f
  | 7, 25 => 0xf6c39d6ef6bc1152f6819ca5f66c47fbf5ef30d3f5c805f0f5c329f8f55cc17ef523895df4d1d519f4cee2faf4c93604f4b52652f48dc47df4628877f4216b0bf3ff4328f3aafd0ef3a93316f39a36a0f3667e36f360afccf3471fe4f32ad085f2f19ae5f2db4fabf2cfa4faf2c866d9f26e0bccf264f621f2536c16f2467e6df2426102f2086d66f1ee5b8bf1814993f14bf770f11b92b1f0f07649f0ca90eaf0b3f493f042d506f008d9a9efeb3a30efd50b66ef5f6388ef3d15ceef2bee39eefe3d26eefdf988eee42dfdeecbb1d5ee9f484bee83b9cdee8129cbee587d50ee4424d3ee293e05ee1f48c2ee0f2c2aee0badebedc161b4edbe51e7edb1d2a7
  | 7, 26 => 0xffe8da52ffe836c7ff4ba005ff49bf84ff3cab79ff3a73d5ff27f417ff0e5f39fed634b2fec7887bfe25e3d0fdacc1effdac0e7dfd9c6aa0fd90dc53fd1521c2fd0886c5fcead502fce43c25fc792c06fc6db308fc6ba056fc67ec09fc5978d2fbf8e9a3fbf145f8fbdfabc4fbb19da8fba955c4fb44f4a7fb1aa348faf72a31fa6d2ca9fa5aba37fa27a7a1fa157eacfa009b7ef9dc8960f9b12052f960a7fbf9494da8f93ef24ef939f38bf905cab7f870220ef8633169f85763bff8452433f804f0ecf7fd7f57f7db01daf7c4f1aef7ae3510f6cd4f05
  | 8, 0 => 0x19056fde18a1d522188bc8eb183573b717beeb92179e9253177f261c168f19c1165c071915ecdf7b15c9f8f4155b231b14e4c63814d8760714a557e0143b447a13e03d4013d5d67113525e1412afea6012621fea1203cd3d12034bf411afeca81134d98b10fb98ac10cf47f7107bd7e2105fae6e100673930f5b4b4d0e6e27760e0815b50dac57240ce1d5850c995b070c5d09e50c3965cf0b907baf0b15f2c70b0609310a7c280e0a1fa6d609de22d109c00ece09362f25092d7b59090539cd08acfdab07db97c80770e178072f7f9a0706b2c40703f3cf06e1b5240636a78e05dedabf039fa6b5030285c302c61e3b021425eb0207384501203cb500274461
  | 8, 1 => 0x2e5ad0f42e33970b2e1d54c32de250752d9c2f0a2d8fa4172d5db3a82d4e2c012d3767d92c54b4db2c07c3d52c05ae5b2b6edaf12b6276682b61d0852b1fd4852a23fcd82a134ad929cf964b299e18fb294fefd22946da2728e43b1e28d33cda28c93b4a26e769e8263c19f42603f20d25eb3ab625050bbd24b7414724adcced24582c84242898c823d4433c23c8f7f122a83ace22081eaf21b11340211ed878210bef7d20e0c95520d53b2f20d44a152073dbac1f62a8161f233dd11f1de2f31e7a9e281dedaf2f1d6cc1251d6b14241d29cf891cf51ab41ca7503e1c92f1f71bcad3701b5837d81b5611741b23c1681a69146e19cec221194af0fa191da051
  | 8, 2 => 0x43007ac44210a9cf41dca50e41bedf38416b83fa41579f7d4129e34b411db98440fbaa5140c24e1740bb73744004bb263ff68f7c3fb6052e3f6bf1183f4c73e93f3c68383ed3e4373eb9d19d3ea9d6383e95daab3e8e344a3e70b6583db6d5af3d5b38783d5acb853d0801793c82caf53c1a0eb13b860e3b3b7a38d33b6409d33b256fed3acd677c3ab903833a5d6d8d3a292a3239d18c61394fb8b4392c4c5d3918c5e238bf936638b598033878e26b3828b640379bce513758d8c13740a3f836703f89362d840b360b263134fd8f9434f241283415ef493380ffa7326090e23209bee4316461b03157935130f8a768304d10ac30290db42ecb0af82e816181
  | 8, 3 => 0x5a2ad2705a10bfd659e3bf54599a7f1258d9d41758afec955759a0dd56f6dacc56dcfc7456cab36256bc14ea5628883b55c416e9555817c9554b87375531749d54faa4b654acda405497707f546fb41b536d36bc52f4ce4052d9dbb352c7434052979231528778155259d3f65214412e51fdb13b51e8ca4851b693ab5169f3c24fd860234f402cf04ef8d9b44db846f84d654bd94d625a1e4d60ad1d4c976bcf4bb054c54b7de2204a80849f49d14abc48c49ed0488161e448812873485d335648262bfc479eb2bf4750e8494747e7a84729fcca46a00c7e462e36a145d30e8d4553225e455186bb454ab35b451c491b451b37f944a1f91244542e9c431145a4
  | 8, 4 => 0x686b79bd679d2e7c6722695266a00faf6633c4bb661c891c65b7cff065a9e55465a3f96a65a071736589e6d0657e3cb1655ad617648b31c76388f31c6341849a632f3cb56256236e623d59bb61f6fab761ef8f4561c4ca0961aab76f619d587e6176ff93615cecf961437d3a612176f460de9ed760c7cc875ffebdc45fe8db155f42f66a5ee1b02f5ed814615e9179445e7a70745e76f40d5e46c38d5e2929975e10b92b5dfdfb1f5df314645d85382e5d220a4f5d17af7e5cf92bd15cd9d4965ccd19515cc31b125c09abb45be9bf4c5bd7019d5bbbe13e5b75e7395b104e755b03cc9f5abc8ed05ab1743c5aa50f235aa362225a7d9c7c5a659f515a3189ca
  | 8, 5 => 0x7947844078dc266778bbf1df78684b4e781bbe887761408c775fe21d7718055976ce827376ccd5727656ba3b763302ef7610422375ae762f757c98e9751a8a6975091c447432ac4a742490e173fcdb2e73effae773ed845973d6544573c806ee739aba4d733d97b772b08f167238ba20723112c271ed8a3971e3484c712eded371246430709007b36ffb47d66fe334a96f7703606e9f6f316e6019a66ddf9bf86ddf391b6dd143dd6dc9ac696d7021b16ce1db266ccba2d86c9dac1a6c7230226c6fb5386c53776b6be59fe46ba28d866b6945db6aad1ab56a971b296a08f33d69f4777369a020e96990f250698745fb694327da68fe8c8768ef120d68cac957
  | 8, 6 => 0x8a80765f8a59084f8a4cadd08a31c0758a2e6d018a2c30a989118686890870db887fc31787eccaff873abcfc873a7812869920c38679d8ee866762fa863e8dca862c0e7885618e77855fe17685096e7584c7ef0684554d618379858d8335bccb833507758326c83f82912c53826e74648245fc6c81825f16814eb243813494a08080963d80761e00805cdfa18028538a7f4e6f717edfe1557edf79a77e66cd0b7e64327c7e439ce07e29b6107e29734e7e1902957dbe67387caee35a7c6b15987bf5a68f7be224367b71e4607b6994847b4f81ea7ae5581c7adff66a7a915ed17a8977857a73dcc57a5260d57a4a86af7a00961c79fcbc3979e8677d796de2c7
  | 8, 7 => 0x9f665d639ee876949e7fde839e71833a9e6b37349e57715f9ddc40279d7dd3be9d74f3089d5b548d9d4346a79cf57c319c702a6a9c5450049b2729919af4a6149ac5a49b9a74c3bf9a6fb1559a24df759a1ae87b99f3538199563c299953801d988a940b9856c76d980b978697ac487c973ed5bb971d1063971b78fa971576b396c7ac3d96bfd52d96598bf095f6170295ef1abf95a94f0e943c37c09422854893ef512a936e5d7d9292db56924c0e4492251e76913ca0a890f3b9b090ca03d590bb5efa9016997d8fd5b8278f7b7f1a8f0d1f5a8e51afca8d7050208d0fc2b58cf9d90f8cf5db518cac0e998ca08ee28bf9ac1f8bd5dd3d8b46ae338b313f37
  | 8, 8 => 0xbbfe3380bbec2fc5bb73ec4ebaf6b536bac7e909ba84f501ba7e2584ba6412eab9b6b765b94a71c2b91526ddb8fca74cb8a6039ab873dd03b7f3667ab7304f88b6e81122b6b9fdb8b6b87180b6ad522db4c678f3b3a73663b38388a0b36f1e86b359fd8cb3491b5db3294770b2eae545b270e6dfb1c7f7b8b1b9b89cb1b07a29b1835a13b12b8a76b0ba412eadeac070adb40031acd12ef0ac857047aba938e9aba72f48ab8d39dcab8343f3aaab0016aa913bfaaa8f5ebaa9167427a8fc6209a8adeb37a7c9a9c0a787170ba7451c10a69ea38aa6132c8fa3bc95ada2dc573ea2856c09a2816e63a22ad984a1227608a0996627a0580e3aa01ea3699fdffdca
  | 8, 9 => 0xd170931fd134612bd0a58c92d0a04b2cd08ef8b3cfe6e6c3cfa4cb5dcf7e006acee4c0d7cee280cbce88a557ce2f4783ce21b05ace077de0cdfdc547ccaea0ebcc498e70cb9ed109cb56f0a8cb510693cb4a5d35caea6e3dcaa8a944ca78034cca6f605dca247a61c95ae30ec954b4f9c93813c2c92832a7c87dfbd2c8056c20c78ef939c74fc98cc749d4ecc712a95cc5d12534c5c05a0ac50d2899c4c3a943c4852277c404d970c3c94e1ec397ce49c3031b4ec25b793ec24a4dcbc2054b3fc1c7c6d9c1a029c6c1162fb5c0b1d38bc01f313fbffa6377bf258e37be9151c1bd29a123bd0b56b6bcfc50b1bceb6dddbca76cc7bc61b383bc493651bc0b478b
  | 8, 10 => 0xe4fa4eb6e4ee52bee48b24f7e4491768e43e99c8e3e7eb29e3db6be9e39c45fae28d7487e1b418c1e02ff8c6e0119ff1dffc3c88dff6d8e6dfdc66f4dfdbee33dfae7212df7e4a35df632782df333469df3041e7deea97d0ded08536dd836026dd2676c2dcdb46dbdc73032bdba8f6f6db9cc1d4db9620ccda67937eda3bba91d980a4dad9572f2ed92f797bd909a4cbd8bf007fd8a058a1d86244efd76b586dd7575791d74a8cf3d744e4e4d7244ef1d7202886d64c5e49d57b2f68d5785759d553ab03d513ef94d4f48d21d4950c5cd4555e61d4289873d3e62795d3dcceafd3c2bc15d382f9b6d303e22ad2ef3c3dd2e7ae7fd220727dd2093797d1bae1c4
  | 8, 11 => 0xfe1aa226fcfd74c7fc481500fbfa4a8afbd7cab9fbb7c077fbb254fcfba678c4fb8c9ad2fb688e2afaea3f8cfab63cc8fa551912fa3b72c5fa0434e2f9eda84ff9ebca26f9305a69f891dd94f8213c27f7c4f1aef7705476f6d70d67f6ba45b7f68942f1f65a6128f5fca222f5d284e5f589f083f4e5aef1f4ae1d67f43ab31cf412b20ef39a63bcf2d80fa1f2a17b2cf28e22a6f2301733f1551f9cf0cb414af07ed1b1efced22eefbf048eef56e089ef463ff4ef3d15ceee9ef714ee43f5cfedc22ff3ec628b55eb9a0147eb6e52dfea5ac554e9b49d18e9b0e5b2e98d012ee7ab06f8e7a23e5ee6c9add1e6b6c017e60659a2e5b3348ae548998ee5439b84
  | 8, 12 => 0xff958801ff87ae4aff42f187ff27f417ff1600c5ff11ddb5fea82cdd
  | 9, 0 => 0xf7e6f7f4f4ea3e47f1b3c92fdec9a6b6ddcd7784d54d50f2cd3d5fe9c56e85b2c2f82f95b777c4cfb398956eb34acaf8ac905a35abfe9dd5aa83b7faa71f529c90a7af9c904481bd85e9baae7be7163e6992b6f74d8b8bdc475dbbe84328eb013d421e4436c21e2331caa44b30be63352efa42272eaf12402a92cbe425b09a14227957f719d9378512859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffffcccc00000000000000000000ffaa0000ffaa0000ffaa0000ffaa0000ff00ff0000000000ff00ff0000000000ffffffffcc8800000000000000000000ffaa0000cc880000ffaa000000000000ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffff000000000000000000000000
  | 0, 1 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000ffffffffffff0000ffffffffffffffaa0000cc880000ffaa0000cc880000ffffffffffffffff0000000000000000ffffffffcccccccc0000000000000000fafa0000aaaa0000fafa0000aaaa0000ffaa000000000000ffaa000000000000f0f0f0f000000000f0f0f0f000000000
  | 0, 2 => 0xffff0000cccc00000000000000000000ffff0000cccc0000ffff0000000000000000000033333333ffffffffffffffffffaa0000eeaa0000ffaa0000eeaa0000ffff0000ffff0000ffff0000ffff0000ffaaffaacc88cc88ffaaffaa00000000ffffffff00000000ffffffff0000000000000000ffffffff00000000ffffffff
  | 0, 3 => 0xffaaffaaffaaffaaffaaffaaffaaffaa000000003333ffffffffffffffffffffffffffffcc880000ffffffffcc880000ff00ff00cc000000ff00ff00cc000000ffff0000cccc0000ffff0000cccc0000ff00ff00cc00cc00ff00ff00000000000000ffff3333ffff0000ffffffffffffffffffff00000000ffff000000000000
  | 0, 4 => 0xffaaffaacc88cc88ffaaffaacc88cc88ffffffffcccc0000ffffffffcccc000000ff00ff00ff00ff00ff00ff00ff00ffffff000000000000ffff00000000000000000000ffffffffffffffffffffffff0055ffff0055ffff0055ffff0055fffff0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0fff0fff000000000f0f0f0f000000000
  | 0, 5 => 0xcccccccccccccccc00000000000000000f0f0f0fffffffff0f0f0f0fffffffffffaaffaacc880000ffaaffaacc880000ff00ff00ff000000ff00ff00ff000000ffaaffaa00000000ffaaffaa00000000ffffffffcc88cc880000000000000000ffffffffccccccccffffffffccccccccffffffffccccccccffffffff00000000
  | 0, 6 => 0x55ffff3377ffff0055ffff3377fffff0f0f0f0c0c00000f0f0f0f0c0c000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fff00ff00cc00cc00ff00ff00cc00cc000000000000000000ffffffffffffffffffffffffccccc0c00000000000000000ffaa0000ffaa0000ffaa000000000000cccccccccccccccccccccccccccccccc
  | 0, 7 => 0xffff3333ffff0000ffff3333fffffafafafaaaaaaaaafafafafaaaaaaaaaf0f0f0f0c0c0c0c0f0f0f0f000000000ffffffff00000000ffaa000000000000ffaa0000ffaa00000000000000000000ffffffffffaa00000000000000000000ffffffffffff000000000000000000000000ffff0000ffff0000ffff0000ffff
  | 0, 8 => 0x33333333333333333333333333333333ffaa0000aaaa0000ffaa0000aaaa0000cccc0000cccc0000cccc0000cccc0000ffff0000ffff00000000000000000000ffff0000ffff0000f0f00000f0f00000ffff0000ffff0000ff000000ff000000ff00ff00ff00ff00ff00ff0000000000ffff0000ffff0000ffff000000000000
  | 0, 9 => 0xffaaffaaffaaffaa00000000000000000f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3fcc880000cc880000cc880000cc880000cccccccccccccccccccccccc00000000ff00ff00ff00ff00ff000000ff000000f0f0f0f0f0f0f0f0f0f00000f0f00000fff0fff0fff0fff0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000f0f0f0f0f0f00000
  | 0, 10 => 0xf0f0f0f0f0f0f0f0f000f000f000f0003333000033330000333300003333000000000000ffffffff0000ffffffffffffffffffffffffffffffffffff00000000aaaaaaaaaaaaaaaaffffffffffffffffcc88cc88cc88cc88cc88cc88cc88cc88faaafaaafaaafaaafaaafaaafaaafaaaccddccddccddccddccddccddccddccdd
  | 0, 11 => 0xff000000ff000000ff000000ff0000000ff00ff00ff00ff00ff00ff00ff00ff0ffaaffaaffaaffaaaaaaaaaaaaaaaaaaffaa0000ffaa0000ffff0000ffff0000fffffffff0f0f0f0fffffffff0f0f0f0feaa0000feaa0000feaa0000feaa0000ffffff00ffffff00ff00ff00ff00ff00f0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3
  | 0, 12 => 0x33220000332200003322000033220000ff00ff00ff00ff00ff000000cc000000f0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0ff00ff0000ff00ffff00ff0000ff00ffffccffccccccccccffccffcccccccccccccccccccccccccccc00cc00cc00cc00f0f0f0f0f0f0f0f0f0f0f0f000000000ffffff00ffffff00ffffff00ffffff00
  | 0, 13 => 0xcccccccccccc0000cccccccccccc0000ffff0000ffff3333ffff0000ffff3333ccccc0c0ccccc0c0ccccc0c0ccccc0c0ffaaffaacc88cc88cc88cc88cc88cc88fff0fff0fcf0fcf0f0f0f0f0f0f0f0f0ffaaffaacc88cc880000000000000000ffffffffccccffff0000000000000000ffffffffccccccccffffcccccccccccc
  | 0, 14 => 0xf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0cffff0000cccc0000ffff0000ffff000000ff00ff00cc00cc00ff00ff00cc00ccf0f0f0f000000000f0f0000000000000ffaaffaaeeaaeeaaffaaffaaeeaaeeaaf0f0f0f0ccccccccf0f0f0f0cccccccc00000000cccccccc00000000cccccccc0f0f0f0f000000000f0f0f0f00000000
  | 0, 15 => 0xff00ff00ffffffffff00ff00fffffffffffff0f0fffff0f0fffff0f0fffff0f0f0f00000f0f00000f0f00000f0f00000ff00ff00ff00ff00f000f000f000f000ccccccccccccccccffffffffffffffffffff0000cccc0000ffcc0000cccc0000ffffffff00000000ff00ff0000000000ffee0000cccc0000ffee0000cccc0000
  | 1, 0 => 0xffffffffffffffffffff0000ffff0000ffff0000ffff00000000ffff0000fffffff0fff0fff0fff00000000000000000ffff0000fcfc0000ffff0000fcfc0000f0f0f0f0f000f000f0f0f0f0f000f000f0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0ffffffffff00ff00ffffffffff00ff00
  | 1, 1 => 0xfcfcfcfcccccccccf0f0f0f000000000aaaaffffaaaaffffaaaaffffaaaaffffffffffffccccccccccccccccccccccccccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8faaa0000faaa0000faaa0000faaa00000f0f0f0ff0f0f0f00f0f0f0ff0f0f0f0ffffffff00000000f0f0f0f000000000f0f0f0f0f0f0f0f00000000000000000
  | 1, 2 => 0xff00ff00fc00fc00f000f000f000f000ff00ff00ff00ff000000000000000000ffffccccccccccccffffccccccccccccfffffffff0f0f0f00000000000000000ffaaaaaaffaaaaaaffaaaaaaffaaaaaacccc0000cccc00000000000000000000ff00ff00ff00ff00ff00ff00cc00cc00fffff0f0ccccc0c0fffff0f0ccccc0c0
  | 1, 3 => 0xfff0fff000000000fff0fff000000000ff00ff00fc00fc00ff00ff00fc00fc0000ff00ff00ff00ffff00ff00ff00ff00f0f0f0f00f0f0f0ff0f0f0f00f0f0f0f0000000033333333000000003333333300ff00ff33ff33ff00ff00ff33ff33ff000000003333ffff000000003333ffffffaa0000ffaa0000faaa0000faaa0000
  | 1, 4 => 0xffffffffffffffffffaa0000ffaa0000ffff0000cccc0000f0f00000c0c00000ffff0000ffff0000ff00000000000000ffffffffffffffffff00ff00ff00ff00aaaa0000aaaa0000ffff0000ffff0000ffaaffaaffaaffaaf0a0f0a0f0a0f0a0f0f0f0f0f0f0f0f0f0a00000f0a00000aaaaaaaabbbbbbbbaaaaaaaabbbbbbbb
  | 1, 5 => 0xf000f000f000f000f000f000f000f000ff00ff00f000f000ff00ff00f000f00000000000ffffffffffffffff00000000f00ff00ff00ff00ff00ff00ff00ff00fffccffcc00000000ffccffcc00000000ffaaffaaaaaaaaaaffaaffaaaaaaaaaacccccccccccccccccccc0000cccc0000ffffffffffaaffaa0000000000000000
  | 1, 6 => 0xffffffffccccccccf0f0f0f0c0c0c0c0ffffffffffccffcc0000000000000000fffff0f0fcfcf0f0fffff0f0fcfcf0f0f0f00000c0c00000f0f00000c0c00000ffffcccc00000000ffffcccc00000000ccccccccccccccccc0c0c0c0c0c0c0c0ffaacc88cc88cc88ffaacc88cc88cc88fff0fff0fff0fff0fff0fff0fff0fff0
  | 1, 7 => 0xffffffff00000000ffffffff0000ffffffffffccffccff00ff00ff00ff00ff00ff00cc00cc000000000000000000ffaaaaaaeeaaaaaaffaaaaaaeeaaaaaafcfcfcfc00000000fcfcfcfc00000000ffff0000ffcc0000ffff0000ffcc000000550055005500550055005500550055ffffffffcc88cc88ffffffffcc88cc88
  | 1, 8 => 0xffff0000cccc0000fcfc0000cccc0000ffff0000cccc0000ff000000cc00000000ff00ffffffffff00ff00ffffffffffcccccccccccccccccc880000cc880000fcfcfcfcccccccccfcfcfcfcccccccccfffafffaffaaffaa0000000000000000ffffffffcccc0000cccc0000cccc0000ffaa0000ffaa0000ff000000ff000000
  | 1, 9 => 0xfffaf0f0fffaf0f0fffaf0f0fffaf0f0f0a00000f0a00000f0a00000f0a00000ff00ff00ff00cc00ff00ff00ff00cc00cccccccccccccccccc88cc88cc88cc88f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0fffafffafffafffa0000000000000000fffafffa00000000fffafffa00000000ffffffffccccccccff00ff00cc00cc00
  | 1, 10 => 0xf0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffffffffffffffffccccffff0000ffff00000000000000000000ffffffffccccccccffffffffffffffff0000000033333333ffaa0000ffaa0000ffaa0000aaaa0000f0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c0ffff0000ffff0000f0f0000000000000
  | 1, 11 => 0xffaaaaaacc888888ffaaaaaacc888888fffffffffcfcfcfcf0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c00000000000000000cccccc00cccccc00cccccc00cccccc0033333333333333330000000000000000f0f0f0f0f0f0c0c0f0f00000f0f00000ff00ff00ff00cc00ff000000ff000000fcfcfcfccccccccc0000000000000000
  | 1, 12 => 0xffffffffffff0000ffffffffffff0000ffff0000cc880000ffff0000cc8800000f0f0f0fcccccccc0f0f0f0fcccccccccccccccccc880000cccccccccc880000aaaaffffbbbbffffaaaaffffbbbbffffff00ff00ff33ff33ff00ff00ff33ff33ffffffffccccccccffff0000cccc0000f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0
  | 1, 13 => 0xfffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f033333333f0f0f0f033333333ffffff00ffccff00ffffff00ffccff00ff000000cc000000ff000000cc000000ffccffccccccccccff00ff0000000000cccccccccccc00000000000000000000f0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0cccc0000cccc0000cccc000000000000
  | 1, 14 => 0xffff0000cccc0000ffff0000ccccffffffff00000000f0f0000000000000f0f0f0f0f0f0f0f0f0f00000c0c00000ffaa0000ffaa0000f0a00000f0a00000ffffffffff00ff000000000000000000f0f0f0f0f0a00000f0f0f0f0f0a00000fffa0000fffa0000fffa0000fffa0000ffffffff00000000cccccccc00000000
  | 1, 15 => 0xff00ff00ff00ff0000ff00ff00ff00ff33223322332233223322332233223322fffa0000ffaa0000fffa0000ffaa000000ff00ff0000000000ff00ff000000000000ffff0000ffffffffffffffffffff0f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0f0f0f0f0f0c0f0c0f000f000f000f000ccc8c0c0ccc8c0c0ccc8c0c0ccc8c0c0
  | 2, 0 => 0xffffffff00000000ff00000000000000aaaaaaaabbbbbbbbffffffffffffffffffeeccccccccccccffeeccccccccccccffff0000fcfc0000f0f00000f0f000000000ffff0000ffff0000ffffffffffffccccffffccccffffccccffffccccffff000000000000ffffffffffffffffffffccddffffccddffffccddffffccddffff
  | 2, 1 => 0x3333333300000000ffffffffccccccccccccccccc0c0c0c000000000cccccc88cccccc88cccccc88cccccc88ffffccccccccccccffff000000000000f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0fffffffffffffffffffff0000cccc000000ffff0000ffff0000ffff0000ffff00fffffffffcfcfcfc0000000000000000
  | 2, 2 => 0xff0000ffff0000ffff0000ffff0000ff0f0ff0f00f0ff0f00f0ff0f00f0ff0f000550055337733770055005533773377ffffffffffffcccc0000000000000000ffeeffeeccccccccffeeffeeccccccccfffaf0f0fffaf0f0f0f0f0f0f0f0f0f0ffffffff0000000000000000ffffffffffffffffffaa0000ffffffffffaa0000
  | 2, 3 => 0xffffffff00000000ffaaffaa00000000ffff0000ffcc0000ff000000ff000000ffaaffaaffaaffaaffaaffaa00000000ffaaffaacc88cc88aaaaaaaa88888888fff0fff0fff0fff0ff00ff00ff00ff00ffaaffaaeeaaeeaaaaaaaaaaaaaaaaaacccccccccc88cc88cccccccccc88cc8800ff00ffff00ff0000ff00ffff00ff00
  | 2, 4 => 0xf0000000f0000000f0000000f0000000ffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000fffff0f0ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000cccc0000ffffffffccccc0c0ffffffffccccc0c00000ffff0000ffffffff0000ffff0000ffffff00cccccc00ffffff00cccccc00
  | 2, 5 => 0xffaaffaafaaafaaaffaaffaafaaafaaafafaaaaaaaaaaaaafafaaaaaaaaaaaaa0f0f0f0f0f0fffff0f0f0f0f0f0ffffffafafafaaaaaaaaa0000000000000000afaaafaaafaaafaaafaaafaaafaaafaaffffffffffffccccffffffffffffcccccfcfcfcfcccccccccfcfcfcfccccccccffffffffccccccccffffffffffffffff
  | 2, 6 => 0xccccccccccccccccccccccccffffffffffaaffaaffaaffaacc88cc88cc88cc88ccccccccccccccccffffffffccccccccaaaaaaaaffaaffaaaaaaaaaaffaaffaa33333333333300003333333333330000f0f0f0f0f0f0f000f0f0f0f0f0f0f000ccccffccccccffccccccffccccccffccffffffff00000000ffffffff0000ffff
  | 2, 7 => 0xffffccccffffccccffffccccffffccccffffffffffffffff000000000000ffffffff0000cccc0000cccc0000cccc0000ccccffffccccffff0000000000000000f0f0fff0f0f0fff0f0f0fff0f0f0fff00f0f0f0f0f0f0f0ffffffffffffffffffffffffff000f000fffffffff000f000ff00ff00ff000000ff000000ff000000
  | 2, 8 => 0xf0f0f0f0f0f0f0f0f0f0f0f00000000aaaaffaaaaaaffaaaaaaffaaaaaaffaa00000000ffffffff0000000000000000f0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f0ffffffff00000000ffffffffffffffffcccc0000cccc0000ffff0000ffff000000000000cccccccc0000000000000000
  | 2, 9 => 0xcccc00cccccc00cccccc00cccccc00cc00ffffff00ffffff00ffffff00fffffff0f0f0f0f0f0f0f0f0f0f0f0f0f00000ffffffffffffffffffff000000000000fffffffff0f00000fffffffff0f00000ffffffffccccffffffffffffccccffffccccffffccccffffffffffffffffffff00ff00ff00ff00ff00ffffff00ffffff
  | 2, 10 => 0xfffff0f0fffff0f00000000000000000fffffffffffffffff0f00000f0f00000ff00ff00ff00ff00ff00cc00ff00cc00ffffffff00000000ffffff0000000000fcfc0000cccc0000fcfc0000cccc0000fffafffafffafffafffafffafffafffaffff0000f0f00000ffff0000f0f00000fffffffffffff0f00000000000000000
  | 2, 11 => 0xf0f0f0f0f0f0f0f0ffaaffaaffaaffaaffffffffffffffffffffffffffffffffccccccccccccccccaaaaaaaaaaaaaaaafafafafafafafafaaaaaaaaaaaaaaaaaffffffffaaaaaaaafffff0f0fffff0f0f0f0f0f0f0f0f0f0f0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f0
  | 2, 12 => 0xffff0000ffff0000fff00000fff0000000000000333333330000000000000000f0f000f0f0f000f0f0f000f0f0f000f0ffffffffffffffffff000000ff00000033333030333330303333303033333030fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfaaafaaaaaaaaaaafaaafaaaaaaaaaaaf0f0f0f0f0f0f0f0ffffffffffffffff
  | 2, 13 => 0x33333333333333333030303030303030f0f0f0f0f0f0f0f0f000f00000000000ffffffff33330000ffffffff33330000faaafaaafaaafaaa000000000000000000ff00ff00ffffff00ff00ff00ffffff050505055555555505050505555555550f0f0f0f0f0f0f0f0f0f00000f0f000003030303333333330303030333333333
  | 2, 14 => 0xc0c0c0ccccccccc0c0c0c0cccccccccfffff0f0fffff0f0ffff0000ffff0000faaaaaaafaaaaaaafaaaaaaafaaaaaaacccc0c0ccccc0c0ccccc0c0ccccc0c0cffffff00ffff0000ffff0000ffff0000ccccccccccccccccffffccccffffcccc000000000000000000ff00ff00ff00ffffff0000ffffffffffff0000ffffffff
  | 2, 15 => 0xccccccccccccccccccccffffccccffff00550055005500555555555555555555ccccccccccccccccfcfcfcfcfcfcfcfccc88cc88cc88cc888888888888888888ffccffccffccffccffccffccffccffccffaafaaaffaafaaaffaafaaaffaafaaaffffffffffccffccffffffffffccffccfffffffffffffffff0f0f0f000000000
  | 3, 0 => 0xf0f0f0f0f0000000f0f0f0f0f0000000aaaaffffaaaaffff000000000000000000000000ffffffff00000000ffff0000ff00ff00ff00ffffff00ff00ff00ffffffaaffaaffaaffaaffaaffaaaaaaaaaa0f0f0f0f0f0f00000f0f0f0f0f0f0000fafafafaaaaaaaaaaaaaaaaaaaaaaaaaffaaffffffaaffffffaaffffffaaffff
  | 3, 1 => 0xf0f0f0f0f000f000f0f0f0f00000000000000000333300000000000033330000ccccccccccccccccffccffccffccffcc00ff00ff00ff00ff0fff0fff0fff0fffffffff0000000000ffffff0000000000aaaaaaaaaaaaaaaaaaffaaffaaffaaffffccffccccccccccccccccccccccccccffffffff00000000f000f00000000000
  | 3, 2 => 0xf0f0f0f00000f0f0f0f0f0f00000f0f0ffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000ccccffffccccffff0000ffff0000ffffcccccfcfcccccfcfcccccfcfcccccfcffffffcfcccccccccfffffcfcccccccccfafafafafaaafaaafafafafafaaafaaa00000000ffff000000000000ffff0000
  | 3, 3 => 0x555555005555550055555500555555ff00ff00ff00ff00f000f00000000000ffff0000ffff0000ffff0000f0f00000ff00ff00ff00f000ff00ff00ff00f000ccccffffccccffffccccccccccccccccfffffff000000000fffffff000000000aaaaaaaaaaaaaaaaffaaffaaffaaffaaffff0000ffff0000fcfc0000fcfc0000
  | 3, 4 => 0xffffffffffff0000ffffffff00000000ccffccffccccccccccffccffccccccccaaaaafafaaaaafafaaaaafafaaaaafaf33333300333333003333330033333300ffffffffccccccccffccffccccccccccffaaffaaffaaffaafaaafaaafaaafaaaccccffffccccccccccccffffccccccccfff0fff0ff00ff00f0f0f0f000000000
  | 3, 5 => 0xfff0fff0ff00ff00fff0fff0ff00ff00000f000f000f000f0f0f0f0f0f0f0f0fcccc0000cccc0000fffffffffffffffffaaafaaafaaafaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffaaaaffffaaaaf0f0f0f000f000f0f0f0f0f000f000f0f0f0f0f000000000f000f00000000000ccccfcfcccccfcfcccccfcfcccccfcfc
  | 3, 6 => 0xf0f0f0f0f0f0f0f0f0f0f000f0f0f000ffffcccccccccccc0000000000000000ffffffff00000000ffccffcc00000000fffffffffffffffff000f000f000f000ffaaffaaaaaaaaaaaaaaaaaaaaaaaaaaffffffaaffffffaaffffffaaffffffaa0fff0fff0fff0fff0fff0fff0fff0ffff0f0f0f0f0f00000f0f00000f0f00000
  | 3, 7 => 0xf000f00000000000f000f00000000000ffff0000ffff0000ffff0000ff000000ccccccccccccccccccffccffccffccffff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00cc00cc00cccccccccc00cc00cccccccccccc0000cccccccccccc0000ccccccccffaaffaaffaa0000ffaaffaaffaa0000
  | 3, 8 => 0xffff0000ffff0000ff000000ff00ffffffff33333333ffffffff00000000aaaaaaaaaaaaaaaaaaaaffffaaaaffffffeeffeeffeeffeeffeeffeeffeeffeeccccccffccccccffccccccffccccccfffcfcfcfccccccccccccccccccccccccc000000000000000000000000ffffffffcccccccccccccccc00000000cccccccc
  | 3, 9 => 0xf0f0f0f000000000f0f0f0f0f0f0f0f0f0f0f0f0fffffffff0f0f0f0f0f0f0f000000f0f00000f0f00000f0f00000f0fff00fff0ff00fff0ff00fff0ff00fff0fffafffaffaaffaafffafffaffaaffaaaaaaaaffaaaaaaffaaaaaaffaaaaaafffffffffff0f0f0f0ffffffff000000000f0f0f0f0f0f0f0f0f000f000f000f00
  | 3, 10 => 0xf0f0f0f0f0fff0fff0f0f0f0f0fff0ffffaaffaaffaaffaaffaaaaaaffaaaaaa0033003333333333003300333333333300003333333333330000333333333333fffafffaaaaaaaaafffafffaaaaaaaaa33333333333333333333000033330000ffffffffff000000ffffffffff00000000ff00ff00ff00ff00ff00ffffffffff
  | 3, 11 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f000f000ffffffffffffffffff00ff0000000000fcccfcccccccccccfcccfcccccccccccff00ff00ff00ff00f0000000f0000000fffffffffcfcfcfcfffffffffcfcfcfcffaaffaaaaaaaaaa000000000000000033333333333333333300330033003300ff00ff00ff00ff00fc00fc00fc00fc00
  | 3, 12 => 0xffffffccccccccccffffffcccccccccc00000000ffffffff0f0f0f0fffffffffff00ff00ff00ff00ff00000000000000ffaa0000ffaa0000aaaa0000aaaa0000ffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000ffffff00ffff0000ffffff00ffff0000ffff0000ffff0000f0000000f0000000
  | 3, 13 => 0xffffffffffaaffaaffffffffffaaffaaffff0000ffff0000ffff00ffffff00ff0000ffaa0000ffaa0000ffaa0000ffaafcfcccccccccccccfcfcccccccccccccf0f0f0f0f0f0f0f0f0fff0fff0fff0ffffaaaaaaffaaaaaaaaaaaaaaaaaaaaaa00ff00ff00ff00ffffffffffffffffffffffffffffff0000ffff0000ffff0000
  | 3, 14 => 0xf0f0f0f000000000f0f0f0fffff0000ffaa0000ffff0000ffaa00000f0f0f0f0f000f000f0f0f0f0f000f00f0f0f0f0fffff0f0f0f0f0f0fffff0f0ff0fff0fff0fff0f0f0f0f0f0f0f0f0fffff0000ffff0000ffff0f0fffff0f0fffffffffccccccccfcfcfcfcccccccccffff0000ff000000ffff0000ff000000
  | 3, 15 => 0xfff0fff0ff00ff00ff00ff00ff00ff00ff000f00ff000f00ff000f00ff000f00fffff0f0ffff0000fffff0f0ffff0000f0f0000000000000f0f0000000000000ffaaffaaffaaffaaeeaaeeaaeeaaeeaa0f0f0f0f0f0f0f0f0f0f0f0ffffffffff0f0f0f0f0f0fffff0f0f0f0f0f0ffffffff0000ffff0000ffff0000ffffffff
  | 4, 0 => 0xffffffff00000000f0f0f0f000000000ffffffff00000000ff00ff00ffccffcccccccccc0000000000000000aaaaffffaaaaffffaaaaaaaaaaaaaaaa0f0f0f0f0f0f0f0f0f0fffff0f0fffff00550000005500000055000000550000005500550055005500000000000000000f0f0f0f0f0f0f0f0fff0fff0fff0fff
  | 4, 1 => 0xf0f0f0f0fff0fff0f0f0f0f0fff0fff0ffff0f0fffff0f0fffff0f0fffff0f0f0f0f00000f0f00000f0f00000f0f0000aaaafafaaaaafafaaaaafafaaaaafafa0f0fffff0f0fffff0f0fffff0f0fffffffffffff00000000fffff0f000000000ffee0000ffee0000ffee0000ffee0000ffffffffffffffffffffffffcccccccc
  | 4, 2 => 0xffff0000ffff0000f0f00000f0f0ffff0055ffff0055ffff0055ffff0055fcfcf0f0cccc0000fcfcf0f0cccc0000aaaaffffaaaaaaaaaaaaffffaaaaaaaaffffffffffffffffffaaffaaffaaffaaffaaf0a0ffaaf0a0ffaaf0a0ffaaf0a00055005500550055ffffffffffffffffff00ff00ff000000ff00ff0000000000
  | 4, 3 => 0xcccccccccccccccccfcfcfcfcfcfcfcfffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff0000000000000000ffeeccccffeeccccffeeccccffeeccccfff0f0f0fff0f0f0f0f0f0f0f0f0f0f000f000f000f000f0f0f0f0f0f0f0f0f0000000ff000000ff000000ff000000ffffffffffffffffff00000000ffffffff
  | 4, 4 => 0xff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00ff00ff00ff00ff00ff00ffffff00ffffcccccccccccccccc0000cccc0000ccccfffcfffcccccccccfffcfffcccccccccffffffff00000000ffffffff00ff00ffff00ff00ff00ff00ff00f000ff00f000fffffff0fffffff00000000000000000
  | 4, 5 => 0xfffffffff0f0f0f0f0f0f0f0f0f0f0f0ff00ff00ff00ff00ff00ff00fffffffff0f0f0f0f0f00000f0f0f0f000000000f0f0f0f0000000000000000000000000cccccccccccccccc00cc00cc00cc00ccffffff00ffffff000000000000000000ffffffff00000000ffffcccc000000000000000000000000ffffffff00000000
  | 4, 6 => 0xffccccccccccccccffcccccccccccccc05550555055505550555055505550555aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbf0f0f0f0f000f000f000f000f000f000ffffffffff00ff00ffffffff00000000000f000f000f000f000f000f000f000fffaaeeaaffaaeeaaffaaeeaaffaaeeaacccc0000cccc0000c0c00000c0c00000
  | 4, 7 => 0xff00ff00ff00ff00ff0fff0fff0fff0f00550055555555550055005555555555c0c0c0c0ccccccccc0c0c0c0ccccccccffffffff0f0f0f0fffffffff0f0f0f0fcccc0000cccc0000cc000000cc000000ffffffff00000000fff0fff000000000aaaaaaaaaaaaffffaaaaaaaaaaaaffffffffffff00000000fcfcfcfc00000000
  | 4, 8 => 0xfff0fff0f0f0f0f0f0f0f0f0f0f0f0f033330000333300000000000000000000ffffffff00000000ffffffff0f0f0f0ff0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0ffff0000ffff0000ffcc0000ffcc0000ff0fff0fff0fff0fff0fff0fff0fff0f0f000f000f000f000f000f000f000f00f0f0f0f0f0f0f0f0f0f0f0f0ffffffff
  | 4, 9 => 0xf0f0f0f0f0f0f0fffffff00ffffff00ffff0000ffff0000cccc0000cccc0000ccccccccccccccccffffffffffffff000000000000000000ffaaaaaaaaaaaaaaffaaaaaaaaaaaaaa00ff00ff00ff00ff00ff000000ff0000aaaaffffaaaaffffffffffffffffffffccccccccccccffffccccccccccccffff
  | 4, 10 => 0xf0f0f0f0f0f0f0f0f0f0000000000000aaaaaaaaaaaaaaaaaaaaaaaafffffffff0f0f0f0f0f0f0f0f0f0fffff0f0ffffffff0000ffff0000ffaa0000ffaa000033333333333333333333333300000000ffffffffff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00000000ff00ff00ff000000ff00ff00ff0000
  | 4, 11 => 0xffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafafffaaffaaffaaaaaaffaaffaaffaaaaaa0000000000ff00ff0000000000ff00ff0f0f0f0f0fff0fff0f0f0f0f0fff0fff0000ffff0000ffff00ffffff00ffffff00000000f0f0f0f000000000f0f0f0f0ffcc0000cccc0000ffcc0000cccc0000
  | 4, 12 => 0xffffffff00ff00ffffffffff00ff00ff0000ffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff00000000f0f0f0f0f0f0f0f0f0000000f000000000000000333333333333333333333333ffaaffaaffaaffaaffaa0000ffaa0000ffaacc88ffaacc88ffaacc88ffaacc880000ffff0000ffff0f0fffff0f0fffff
  | 4, 13 => 0xcc888888cc888888cc888888cc888888ffccff00cccc0000ffccff00cccc000000000000ffffffff00ff00ffffffffffcccccccccccccccc0c0c0c0c0c0c0c0c0000000000000000ffffffffffff0000ffffccccccccccccccccccccccccccccffaaaaaaffaaaaaa0000000000000000ff00ff00ff00ff00ff00ff00f000f000
  | 4, 14 => 0xaaaabbbbaaaabbbbaaaabbbbaaaabbbb000000000000ffff000000000000ffffccccc0c0cccc0000ccccc0c0cccc0000ffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000000000000000000ff00ff0000000000ff00ff00f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0cc88cc88cc88cc880000000000000000
  | 4, 15 => 0xffff0000ffff0000cccc0000cccc0000fcccfcccfcccfcccfcccfcccfcccfccc00003333000033330000333300003333ccccccccffffffffccccccccffffffff00ff00ff00ff00ff00f000f000f000f0ffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000000000000000feaafeaafeaafeaafeaafeaafeaafeaa
  | 5, 0 => 0xff000000ff0000000000000000000000ffffccccffffccccccccccccccccccccfcfc0000fcfc0000fcfc0000fcfc0000fffff000fffff000fffff000fffff000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0ffccffccffccffcc0000000000000000ffffffccffffffccffffffccffffffccfffcfffcfffcfffcfffcfffcfffcfffc
  | 5, 1 => 0xf000f000f000f0000000000000000000cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffffffffffff0fff0fffffffffff0fff0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0ffffccccffffcccc0000000000000000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0fff0fff0f0f0f0f0fff0fff0f0f0f0f0ffccccccffccccccffccccccffcccccc
  | 5, 2 => 0x3333333333333333ff00f000ff00f000ff00f000ff00f000ccffccffccffccffccffccffccffccfffffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00ff00000000000000ff00000000000000fff0f0f0fff0f0f0fff0f0f0fff0f0f0f0f0f000f0f0f000f0f0f000f0f0f000
  | 5, 3 => 0xfff00000fff00000fff00000fff00000ffffffffffffffffffffccccffffccccfffffffffffffffffcfcfcfcfcfcfcfc00330033003300330033003300330033fcfcccccfcfcccccfcfcccccfcfcccccfffffcfcfffffcfcfffffcfcfffffcfcff00ff00ff00ff00cc00cc00cc00cc0003030303030303030303030303030303
  | 5, 4 => 0xffffff00ff00ff00ffffff00ff00ff00ffff0000000000000000000000000000fffffff0fffffff0fffffff0fffffff0fcfcfcfcfcfcfcfcccccccccccccccccffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00ffccffccffccffccccccccccccccccccfffff0f000000000fffff0f000000000
  | 5, 5 => 0xffcc0000ffcc0000ffcc0000ffcc0000fffff0f0f0f0f0f0fffff0f0f0f0f0f0fc00fc00fc00fc00fc00fc00fc00fc00ff00ff00000000000000000000000000fcfcfcfcfcfcfcfc0000000000000000fffffffffffffffffff0fff0fff0fff0ffffffffffffffffffffffffffff0000fffffffffffffffffffff0f0fffff0f0
  | 5, 6 => 0xff00cc00ff00cc00ff00cc00ff00cc00ffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0f0f00000f0f000000000000000000000fff0ff00fff0ff00fff0ff00fff0ff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x34050200c4018050200b40080a0200740240200404401802020044018020200740180500404400c02004004
  | 5, 0, 0 => 0x44060080102d41e04c020200f507409008010314130700803c07506c020200f01d4160680103c00503402004100314020040f064005060020040f05d4160080103c0050541101802005411050020040b504c1200801001411034020040b5018020041002d4020040f038075
  | 5, 0, 1 => 0x78240080103d4130200f0940750440d014010314160040f09400504c1f0080801d41607c020040050440d008210314240700103c07508c160080103d411008010880b5058020200f001411018050040b5044060082102d411034020040c506c020800f03141b07c050200c5
  | 5, 0, 2 => 0x1805004000bd42407c020040750440d00425031411018020042a5090020200f01d411034020200c5044060042502d4130080f0b807504c2d00808031411018020200b504c2c0200f02d4130ac020042a50a406014080314280180200400504c2701408031426018020200c5
  | 5, 0, 3 => 0xf002004300ed4110180200407506c2c0200f031409008010c03a50740601401031406008080002f506c020200f0e54020200f0e007504402004370314240083603c0750580203c35001411050340040b50cc11034020054130080803c3250c402004300014240040f094075
  | 5, 0, 4 => 0x130083e0200750900203c3501d4130082003c0b50440d0083503141d018020200c5098020280803141307c050200b5044060d00102d41b0700803c0c5058020f40f001411018020d40b5044030080103141101802004045
  | 6, 0, 0 => 0x441b0084903c0c604402004470880c60441303c350940b604406008480c00c6044060140111c0c604446008011140c60441b0080f0d40c6060020203003c446044020044303c0b60a4400080103c006044021080103c0b604406008350302f6100410043003c0060902c0043003c39608c40008010c00f60440203c350fc0c6
  | 6, 0, 1 => 0x4413008510040b6044340040f0fc0c604406008011400c6044010c0250880c6044130083603c07604406008081140c60441307c340040b60a4180080103c4460cc1106c020200f6044130080102c4f604c0203c2e0002f60441b0080f1380c604409008011340c60441f008010e00b6100020044c03c0060444b1283003c446
  | 6, 0, 2 => 0x4402168010c00c6018020c0350400c604406164010c00c6044130085803c0b6044130b4020040c6044130085703c0b604406008011580c6008010c00f15444615006008010c000614c1106c020040c6100020040f11c006090020043003c3961001f008010c000604406008520d40c60440103c250e00b6044130084a03c0b6
  | 6, 0, 3 => 0xa0130083d03c006044020040f0fc0b604c021844c03c0060446017c0103c0b6000160080103c005090020040f0300760cc1106c1f008016044130c00f1780c6060010c00f0944460441b008011740c60445c008010c00c616c130080803c0b6060020040f11c4460441b0080f0b80c60601f008010c0446100010c00f094006
  | 6, 0, 4 => 0x1a0180080103c446044060080119c0c60441b1980103c0c60441b0086503c0c604406034020040c60a4130080803c39604406004450940c604c640043003c0c6044240080103c076000130080803c07504c020200f0400b6044140d0010c00c60cc1106c0103c25604406008010c03a604463018050040c604406008011880c6
  | 6, 0, 5 => 0x4c410044c03c0060a4130b00803c0c60446e0080103c0b604406008011b40c6098240080f0d40c606006008010c00c604413018020040b60cc11008010c022604c020204c03c00604413008011b00c60541104c020200f60cc1101805004306044130086b03c0b6044130080102c6a6044130680103c0b6044130080103c696
  | 6, 0, 6 => 0x44130040f1d40b601802004100302f6060021d03003c4460441b1cc020040c604c020140803c0b604c021c80f0400c60080103c3f0400c60441b12c0103c0c604c1f008010400b6098130083e0200c60a411018020200c604406008011c40c6044130080f1c00b60441b0d02103c0c60441309c020200c6090020046f03c396
  | 6, 0, 7 => 0x1802004520400c60541104c0103c2560187f004300400c60447e0087d03c0b6098020040f0380c60441b0047c03c0c61ec11018020040c61e8021e40103c0c6044160080803c0c60447807c020040c6044060080811c0c6044130080f1dc0b60541104c1f0080160cc111d8020040f604c0103c250400b606c020040f0400c6
  | 6, 0, 8 => 0x440210c3003c856044840080103c0b604c240080103c0760a411018010940c604406008830c00c60441309c010940c6044400080103c0b60441b0088203c0c6044130083e0200b6044060084d0d40c604406008810c00c604413034020040c6200130140103c0b60441b0082103c0b604406020300940c60cc1101802004456
  | 6, 0, 9 => 0x44160040f0940c600011018020040b504406004470940c601802208300400c604406008012340c604c020200f02c00604406008012300c60440222c011140c606c021e40103c0c604c020c00f2280c604413008810c04f60088910c3003c8860441607c020040c6044870080103c176044020043003c866090020044503c396
  | 6, 0, 10 => 0x80803c380002f60441b24c020040c60441f018020040b6044130086103c0b604402028011140c604406008490c00c6060020040f110926044132440103c0b6044900087d03c0c60441b0083e0040c604c0223c0803c00604413008012380b60441b034020040c606c020840f0400c604c020048903c0b6098130080803c0c6
  | 6, 0, 11 => 0x4413274010c00f604c022703003c0c6044020040f0e00760cc2904406008016044060d0010c00c60cc1104c27008016044060080126c0c6044130040f2680b604c020200f2640c6044980047c0c00c6044130049703c0b60cc110180202030604c790046203c96604495018020040c604c020200f2502f6044130080f0d4076
  | 6, 0, 12 => 0x44131040103c0b604413008a20c08860441b0d00803c0c604406008a10c00c60981b0080803c0c60447a0080103c0c60441b008012800c6090020203003c39604406008010002f604c9f0080103c0b600011034020040c504406008300b80c60a011018020040c60441b0080103c396044130080803c0b60441b2780103c0c6
  | 6, 0, 13 => 0x441b03c350940c604402004a603c0c604406008010c00b60cc11018010c0256018020044d0400c60441f034020040c60441b0b00103c0c60441b07c020d40c6008a50043003c0060a4240080103c3960cc11058020040f60441b2900103c9660cc1101802004476000240080103c075098130700803c0c60cc1128c02004456
  | 6, 0, 14 => 0x44132c0af03c0b60441b008010304f6044062b8010c00c6090020040f11c3962b413008010c00f60901f008010c0396044132b03003c0c604cab0080103c0b6044132a8020040b6044130087203c0c604406008012a40c604c2b008010c0a86044020040f0fc0c60a0130680103c006044a7008010c03b60441307c020040b6
  | 6, 0, 15 => 0xa411050340040c604413008010306a60441b0085703c0c60440203c350e00b6090010c00f094396100020048d03c0062cc130080103c0b6044020c0350880c60441b0084a03c0c60441b008510040c604c02224b203c88604406014300d40c6044130040f0940b60441b0080803c0b60441b07c340040c6044132c4020040c6
  | 6, 1, 0 => 0x4413008012e40b6060020c00f0d44462e0130ac020040c60441b07c020040b604414008010c00c6044340040f0e00b604413008b703c8860440d008010c00c6044130d00103cb6616c1b0080803c0c6100020c00f0d4006044b5008b403c0c60440612c010c00c6044130d00f0d40b6044061fc010c00c60441b0085803c0c6
  | 6, 1, 1 => 0x441b018020040c6008010c00f2fc0c6044132f80103cbd6044020840f0fc0c604406008820c00c60441307c020840b604406008450d40c60cc1106c0203c3560441b0700103c0c60441b2f0020040c60441b0040f0940b606c020200f0400c604c022ec0103c0b6044ba0d00103c0c6044060047c0c00c604c020040f040076
  | 6, 1, 2 => 0x7411018020040c604402004220302f6018021e4010c00c60441b0080f1c00c6090021203003c396044ba0080103c0b604406014010302f604413008010c0c260cc1106c340040f604c02020c103c0c604402260010c00c614c330441b008016044130084803c0b60441307c050040b6044130840f0940b604402300010c00c6
  | 6, 1, 3 => 0x441b0080f1dc0c604c0203c350400b6044023180103c0c604406004303140c604406008010c0a8604406014011480c6100020040f0002f60cc111700200430606c0103c250400c604406008013100c604c020f8080002f60441b0040f1d40c604406008c30040c606c020140803c0c606c1f008010400c6098240080103c0c6
  | 6, 1, 4 => 0x80103c380400b60541104c0203c3562001b0140103c0c6060020040f1102f6008010c0220400c604413008cb0c0ca601805004300400c604cc9008011480c606002004a903c44604c2b008081480c6044133200103c9660440231c0103c0c604c021e4010c04f604431008010c00c6090020040f2640c604402004520880c6
  | 6, 1, 5 => 0x4406008010c0396098240700103c0c60a411018020d40c6054110080103c386044d2008010c00c60441309c020d40c60a0130080803c00604413008d103c0b6008013403003c006044cf008ce0c00c604c340040f0400b604402028081140c6044133340103c0b60441b0083e0200c604406008013300c6044131cc340040b6
  | 6, 1, 6 => 0x44133640103c0b604c020200f000d860981307c020200c604427008010e00c60440235c3003c0c6358020043003c0c62e011018020040c606c020200f030006044d50080103c17604c021840f0002f63501106c020040f60541104c340040f608c2804c020040f60604b0043003c44604c790040f2582f60441b0080103cd36
  | 6, 1, 7 => 0x1802004450400c6098130200f0940c606c020048903c0c604406008013700c60cc1b0080103c1060a411018340040c6044160080f0d40c604406008470d40c6044060b0010c00c60440600801030db604413008da03c0b6098130080803c076044840082103c0c60441300801148ca604406290010c096604c180080103c0b6
  | 6, 1, 8 => 0x441b0040f2680c604427034020040c604402004e30fc0c60a0130040f094006044133880103c0b60441b0086103c0c61ec33044060080160441b2440103c0c6044060c0350940c6044e10080103c4460a41307c050200c60441b008012380c60a01307c0200400604413008e003c0b60441337c020040c604413008de03cdd6
  | 6, 1, 9 => 0x10002004e803c0060a411018020040b604406008080302f60441309c020040b6044130080103c07639c130080803c0b604406008570c00c60a4130082003c0c6044020200f0fc0c6044e607c020040c60441307c020200b60441b0080138c0c6044060084a0c00c604c410040f0002f6044130080f3940c604406008013900c6
  | 6, 1, 10 => 0x4406008081480c604413008570c04f6044020044d0880c6044130088303c0b604406014011340c60441b1040103c0c6018050043003000632406008010c00c616c06008080c00c604c023ac0103c006090020040f0e4ea60ac06008080c00c604406008e90c00c606c9f0080103c0c6044130200f0940b60441b0080803c0c6
  | 6, 1, 11 => 0x4c05004300004f60441307c010940b604c050040f3cc2f60441b07c020040c60cc11018020c035604406008f20c00c6044f1008011480c606c02004f003c0c60441b008ef03c88601802020300400c60cc2604c020200f60441f008010fc0c604413008ee03c0c6054130080103c106044ed3b00103c0c6044160080103c0b6
  | 6, 1, 12 => 0x8013d83003c44604406008210c00c60441b008f503c0c60441b0040f0940c60a411034020040c609002004c103c0c60441b2c0af03c0c6044130700103c07604406004250302f60a406008010400c604402004f40c00c604c27008010400c60441b0080103c0760441b2a8020040c60440103c250fc0c604c022080f0400b6
  | 6, 1, 13 => 0x4402004300880c60441b0d00f0d40c63ec18008010c00f604413008fa0c00f604406008301c00c6044130080f1380b6090020c00f0d4396044130084903c0b604413008f903c0b604406008010c0ca604406008013e00c604406008011bc0c6044130080f0d40b6044020040f3dc0b60a411050020040c6098130080f0b80c6
  | 6, 1, 14 => 0x44130043003cff604406008013f80c6018010c0250400c604413008080c0c2604c020040803c076044fd008010c00c60781104c020040f604406004303f00c614c1104c020040b604406008012c80c6254240080103c396044020040f0e00b6058020040f0400c6008c70048903c0c604406004520940c601802004470400c6
  | 6, 1, 15 => 0x4413008011740b6008010c00f40c006008010c00f038396044760080103c0c620006014010c00c604406008014080c604406008c30200c604c1f014010002f640424008010c00f6044130080f0b80b60441307c020042a60441b008012e40c604406008014000c6100020043003c006098240080803c0c6044160083d03c0c6
  | 6, 2, 0 => 0x982407c020040c6009070043003c4460441b07c050040c60441b0840f0940c60441b0080103cb660cc1106c020040f60cc11018020042f6418150441300801604505018020040c61e4420043003c966044020050403c0b6060021283003c4460cc110080103c3f60441b07c020840c60441b0080f0d40b6060020043003c446
  | 6, 2, 1 => 0x450a0080103c17604406008081340c6098240040f0940c60cc110180200452604427018020040c60180202030030006008083403003c006044010c00f4240c6044020040f0e06960441b0d00103c0b6098240080103c0760441b0080103d086044130086503c0b60183c008010c00c60441b0083603c0c60441b0084803c0c6
  | 6, 2, 2 => 0x44431f03003c88604c02020300004f604406008610c00c6044131cc020040b6044130083003d0b60441312c0103c0b606c0203c350400c604405004300880c6044130d02103c0b6044d2104010c00c6044130082103d08601802004890c00c60cc06008010c01061501b0080103c006044020840f0e00b6090020040f0e42f6
  | 6, 2, 3 => 0x44060044d0940c604c020040f43c0060541104c020040f60441b008d103c0c604c020210e03c006044130083d03c0b6044130047c03c0b606c340040f0400c6058020040f0300060441b3340103c0c604402005000880c60441b1cc340040c604406008014340c639c240080103c0b604c020040f0400b604d0c0080103c006
  | 6, 2, 4 => 0xa0160080103c00604513018020040c60cc26090020040f604406014011140c604406009120c00c604406104010c00c604c020043003d116044130080803c0760441309c020040c644009008010c00c6044130088203c0b604413048020040c6044160080103c0060cc1106c020840f608c130080803c2f604c020200f030076
  | 6, 2, 5 => 0x444215c3003c966045170043003c0c6100020044503c006044a3008011140c60441b008e003c0c604c021e40103c0b6044020c00f4580c604406008ef0c088606c020040f0400b604c1f008080002f604413008014540c60441b0080103d146098240083603c0c604406008011300c606c180080103c0c604402004450880c6
  | 6, 2, 6 => 0x44130083e0040b60441b07c020200c6060020044503c446044020040f0640c6098020200f0e00c60a0130080f0d400604c020840f0400b60441307c02004076044b0018af0c00c604413008014680b60541106c020040f604406008014640c60441b3880103c0c604c0803c250002f6044160080103c0c604c010c00f4600c6
  | 6, 2, 7 => 0x47c06008010c00c60a0020040f0e00060441b0200f0940c6044024780103c0b60541104c020840f60cc11018020044d604d1d008010c00064181104c020040b601802004101c40c60441324c020040b6044130040f09407604413008014700c60441b09c020040c639c1b0080803c0c6044020048e0e00b60440646c010c00c6
  | 6, 2, 8 => 0x45230080103c0b604463018020040c6044020200f0e00b6488130080803c0c6044132780103c0b604402020300880c60a411018020840c604c160080103c00604406014080c00c60441346c010c04f60441309c020840c604521008010c00f60441b0088303c0c60452017c0103c0c609811018020040c6100021843003c006
  | 6, 2, 9 => 0x44130b00103c0b60441307c020d40b604c022240f2202f604406008010300b606c022080f0400c60441b07c010940c6100020203003c00604c020048f03c0060a411008010880c604d1f008010c04f6044160680103c0c6044130d00803c0b60a411018050040c6044fd008080c00c60441309c050040c604413008012800b6
  | 7, 0, 0 => 0x441b0080f0d40c60001104ca40c00f0d496700011008010c00f0e039700128044130080103c0c7000290440203c350e00c70001104cb049c3003c0c7000130047c0c00f0400c70001104c011300f0940c700011498010c00f4940c7000292cc130080103c0c70001121c1b0080103c0c7000000cc11018020043060001104c023bc0f11c88700054100020043003c0070001104c1f008ef0c088700011490020043003c0c7
  | 7, 0, 1 => 0x1104c02004300312c700026044130080803c0c70001104c02004304ac0c70001104cef0c00f0948870001104c02004a026c0c70001104caa0080111c0c70012a044130080103c0b70001104c2c0c00f0d40c70001104c0203c35030db70001104ca41243003c9670003304c02004890c00f700013008790040f0302f70001104c2b008011480c70005404c020044503c00700011354130080103c0b70001104c024a40f0d40c7
  | 7, 0, 2 => 0x1104d2f008010c00c70001104cb02bc0f11c0c70002804c020040f0300070001104cb007caf0c00c7000130084503c350400c70001104c024b8080c00c700011240130080103c0c70003304413008010c08e70001104c023700f0d40c70001104c020c00f4b40c70001104c020040f02cbd70001106c023bc0103c0c7000020050203c380400c7000330441328c0200430700029044130d00f0d40c70001104c1f008014640c7
  | 7, 0, 3 => 0x1104c630080803c0c700011290010c00f0e09670001106cb00080103c0c70001104caa004300940c700011008014c40f0e00c7000330441f018020043070001104c02020302e40c70003304413008610c00f700000044130080103c0b600011008430c00f0d40c700013008820c00f0400c7000130083003c2e0300070001104c020048d03c0c700011008420c00f0d40c70013004c020043003c0c70010104413008010c00f7
  | 7, 0, 4 => 0x1104c02004304d80c700028044130080103c0070001306c020040f0400c7000110080f11c350e00c700135044130080103c0c7000110b0010c00f0e00c7000110080103c38030db700013008010c1340400c70001107c020c0350e00c700000090020043003c3960007b0cc1104c0203c3570001104c020040f4cc0c70001104c024c83003c0c70001106c0217c0103c0c700011018a4008010c00c70001104c1f46c010c00c7
  | 7, 0, 5 => 0x13904c020203003c0c70002904413008012e40c70001100801238380302f7000130083003c2e1c00c70001121c020044503c447000020044503c380400c70001104c020f8010302f70001104c020c0350304f70001104d380043003c0c7000290441b07c020040c70001307c02004101c40c700011008010c00f3dc0c700011008013700f0e00c7000000441b0d00103c0c60001104c020053703c0c700029044340040f0e00c7
  | 7, 0, 6 => 0x1104c020053d03c0c7000290441b0040f0940c7000130040f094101c40c70007b0cc110080103c387000110080103c380313c70001307d1f008010c00c70001104c020c00f1380c7000110093b0c00f0e00c70002904c022ec0103c0c7000110c00f0d4250e00c70001104c02144300d40c70001104c020200f0300b70001104c021243003c0c70001104c93008010302f70013a04413008ef0c00f70001104c020040f02c887
  | 7, 0, 7 => 0x1104ca4004301749670001104c1f014080c00c7000130080103c100314070001106c020042103c0c70001104c020040f26c0c7000114fc06008010c00c70001104ca4008010c04f700029044130080f0d40b700011008010c0380304f70001104c020043003d3e7000260441307c020040c70005404c021843003c0070007b14c3304413008017000111f8021f46d03c0c70001106c020040f03000700011254130080103c0c7
  | 7, 0, 8 => 0x13008080c00f03145700026044130040f0940c70001104c6307c020040c70003304413104010c00f70001106c023b00103c0c70001104d440c00f50c0c70001104c0223c0803c0c70001104c02004472e40c7000110084a0c00f0e00c70001100851004300e00c7001420cc13008080c00f700026044130080103c07700013008c30040f0400c70001104d410080103c0c7000110180200430030447000290441307c020840c7
  | 7, 0, 9 => 0x13060020044503c0c7000110080803c380302f70001104c021600f26c0c7000290441307c050040c70014b04c020203003c0c7000130083e004300400c70001104c632a8020040c700029044130840f0940c70001104c020040f0e42f70014a044130080103c0c700149044130080103c0c70001104c010c00f5200c70001104c020c00f51c0c700011008570c00f0e00c700029044130080103cb6700011008010c1460e00c7
  | 7, 0, 10 => 0x1104c1f008010300b700029044130d00103c0b70005404c020203003c0070001104c630040f0940c700029044130080103d0870001104c025343003c0c70001106c020047d03c0c7000111805f0c00f0d40c70001324c02004300400c70001104c020c00f0b80c700011530020043003c44700029044130084803c0c70003304413008011300f7000000441b0080103c0b60000200430238380400c700029044020040f0e00b7
  | 7, 0, 11 => 0x1104c0103c250300b70005404c410043003c0070001104c2c0040f0302f70001104c1f008350302f70001154806008010c00c70002315013008010c00f70001106c020c00f0d40c70001104ca40040f2582f70005b008080c00f0e00c700011544020044503c0c70001104c020043003d5070001104c0153c0f0940c70001104c020200f1580c70001104c020803003c0c700029044ba0080103c0c700011180010c00f5380c7
  | 7, 0, 12 => 0x5404c020044c03c0070001104c025583003c8870001104d550043003c0c7000112541b0080103c0c700011008420040f0302f700033044132c0af0c00f70015404c020043003c0c70001104c0254c0803c0c7000e7044130080103c0b70001104c021200f11c0c70001104c1f008480c00c70001104c1f0140111c0c700000044130082103c0b600029150130080103c00700033044132a8020043070001104c020040f030d87
  | 7, 0, 13 => 0x1104c1f008081140c70001107c02004380302f70001104c480c00f0940c7000110095a1f43003c0c700011009590c00f5600c70001104c06008300d40c70001121c020203003c447000020203003c380400c70001106c020040f26c0c70001104c0f0d4250302f7000e7090020043003c39700013008010c00f0403970002904c0203c350400c7000111801b0080103c0c7000110087d0c00f031577000110080110c0f0302f7
  | 7, 0, 14 => 0x5b04406008010c00c7000330a41106c020040f70001104c02570010c00c70003304c020040f0407170001106c02004af03c0c7000110ac06008010c00c7000530cc1104c020c03570001104c020040c13c2f70001104c1f008520d40c70001106c340043003c0c70001104c021bc0f0d40c70015b04413008010c00c70001104c020206203c0c70001104c021943003c0c700033044020c00f0d43870001104c1f008011400c7
  | 7, 0, 15 => 0x110040f094380302f70001104c021280f0302f70000006c020040f0400c600013290010c00f04096700029044131cc340040c70001104c02144010302f7000290080103c380400c70001104c1f008011580c70008004c0520c3003c0c700011008a50043003c0c700160044130095f0c00f70005404c020040f11c0070015e04413008010c00c70005404c1f008010c00070001106c020055d03c0c70001104c02128a903c0c7
  | 7, 1, 0 => 0x1104c0215c0f0302f700011008210c00f0e00c7000e70902c0043003c0c7000130080f11c350400c7000130b0010c00f0400c70001101802004300e00c7000130080103c10030db70001104c020840f26c0c70001307c020c0350400c70001104c1f164010c00c70001106c020040f03096700029044133340103c0c70011004406008010c00c70001104c02584080c00c700029044870080103c4470001104c081140f0940c7
  | 7, 1, 1 => 0x2904413008d103c0c7000330981104c020040f70001159c020043003c0c7000530cc11008010c03870001104c0103c560940c70001107c02004520e00c70001104c020040f0316670001104d650c00f0940c700011008011bc0f0e00c700011009640043003c447000111b8020040f26c0c70001104c020040f58c0c700013008013700f0400c70005404c010c00f0940070002904c340040f0400c70001104c025880103c0b7
  | 7, 1, 2 => 0x110083003c700e00c70001104c010c00f5ac0c7000130c00f0d4250400c70001104c02004305a80c7000330a41104c020840f70001104c02004520304f70001104c0220c4503c0c70001104c0230c3e0040c700002004430c00f0400c70001101802004300400c70001104c340843003c0c70001104c020c00f5a40c70001104c020200f5a00c700002108010c00f0400c700028044130680103c0c70001104c022c80f0d40c7
  | 7, 1, 3 => 0x1121c020040f11c447000330441318c020040f70001121c1f008010c04470001104c020206d03c0c7000020040f11c380400c70001104c73008010c00c70001f008010c0380400c70001104c025b83003c0c70016d044130080103c0c70007b0cc130080103c1070003304413008010c0b9700026044130083603c0c700013060020203003c0c70001104c4b0043003c0c7000800441b0080103c0c70001104c02004300316c7
  | 7, 1, 4 => 0x1104c020200f1c40c70001300851004300400c7000115cc020043003c0c7000330457204c020040f70001101802004300303b70001106c020043003c0b700011008012c80f0e00c70001104c6307c050040c70001104c010c00f5c4967000115c0020044503c0c70001104c1f008011880c700013008010c0100304f700011004431f03003c0c70001104c020040f5bc0c70005b04c020200f0302f70001104c4b1283003c0c7
  | 7, 1, 5 => 0x1104c011f03003c0c700013008010200f0002f700029044130080103d1470001104c011880f0940c700013008570c00f0400c70001106c020040f0940c700033044130080103c0b700013008821140f0400c70001104c1f004450940c70008004c050c00f0d40c70001121c010c00f0944470001104c024080f0d40c7000010c00f094380400c7000130084a0c00f0400c70002904c180080103c0c7000111805f0040f0302f7
  | 7, 1, 6 => 0x1104c020843003c0b700033044130080f0d42f70001104c020200f5dc0c70001104c05004301740c700011008c30200f0e00c7000115d8021f43003c0c70002904413008e003c0c700011100020c00f0d40c70001104c5f1243003c0c70001104c020040f0301770001104c025d4010c00c70002904c020040f0400b7000130080803c100302f70001104c025d00f0d40c700013008010c00f1540c70001104c02004502e40c7
  | 7, 1, 7 => 0x1104c022083003c0c700013060020040f11c0c700033044130097d0040f70001104c020045d5f00c70001106d7b0080103c0c7000130601f008010c00c700080014010c00f0e00c700013008082340f0300070001101802014010c00c70003304413008480c00f70001104d7a008010c00c7001790441b0080103c0c700011008014080f0e00c700013009780203003c00700013290790043003c967000330441307c05004307
  | 7, 1, 8 => 0x3304413008081140f700033044020040f0e02f70001104c02004304d00c7000021e4420043003c0c70001104c06008010302f70001104d80008010c00c7000150a41104c020040f7000110083e020300e00c70001104c02028080c00c70007b044130080803c0c70001104c020057f03c0c70001104c1f008011b40c70001104c021244503c0c70001104c020040f0fc0c70001104c02004305f80c700029044133880103c0c7
  | 7, 1, 9 => 0x1104d840043003c0c70001104d83008010c00c70001104c011b40f0940c7000290441307c020200c70001104c1f008011c40c7000530cc1104c020042f70001121c06008010c00c70001104c020d00103c0b70001106c020040803c0c700013060010c00f0940c700026044240080103c0c70001104c020c00f6080c700000098130080803c0c60006017c010c00f0400c70001104c1b0080103c0c70001104c02020306040c7
  | 7, 1, 10 => 0x11018023bc010c00c70001104c020058903c0c70001307c02004100302f700013008790043003c0c700013008016203003c0c70001104c0261c3003c0c70001104c02004300318670001b008010c00f0400c70001104c0203c700302f700033044130080103c56700013008010c00f6140c7000290441309c020040c70000004406008300d40c6000e70a4130080803c0c70005304413008011140c70001104c020040f34c9b7
  | 7, 1, 11 => 0x1104c020040f6380c7000111f81b0080103c0c7000020203003c380300070001104d8d0080103c0c70001104c010c00f6300c700011490020203003c0c70001104c06008011480c70018b04c020203003c0c70001104c02004306280c7000000a0130080103c0060001104caf0c00f03085700013008890c00f0d40c700029044130200f0940c70001104cb01f03003c0c70001104c0103c251c40c70003304c020c00f0d4107
  | 7, 1, 12 => 0x11648130080103c0c70001106c020040f0301770001104c1f0080811c0c7000130040f094100302f70001104c02004300303b70001104c0230c0103c0c70006804c180080103c0c7000112c006008010c00c7000130087915c3003c0c7000115d8020044503c0c70001104c02644830c00c700170008010c00f6400c700013008080c00f0309470001104c0263c3003c0c70001104c021140f0b80c70001104c020c08e0d40c7
  | 7, 1, 13 => 0x330441307c02004457000e7090020046f03c0c70001307c02004520400c700013008011bc0f0400c70001307c7f004300400c700002004890c00f0e00c70001104c02004451740c70001104c020040f6500c70001104c02020300312c700033008010c00f0e010700013008210c00f0400c70001301802004300400c700029044130088303c0c70007b0441307c020040c70001104c020059303c0c70001107c06008300d40c7
  | 7, 1, 14 => 0x19a04c020043003c0c70001104d99008010c00c700011009980043003c0c70001104c0265c3003c0c7000130083003c700400c70007b044130040f0940c70001104c1f008810c00c7000111f8021f40f0302f700000044130080803c0b60001106c020040f0fc0c70003304413008011880f70001104c0803c470940c70001104c020208d03c0c70001104c1f020300940c700196008010c00f6540c7000530cc13008010c0107
  | 7, 1, 15 => 0x290441307c010940c70001104c0220c0f11c0c70001104c020f8080302f70001104c1f008830c00c70001129c06008010c00c70001101802004300304f700054044130080103c0b700011674020043003c0c70001104d9c0043003c0c700013008080c00f00044700011018020043003000700033044130044503c2570008004c050040f0302f70001104c2c0043003c39700011008610c00f0e00c7000110080166c0f0e00c7
  | 7, 2, 0 => 0x11008015583003c4470001104c830c00f0940c70001104c492bc3003c0c70001368c021e40103c0c70001104da20047c0c00c70001104c02005a103c0c700013060021d03003c0c70001104c026803003c0c70001104c020043067c0c700011100020040f0302f70001104c020040f0d40b700011090020204503c0c70001104c016783003c0c70005b04c0230c0803c0c700013008012c80f0400c70002904c022080f0400c7
  | 7, 2, 1 => 0x1104c02004306940c70001104c1f008012300c700011290420043003c9670001104c020200f26c0c70003304413008011b40f70001104c020043003c3970008004c010c00f3140c70001104c020040f6900c70001104c1b0082103c0c70001104c410c00f0d40c70001104c9e0043003c0c70001104c011f0b203c0c70005b04c020f8080c00c70003304c18008010c00f700011254130080803c0c700029044020040f3dc0c7
  | 7, 2, 2 => 0x1148c020043003c0c70001104c021300f0d40c70001104c1f004470940c70005304413008080c00c700013008820203003c0c70001307c02208300400c70001104c1f008012340c700011008016a00f0e00c700011018020047d0c00c70001104c02004300004f700013008c30200f0400c7001a704c020043003c0070007e0087d0c00f0400c700029044130084903c0c70001104c02005a603c0c70001104c020040f3cc2f7
  | 7, 2, 3 => 0x4406008010302f600033045ab04c02004307000330a41104c020200f70001104c026a83003c0c700033044130080103c717000111809317c010c00c70001104c340203003c0c7000130080803c0c0002f700000044020040f0fc0c60012a0441b0080103c0c700013008014080f0400c7000000441307c020040b600029044130080f1380c70001104c02004302800c7000130088203c470400c700013008796a43003c0c7
  | 7, 2, 4 => 0x44130040f0940b600028044130080803c0c700011008013403003c0c7000132083003c250400c70001104c012340f0940c70001104c020052903c0c7000000441b0080103c0c60001104c4b0044503c0c70001104c020c00f6b80c7001ad044130080103c0c70001104c02004306b00c7000130083e020300400c700015044130080103c0b700011104010c00f0e00c70001104c020053103c0c70002604c240080103c0c7
  | 7, 2, 5 => 0xe7090020044503c0c70001104cb00c00f6c40c70001104c021240f11c0c70001104caa008300d40c70001104c1f008490c00c70001104c0230c2103c0c70001104c026c03003c0c700011008011300f0e00c7000110901f008011140c700013008012240f0302f70003304c020040f0402f70001104c2c0043003c0c70001104c020200f0002f70001104daf2bc3003c0c7000530a41104c020040c700040008010c00f0400c7
  | 7, 2, 6 => 0x1107c06008010302f700033044130080803c4770001106c020040f0308870001104c021840f0302f7000330441307c02020307000112541307c020040c700011008ef0c00f0e0887000116c806008010c00c70001104c02020301740c7000110080110c3003c0c700023044130080103c2f70001104c020040f03007700011008420043003c0c70001118006008010c00c70001104c020048e0302f70001104ca415c3003c967
  | 7, 2, 7 => 0x11018020055d0c00c70001104c016d03003c9670001101802004af0c00c7000110084215c3003c0c70001104c02004306cc0c70001104c011f04503c0c70001121c020040f1109270001104c020200f030d870001104c490c00f0940c70007b0cc1104c020040f70001104c1f0080126c0c70001104c020040f0313c70000004406008011480c600011090011140f0940c70001104c024ec3003c0c700029044130080f0b80c7
  | 7, 2, 8 => 0x1104c0103c2526c0c70001104c020040f031b67000112c0af0c00f0e00c7000113b41b0080103c0c7000330a41104c1f0080170000001802004300400c6000290441b0080f0d40c7000130080f0d4101c40c70001104c020203003c0b700033044130203003c2570001104c1f0d0010c00c700011254130040f0940c70002904413008011740c7000136d4020043003c0c700053044130080111c0c7000112a802004300e00c7
  | 7, 2, 9 => 0x1104db8008010c00c70001104c0203c470b80c70001104c1f008300b80c70001104c026dc3003c0c70001104c0215c3003c0c70001107c06008011480c70001104c02004305180c70001104c93014010c00c70001104c02020a903c0c70001104c022084503c0c70005304413004300940c7000280441307c020040c70001104c240080103c0b700087060020043003c4470001104c021283003c0c7000110180200430030967
  | 7, 2, 10 => 0x13008610c00f0400c700028044130040f0940c70001104c02005bd03c0c70008004406008010c00c7000116f0010c00f6ec0c7000020040f0e0101c40c700026044130080f0d40c700013008016e80f0400c70001104c06008011340c7000111805f004dc03c0c700013008016e40f0400c70001104c021603003c0c700013008010c08e0400c7000330a41104c0103c2570003304413008830c00f70001104c1f008010002f7
  | 7, 2, 11 => 0x13008010c00f7040070001104c020046f03c397000130080103c107000c7000290441b0d00103c0c70001104daf6fc3003c0c7000112c00210c3003c0c7000330441307c020044770001104c0103c250002f7001280cc1104c020040f700029044130086503c0c70001104c3003c2e0940c70001104c025e03003c88700013004891f03003c0c70001104c020045d11c0c7000116f8020043003c0c70001f01802004300400c7
  | 7, 2, 12 => 0x1104c020c00f7200c700026044020040f0e00c70001104c02020305a80c70001104c010c05d0940c700011008010c00f71c0c70001104c0230c3e0200c700013530020043003c00700013008790044503c0c7001c6044130080103c0c70001104c02004307140c70001171006008010c00c70001104c02005c303c0c70001104c630080f0d40c70001104c02005c203c0c70001104c410040f0302f70001104c020c0352e40c7
  | 7, 2, 13 => 0xe70441b0080103c0c70001110002004e803c0c7000000441b0082103c0c60001104dcb008010c00c70001104c02004307280c700029044020840f0e00c70001101802004300940c700011008010c00f0fc0c700011008014088e0e00c70001104c4b0203003c0c700033044130040f11c2570003304c022083003c1070003304413008012340f7001c904c020203003c0c70001104c1f008010c00b7000330441307c010c0257
  | 7, 2, 14 => 0x1104c010c00f0940b70001104c010c00f7400c70001104c2c0046f03c0c7000e7090020203003c0c70001104c0273c3003c0c700013008080c00f0400c70001118c020040f0e00c700029044130d02103c0c700013009ce0c00f0400c7000334d41104c020040f70001104c1f008012a40c7000110087d0c00f7340c70001104c023bc0f2202f70001104c0203c350300b700011730010c00f0e00c700011008010c0b90e00c7
  | 7, 2, 15 => 0x1104cbe0080103c0b70003304413008490c00f7000115ec06008010c00c70001104c020040f7480c700000098240080103c0c60001104c020f8011140c70001104caa008010302f70001104c630d00103c0c700029044131cc020040c70003304424008011140f70001104c023ac0103c0c7000290441312c0103c0c70001104c024a40f1c00c7001d104c050043003c0c70001104c1f2b8010c00c70001104da30080103c0c7
  | 7, 3, 0 => 0x290441b0080103c0b70001104ca40080103c0b70002904c020040f0400c70001104c020040f7540c70001104c026a43003c0c7000110080103c380300b70001104cb02bc0f0302f70001104c020040f7500c70001104c93008011140c70001104dd3008010c00c700013104010c00f0400c70001104c081f03003c0c700013008c30200f0300070001104c012a40f0940c70001104c1f014300d40c700011008011148e0e00c7
  | 7, 3, 1 => 0x11008084080f0e00c70001104c017703003c0c70001104c340040f0300b70001101802004080c00c700013008011300f0400c700033044130080103c9b7001db044130080103c0b70001104c0200430031da70001104c020040f7640c7000330449504c020040f70001104dd80043003c0c70001104c0275c3003c0c70005404c020048d03c0070001104dd612c010c00c7044130085f0040f0300b8000e70a4240080103c0c7
  | 7, 3, 2 => 0x33044130d0010c00f700011008480c00f0e00c7000110080110cb203c0c700013009de0043003c0070001104c4b0040f11c0c700040008010c00f03000700029044130047c03c0c70001107c05004300e00c70001104c1f12c010c00c70001104c027740103c0c70001106c025880103c0c7000111b8020043003c0c7000110080f0d4380302f70001104c1f1fc010c00c70003304413504020040f7000130083e02030030007
  | 7, 3, 3 => 0x11100020043003c0070001104c02688010c00c700011008017803003c0c7000330a01104c020040f7000e7090020040f11c0c70001104c1b0080803c0c7000e70901f008010c00c700029044130082103c0b70001104c026d03003c8870001104c0203c560d40c7000112d41b0080103c0c70001104c020c00f1c00c70001104c05004300304f70005404c020c00f0d40070001104c0277c3003c0c700013008ef0c00f040887
  | 7, 3, 4 => 0x132c0af0c00f0400c70001104c025882103c0c70001104c010c00f1d40c700018008010c00f030447001e3045e2008010c00f70001104c020040f02c4470001104cef1f03003c88700029044130088203c0c70001101802004300880c700011008081140f0e00c7000132a802004300400c700033044130083003c2e7000117845f0043003c0c70001104c020044503c397000114fc130080103c0b7000111f806008010c00c7
  | 7, 3, 5 => 0x1e904413290010c00f700011060020043003c4470001104c020c00f1dc0c70001104c02004b90302f7001e8090020043003c0c70001179c130080103c0c700013008010c00f7980c70001104de50043003c0c7000110080103c560e00c70003304413008010c05d700013008790203003c0c70001104c011f00f11c0c7000e7090010c00f0940c700054008010c00f0e00070001104c1f0047c0c00c70001104c02004307900c7
  | 7, 3, 6 => 0x1ef04c2b008010c00c7000117b8020043003c0c70001107c02004307b40c70001104c2c0044503c0c70001104c027b00103c0c70001104c1f008450d40c70001104c027ac3003c0c70001121c020c00f0d44470001107c02005020e00c70001104c02004307a80c7000020c00f0d4380400c70001104ca40044503c9670000004406008011340c6000330441b0080103c0c700024008010c00f0004470001104d83104010c00c7
  | 7, 3, 7 => 0x13009f40c00f0400c7000110050203c250e00c7000110080110c4503c0c700011008420044503c0c70001106c020843003c0c70001104c020c00f7cc0c70001104c020050203c0c7000131e4010c00f0309670002904c021e40103c0c70001104c022080f11c0c70001104c1f008820c00c70001104c021880f0d40c7000117c8020043003c0c70001104c027c40103c0c7000117c0020044503c0c70002906c020040f0400c7
  | 7, 3, 8 => 0x11008011880f0e00c70001104c93008080c00c700033044130095c0043070002604c020040f0400c700011100020043003c0c70001107c02004450e00c70001107c06008011340c70003356c1104c020043070001104c820c00f0940c700011008080c08e0e00c70001104c02004522e40c70003304413008012a40f700013008610c00f0300070001104c020c00f7d40c70001104c1b07c020040c70001104c4503c350940c7
  | 7, 3, 9 => 0x1104c020043003cd3700029044130083e0040c7000117e0020043003c0c700013008790040f11c0c70001104c021200f0302f700013008010c0b90400c70001307c021e4010c00c700011210020043003c0c70001106c020d00103c0c700013008080c00f7dc0c70001104c1b0040f0940c70001104c1f014010302f70001104c02004450304f70002904c020840f0400c7000117d81f008010c00c70015e0cc1104c02004307
  | 7, 3, 10 => 0xd404413008010c00f7000117f4027f03003c0c70001104c021b40f0d40c7000290441324c020040c700011008010c00f40c0c70001104c086783003c0c70001104c02005fb0c00c700013060020c00f0d40c700029044020048e0e00c70001318c020040f0400c70001104c020c00f7e80c7000110044503c250e00c70001104c021284503c0c70001104c027e43003c0c7000130088203c101c40c70001104c02144011140c7
  | 7, 3, 11 => 0x1104c020203003c3970001104c0203c351c40c7000130080103c100300b70001104c020c00f8000c70001104c02004300880c7000330441312c010c00f70001104c06014010c00c70001104dff0043003c0c7000020048910c3003c0c7000131e4010c00f0940c70005b044130080103c0b70001104c1f008c30040c70000004c020200f0002f60001104dfe0c00f0d40c70001104c0215c4503c0c7000114281b0080103c0c7
  | 7, 3, 12 => 0x5b04c020204503c0c700013008012243003c0c70001104c7c0c00f03088700013104010c00f0300070003339c24008010c00f70001100801238470e00c700011008011b40f0e00c70001104c020f80111c0c70001104cc30040f0940c70001104c020043003201700018008010c00f0e00c70001104c020040f0e00b70001104c1f004303140c70005404c020040f0002f70001104c1f008010c0a870001104c1f014011480c7
  | 7, 3, 13 => 0xe7090021203003c0c700029044130080103c39700013008010c00f8180c70001104c020040f03205700013008480c00f0400c700029044132780103c0c70001104ca3008010c00c70001307c05004300400c700000044130080103c0760001104c020040f0400b700011008010c2040e00c70001104c020c00f80c0c70001104c930080111c0c700013008080c00f1c00c7000130080f0d4100302f70001104c02004308080c7
  | 7, 3, 14 => 0x29045230080103c0c700033044130047c0c00f70001104c021843003c0c70001100430238250e00c70001104c020059b03c0c700011008083403003c0c70001104c910043003c0c7000000441b0080803c0c60001104ca40203003c96700029044020200f0e00c70001104c3e004300940c7000110180200430030887000111805f0044503c0c7000110080103c381c40c700013100020043003c00700015044130080103c0c7
  | 7, 3, 15 => 0x540441b0080103c0c700013008081140f0400c7000020040f0e0100302f700208044130080103c0b70001104c02020dc03c0c70007b044130080f0d40c70001104ce20040f26c0c7000117f4021f43003c0c700029044130d00803c0c70001121c02004a903c4470001104c93004300940c700013008010c00f81c0c70001104c2c0203003c0c70001104c020200f030db70002904413008012800c70001104c1f008013300c7
  | 7, 4, 0 => 0x11008010c20c0e00c7000290441307c020d40c70003304413008820c00f70001106c020040f0d40c700029044132900103c96700033044130084503c35700013060020043003c447000110080810c3003c0c7000111f8020c00f82c0c700033044020050203c3870020a04c020043003c0c700011008420203003c0c70001104c010c00f2680c7000118241f008010c00c70001121c020040f1102f70001104c020044c03c007
  | 7, 4, 1 => 0x29044021080103c0c70001104c02020300304f7000117a0020043003c4470001104e100043003c0c70007b044020040f0e00c70001104c020043013c8870001300a0f0c00f0400c7000110080803c470e00c7000111645f0043003c0c70001107c02020300e00c70007b0cc1104c020200f700011838020c00f8340c70001104c020040f11c39700029044130b00103c0c7000130080103c560400c70001104c1f008010c0397
  | 7, 4, 2 => 0x1104c0203c2e5dc0c70001104d0c0080103c0c7000132c0022243003c0c700033044020044503c3870001104c010c00f094397000b80441307c020040c70001104c02005a803c0c7000290441303c350940c70021104413008010c00c70001104c06008011140c70007b14c1104c020040c700029044020044303c0c700011008011140f6540c7000330441306c020040f70001104c027383003c0c700011108010c00f030967
  | 7, 4, 3 => 0x11008010c2140e00c70001306002004a903c0c70001104c02644010c00c70001104ca40040f11c9670014204c020203003c0c7000000441b07c020040c60001104c1f290010c0967000290441f008010e00c7000530cc1104c020044570001184c06008010c00c70001104c016980f0940c70001121c4b0043003c447000110203003c250e00c70001104c020140103c0b70001104e12008010c00c70001104c02144080c00c7
  | 7, 4, 4 => 0x1104c02004a20c00c7000290441307c340040c700011008ef10c3003c88700013060020040f0302f70001104daa0c00f0940c70001104c021140f1c00c70001104c2c0040f11c0c70001104c410043003c0c70001104c1f008470d40c7000118581f008010c00c70001104c1f0b0010c00c70002904413008010304f70001104c028540103c0c70001104c1f00801030db70003304c021e4010c00f700013014010c00f030f37
  | 7, 4, 5 => 0x290440103c250e00c700029044130084a03c0c7001ef04406008010c00c70001104c020210e03c0c70002904413008510040c70001104c028683003c0c700011008830c00f0e00c70003304413634020040f70001104c020c12b0d40c70001307c02004450400c70001117c010c00f8640c70001104c1f008013700c700013008010c00f86145700087008010c00f04044700011008010c00f85c0c700029044130080803c0b7
  | 7, 4, 6 => 0x29044130085703c0c7000e704406008010c00c70001101802004302e40c70001104c0f11c350940c70001104c022340f0d40c70001104c0103c25030db70001104c1f0c0350940c70003304413008c30040f70001104c020040f43c0c7000110080110c0f11c0c70001107c02004430c00c700011008420040f11c0c7000000441b0040f0940c60001121c130080103c0b700013008011880f0400c70001107c02108010c00c7
  | 7, 4, 7 => 0x1104c023bc0103c0b700011108010c00f0940c70001104e13008010c04f700029044130085803c0c70001104c02021c203c0c70001107c02004470e00c7000130044503c250400c70001104c013700f0940c700013090020040f0002f70007b0cc1104c1f0080170001187006008010c00c70001104c0286c3003c0c700000044130080f0d40b60001104dd6008010c00c70001104c570c00f03096700011480130080103c0c7
  | 7, 4, 8 => 0x11008012340f0e00c70001104c021440111c0c70001107c010c0250e00c7000330441324c0200430700028044160080103c0c70001104c1f0084a0c00c70007b0cc1104c0103c2570001104dcb008080c00c70000004402004300880c6000130604b0043003c0c7000330440200430238387000111805f0203003c0c70000004406014010c00c600033044130083e0043070001104c02004470304f700011004430c00f0940c7
  | 7, 4, 9 => 0x1104c020043003e2070001104c1f008570c00c70001104c010c0250304f70001104c020061f03c0c70001104c0217c0103c0b70005b0a4130080803c0c7000111f8021f44503c0c70001104c010c00f87a1d700000044020040f0e00b60001104cb00080103c0b7000110040f11c250e00c70001133c06008010c00c70001104c021280f11c0c700011090021140f0d40c7000330441366402004307000022083003c380400c7
  | 7, 4, 10 => 0x110080103c388900c70001104c46008010c00c70001104c51004300940c700011254130080f0d40c7000290446017c0103c0c70001104e230080103c0c7000290441307c020040b70001104c1f008080302f70022204c020043003c0c700013008011b40f0400c700000044130d00103c0b60001104cb0144af0c00c70008004c050044503c0c70001104e210043003c0c70001104c0215c0f11c0c70001106c020203003c0c7
  | 7, 4, 11 => 0x118a0130080103c2f70001104c1f008e90c00c70001104c570c00f0940c700011100020044503c0c70001107c02004300880c70022704413898010c00f70001104c0203c3526c0c700000100020043003c0060001107c06014010c00c70001104c020f8081140c70001101802588010c00c70001106c240080103c0c70001300801224b203c0c70001104e250043003c0c70001104c4a0c00f0940c700029044020040f0fc0c7
  | 7, 4, 12 => 0x1104c06008080c00c70001307c05004300300070005b04c020200f11c0c7000133241f008010c00c70001104c020040f02c0070005b04c1f008080c00c70001104c340c00f0d40c70001307c2b008080c00c70001185802004302e40c700029044130040f0940b70001104c0803c250302f70001117c010c00f0322a70002904c020200f0400c700011008490c00f0e00c70022904c020043003c0c70005304413008300d40c7
  | 7, 4, 13 => 0x110080103c3826c0c700013009f10048903c0c70001104c1f008081480c70001104c020206f03c0c700000060020043003c446000111a0130080103c0c70001104c027d03003c0c700013008790046203c0c70001104c028b43003c0c70001104c020042103c0b700033044020203003c3870001104ce10080103c0c700011254020040f0e00c70001104c025e03003e2c70001104c0103c258ac0c7000330a41104c0203c357
  | 7, 4, 14 => 0x23304c050043003c0c70001104caf0c00f8c80c70001104e31008010c00c70005304402004300e00c70005b04c080c00f0940c7000110080110e3003c0c70001300a2f0203003c0c70001104c0203c350002f70001104c0220c0f0302f70001104e2e0043003c0c70001104c021203003c397000111805f0040f11c0c7000111801f17c010c00c700028044130080f0d40c70001104c027740803c0c7000530cc1104c02020307
  | 7, 4, 15 => 0x1104c02004b703c0c7000000cc1106c020040f6000130080803c470400c7001ad0cc1104c020040f7000330a4110080103c3870001307c02020300400c70001106c1f008010c00c70001104c02004308d40c7000110d0010c00f0e00c70001104c02005022380c700013008081140f0300070001104c024b8010c00c70002904413018020040c70001104c340040f26c0c70001104c028d03003c0c700011008011140f0380c7
  | 7, 5, 0 => 0x33044130080103cdb70001300a380043003c0c7000330441307c020c0357000530cc29044130080170001104e370080103c0c70007b04c020040f0400c70001104dcc0043003c0c7000290446e0080103c0c70000004406008011140c60001104d1d008010c00c70014a044020040f0e00c700011008430c00f0308870001104c020c05d0d40c70003304406008010c00c70001104c020048d03c0b70001104c02004308d80c7
  | 7, 5, 1 => 0x110080103c380002f70003304413008013700f7000110083003c2e0e00c7000330a41104c340040f70001104c020047d03c0b70001104c02020b203c0c70001104c020040f02cdd70001104c630080103c0c700028044020040f0e00c70001112c010c00f0304470001104c02124301740c70001104c022080f1c40c700033044130080f11c357000138e8020043003c0c700033044130b0010c00f70001104c02004308e40c7
  | 7, 5, 2 => 0x1104c020040f2640c7000130088203c100302f700011100021843003c0c70001104c1f004250302f700011008420063b03c0c70002904c1f008010400c70003304402004430c00f7000115c8130080103c0c70001104c020040f2502f70003304402108010c00f70001104c2c1203003c0c7000130203003c250400c70001106c010c00f0940c700013008012244503c0c700029044130080f1c00c70003304c020044503c107
  | 7, 5, 3 => 0x29044130040f1d40c70001107c06008011140c700033044020040f11c3870001104c021844503c0c70001104c160080103c0c7000330441f008010c03870001104c021d03003c0c70001104c020040f0300b70001104c1f008210c00c70001104c060080111c0c700011008010c05d0e00c70002904c020140803c0c70023c04c020c00f1c00c70001104c020c00f0d40b700033044130c00f0d42570001104c02004452380c7
  | 7, 5, 4 => 0x1104c020043003cb670001104c029003003c0c7000130080103e180402f700024008010c00f0303970001104e3f0043003c0c70003304413008010c04f70002904c0103c250400c70001104c1f008010c0ca7000530cc1104c020044770001104c022a40f0d40c700013008830c00f0400c70001106ca40080103c0c70001104c027b00803c0c70001104c02004308f80c700013008828f40f0400c70001104c1f008011bc0c7
  | 7, 5, 5 => 0x11008010c00f0e00b700033044010c00f09438700033044130084a0c00f70003304413008510043070001104c020040f26c0b700029044130080f1dc0c70001104c0203c471c00c70001190c020043003c0c70001104c210c00f0940c70008004c050203003c0c70001104c1f008301c00c700011180130080103c0b70001104c06004300940c7001db0441b0080103c0c70001104c020210203c0c70001104e420c00f9040c7
  | 7, 5, 6 => 0x1106c02004b403c0c70001104c020048f03c0c70003304413008570c00f700011090020043003c3970001104c025f40103c0c7000530cc1104c010c02570001104c0291c3003c0c70001104c023bcb203c8870001104c1f004520940c70001104c020040f0324670001307c02004470400c70001104c011bc0f0940c70001104c021203003c0c70001104c021240f0302f70024504c020043003c0c70001104c029103003c0c7
  | 7, 5, 7 => 0x1104e4b008010c00c70001104c020055d03c0b70001104c3003c700940c70001104c010c00f9280c70024904413008010c00c700033044130080803c2f70001104c020064803c0c70001104c02004af03c0b70001104c1f008012c80c700011008012a40f0e00c7000112e8020043003c0c7000260441b0080103c0c70001104c340043003c0b700011100020203003c0c70001104c020043003d087000290447e0087d03c0c7
  | 7, 5, 8 => 0x29044130083e0200c70005304413008010302f7001db044130082103c0c700028044130080103c0b7000114fc1b0080103c0c70000004c020040f0400b60001104c020043003e4c7000130040f11c250400c70001104c1f008013f80c700013008012340f0400c70001307c010c0250400c7000fb04487008010c00f7000800a4130140103c0c700026044130700103c0c7000290441b0082103c0c70001104c1f004303f00c7
  | 7, 5, 9 => 0x1104c1f008c30200c7000111f81f0087d0c00c70001104c410044503c0c70001104ca40046203c967000119385f0043003c0c70003316c13008080c00f70001104c025943003c0c70001104dde0043003c9670003304413008019340f700029044400080103c0c70001104c012c80f0940c70001104c4b0c00f0d40c700011100410043003c0c70001101802004ce0c00c70001106c020040f0304470001104c020040f02c967
  | 7, 5, 10 => 0x80044130080103c0b700029044130080103cd370001104c0203c2e0302f7000330446017c010c00f70001104c020c00f93c88700024008011140f0400c700013008013d83003c0c7000000541104c020040f60001104c1f008014080c7000e7090020c00f0d40c700179044130d00103c0c700029044840080103c0c70001104dff0203003c0c7000111f8021f40f11c0c700011100020044c03c0c70001104c0283c3003c0c7
  | 7, 5, 11 => 0x1104c020040f94c0c70008004caa014010c00c70002304c020203003c0c70001112c010c00f0e00c700011008420046203c0c700013948050043003c0c70001104e510043003c0c700011938020044503c0c70000004406008080c00c60008004c050040f11c0c70001104c010c00f9400c70008004c1f014010c00c700013008490c00f0400c70001106c020040f0300b70001104d7b0d00103c0c70001104d640043003c967
  | 7, 5, 12 => 0x111001f008010c00c700013008890203003c0c70001104c020045d0302f70003304413009cf0c00f7000e7254240080103c0c70001104c7c0c00f0d40c70003304c020203003c107000330441b008010c00f70001104c029543003c0c70009504c020040f0400c70001104c020f80811c0c70001107e54008010c00c70001104cc30200f0940c7000111f87d0c00f0940c70001104c0254c0103c0c7000293501104c020040f7
  | 7, 5, 13 => 0x1a7090020043003c0c70001104c730d0010c00c70001104e580080103c0c70005b04c020c00f0b80c7000000441309c020040c60001104c491f03003c0c7000130080103c1026c0c7000330441307c020042f70001104c0295c3003c0c70001104c02004309580c70005404406008010c00c70002904c020200f03000700011100020040f11c0c70002604c020040803c0c70001104c023bc4503c8870001104c014080f0940c7
  | 7, 5, 14 => 0x11100010c00f0940c70001107c06008080c00c70001104caa008011140c7000130d0010c00f0400c70001104c020840f0300b70001121c021283003c447000110090203c350e00c70001104c020040f0940b70001104c3e020300940c70001101802004300d40c70005304c02004300400c70001104ccd0043003c0c70001104c05004302e40c7000000a411018020040c600013008820c00f9640c70001104c02020302380c7
  | 7, 5, 15 => 0x1104c02584010c00c700013014010c00f9700c70002904413008012380c70002804c020040f0400c70003304413008210c00f70001104d1b2bc3003c0c70003304413018020043070001101809008010c00c70001104cb02bc4503c0c7000110047c0c00f0e00c70001104c020c00f96c0c70001104c023443003c0c700011008010c00f9680c700033044130040f0942f70002904c020048903c0c7000330a4130080103c107
  | 7, 6, 0 => 0x1104c023bc3003c8570001104c411843003c0c700029044132440103c0c700011008010c00f97c4470001104c1b0080f0d40c7000330441307c020045270001104c02004309780c7000130080803c4703000700179044130080103c0b70001104c1f09c020040c70003304413008011bc0f7000130080103c100002f70001104e5d0b0010c00c70001307c0202030030007000130083003c2e0400c70001104c0215c6203c0c7
  | 7, 6, 1 => 0x33044130083003c7070001104c020040f5a00c700000044160080103c0c60001104c021206f03c0c70001104c020040f98c0c700013008ef2243003c8870001104e62008010c00c700000044060080111c0c6000110084503c350e00c70001104d7b0080103c0b7000113c41f008010c00c7000290441f018020040c700029044130086103c0c7000e7008010c00f0380c70001104e61008010c00c700011008010c00f9800c7
  | 7, 6, 2 => 0x1104c010c00f9940c700013060020043003c0c700013008790c00f0d40c700013008012240f11c0c70001160002004300e00c70001307c02004890c00c70003304c020040f11c10700029044130040f2680c7000130203003c250300070003304c1f008010c010700028044130083d03c0c70001104c029903003c0c70001104c021844c03c0c700013008010c05d0400c700011008820c00f0e00c70005b0441b0080103c0c7
  | 7, 6, 3 => 0x1104c4b004a903c0c70001104e5d008010c00c70001104c02004308100c70008004c630140103c0c70001104d52008cb0c00c70001104c020043003d14700013090020043003c3970001104c020040f0e4ea70001104dfe0043003c0c700013060021283003c0c70003304413008012c80f70001104c020048e11c0c70001106c020040f0e00c700011008010c00f9980c70000004406004300940c60001104c020040803c0b7
  | 7, 6, 4 => 0x11008010c0380318670001104c023803003c0c70001104c0222c010c00c70001104c410203003c0c70001104e680043003c0c70001106c020040f0400c70001104c028540803c0c70026704c010c00f3f00c70001104c0230c0f0d40c70001107c060080111c0c70001104c1b0d00103c0c70001104c021840f11c0c700013004890c00f0940c70001104c1f008610c00c700013008010c00f0400b70003304c010c00f094107
  | 7, 6, 5 => 0x1104c020f8300d40c70001107c06004300940c70001104c610c00f0940c70001104c020204c03c0c70001104c02004452e40c7000111f8130080103c0b70002904c9f0080103c0c700013009070043003c0c700013008012a40f0400c70001104c1f008014340c7000021e4010c00f0e00c70001104c010c08e0940c7000116ac13008010c00c70001104c4b0040f0302f700029044130080803c0c70001104c0200430032697
  | 7, 6, 6 => 0x11008c30040f0e00c700029044131040103c0c70003304413008014080f7002080441b0080103c0c70026b04413008010c00f70001104c020040f02c1770001104c023780103c0b70001504413008010c00f70001100830238350e00c700013008050040f0002f70001101802004cb0c00c7000e7090020040f0302f70003304413008c30200f7000330447e0087d0c00f70001104c020066a03c0c70001104ce20043003c0c7
  | 7, 6, 7 => 0x1109006008010c00c7000110080103d940e00c70001104c029c43003c0c700033044130083e0203070001104c410044c03c0c70001104c02004308300c70001104c020040c13e70700013008018f40f0400c700013008015e03003c00700013008080c0f003c0c70001104c93008019bc0c70001104e6e0080103c0c700013008010c00f9b40c70003320013014010c00f70001104c0203c359b00c70001104c93008300d40c7
  | 7, 6, 8 => 0x2904c02004f003c0c70001104c020227503c0c70002904413008ef03c8870001104c023200103c0c70002904406008010c00c70001104c020c00f9d273700011090020046f03c0c70001104c02004c103c0c7000131fc010c00f9c80c70001104c27008010c00c70001104caa008080c00c7000110083e004300e00c70001104c02028010c00c70007b044130080103c0c70003304440008010c00f70001104c011f00f0302f7
  | 7, 6, 9 => 0x1104c02004308500c700024008010c00f9d80c70001104c022080f0302f70001104d1307c020040c70001106c020140103c0c700024008011140f0300070001104c1f014011140c70001104c410040f11c0c70001104d52008011480c70001104c1f104010c00c70001312c010c00f0400c70001104c1b0080103c0b70001104c0230c0f0b80c70001104c02004306040c700011009970c00f0e00c70001124c02004300e00c7
  | 7, 6, 10 => 0x1104c0220c3003c0c70001104c010c00f9ec0c700029044132c0af03c0c70001104c0220a3d03c0c70001104c020f8300b80c70001104c1f008011300c7000110084a0c00f03044700011008010c00f9ea79700170008011140f0400c70001104c029e0010c00c70001104c020c00f0d43970002904cab0080103c0c700029044132a8020040c7001428a013008010c00f70001104c02004309dc0c70001104c021204503c0c7
  | 7, 6, 11 => 0x1104c020040f8602f700013008890c00f0308870003304c020203003c007000290441b0080803c0c7000130080803c101c40c700011008016840f0e00c7
  | 8, 0, 0 => 0x2904413008080c00f032000044130080115c3003c0c8000000001104c020040f02d8000001104c0103c470940c70000004c022083003c10031c000001104c020048d03c0c7000000441307c010c025031c0004413090020203003c0c80001104c020044a0c00f03200020013008010c00f0400c8000000441307c0200447031c0004413008010c00f9f40c80001104ca4008011140f03200004413008019f03003c0c80001104c020043003e18032000044130043003c350940c8
  | 8, 0, 1 => 0x5b04c02004080c00f0320000001104c021243003c0c70000004424008011140f031c0004413009780203003c0c80001104e80008010c00f0320000448704c021283003c0c80001104c020044503c0c1120000a41104c240080103c0c800011008010c00f0e19503200004413008010c27f03c0c800013008010c00f094100320000441300a7e0043003c0c800011008ef004430c00f03200004413008010c00f3f00c80001104c020040803c0c0be00004413008790043003c0c8
  | 8, 0, 2 => 0x331501104c020043003e00039c13090020043003c0c80000014c1104c0200430031c0004413090020040f11c0c80001104c2407c0200430032000044130083003c3503088800011a0413008010c00f0320000001104c020040f26c0c70007b04413008010c00f03200020013008050043003c0c80001104c020043003e5f0320000003304413008080c00f7000000449504c020040f031c0004d7b008010c00f0400c8000111f8130080103c0c0be0000441307c02004cb0c00c8
  | 8, 0, 3 => 0x29044130043003c250320000001104c020040f0002f70001104ca4008080c00f0320000001104c020c00f0b80c700011008010c00f0e00c22200004413008010c00f030398000000a01104c020040f031c0004413090010c00f0940c80001104c02005fc0c00f0320000cc1104c020043003c3580001104c020043003c0ca0a000000330a41104c020040f70001104c020043003df70320000a41104c1f008010c00c800000044130d0010c00f031c0004c02004080c00f0400c8
  | 8, 0, 4 => 0x5b04413008011140f0320008f01104c020c00f0d40c80001104ca40043003c0c25a0000a41104ca40080103c0c80001104c020043003e3203200000033044130080103c477000000cc1104c1f008010c1c00044132c0023bc3003c0c80000004413008010c05d031c0004413908020043003c0c80001104c020050203c3803200004413008010843003c0c80007e04c020043003c1003200004402564010c00f0e00c80001104c02510010c00f03200004413008010c00f9e80c8
  | 8, 0, 5 => 0xe7044130083003c350320001ec33044130080103c0c80001118013008013700f03200004413008010c00f8780c80001104c02006830c00f03200004413008080c00f0304480001104c020044503c380320007441104c020043003c0c8000114fc13008080c00f0320000001104c020043003c0b70016004413008010c00f03200000033044130043003c2570001104c020048d0c00f03200076c29044130080103c0c80001104c02898010c00f03200004413008010c00f1c00c8
  | 8, 0, 6 => 0x1a704413008010c00f03200039c11008010c00f0e00c80001125413008010c00f032000045bc008010c00f0e00c80001104c0230c010200f0320000447e008011f43003c0c80001104ca40043003c250320000441300801a183003c0c80001104c02a14010c00f0320000a41104c020040f03044800011a1013008010c00f0320000cc118a013008010c00f8000290453f04c020040f03200004413290020040f11c0c80001104c1f290020043003200004413008011140f0400c8
  | 8, 0, 7 => 0x1104c025883003c350320000441307c02004300304480001104c0517c010c00f0320005081104c020043003c0c80001104c023bc012c80f0320000001104c4b0043003c0c70001104c020043023838032000044130083e004080c00c8000114fc1307c02004300320000cc1104c24008010c00f80001104e88008010c00f0320000a41104c020040f0300b80001104c020043003c0ca1e000044130080103c0c2202f8001e30cc1104c020043003e00004413008010c00f26c0c8
  | 8, 0, 8 => 0x13008010c00f0400c22200004c02004080c00f03000800033044130080157c3003e0000001104c011f03003c0c70005b04413008080c00f03200004402588010c00f0e00c80003304413788020043003e000044130043003c250304480001104c02014011140f0320000453f04c010c00f0940c80001104c02104010c00f032000000e7090020043003c0c70001104cb00087d0c00f0320000441300851004af0c00c8000330a41104c020043003e000044130080103c47030448
  | 8, 0, 9 => 0x1104c020203003c10032000044132c05f0043003c0c80001104c020043003c0ca2e00004413008010c28a03c0c80000004413008820c00f031c0016c29044130080103c0c800013008010c00f0419003200004413a24020043003c0c800000044130084503c35031c00044135481f008010c00c800033044130083003c3503200000011008014080f0e00c70001104c020203003c3803200004413008010c00f7340c80001104c020043003e4f0320000448704c020044503c0c8
  | 8, 0, 10 => 0x1104df0008010c00f03200000011008011140f0e00c70001104cb0008011140f0320000cc1104ca4008010c00f80001104c02004610c00f03200004413008010c00f0321d800033044020043003c3803200039c1104c020040f0302f80001104c020068c0c00f0320000001104c1b0080103c0c700029044130080103c38032000044132c0022bc3003c0c80001104c020043003e4103200004413008ef0044503c0c80001104c020043003e0b032000045e104c020043003c0c8
  | 8, 0, 11 => 0x1104c020043003c0ca3e0005e41104c020043003c0c80000004c021e4010c00f031c00044130080110c3003c0c80005b044130080103c4703200004413008420043003c0c80001104c020043003dc103200016c1104c1f008010c00c80001104c02a383003c350320000441307c2b008010c00c80028d04413008010c00f0320000a41104c020040f0400c80001104c02005bf0c00f03200014c3304413008010c00c80001104d1b008010c00f032000044130085f0044503c0c8
  | 8, 0, 12 => 0x3304413008010c00f112000044130080103c470400c80001104c1f008010c01003200004413008010c00f9d80c8000330453f04c020043003e00004413008011140f0300080001104e91008010c00f0320000001104c0230c0103c0c700013008ef004890c00f0320000441300801a403003c0c80005b044130043003c250320000441300a2f0043003c0c8002080a41104c020040f032000044130080103c470e00c80001104c1f008010c03803200004413530020043003c0c8
  | 8, 0, 13 => 0x29404413008010c00f03200004413008011f44503c0c80029304413008010c00f0320000448704c020203003c0c80001104c02a48010c00f03200004413014010c00f0309680002904413008050040f032000044020043003c385600c8000000441324c0200430031c00044130043003c250400c800000044020043023838031c000001104c020f8010c00c7000e704c020043003c1003200004413008050203003c0c80001104c010c00f0943803200089c1104c020043003c0c8
  | 8, 0, 14 => 0x1104c020140103c470320000441307c02014010c00c80000004413008010c00f0e5c0000029044130080f0d40c7000111801317c010c00f0320001501104c020c00f0d40c80001104c01a543003c2503200004c02588010c00f0400c8000290448704c020040f03200004413290020046203c0c80008004413014010c00f0320000cc1104c020040f0302f80001104c023bc080c00f03200004402005020c00f0e00c80001104c02778010c00f03200004413008ef0043003c888
  | 8, 0, 15 => 0xa4110080103c38031c000a41104cb00080103c0c80001121c1307c020043003200004413008087f03003c0c80001104c050043003c2503200015011008010c00f0e00c80001118013008011140f032000044132c0012bc3003c0c80002904413008ef0040f0320000441306c020043003c0c80001104c020043003c0c3ce000044132a802014010c00c80001104c0217c080c00f03200004413009640043003c0c800000044020203003c38031c00044132c0020203003c0c8
  | 8, 1, 0 => 0x1104c010c00f094fc03200000029044130d00103c0c700000044130080f11c35031c000001104c2c0043003c0c700000044130080103c0c36dc000001104c1f008300d40c70001104c02004af1140f0320000cc5b04413008010c00f800011090020043003c0c112000044020043003c350e00c80001104c02a58010c00f0320000441317c010c00f03096800029044130085f0040f032000000000441b0080103c0c60000004413290010c00f259c000448704c020040f11c0c8
  | 8, 1, 1 => 0x1104c0230c010c00f032000000110080110c3003c0c70001104c59008010c00f03200004413008011140f0309680000004402108010c00f031c0004413008ef0040f11c0c80003304413008010c00f0e20000441307c023bc010c00c80001121c130043003c250320007a41104c020043003c0c80001104c020043003e9803200000013008011140f0400c70003304c020043003c1003200004413008080c00f0300080001104c020043003e9703200004413008010c00f6540c8
  | 8, 1, 2 => 0x4413008010c00c13dc00044133bc010c00f0940c80001104c0217c0103c470320000a41104c020040f0300080001104c1f0085f00430032000000110080103c470e00c70001104cb00080103c4703200004413008012243003c0c8000000441f008010c038031c00044132c01f008010c00c80003304413008010c00f0420000007b0cc1104c020040f70012a04413008010c00f032000044130080103c0c1109280002304413008010c00f0320000001104c3003c350940c7
  | 8, 1, 3 => 0x11838130083003c350320000001104c0215c3003c0c70001104c63008050040f03200004413008010c00f8640c800013008010c00f0400c5160000441317c010c00f0940c80001104c020207d0c00f03200004413008010c29903c0c800000044010c00f09438031c000001104c021283003c0c70001104cb00043003c250320000452604c020043003c0c800000044130085100430031c00045fd04c020043003c0c80008004413008011140f0320000a41104c020042103c0c8
  | 8, 1, 4 => 0x1104c02a6c010c00f0320001501104c020040f0302f8000111f8130087d0c00f03200004413009590043003c0c80001104c240083003c350320000469a04c020043003c0c80002904413008011f40f03200004413008011140f0940c80001104c1f008010c00c13e000044020043003c386ec0c80001104c020040f11c0c002000044130083003c350327380001104c1f008010c00c00200000029044130080103c0b700000044130080803c0c0bdc0004413008010c00f4940c8
  | 8, 1, 5 => 0x11090020043003c38032000000111805f0043003c0c70001104c9f008010c00f03200004413008011203003c0c80001125413090020040f0320000cc1104c02014010c00f80001104c020040f0d40c0be0000a41104c020c00f0d40c80023304413008010c00f0320000446004c020203003c0c80000016c13008080c00f031c00044130043003c250300080001104d440043003c2503200004413008010c00fa700c8000e704413008010c00f0e600004413008010c00f6400c8
  | 8, 1, 6 => 0x1104c020203003c0c25a00004413008ef0c00f0308880001104c02004081140f03200000013008080c00f0400c7000e7044130b0010c00f0320000001106c020043003c0c7000330448704c020043003e000044130083003c358340c800029044020043003c380320000a41104c020040f26c0c8000290446004c020040f03200004413008085743003c0c80001104c020047d03c4703200004413008082bc3003c0c80001104c1f008011f43003200004413100020043003c0c8
  | 8, 1, 7 => 0x44130040f0940c0bdc000002904c020040f0400c70001104c02004303c00f03200004413008010c00f0380c80003304413008ef0043003e00015013008010c00f0400c80001104c010c00f878250320000a41104c020055d03c0c80001104c012bc3003c0c25a0000a41104c02004af03c0c80001104c020043003c0c8aa0000a41104c340043003c0c80001104c011f43003c2503200000033044130083003c3570023c04413008010c00f0320000001104c1f008010302f7
  | 8, 1, 8 => 0x1104cab008010c00f0320000cc1104c0217c010c00f80001104dbc008010c00f03200000033044020043003c38700033044132c0020043003e0000001104c020843003c0c7000116c81307c02004300320001ec3304413008010c00f800000044130180200430031c00044130080149c3003c0c8000111f813008011140f0320000446004c020040f11c0c80008004413008080c00f0320000446004c1f008010c00c800029044130080103c0c25a00004c020043003c350400c8
  | 8, 1, 9 => 0x1104c020203003c25032000000130080103c470400c7000112cc13008010c00f0320000001307c02004300400c7000131fc020043003c1003200020029044130080103c0c800000044130083003c70031c0004413008012bc0f11c0c80001104c1f00801574300320000441300a9d0043003c0c800011180130043003c2503200004413008015583003c0c80001104c1f008012bc3003200004413290020c00f0d40c80000014c3304413008010c1c000001104c1f008011480c7
  | 8, 1, 10 => 0x800441307c0200430032000044130043003c2503096800029044130080103c2503200004413008010c00f50c0c80001104c240080103c0c0be000000130043003c250400c700011290020043003c380320000cc1104c020043003c0080001104c02021bf0c00f032000044130080103c101c40c80001104c015743003c250320000a41104c020043003c0b80001104c012bc3003c25032000044130080103c470309680001104c1f01802004300320000441307c0200430030968
  | 8, 1, 11 => 0x1104e9f008010c00f0320002001104c010c00f0940c80000004413008014080f031c005803304413008010c00f8001790a41104c020040f032000044137101f008010c00c80000004413008c30200f031c00000111f8021f43003c0c7000330441300a260043003e000044130087d0c00f0308880001104c020c00f0d40c11200004413948020043003c0c800011a7813008010c00f0320002001104c020040f11c0c80001104d7b008080c00f0320000453f04c020c00f0d40c8
  | 8, 1, 12 => 0x13904413008010c00f03200004413008010c00f9700c800013090020043003c100320000a41104c020040803c0c8000000cc1104c020040f0bdc0000011100020043003c0c70001104c022ec010c00f0320000001104c020f8080c00c70001104c020040f11c25032000044020043003c380304480001104c1f008010c025032000046a004c020043003c0c8000114fc020043003c380320000cc1104c020047d0c00f800029044135ec020040f0320000008004c050043003c0c7
  | 8, 1, 13 => 0x1104c1f0080102030032000044135ec010c00f0940c80001104c020044503c0c22200099c1104c020043003c0c80000004c020203003c0c001c000a4111f8130080103c0c8000e704413008011bc0f03200004413008af0c00f030888000330446004c020043003e0000441300801a843003c0c80001104d7b07c02004300320000a413008010c00f0400c80001104c010c00f0940c8760000464e04c020043003c0c80008704c18008010c00f0320000447e04c020203003c0c8
  | 8, 1, 14 => 0x14b04413008010c00f03200000013008012243003c0c70001104c020d0010c00f03200016c1104c020c00f0d40c8000000cc13008010c00f041c0004413a8c020043003c0c80001104c020043003c0c51600015013008010c00f0300080001104c020068e0c00f0320000cc1104c020055d0c00f80003304413008012bc3003e0000000004406008010c00c6001420cc1104c020043003e00004413290020040f0302f8002a204413008010c00f03200004413008010200f11c0c8
  | 8, 1, 15 => 0x1104c02004830c00f0320000a41104c1b0080103c0c80001104c020043003c0c2160000001107c06008010c00c70001104c020043003d580320000001104c021843003c0c70001104c02006a40c00f03200004c020043003c109640c80005404413008010c00f002000044130083003c350e00c8000111f8130080103c470320000447e04c1f008010c00c800011008010c00f0e00c9e60000001104c02004302380c70003304413008010c00f25a00004413004080c00f0940c8
  | 8, 2, 0 => 0xe704413008011140f032000045fd04c020203003c0c80001104c020c00f9d03503200004c02208010c00f0400c80003304413008010c00f096000044020043003c380400c80001104c02005020c00f032000046a504c020043003c0c80001121c020043003c0c11200004413008c30203003c0c800013290020043003c100320000447e04c010c00f0940c80001104c020040f030440be000044130083003c350400c8000332001104c020043003e00016c11008010c00f0e00c8
  | 8, 2, 1 => 0x1104c18008010c00f0320000001104c023bc3003c8870003304413008010203003e00004413008490043003c0c80001104c020143003c3503200004413008080c00f03088800033044135ec020043003e00004413008010c00f5c40c800013008010c00f0400c1120000001104c410043003c0c70001104c022b8010c00f0320004fc13008010c00f0400c8000110085f0043003c0c11200004413008010c00f032a6800196044020043003c380320004a829044130080103c0c8
  | 8, 2, 2 => 0x330447e04c020043003e000044130080103c380302f800000044132c0af0c00f031c00044136bc020043003c0c800000044132a80200430031c005c013008010c00f0400c80005b044130080103c0c0be00004402014010c00f0e00c80001104c0212c010c00f03200004ca4008790043003c0c800011a9c13008010c00f0320000448704c020c00f0d40c80001104c7f008010c00f03200004c24008010c00f030008002270cc1104c020043003e0000a41104c020040f030888
  | 8, 2, 3 => 0x4c020040f04071031c0004413008010c00f5380c80001104c020043003dbb032000044130085f0c00f0d40c80001104c020047c0c00f032000044020047d0c00f03044800000044020c00f0d438031c00044132c0020c00f0d40c80001104c020040f0400c0be000044130080103c4703088800011498130043003c250320000441307c02004300308880001121c020043003c3803200004413008010c00f0b80c800011aa013008010c00f03200004413008ef0c00f0d40c8
  | 8, 2, 4 => 0x13008010c00f0e01003200000026044130080103c0c70001104c020043003c0c9ce0000440217c010c00f0e00c8000112c0020043003c380320000460e04c020043003c0c8000e704413008080c00f03200016c13008010c00f0400c80001104c010c00f0940c2220000cc1104c020044503c0c80001104c020048d03c0c002000044023bc010c00f0e00c8000118a013008010c00f032000044130043003c254940c80001104c020043003c0c8b2000000290441b0080103c0c7
  | 8, 2, 5 => 0x1104c020c00f0d4700320000458b04c020043003c0c800011008010c00f9e83803200004413008050040f0302f80013a04413008010c00f0320000001104c630080103c0c70001104e1307c0200430032000aa41104c020043003c0c80000004413008010c0b9031c0039c29044130080103c0c80001104e420083003c3503200004c020043003c109c80c8000000a41104c020840f031c000448704c020043003c4480001104c020c00f0d40c00200078c1104c020043003c0c8
  | 8, 2, 6 => 0x1121c130080103c0c0be00039c1104c020040f11c0c80001104c020043003e0d03200039c1104c1f008010c00c80001104c1f008010c0b9032000044130087d0c00f0d40c80001104eaa008010c00f0320000001104c020040f0300b70001121c13008012a40f03200004413788020043003c0c80001104c02005780c00f0320007bc1104c1f008010c00c80001104c020043003c0c25200004413009620203003c0c8044130085f0043003c0c002400044020043003c38030008
  | 8, 2, 7 => 0x1104d51008010c00f032000045e804c020043003c0c800011008011f43003c3803200004413008010c00f9640c80001104c023bc0103c0c0be000044a4008420043003c0c80000004413008480c00f031c0039c1104c010c00f0940c800013008019f03003c100320000001104c1f014010c00c70001104c020043003cc503200004413008820c00f0400c800000044130080f0d40c0bdc000a41104c025880103c0c800013008010c00f86010032000044130080157c3003c0c8
  | 8, 2, 8 => 0x1104c1f00962004300320000447e04c020046d03c0c80005404440008010c00f03200004413008010c00f032ab80001104c0217c0103c0c0be0000448704c4b0043003c0c80000004413008081140f031c00000110080103c380302f70001104cb00080103c0c0be0000cc1104c020203003c0c800011180130083003c350320000cc1104c020043003c888000fb04413008010c00f03200004c02014010c00f0400c80008004413008830c00f03200004413008010c00f000448
  | 8, 2, 9 => 0x1104d620043003c2503200004413008011140f0d40c80000004c020c00f0d410031c00044132900215c3003c0c800011180020043003c38032000044130043003c2550c0c8000330a41104c020040f032000044130095d0c00f0d40c80008704c020043003c100320001501104c020044503c0c8001db04413008010c00f0320000001104c020040f1580c70001104c022bc3003c350320000005404c020043003c007000290441b008010c00f03200004413008010c00f6c40c8
  | 8, 2, 10 => 0x330441307c02004300320000001121c020043003c447000130085f0043003c100320002001104c020c00f0d40c80001104c63008010c00f032000000020043003c380400c7000132c0020043003c1003200004413008016d03003c0c800011008015743003c3803200004402004af0c00f0e00c80002904413008210c00f032000044130080103c0c0002f800013008ef0043003c1003200004413008490c00f0309680001104c02208010c00f032000044130083003c35030968
  | 8, 2, 11 => 0x5404413008610c00f03200020011008010c00f0e00c80001104c020c00f0d64103200004413008011f40f0302f800000044130044503c25031c0004413008010c00f0300b800033044130043003c250320000441300aad0043003c0c80002904413008340040f032000044130082c0043003c0c80001104ca4008010c00f25a0000001104c1f008011140c700033044130080103c47032000044020043003c380309680001104c020043003c0cab2000044133bc011f03003c0c8
  | 8, 2, 12 => 0x5404413008080c00f0320000446004c020040f0302f80001104d7b0083003c35032000044020043003c250e00c80000004c18008010c00f031c0004413008010c05d0309680001104eaf008010c00f03200099c1104c010c00f0940c8000e704413008480c00f032000044130095a0043003c0c8000115c013008010c00f03200004c020043003c1003000800011ab813008010c00f032000044130083003c350940c80001104c020043003c0c55e0000cce704413008010c00f8
  | 8, 2, 13 => 0x13008050043003c0c002000044130080103c0c2582f8002b204413008010c00f0320000a454044130080103c0c80000004c020040f0400c0bdc001501104c410043003c0c8000115ec020043003c3803200004413008010c00f032b180001104c02004af03c0c0be00004413008080c00f0d40c80001104c24008011140f03200004c020047d0c00f0400c80003304413009620043003e00000029044130080803c0c70001104eb0008010c00f03200004413008010c00f032798
  | 8, 2, 14 => 0x1104daf008080c00f0320000441300ab40043003c0c800080044130080103c0c0be00039c11090020043003c0c8000001ec1104c020040f031c0018013008010c00f0400c800000044130080803c47031c0004413008010c00f9c80c8000000441307c0202030031c00044600085f0043003c0c8000111f8130083003c35032000046b304c020043003c0c800011008010203003c380320001501104c020044c03c0c800029044130080103c350320007241104c020043003c0c8
  | 8, 2, 15 => 0x54044130043003c250320008201104c020043003c0c80001104c020040f11c350320000441307c02004300d40c800013008015743003c100320000447e008010c00f0e00c80001104c020203003c2e0320000457604c020043003c0c800013008012bc3003c10032000000290441307c020040c70019604413008010c00f0320000001104c080c00f0940c70001104c930085f004300320001501104c020040f11c0c8000000cc1104c020044503dc001501104c1f008010c00c8
  | 8, 3, 0 => 0x29044130040f0940c70001104c020203003c0c8b20000441300801a543003c0c80000004413008830c00f031c0004413008010c00f9d00c80001104c020040f0940c0be00004c020043003c10030968
  | 9, 0, 0 => 0x2001104c020043003c0c804413008010c00f03096800013008010c00f0400c704413008015743003c0c804413008012bc3003c0c80446004c020043003c0c80001104c020040f0302f704413008011f43003c0c804413008010c00f030008044130085f0043003c0c800011008010c00f0e00c7044132c0020043003c0c804413008ef0043003c0c80001104c020c00f0d40c70448704c020043003c0c804413008050043003c0c8
  | 9, 0, 1 => 0x1104c010c00f0940c70001104c020040f11c0c70001104c1f008010c00c704413008010c00f0d40c800029044130080103c0c71501104c020043003c0c80001104c020203003c0c70001104c020044503c0c70cc1104c020043003c0c804413009620043003c0c839c1104c020043003c0c804413008010c00f0308880447e04c020043003c0c804413008010203003c0c8044135ec020043003c0c804413008010c00f0940c8
  | 9, 0, 2 => 0x4413008010c00f0400c804413008010c00f0e00c816c1104c020043003c0c804413008010c00f0304480453f04c020043003c0c804413290020043003c0c80003304413008010c00f70a41104c020043003c0c804413090020043003c0c8
  | 10, 0, 0 => 0x1104c020043003c0c7
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 44
  | 5 => 54
  | 6 => 64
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
  | 0, 0 => 0xffff00e300000000000000000000ff18c0000ffccc0003ff0000000000000ff003ffc000ffff000000000000000000000000000000000ffccc0000000000ff003ffc0ff003ffc3fc0000f0fc3f03e00ff3fc3ff2ffff00000000000000000000
  | 0, 1 => 0x39ccc18f2cb5ccccf32ab2b03fffffffffff00003ffffff0000000000000ffccc0003cffffffffffffff00000000000ffff00e33cf39000000000000000cc18c0000ccffc00032b0000000000000ffccc000000000000000000000ff3fc3c00
  | 0, 2 => 0xfc0000e30000000000000000fc0000e300000ffffc0000000000ff1cc30c6fffffffffff0000cc18c0000ffccc0003effc00ffffc0000ffffc0003ff039c00003cf31ffccfffe800ffff000000000ffffffffc000000fffffffff000000003ff
  | 0, 3 => 0x39cff18ffff5ffccfffebff0000ff1cffffffffffffffffffff000000000fffffffffcf0000000000000ff003ffc3ccfc0000e300000ffffc0003cf000000003cf00ff003ffc00003ffff1cfffff00003ffffffffff000000000ffffc000000
  | 0, 4 => 0x39c00003cf31ffccfffebcfffff00e300000fffffffffcfffff00ffc003f00ffc003c03fc00000000000ffffc0000000000ffffffffffffffffffffffff00e73ffff00333fffc00000000e03c03800ff3fc3fc2000000000000000ff3fc3c00
  | 0, 5 => 0xe3e000e33cf3900000000000fffffffffffffff00c03c3ff039c000000000ffccfffebcf0000ff0000000ff003ffc3fc039c000000000ffccfffe800ffff00003cf3100000000000ffff00e33cf39fffffffffcfffff00e33cf39ffffffffc00
  | 0, 6 => 0xfffffffffffff00333fffc30000000e00000000ff3fc3fc2ffff0f03c0fc1ff00c03c00d000000003cf00ff003ffc3cc0000000000000fffffffffffffff00e33c038000000000000000ff18c0000ffccc000000e3e000e33cf39f0f0bc333cf
  | 0, 7 => 0x3ffff1cfffff00003fffc30039ccc18f2cb5ccffffebf2b000000e03c03800ff3fc3c00ffff000000000ffccc0000000000ff18c000000000000000ffffff18c000000000000000ffffffffc00000000000000003ff00003ffff00003fffc00
  | 0, 8 => 0x1c1fff1cc30c60f0f43ccc300000cc18c0000ffccc00032be00000e300000f0f080003cffc00ffffc000000000000000fc00ffffc000000ff00003f2fc00ffffc0000ff0000003fc0000ff003ffc0ff003ffc000fc00ffffc0000ffffc000000
  | 0, 9 => 0x39cff18ffff500000000000ffffff1fc3fc7ff00c03c03d0000000000000f0c080003cfe3e000e33cf39f0f0bc330000000ff003ffc0ff0000003fc0000f0fc3f03e00ff00003f20000fffc3fffe00ff3fc3ff20000f0fc0000000ff3fc3ff2
  | 0, 10 => 0xf0fc3f03e00003fc03f01c00ff1cc00000f0f40000300000fffffffff00003fffffffffffffffffffffffffffc00039ccc18f2cb5fffffffffff038000003cf31f0c0bc323cf039cfc18ffcb5ccccffeabfbffe300e73cf3bf0f3bc337cf
  | 0, 11 => 0xff0000000ff0000003fc00000ffc00ffeffff003fc0e039cff18ffff5ccccf32ab2b0000ff18c0000ffffc0003fffffff0fc3f03effffffffff20000fc18c0000fcccc0003fffc00fffffffc0ff003ffc3fc0000fffcff0fe00ff3fc3ff2
  | 0, 12 => 0xff18c00000f0c40000300000ff003ffc0ff0000003cc0000f0fc3c03800ff3fc3ff2000000ffc003fff003ffc003e3e000e33cf39fff0bfff3cfe3e000e33cf39f0003c303cc0000f0fc3f03e00ff3fc3c00fc00fffffffc0fffffffc3ff
  | 0, 13 => 0xe3e000e300000f0f0bc333cffc00ffffc30c6ffffc0003ffe00000e33c038f0f0bc033cf039c00003cf31f0c0bc323cf0000f0fc3ff3e00ff3fc3ff2039c00003cf3100000000000ffff00e33ffff00000000000ffff00e33cf39fffffc333cf
  | 0, 14 => 0xffff000300f01ff00c03c00dfc0000e300000ffffc0003ffffff00e30003900ffc003c03000000000000000ff0000000039ccc18fefb5ffccfffebef000000e33cf3900ff3fc3fcf000000e33cf39000000003cfffff000000000ff00c03c000
  | 0, 15 => 0xfffffffffff003ffc3fffc00ffffff03effffffc3fff0000f0fc0000000ff00003f20000ff003ffc000003fc03f0e3e000e33cf39ffffffffffffc0000e300000fff080003cfffff000000000ff003ffc000e00000e300000fffcc0003cf
  | 1, 0 => 0xfffffffffffffffffc0003fffc00ffffc000000003fffc000000fffc3fffe00000000000fc00f0ff00000ffffc0003ff0000f0003f00000ff3fc3ff00000fffffffff00ff3fc3fff0000f0fc3f03e00cc3fc2bf2ffffff003ffc0ffffffffffc
  | 1, 1 => 0xe3e000e33cf3900ff3fc3c0003ffcc18fffffccccfffff2bffff00e33cf39f0f0bc333cf038000e03cf39f0f0bc333cf0000fc18c0000ccccc0003fbfffff0fc3f03eff00c03c3f2ffff00000000000ff3fc3c000000f0fc3f03e00000000000
  | 1, 2 => 0xf0003ff0000003fc03f00000ff003ffc000000000000ffe000e33cf39fffffc333cffffff0fc3f03e00000000000039cff18f2cb5ffccf32abffe00000e300000000000000000000ff003ffc0ff003ffc3ccfc0000e33c038ffffffc3fcf
  | 1, 3 => 0xffff3fffc000000f0003ff00ff003ffc3fcffff00ffc003fff003ffc3fc00000f03c0fc100ff3fc3c0d0000ff1cc30c600000000030ffffffffc30ff00ffc003c330000ff1cfffff000000000300000ff18c0000ccccc0003fb
  | 1, 4 => 0xfffffffffffffffccc0003fffc0000e30000000ff00003c2fc00ffffc0000ff000000000fffffffffffffff003ffc3fc0000cc18c0000ffffc0003ff039cff18ffff500cc3fc2bf20000f0fc3f03e00cc00003f2039cff1cf3cf7ccccf32ab3b
  | 1, 5 => 0xf0003f00000003fc03f00000f0003f000ff003ffc3f00000fffffffffffffffffc00fffff003ff0010000ffc03f1e3e0000000000fff0bfff000039ccc18f2cb5ffccfffeb2be3e000e33cf39f0f080003cfffffff18ffff500000000000
  | 1, 6 => 0xffff00e33cf3900ff3fc3fc2ffffffe33fff900000000000fc00f0ff3f03effffffc3fff000000e00000000ff00003c2ffe0000000000fffffc33000e3e000e33cf3900f03c033c2038000003cf31ffccfc323cf0000fffc3fffeffff3fffffe
  | 1, 7 => 0x3ffffffc000000003ffffffffffffe33fff9ff003ffc3fc000000003cf0000000000000039ccc18f2cb5ffccf32abefe3e0000000000f0ffbff3c00fc00ffe300000ffffc0003fffc6300e70000a00330001400ffff00003cf31fffffffffcf
  | 1, 8 => 0xfc0000e300000f0ff80003cffc0000e300000ff0000003ccfffffffffffff00ffc003fffe3e000e33cf39f0c080003cfe3e000e33cf39f0ffbff3fcf039cff18ffff500000000000ffff00e300000f0f080003cf0000ff18c0000ff0000003fc
  | 1, 9 => 0xfffcff03effffffc3fff0000f0180000000cc00003f20000ff003cf00ff003ffc3fce3e000e33cf39f0c0bc323cf0000f0183f03400cc3fc2bf2039cfffcfffff00000000000039c000000000ffffffffc00ffff00e33cf39ff003ffc3cc
  | 1, 10 => 0x3fff0fc00fc100ff003c3f2fc0000003ffffffffc000000fffffffffcf39ffffc0003ff0000000000000fffffffffcffffffffffffff000000000300000ff18c0000ffccc00032b0000f0e03f03800ff3fc3ff2fc00ffffc000000ff0000000
  | 1, 11 => 0x39c000030c31ffccf32abcffffff0ff3ff3f00ff3fc3ff2000000e03c03800000000000e00000e33cf00f0f0bc303cf1c1fff1cc30c6000000000000000f0fc3c03800ff00003f20000ff003cf00ff0000003fce3e000e33cf3900000000000
  | 1, 12 => 0xffffffffc0000ffffffffffffc00000000000ffffc0003cfffff00e33cf39ff00c03c3cfe3e0000000000f0f0bc333cf03ffff1cfffffccccfffff3b0000ff1cfffc6ff003ffc3fcffff00e33cf39ffffc0003cf0000f0fc3f03e00ff3fc3fc2
  | 1, 13 => 0xfffffffffffff00ff3fc3ff20000ff1cc30c600ff3fc3c30fc00ffe33ffc0fffffffc3ff0000000000000ff0000003cce3e000e33cf39ff003ffc000e3e000e300000000000000000000f0183f03400ff3fc3ff2e00000e300000f0f08000000
  | 1, 14 => 0x3ff00003cf3900003fffc00ffff00000000000ff00000000000f0fc3f03e00ff00003c20000ff18c000000cc00003f2ffffff003ffc0000000000000000f0180000000ff3fc3ff20000fffcc0000ffffc0003ffffff000000000f0f0bc33000
  | 1, 15 => 0xff003ffc000ffc003c03001cff18c30c40f0c43cc8300000ff18c0000ffffc0003ffffff00000000000ffc003c0003ff00003fffffffffffffffffff0f03c0fc100ff3fc3ff20000f0e03f03800003fc03f0000000e03c038f0f0bc033cf
  | 2, 0 => 0xffff000000000ff000000000039cff1cf3cf7fffffffffffe3e000e33cf39fffcfc333cffc00f0ff0000000ff00003f203ff00003ffff00003ffffffe3ff00e33fffff0f0bffffcf000000003fffffffffffffffffff00e73fffff0f3bffffcf
  | 2, 1 => 0xff1cc30c6000000003ffe3e000e33cf3900f03c03000e38000e33cf31f0f0bc323cfffe000e33cf39ffffc0000000000f0fc3f03eff00c03c00dfffffffffffffffffc0003cffc0000fffffc000fffffc003fffff0ff3ff3f00000000000
  | 2, 2 => 0x3ffff000003fff000003ffcfc000f03ff03eff00ffc3c0dfc63ffffc30ce00330001430fffffffffcf3900000000000e3fc00e33cf39fffcffffbcf0000fffcff03e00ff3fc3ff2ffff000000000000000003ffffffff18c0000fffffffffff
  | 2, 3 => 0xffff000000000ffccfffe800fc00ffe300000ff0000003fc039cff18ffff5ffccfffe800039c00003cf31ccccf32ab0b0000fffc3fffeff003ffc3fc039ccc18fefb5ccccf32ab2be3e000003cf31f0f0bc333cfffffff003ffc000ffc003ffc
  | 2, 4 => 0xf00000000000000003f0ffffffffc003fffffc003ffffc0000ffc000000ffc000003fc00ffffc0000ffffc0003fffc00ffffc0000ffffc0003cfffff00e33c038fffffffffcf03ff00003ffffffffc0003fffc0000e33cf00fffffffc3cf
  | 2, 5 => 0x39cfc18ffcb5ffccfffebfb039ccc18f2cb5ccfff32ab2bffff0f03fffffff00c03c00d039ccc18f2cb500000000000039ccf18f2ff5ffccf33eb2ffffffffffcf39fffffffffffffff00e33cf39fff0fc3f3cfffff00e33cf39fffffffffff
  | 2, 6 => 0xe3e000e33cf39f0f0bc333ff039cff18ffff5f0c0bc323cfe3e000e33cf39fffffffffcf039cff18ffff5ccccf32abff1c1fff1cc00000f0f43ccc300000f0fc3f00000ff3fc3ff2e3e000e33fff9f0f0bfff3cfffff000000000ffffffffc00
  | 2, 7 => 0xffe0fffffcf39fffffc333fffffffffffffff00000000000fc0000e300000f0f080003cfe3ff00e33ffff000000000000000f0fc3fffe00ff3fffff2ffff0f03c0fc1ffffffffffffffff0003f000ffffffffff00000ff0000000ff0000003fc
  | 2, 8 => 0xffff0f03c0fc1ff00c03c000039ccc18ffff5ccccfffeb2b0000fffffffff00000000000fffff0ffff03f00ffffc3ff3000000fc0003e00ff0003c02ffff000000000fffffffffffe00000e300000ffffc0003ff000000e33cf3900000000000
  | 2, 9 => 0xe3e000e300039f0f080033cfffff00fffffff00ffffffc030000f0fc3f03e00ff3fc3ff2fffffffffffffffffc000000fffff0fc00000ffffffffff2ffff00e33fffffffffffffcfe3ff00e33fffffffffffffffffff00ffc003f00ffffffc03
  | 2, 10 => 0xfc00ffffff03e00000000000fffffffffffff00ff00003f20000ff003ffc0ff003c303fcffff000000000fffffffc000e00000e300000f0ff80003cf039cfffcfffffffffffffffffc00f0fc00000ffffc0003f2ffffffffff03e00000000000
  | 2, 11 => 0xff3fc3ff2039cff18ffff5fffffffffffffffffffffffff0f0bc333cf039ccc18f2cb5ccffffebffb039ccc18f2cb5fffffffff2bfc00ffffff03e00ff3fc3ff203fff0fc3ffff00ff3fffff2000000003f03e00003fc3c00
  | 2, 12 => 0xfc00ffffc0000ffff00003fe0000ff1cc30c6000000000000000f0fc0003e00ff0003ff2fffffffffffffff0000003fc1c00ff1cc30060f0f43c0c30e3e0f0ff3ff3ff0ffbff3fff039ccc18f2cb5ccccffeab2b0000f0fc3f03efffffffffff
  | 2, 13 => 0x1c1fff1cc30c6000f03c0c300000f0fc3f03e00003fc0000ffffff1cc0000ffffffffc30039cfc18ffcb500000000000ffff00fffffff00ffc003c03fc6333e70d34a330000140d4ffff0f03c0fc1ff00c00000d1c1fff1cc30c60f00400c030
  | 2, 14 => 0xe3e000e33cf39f00080303cffc00ffffff03effffc0003ff039cfc18f2cb5ccccf32abfbe3e000e300f01f0f080303cffc00ffffc0000ffffc0003ffe3e000e33cf39fffffc333ff000000000000000ffc003c03fc00fffffffffffffc0003ff
  | 2, 15 => 0xe3e000e33cf39f0f0bffffcffc6300e70000a33330cd54d4e3e000e33cf39f0ffbff3fff038000003cf31c0c0b02230be3e0ffe33fff9fff0bfff3ff039cff18ffcb5ffccffeabffffffffe33fff9ffffffffffffffffffffffff00ff3fc3c00
  | 3, 0 => 0xf0000000000ff3fc3ff003ffcc18fffff000000000000000fffffffff000000003ff0000ff003ffffff003ffc3fc039cff18ffff5ffccfffeb2bffff0f03c0000ff00c03c00d039ccc18f2cb5ccccf32ab2b03ffff18fffffffccfffffff
  | 3, 1 => 0xf0003f00000ff3fc3c000000ff1cc000000000000030e3e000e33cf39fff0bfff3ffffff00ffc003fffffc03fc0ffc00000000000fffffffc000039ccc18f2cb5ccfff32bf2be3e000e33cf39f0f0bc333cfffff00000000000003fc0000
  | 3, 2 => 0x3f03e00ff3fc3c00ffff00003ffffffffffffc0003ff00000000000003fffc00e3ff00e33ffff00003fffc00e3ff00e33cff9f0f0bc3f3cfffe000e33cf39fffffff3fcf039cfc18ffcb5ccffffebffb0000ffffc0000000000003ff
  | 3, 3 => 0xfc6300e70d34a00330cd54000000ff003ffc000003fc0000fc00ffffc0000ffffc0003f20000ff003f000ff003ffc3fce3ff00e33fffff0f0bc333cffc00000000000ffffffffc00039ccc18f2cb5ffccfffebfffc00ffffc0000f0ff80003ff
  | 3, 4 => 0xffffffffc0000ffffffffc00ffff00e33cf39f0fffc33fcf03ffcc18f2ff5ccccf33eb2b1c00ff1cc30c00f0f43cc030ffff00e33cf39fff0bfff3cf039cff18ffff5ccccffeabfbe3ff00e33cf39f0f0bffffcf0000ff003ffc000ff3fc3c00
  | 3, 5 => 0xff003ffc0ffff3fffffcffff0003c0001ff00c03c00de00000e300000fffffffffff039cfc18ffcb5ccccf32ab2b039ccc18f2cb5fffff32abff000000fc0003e00ff3fc3c02000000000000000003fc0000e3e000e33ff3ff0f0bff3fcf
  | 3, 6 => 0xf0fc3f03e00ff3fc03f2ffe000e33cf3900000000000ffff000000000fff0bfff000fffffffffffff00003fc03f0039ccc18f2cb5ccccf32ab2bff9cffffffff5fffffffebffffff0fffc0fffffffc03fc0f0000f0fc0000000ff00003f2
  | 3, 7 => 0x3fc0000fc00ffffc0000ffffc0003fce3e000e33cf39f0fffc33fcf03ffff003ffffff003fffffc000000003ffc000003ffc000000000e33cf39f0003c303cfe00000e33cf39f0f080003cf039cff18c0000ffccfffebff
  | 3, 8 => 0x3ff00003ffff00003ffc000ffffff1cc30c6ffffffffc00039ccc18f2cb5ccccfffff2be3fcfffbffffdfffcffffbffe3ff00e33cf3ff0f0bc33fcfe3e000e33cf39f0f0bc333cf0000000000000000000003ffe3e000e33cf39000000003cf
  | 3, 9 => 0xff3fc3ff20000fffffffff00ff3fc3ff203ff000000fc10000003c0000000ff003fffeff003fffffc039cff18ffff5fffffffffff03ffcc18f2cbfccccf32bf2bfffff0fc3f03effffffffc00ffff0f03c0fc1ff00003c00c
  | 3, 10 => 0xf0ffff03f00ff3fc3ff3039cff18ffff5ffccf32abff1c1fff1cc30c6000f4000c30001fff1cc30c6000003ccc30039ccc18f2cb5fffffffff2b1c1fff1cc30c60f0f4000030ffffff0000000ffffffffffcffff00ffc003f00ffc003fff
  | 3, 11 => 0xf0fc3f03e00ff3fc3ff0fffffffffffffff003ffc000e3e000e33cf39f0f0bff33cf0000ff003ffc0000000003f0fffff0ff3ff3ffffffffffff039ccc18f2cb5000000000001c1fff1cc30c60f0003cc0300000ff003ffc0f0003ff03fc
  | 3, 12 => 0xffe000e33cf39ffffffff3cf0000fffffffffff00c03c3ff0000ff003ffc0ff0000000000000ff18c0000ccccc00032bfc00ffffc0000fffffffffff0000000000000ffffc0003fffc00ffffc0000fffffffc3fffc00ffffc0000000000003f0
  | 3, 13 => 0xffffff18ffff5ffffffffffffc00ffffc0000ffffc003fff039c00003fff500003ffe800e3e000e33cf39f0ffbc333cf0000f0fc3f03e00ffffc3ff3039cff18f2cb5ccccf32ab2bffff00ffc003ffffffffffffffffffffc0000ffffc0003ff
  | 3, 14 => 0xf03c0fc10000000000dfc00ff18c0000ffffc0003ffffff0f0000fc0ff00c03c00c0000ffffff03e00ff3fc3fffffffff03fffc1ff00c03c00dfc00ffffc0000ffffc03c3ffffff00e33cf39f0ffbff3fcffc00ff0000000ffffc0003fc
  | 3, 15 => 0xff003ffc0ff003ffc3fc0000ff0000fc0ff00003c3fcfc00ffffc0000ffffffc3fff000000000000000ff0000000039cff18ffff5fcccff3abefffff0f03c0fc1ff00c03c3ff0000f0fc3ffff00ff3fc3ff2fc00ffffc0000ffffc0003ff
  | 4, 0 => 0xfffffffff000000003f20000fffffffff000000003fce3e000e33cf390000000000003ffcc18fffffccccf32ab2bffff0f03c0fc1ff00ffffc0dfc0000e70000000330000000fc6300e70000a00000000000ffff0f03c0fc1ffffc03fc0f
  | 4, 1 => 0xfffc3fffe00ff3fc3ffeffffffffc0fc1ffffc03c3fffc000f03c0000ff00c00000d039ccc18ffcbfccccffebf2bffff0f03fffffff00ffffc0dffff000000000ffffffc3c00e000fffbc0000fffcc0003ffffffffffffffffffffffffcf
  | 4, 2 => 0x3ff00003ffff00003fc3c00fc63ffffc000affffc0017ffe00000e300000f0ffbfc3fcf03ffcc18f2cb5ccccfffff2bfffffffffffffffccfffebff0000ff18ff034ffccffc2bfffc6300e70000afffffffffff0000ff0000000ff003ffc000
  | 4, 3 => 0xe3e000e33cf39fff0fc3f3cffffffffffffff00ffc003c03ffff00ffc003f00000000000e3e0fffbfcf39fffcfc333ff0000fffc3f03e00ff3fc3ff2000000fc0003e00ff3fc3ff203ff00000003f00000003c00fffffffffffff000000003ff
  | 4, 4 => 0xff003ffc0fffffffffff0000000000000ff003ffc3fc0000ff003ffc0ff003fffffce3e000e33cf3900003c33000e3e000e33cf39ffffbffffcfffff000000000ffffffffc030000ff003ffc0ff003fc03fcfc00ffffffffe00000000000
  | 4, 5 => 0xfffff0fc3f03e00ff3fc3ff20000ff003ffc0ff003ffc3ff0000f0fc0000000ff3fc3c00000000000000000000000000e3e000e33cf3900f08003003fc00fffffffc000000000000ffff000000000fffffc330000000000000000ffffffffc00
  | 4, 6 => 0xe3e000e33cf39fff0bc333cffc6303e70034a33330015404039ccc18f2cb5cfcff3eef3b0000f0003f00000003fc03f0ffffff003ffc0ffffffffc00ffff0003c00010000c000001039cff18fefb5ffccff3abffe00000e30000000f000003c2
  | 4, 7 => 0xff003ffc0ff00fffc3fdfc6333e70d34a003300014d4000000e33cf3900f03c033cfffff0f03c0fc1ffffffffc0de00000e300000f00000003ccffff000000000ffff3fffc00039ccc18fffffccccf32ab2bffff000000000f0ffbff3c00
  | 4, 8 => 0xf0fc3f03e00ff3fc3ff21c00ff1cc000000000000000ffff000000000ffffffffc0d0000f0fc3f03e00ff3c033f2fc00ffffc0000fff080003ffffffff03fffc1ff00fffc3fd00000f0000fc0ff00003c00c0000f0fc3f03e00ff3fc3fff
  | 4, 9 => 0xff00c03c00dfc00fffffffc0ffffc0003ffe00000e300000f0f0bc333cffffffffffffc000000000000039ccc18f2cb5ffccf32ab2bffff00ffc003f00ffc00000303ffcc18ffffffffffffffffe3e000e33fffff0f0bc333cf
  | 4, 10 => 0xf0fc3f03e00ff0000000039ccc18f2cb5ccccf32abff0000f0fc3f03e00ff3fffff2fc00ffffc0000ffccc0003ff1c1fff1cc30c60f0f43ccc00ffffff003ffc0ff003ffc3fc0000ff003ffc0ff003ffc3fcffff00ffc000000ffc003c03
  | 4, 11 => 0x3fffc00039ccc18f2cb5ffccf33eb2f039cff18f2cb5ffccfffebff000000ffc003f00000000003ffff0fffc0fffff00c03c00f03ff00003ffff00ffffffc030000f0fc3f03e000000003f2e00000e300000fff080003cf
  | 4, 12 => 0xffff00ffc003fffffffffc0303ff00003ffff00003fffc00ffff00ffc003f00ffc003c000000f0fc3f03e000000003f00000ff1cc30c60f0f43ccc30039cff18ffff5ffccc0003ff0380ff18fcf31ffccfc323ff03ff00003ffffff00ffffc0d
  | 4, 13 => 0x380000030c31f0c0b0223cfe00000e300000fff0bffc3cf0000fffffffff00ffc003fffe3e000e33cf39f000803000d0000000000000fffffffffffffe000e33cf39f0f0bc333cf039cff18f2cb5000000000000000ff003ffc0ff003ffc3f0
  | 4, 14 => 0x39fcc18f3cf7ccccf3eef2b000000003ffff00000000000e00000e300000f0f0bc033cffffffffffffffff00c03c00dffff0f03c0fc1000000000000000ff003ffc0000000003fc0000f0fc3f03e00f03fc33f2038000003cf3100000000000
  | 4, 15 => 0xfc00ffffc0000f0f080003cfe3e0f0e33ff39f0f0bff33ff001f0000030c6000003ccc00e3e0ffffffffff0f0bc333ffffff00ffc003f00ff0003c02fffffffffffff00003fffc0003ff00003ffff00000000000039cfc18fffb5fcccfffabff
  | 5, 0 => 0xff000000000000000000ffe0fffffcf39f0f0bc333cfe000f0ff00000f0ff80003fffc00ffffff000ffffffc03ff0000f0fc3c03800ff3c033f2e3e0ffe33fff900000000000ffe0ffffffff9ffffffff3ffe3e0ffff3ffffffffbffffff
  | 5, 1 => 0xf0003f00000000000000ffff0fe3fcff9fff0fc3f3cffffffffc3fffeffffffffffe0000f0e03f03800f03fc33f2ffe0fffffcf39000000000000000f0fc3f03e00f03c033c20000f0fc3f03effff3fffff2e3e0ffe33cf39fff0bc333ff
  | 5, 2 => 0xf0f43ccc300000ff003f000ff003fc03fcffff00fffcf3ff0fffc33fcffffffffffffffffffffffff2fffffffffffffffffffffffc0000000000000ff0000000000000fffc3f03effff3fc3ffe0000f0fc3f00000ff3fc03f2
  | 5, 3 => 0xfffc00000ffff00003feffffffffffffffffffc333ffffffffffffffff0ffbff3fff1c1f001cc0006000f4000c00e3e0f0ff3cf39f0ffbc333ffffe0fffffff3ffffffff3fff0000ff003ffc0f0003c303cc1c1f0f00c00c00f00400c000
  | 5, 4 => 0xfc00ff003ffc0fffffffc3fcfc0000000000000000000000fc00ffffffffefffffffffffe3e0f0ff3ff3ff0f0bc333cfffffffffffffffff0bfff3fffffffffffffc0fffffffffffe3e0ffe33fff9f0f0bc333cffc00000000000ffffffc3c00
  | 5, 5 => 0xe000ffe300000fff080003fffc00f0fc3f03effffffc3ff20000f0003ff00f0003ff03fc000000000000000000000000e3e0f0ff3ff3f00000000000fffffffffffffffff3fffffefffffffffffffffffffffffffffffffffffffffffffc3fff
  | 5, 6 => 0xff003cf00ff003c303fcffffffffffffffffffffc3ffffffffffff03efffffffffff0000f0fc00000000000000000000fffc3ffc0ffff3ffc3fe
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffffffffffffaaaaeabfe8fb610ff7bd4511ffddd5403ff914aaa002bac0ff553ffc170fffffffffffffaaaaeabfe8fb610ff7bd4511ffddd5403ff914aff423ffc0ff553ffc3fc48a5f0fc3f03e55ff3fc3ff2ffffaa94abaeeaaaaeabfc00
  | 0, 1 => 0x279ccc39f2cb5ccccf32ab2b01ef556b7ffff00002abfe8fb610ff7bd4511ffddd5403fffffffffffffffaaaaeabfe8ffffffffffffffaaaaeabfe8f6e10ecbdd0411ddffd54037bb610aa1080000ffddd54017048a5a0942b02e55ff3fc3d70
  | 0, 2 => 0xfe10ffffd4511aaaac00028ffe10ffffd4511ffffd5403ff000000000000055551540170b610ff7bd4511ffddd5403fffe10ffffd4511ffffd5403ffb7deff7bffff5ffddfffebffffffaa94abaeeffffffffd700000556b545110000000028f
  | 0, 3 => 0xb7deff7bffff5ffddfffebff000000000000055551540170ffffffffffffffffffffffff914aff423ffc0ff553ffc3fcfe10ffffd4511ffffd5403ff914aff423ffc0ff553ffc3fc01ef00002baee00002abfc00ffffaa94abaeeffffffffd70
  | 0, 4 => 0xb7deff7bffff5ffddfffebffffffffffffffffffffffffff6eb500bdc003f00aac003c03fe10aa9480000ffffd5401700000556b54511555515403ff49ef00842baee00222abfc0048a5f0fc3f03e55ff3fc3ff2d9efaa942baeeffff3fffd70
  | 0, 5 => 0xe3e055eb7cf39a0a0a83328fb75a5f6bd4fd1aa00c03c28fb7deff7bffff5ffddfffebff914aff423ffc0ff553ffc3fcb7deaa10abae4ffddfffe970fffffffffffffaaaaeabfe8fffffffffffffffffffffffffffffffffffffffffffffffff
  | 0, 6 => 0x49ef00842baee00222abfc0048a5f0fc3f03e55ff3fc3ff2b75a0f03c0fc1aa00c03c00d914aff423ffc0ff553ffc3fc000000000000055551540170fffffffffffffaaaaeabfe8fb610ff7bd4511ffddd5403ffe3e055eb7cf39f0f0bc333cf
  | 0, 7 => 0x1ef00002baee00002abfc006fbdecbdfbcbfddffffebf7b48a5f0fc3f03e55ff3fc3ff2ffffaa94abaeeffffffffd70b610ff7bd4511aa88c00028ffffffffffffffaaaaeabfe8ffffffffffffffaaaaeabfe8f01ef00002baee00002abfc00
  | 0, 8 => 0x1c1faa14830c60f0f43ccc30b610ee39d0411ffddd54037be20055eb54511f0f094003cffe10ffffd4511aaaac00028ffe10ffffd4511ffffd5403fffe10ffffd4511ffffd5403ff914aff423ffc0ff553ffc3fcfe10ffffd4511ffffd5403ff
  | 0, 9 => 0xb7deff7bffff5aa88eabea8fb75a0f03c0fc1aa00c03c00da200556b54511f0d094003cfe3e055eb7cf39f0f0bc333cf914aff423ffc0ff553ffc3fc48a5f0fc3f03e55ff3fc3ff2d9effffe3fffeffff3fffffe48a5f0fc3f03e55ff3fc3ff2
  | 0, 10 => 0x48a5f0fc3f03e55ff3fc3ff21c10aa14800000f0f41400300000556b545110000000028fffffffffffffffffffffffff279ccc39f2cb5ddddf76ab7ba3c0556b7cf31f0d0bc323cf279cfc79ffcb5ddddffeabfbebe155ef7cf3bf0f2bc337cf
  | 0, 11 => 0x9000ff4214500ff5515403fcd9ef0fbe00ffeaaaa003fc0eb7deff7bffff5eeccfbbebafb610ff7bd4511ffddd5403fffffffafcbfafeffffffffff2a610fd7bd4511fdddd5403ffff5afffffffd1fffffffc3ff48a5f0fc3f03e55ff3fc3ff2
  | 0, 12 => 0x1410aa10800000f0d4140030914aff423ffc0ff553ffc3fc48a5f0fc3f03e55ff3fc3ff2914aaa296bad1ff553ffc173f3eaffeb7fff9fff5bfff3ffe3e055eb7cf39f0f0bc333cf48a5f0fc3f03e55ff3fc3ff2ff5afffffffd1fffffffc3ff
  | 0, 13 => 0xe3e055eb7cf39f0f0bc333cffe10ffffd4511ffffd5403ffe2a055eb7c539f0f0bc033cfb7deff7bffff5fad8febebcfd9effffe3fffeffff3fffffeb7deff7bffff5aa88eabea8ffffffffffffffaaaaeabfe8fffffffffffffffffffffffff
  | 0, 14 => 0xb75a0f03c0fc1aa00c03c00dfe10ffffd4511ffffd5403ff6eb500bdc003f00aac003c0348a5a0942b02e55ff3fc3d70b7deff7bffff5ffddfffebff48a5f5ff7f53f55ff3fc3fff0000556b545110000000028fb75a0a0080ac0aa00c03c000
  | 0, 15 => 0x914aff6b7ffd1ff553ffc3fffeb5ffffff53fffffffc3fff4800f0fc1401055ff15403f2914aff423ffc0ff553ffc3fce3e055eb7cf39f5f5bd733fffe10ffffd4511ffffd5403ffffffaa94abaeeffffffffd70f610fffbd4511fffdd5403ff
  | 1, 0 => 0xfffffffffffffffffffffffffe10ffffd4511aaaac00028fd9effffe3fffeaaaa2abfe8efe10ffffd4511ffffd5403ff48a5f0d43f02e55ff3fc3ff048a5f5ff7f53f55ff3fc3fff48a5f0fc3f03e55ff3fc3ff2ffffffd6bffeeffffffffffc
  | 1, 1 => 0xebe5f5ff7ff3ff5ffbff3fff27ffcc39fbeffccccfbbff2bffffffffffffffafafebffcfe3e055eb7cf39f0f0bc333cf2610fc79d4411ddddd5403fbb75a5a6894ad0aa00c03c282ffffaa94abaeeffffffffd7048a5f0fc3f03e00aa2a83e82
  | 1, 2 => 0x914aff423ffc0ff553ffc3fc914aff423ffc0aa002abc28cfff0fffffcf39fffffd733fffffffafcbfafeaaaaeabfe82b79cff7bf6db5ffddf76abffe20055eb54511a0a0800028f914aff423ffc0ff553ffc3fcfeb5ffffff53fffffffc3fff
  | 1, 3 => 0xd9efaa942baeeffff3fffd70914aff423ffc0ff553ffc3fc6eb500bdc003f55ffd543d7348a5a5976b52f55ff3fc3d7d0000000000000000000000006eb500bdc003f00aac003c03000000000000000000000000b610ff7bd4511ffddd5403ff
  | 1, 4 => 0xfffffffffffffffffffffffffe10ffffd4511ffffd5403fffe10ffffd4511ffffd5403ffffffffffffffffffffffffff2610cc39d0411ddddd54037bb7deff7bffff5ffddfffebff48a5f0fc3f03e55ff3fc3ff2279ccc39f2cb5ccccf32ab2b
  | 1, 5 => 0xf0403f00055553fc03f0914afa403fac0ff553ffc3f00000556b54511555515403ff2610f041ff0015555ffc03f1f3eaaa802bae8fff5bfff170b7deee39fbef5ffddfffeb7be3e055eb7cf39f0f0bc333cffffffffffffffaaaaeabfe8f
  | 1, 6 => 0xfffffffffffffffffffffffffffffffffffffaaaaeabfe8ffeb5ffffff53fffffffc3fff4800f0fc1401055ff15403f2fff0aa94a8a28fffffd73170e3e055eb7cf39f0f0bc333cfb7d0ff7bfcf31ffddfd723ffd9effffe3fffeffff3fffffe
  | 1, 7 => 0x1ef556b7ffff00002abfe8fffffffffffffffffffffffff914aff423ffc0aa002abc28cb79cff7bf6db5ffddf76abffebe5a0942ba2ef5ffbff3d70fe10ffffd4511ffffd5403ff482100840000a00220001400ffffffffffffffffffffffff
  | 1, 8 => 0xfe10ffffd4511ffffd5403fffe10ffffd4511ffffd5403ff6eb555ffd453f00aac003e8fe3e055eb7cf39f0f0bc333cfebe5f5ff7ff3ff5ffbff3ffffffffffffffffaaaaeabfe8fffffffffffffffafafebffcfb610ff7bd4511ffddd5403ff
  | 1, 9 => 0xfeb5ffffff53fffffffc3fff0000f0781401055dd15403f2914aff423ffc0ff553ffc3fce3e055eb7cf39f0f0bc333cf0084f0783f03455dd3fc2bf2fffffffffffffaaaaeabfe8fffffaa94abaeeffffffffd70ffffffffffffffffffffffff
  | 1, 10 => 0x494af0fc14ad055ff157c3f2fe10aa9480000ffffd540170ffffffffffffffffffffffff000000000000055551540170fffffffffffffaaaaeabfe8fb610ff7bd4511ffddd5403ff48a5f0fc3f03e55ff3fc3ff2fe10ffffd4511ffffd5403ff
  | 1, 11 => 0xb79cff7bf6db5ffddf76abffffffffffffffffffffffffff48a5f0fc3f03e00aa2a83e82e34055eb7cf11f0f0bc303cf1c1faa14830c60a0a428cc0048a5f0fc3f03e55ff3fc3ff2914aff423ffc0ff553ffc3fcebe5f5ff7ff3fa0aaaab3e8f
  | 1, 12 => 0xfffffffffffffffffffffffffe10ffffd4511ffffd5403ffb75a5f6bd4fd1aa00c03c28fe3e055eb7cf39f0f0bc333cf27ffcc39fbeffccccfbbff2b914aff423ffc0ff553ffc3fcffffffffffffffffffffffff48a5f0fc3f03e55ff3fc3ff2
  | 1, 13 => 0xffffffffffffffffffffffff48a5a0942b02e55ff3fc3d70ff5afffffffd1fffffffc3ff9000ff4214500ff5515403fcf3eaffeb7fff9fff5bfff3ffe3e055eb7cf39a0a0a83328f48a5f0fc3f03e55ff3fc3ff2e20055eb54511f0f094003cf
  | 1, 14 => 0x1ef00002baee00002abfc00ffffaa94abaeeffffffffd7048a5f0fc3f03e55ff3fc3ff2b610ff7bd4511ffddd5403ffffffffd6bffeeaaaaeabfe8c48a5f0fc3f03e55ff3fc3ff2fe10ffffd4511ffffd5403ffffffaa94abaeefafafebfd40
  | 1, 15 => 0x914aff423ffc0aa002abc28c141eaa10830c40f0d43cc830fe10ffffd4511ffffd5403ff6eb500948002e00aac003c0001ef00002baee55553fffd70b75a0f03c0fc1ff55d57c17d48a5f0fc3f03e55ff3fc3ff2e2a055eb7c539f0f0bc033cf
  | 2, 0 => 0xffffaa94abaeeffffffffd70279ccc39f2cb5ddddf76ab7bf7f0fffbfcf39fffdfd733fffe10ffffd4511ffffd5403ff01ef00002baee00002abfc00e3ef55eb7fffff0f0bebffcf000000000000055551540170ebef55ef7fffff0f2bebffcf
  | 2, 1 => 0xe3e055eb7cf39f0f0bc333cfe3c055eb7cf31f0f0bc323cffff0fffffcf39fffffd733ff48a5f0fc3f03e00aa2a83e82ffffffffffffffffffffffff6f5a00bdebad100aaeabc003fffffffffffffaaaaeabfe8f
  | 2, 2 => 0x90a5ff421452eff551543ffcb6b50f03eb52faa00ea83c0d482100840000a00220001400fffffffffffffaaaaeabfe8ff7fefffbffffdfffdffffbfffeb5ffffff53fffffffc3fffffffaa94abaeeaaaaeabfc00ffffffffffffffffffffffff
  | 2, 3 => 0xffffaa94abaeeffffffffd70fe10ffffd4511ffffd5403ffb7deff7bffff5ffddfffebffb7deff7bffff5eeccfbbebafd9effffe3fffeffff3fffffeb7deff7bffff5eeccfbbebafe3e055eb7cf39f0f0bc333cf6eb555d69452e00aac003e8c
  | 2, 4 => 0xf04014000555515403f0feb5ffffd453fffffd543fff6e1000bdc001100aac000003feb5ffffff53fffffffc3ffffe10ffffd4511ffffd5403ffffffffffffffffffffffffff01ef00002baee55553fffd70ff5afffffffd1fffffffc3ff
  | 2, 5 => 0xb7defe79ffef5ffddfffebfb6f9cecbdf2cb5ddfff76ab7bb75a0f03c0fc1aa00c03c00d6fbdecbdfbcbf88aaeaabe0bb7decf3bf2ff5eeccf33eb2ffffffffffffffffffffffffff7fa5febfcff9faf0fc3f3cfffffffffffffffffffffffff
  | 2, 6 => 0xe3e055eb7cf39f0f0bc333cfb7deff7bffff5fad8febebcfe3e055eb7cf39f5f5bd733ff279cdd7bf6db5ccccf32abaf1c1faa14830c60f0f43ccc3048a5f0fc3f03e55ff3fc3ff2e3ea55eb7fff9f0f0bebf3cfffffaa94abaeeffffffffd70
  | 2, 7 => 0xfff0fffffcf39fffffd733fffffffffffffffaaaaeabfe8ffe10ffffd4511fafad4003cfe3ef55eb7ffffa0a0aabfe8f49eff0fc3fafe55ff3fffff2b75a0f03c0fc1ff55d57c17dfffffad4bfaeeffffffffff0914aff423ffc0ff553ffc3fc
  | 2, 8 => 0xb75a0f03c0fc1aa00c03c00d27decc39fbef5ccccfbbeb2b0000556b545110000000028f6eb5f0fdff03f55ffffc3ff348a500bc0003e00aa0003c02ffffaa94abaeeffffffffd70e20055eb54511f5f595403ff0000556b545110000000028f
  | 2, 9 => 0xe2a055eb54539f0f094033cf6fff00bdebaff00aaeabfc0348a5f0fc3f03e55ff3fc3ff2fffffffffffffffffffffffffffffafcbfafeffffffffff2ffffffffffffffffffffffffe3ef55eb7fffff5f5bffffff6eb500bdc003f00aac003c03
  | 2, 10 => 0xfeb5ffffff53faaaaea83e8fffffffffffffffffffffffff914aff423ffc0ff553ffc3fcffffaa94abaeeffffffffd70ea00f5ff54511f5ff95403fffffffffffffffffffffffffffe10fafc94010ffffd5403f2fffffffffffffaaaaeabfe8f
  | 2, 11 => 0x55551540170b7deff7bffff5ffddfffebffffffffffffffffafafebffcf279ccc39f2cb5ddddf76ab7b279ccc39f2cb5ddddf76ab7bfeb5ffffff53fffffffc3fff49eff0fc3fafe55ff3fffff200a500002b02e00002a83c00
  | 2, 12 => 0xfe10ffffd4511ffffd5403ff00000000000000000000000048a5f0fc1403e55ff1543ff2ffffffffffffffffffffffff1c15aa14830060f0f43c0c30ebe5f5ff7ff3ff5ffbff3fff279cec39fbcb5ddddffeab7b48a5f0fc3f03e55ff3fc3ff2
  | 2, 13 => 0x1c1faa14830c60f0f43ccc3048a5f0fc3f03e55ff3fc3ff2ffffaa94abaeeffffffffd70279cfc79ffcb58888eaaaa8b6eb500bdc003f00aac003c03904213420434022000014084b75a0f03c0fc1aa00c03c00d141a0a00800c00a00400c000
  | 2, 14 => 0xa340556b54f11a000803028ffeb5ffffff53fffffffc3fff279cfc79f6cb5ddddf76abfbe34055eb54f11f0f094303cfff5afffffffd1fffffffc3ffe3e055eb7cf39f5f5bd733ff000000000000000000000000fe10ffffd4511ffffd5403ff
  | 2, 15 => 0xe3e055eb7cf39f0f0bc333cf482100840000a11330441450e3e055eb7cf39f5f5bd733ffa3c0556b7cf31e0c0b83238ff3eaffeb7fff9fff5bfff3ffb79cff7bffdb5ffddffeabffffffffffffffffffffffffffffffffffffffffffffffffff
  | 3, 0 => 0x48a5f0d43f02e55ff3fc3ff027ffcc39fbeff8888eabfe0b0000556b545110000000028f914aff423ffc0ff553ffc3fcb7deff7bffff5ffddfffebffb75a0f03c0fc1aa00c03c00d6fbdecbdfbcbfcceefbabf2bb7ffff7bfffffffddfffffff
  | 3, 1 => 0x48a5f0d43f02e55ff3fc3ff0000000000000000000000000e3e055eb7cf39f5f5bd733ff6eb500bdc003f00aac003c03ff5aaa94abac0fffffffc170279ccc39f2cb5ccccf32ab2bf3eaffeb7fff9faf0bebf3cfffffaa94abaeeffffffffd70
  | 3, 2 => 0x48a5a0942b02e55ff3fc3d70ffffaa94abaeeffffffffd7001ef00002baee00002abfc00e3ef55eb7ffffa0a0aabfe8fe3ea55eb7cff9f0f0bc3f3cffff5fffffff3ffffffff3fff6fbdfcfdffcbfddffffebffb0000556b545110000000028f
  | 3, 3 => 0x486300840924a00220895400914aff423ffc0ff553ffc3fcfe10ffffd4511ffffd5403ff914aff423ffc0ff553ffc3fce3ef55eb7fffff0f0bebffcfffffaa94abaeeffffffffd70279ccc39f2cb5ddddf76ab7bfe10ffffd4511ffffd5403ff
  | 3, 4 => 0xffffffffffffffffffffffffeff555fffcf3ff0fafc33fcf27decc39f2ef5ccccf33eb2b1c1aaa14830c00f0f43cc030ffffffffffffffffffffffffb7deff7bffff5ffddfffebffe3ef55eb7fffff0f0bebffcfd9efffd63ffeeffff3fffffc
  | 3, 5 => 0xd9efffd63ffeeffff3fffffc26100001c00010000c000001e20055eb54511f5f595403ff279cfc79ffcb5ccccfbaabab279ccc39f2cb5ddddf76ab7b48a5a0bc2b03e55ff3fc3d7248a5a0942b02e55ff3fc3d70e3e555eb7ff3ff0f0beb3fcf
  | 3, 6 => 0x48a5f0fc3f03e55ff3fc3ff2fff0fffffcf39aaaae83328fffffaa94abaeeffffffffd70ffffffffffffffffffffffffb7deee39fbef5eeccfbbeb2bffdeffffffff5fffffffebffffff0fbfc0fffaaaac03fc0f48a5f0fc3f03e55ff3fc3ff2
  | 3, 7 => 0xa0002b00055553fc0170fe10ffffd4511ffffd5403ffe3e055eb7cf39f0f0bc333cf91efff423ffeeff553fffffc014a00002bac000002abc0008140556b7cf11f0503c303cfe20055eb54511f0f094003cfb7deff7bffff5ffddfffebff
  | 3, 8 => 0x1ef00002baee00002abfc00ffffaa94abaeeffffffffd70279ccc39f2cb5ccccf32ab2bf7fefffbffffdfffdffffbffe3e555eb7cf3ff0f0bc33fcfebe5f5ff7ff3ff0fabeb3fcf000000000000000000000000e3e055eb7cf39a0a0a83328f
  | 3, 9 => 0x48a5a0942b02e55ff3fc3d7048a5f5ff7f53f55ff3fc3fff014a000000ac00000003c00091efff423ffeeff553fffffcffffffffffffffffffffffff27bdcc39f2cbfccccf32bf2bfffffafcbfafeffffffffff2b75a0f03c0fc1aa00c03c00d
  | 3, 10 => 0x48a5f0fd7f03f55ff3fc3ff3b7deff7bffff5ffddfffebff0c15001480006000a4000c00000f0000030c60000028cc00ffffeebdfbefffffffffff7b1c1faa14830c60f0f43ccc30ffffffd6bffeeffffffffffc6eb500bdc003f00aac003c03
  | 3, 11 => 0x48a5f0fc3f03e55ff3fc3ff2ffffffffffffffffffffffffe3e0f5eb7ff39f5f5bff33ff914aff423ffc0ff553ffc3fcffffffffffffffffffffffffb7deee39fbef5aa88eabea0b1c1faa14830c60f0f43ccc30914aff423ffc0ff553ffc3fc
  | 3, 12 => 0xfffaffffffff9ffffffff3ff0000556b545110000000028f914aff423ffc0ff553ffc3fcb610ff7bd4511eeccd1003affe10ffffd4511ffffd5403ff000000000000055551540170ff5afffffffd1fffffffc3fffe10ffffd4511ffffd5403ff
  | 3, 13 => 0xfffffffffffffffffffffffffe10ffffd4511ffffd5403ff01ce00002bae400002abe800ebe0f5ff7cf39f5ffbd733ff48a5f0fc3f03e55ff3fc3ff2b79cff7bf6db5eeccf32abaf6eb500bdc003f55ffd543d73ffffffffffffffffffffffff
  | 3, 14 => 0x503405010000000000dfe10ffffd4511ffffd5403ffb75a0f0280fc0aa00c03c00c48a5f5ff7f53f55ff3fc3fffb75aff43fffc1aa00eabc28dfe10ffffd4511ffffd5403fffffffffffffffffffffffffffe10ffd694500ffffd5403fc
  | 3, 15 => 0xd9efffd63ffeeffff3fffffc914aff4214fc0ff55157c3fcfeb5ffffff53fffffffc3fff4800a0940000055ff1540170b7deff7bffff5fedcffbebefb75a0f03c0fc1aa00c03c00d48a5f0fc3f03e55ff3fc3ff2fe10ffffd4511ffffd5403ff
  | 4, 0 => 0x556b545110000000028f0000556b545110000000028ff3eaffeb7fff9aaa0aabf28f27ffcc39fbeffccccfbbff2bb75a0f03c0fc1aa00c03c00d480000840000000220000000482100840000a00220001400b75a0f03c0fc1aa00c03c00d
  | 4, 1 => 0x48a5f5fe3f53e55ff3fc3ffeff5affffd4fd1ffffd57c3ffb6100f03c0501aa00c00000d27bdcc39fbcbfccccfbabf2bb7ff0f03ebfefaa00eabfc0dffffaa94abaeeffffffffd70f610fffbd4511fffdd5403ffffffffffffffffffffffffff
  | 4, 2 => 0x1ef00002baee00002abfc00fe31ffffd451bffffd5417ffeaa5f5ff7f53ff5ffbfc3fff27ffcc39fbeffccccfbbff2bffffffffffffffffffffffffb694ff7bff535ffddffc2bff482100840000a55771541570914aff423ffc0ff553ffc3fc
  | 4, 3 => 0xe3e055eb7cf39f0f0bc333cffffffffffffffaaaaeabfe8f6eb500bdc003f00aac003c03f7f0fffbfcf39fffdfd733ffd8a5fffe3f53effff3fc3ffe48a500bc0003e55ff1543d7200a500000002e00000003c00fffffffffffffaaaaeabfe8f
  | 4, 4 => 0x914aff423ffc0ff553ffc3fc000000000000055551540170914aff423ffc0ff553ffc3fce3e055eb7cf39a0a0a83328ffbefffff7ffffffffbffffffffffaa94abaeeffffffffd70914aff423ffc0ff553ffc3fcfffffffffffffaaaaeabfe8f
  | 4, 5 => 0xfffffafcbfafeffffffffff2914aff423ffc0ff553ffc3fc48a5f0fc3f03e55ff3fc3ff248a5a0942b02e00aa2a83c00e3e055eb7cf39a0a0a83328fff5afffffffd1aaaaeabc28fffffaa94abaeeffffffffd70000000000000055551540170
  | 4, 6 => 0xf3e0ffeb7cf39fff5bd733ffd86303860034a22220015404279ccc39f2cb5cdcdf36ab3b48a5f0d43f02e55ff3fc3ff0ffffffd6bffeeffffffffffc26100001c00010000c000001b7dcff7bfefb5ffddff7abffe20055eb54511f0f094003cf
  | 4, 7 => 0x914aff423ffc0ff553ffc3fc482111c60410a0022000148440a055eb7c53950f03c033cfffffaf97ebfefffffffffd7de20055eb54511f0f094003cfffffaa94abaeeffffffffd70279ccc39f2cb5ccccf32ab2bffffaa94abaeeffffffffd70
  | 4, 8 => 0xd9effafc3fafeffff3fffff21c10aa14800000a0a4000000ffffaa94abaeeffffffffd7048a5f0fc3f03e55ff3fc3ff2fe10ffffd4511ffffd5403ffb75aff43fffc1ff55fffc3fd914a0f0200fc0aa00003c00c48a5f0fc3f03e55ff3fc3ff2
  | 4, 9 => 0xff5afffffffd1fffffffc3ffe20055eb54511f0f094003cffffffffffffffaaaaeabfe8fb79cee39f2cb5ffddf76ab7b6eb500bdc003f00aac003c0327ffcc39fbeffddddfffff7be3e055eb7cf39f0f0bc333cf
  | 4, 10 => 0x48a5f0fc3f03e55ff3fc3ff2279ccc39f2cb5ccccf32ab2b48a5f0fc3f03e55ff3fc3ff2fe10ffffd4511ffffd5403ff1c1faa14830c60f0f43ccc30ffffffd6bffeeffffffffffc914aff423ffc0ff553ffc3fc6eb500bdc003f00aac003c03
  | 4, 11 => 0x279ccc39f2cb5ccccf32ab2bb7deff7bffff5ffddfffebff000000294001100000000003b75a0f2bc0fd1aa00c03c00f01ef00002baee00002abfc00000050681401000000000282f200ffeb54511fff595403ff
  | 4, 12 => 0xffffaabdebaffffffffffd7301ef00002baee00002abfc006eb500bdc003f00aac003c0348a5f0fc3f03e55ff3fc3ff2000000000000005050140030b7deff7bffff5ffddfffebffb7d0ff7bfcf31ffddfd723ff01ef00002baee00002abfc00
  | 4, 13 => 0xa380556b74d31f0d0b4223cff34affeb7ffd1fff5bffc3ff0000556b545110000000028fe3e055eb7cf39a0a0a83328f000000000000055551540170fff0fffffcf39fafafc333cfb79cff7bf6db5aa88e22aa8f914aff423ffc0ff553ffc3fc
  | 4, 14 => 0x279fcc39f3cf7ccccf3aef2b000000000000000000000000e2a055eb7c539f0f0bc033cffffffffffffffaaaaeabfe8fb75a0f03c0fc1aa00c03c00d00005542145000000000028c48a5f0fc3f03e55ff3fc3ff2a3c0556b7cf31a080a83228f
  | 4, 15 => 0xfe10ffffd4511fafad4003cfe3e0f5eb7ff39f5f5bff33ff000f0000030c60000028cc00e3e055eb7cf39f0f0bc333cf6eb500bdc003f00aac003c03fffffffffffffaaaaeabfe8f01ef00002baee00002abfc00a7dcfd7bfffb5fdddfffabff
  | 5, 0 => 0x9000ff4214500aa00000028cfff0fffffcf39fafafc333cfea00f5ff54511f5ff95403fffe10ffffff511ffffffc03ff48a0f0fc3c03855ff3d433f2f3eaffeb7fff9aaa0aabf28ffffaffffffff9ffffffff3fffbefffff7ffffffffbffffff
  | 5, 1 => 0xf0403f00000002a80280f7fa5febfcff9faf0fc3f3cffffffffebfffeffffffffffe40a0f0e83f03855f53fc33f2fff0fffffcf39aaaae83328f48a5f0fc3f03e50fa3e83fc2d9effafc3fafeffff3fffff2f3e0ffeb7cf39fff5bd733ff
  | 5, 2 => 0x50501400309000ff423f500ff553fc03fceff555fffcf3ff0fafc33fcfffffffffffffffffffffffffffffffffffffffffffffffff9000aa0000000ff551540170d8a5fffe3f53effff3fc3ffe4800f0fc3f01055ff3fc03f2
  | 5, 3 => 0xd800fffe14510ffff15403feffffffffffffffffffffffffffffffffffffffffffffffff0c15001480006000a4000c00ebe0f5ff7cf39f5ffbd733fffff5fffffff3ffffffff3fff914aff423ffc0fa503ebc3cc141a0a00800c00a00400c000
  | 5, 4 => 0xff5affd6bffc0fffffffc3fcfe10aa9480000aaaac000000ffffffffffffffffffffffffebe5f5ff7ff3ff0fabeb3fcffffffffffffffffffffffffffffffffffffffffffffffffff3eaffeb7fff9faf0bebf3cffeb5aa94ab02effffffc3d70
  | 5, 5 => 0xf200ffeb54511fff595403fffeb5fafcbf03effffffc3ff28140f5423ff00f5553ff03fc914aaa002bac0aa002abc000ebe5f5ff7ff3fa0aaaab3e8fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 5, 6 => 0x9140ff423cf00ff553d703fcffffffffffffffffffffffffffffffffffffffffffffffff4800f0fc1401000aa0000282d94afffe3ffd0ffff3ffc3fe
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 96 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 96 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 693 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 693 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 693 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 693 then wireAt i else 0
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
  | 5 => 20
  | 6 => 257
  | 7 => 875
  | 8 => 507
  | 9 => 23
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfcc81b4ceec05022d89014e0d2ef472bc20723a29f9466f09e1dccdd9ba58b198de236fd65221eed54e6890d50f7ad3650b17fac48ea986d3829f13d2581190217b5d1bc0feeea7d0c000ea60beaf51b
  | 6, 0 => 0x46d9b8fa44a198c94479f16c4347cc6b42e8723242d72be141f8eb4d40cad6b140aef489406b17814024c561401f6a13401d5ec24013f3e93d7bab473b80e52c37c08cf23768ac9735f31bdc35ef25c13416b297310abc0430f19ce8302bd0f72b651f1d2b4981b42adaeff52a4035bf2917edf72824f5e7259aa9a9252f06e723916ad3237e83b6232f8d6f21aa48a6212d222420f4454b1f943dcf1c964d901be984721b0cacea19aa6e4d192e0ced190f917c1782142916eb9ff916ae77b21583e69a14f1b0af117f215b0fb6a3ef0c9e49b80c614aee08d606360770e17805d793ab052b7467037b327a0239995401e21a6a010ad9130108cdc200b73fac
  | 6, 1 => 0x8b225a318acd47f68967077a8892b22e87e010c2871318c886b4123185fa698c8414107e83fe57ec82c3d7f7819c9b0c807883bc803f4b377eeceb207df1358a7c45e03b7b31b0eb7ae6c451799b9cfb788b068b78774a4c769e25d774b703aa72b179ab708618ce6fdce4ca6eead3b16ee0416a6e418c3f6c3b3ed06a5e12b469c10fb569bb32b668b531cc64b7629a648bdc5f6489d10e63ca26cc62a4cff561997ddc618e4d9d613f39c65c2cff3e5ba616425b170bf05a7d9c7c597c07ed5761f71256d963f154e61ebc54ae427f54641eee545ef06753c3fab05340e46552b6b53d50bbe3274fc8bb914d2a2ac84bb8b6f64872d10a48237ef2473dd5be
  | 6, 2 => 0xc4731d75c41e0821c392d3d2c2f7a9d3c1ecfc6ec1e4f5abbf4cad09bf2e0c2ebeff02c2bc230078bc133a83b9918eb4b839e7b0b7e43eaab7c41d9eb798594bb797c005b78190aab63b0dd8b5b10f35b3e27241b343fe4fb3113b94b2cad8a7b2536edab081960eb06e7776af39ba42aeb2d146ae48bf2aadd62ed4ad561d3faadf5859aa183c21a96b35c8a81b107fa8169d9fa7e9e9ada76bab6ba653f425a64d9f69a4abbd83a46db37fa3c89e2b9f5c2062983882f597d678fa97ae53cd97ac487c963e7d5395f52d3694c05a21947fb05893d9074393bbaf8d9320aeed91bcabd6918796dd8f99b9938f4f76ac8eca85008de1ccac8cf0d11d8c985273
  | 6, 3 => 0xff57df3bfe905024fdec135dfc8ff7dbfb27cb83f960af29f77a6e83f74b0d6af5661606f39a72b6f338cf69f2cdcd64f187fa28f16d3668eed2b26aed27fb80ed180a5ded12af0fecf4126deb453df9eb4332a8e90c3bb3e8dffbfae7dadea7e78c6b5ce7640347e7476e2fe5fc3eaae4ee959ce36a7f9ee34217c4e3157cc8e2e660d8e25c31b0e10fd8b3e109f793e05d2cebe0376857dfca0baedf6e3804ddfe0100db882827daeccbc6daeac075d8f179e7d8d0a5d3d7ce34f1d36a3eb5d28deea5d1f40169d1e86fadd1cab274d1c28f8bcfa2f989cf8ef8eccd89b8b8cc8782cbcb97c18fcb92c37ccb26619fc602d678c594a234c4db1305c4755925
  | 6, 4 => 0xffa9fa39
  | 7, 0 => 0x12373fbc12344f22122b4304120d0f3e1120786e1116dee6110d860010f01bba10e7060f10daede3106e8c78105286ac103489f20ffd77280fb83edd0f0c76f70eea8c280e56e7f80e361c360d943bdc0cde70a10cd582ae0c7254fa0c51f0e90c33e2950b9cd77b0b57c2f90b5267ab0b1def470ae507220ac65b250a91bd830a7fa2dc0a5779500a3ba75e0a11ffa609e9056909451ef708ff05a508b4f0a30898c72f0854b33407a8ba9d076ca8b5073ebfe606be0edb067b72fa06744c5305e56fe5051aee4604e506f904bc7839043c606d039d8bc8034829b802f1115b02c3ed500285c8da0126197400fe0bba00ddacaa00d3eb2400babb9b0033d29f
  | 7, 1 => 0x278b7ca526cf67d3268b58172636069325c8bcd825b09a1423c3d3e623bd7fd6237aa77d2362218522ee679722776461225358f321f97daf21aab8b821811b9d216f511920e5525020e38a6120e0c955208cfc251f3c79491f2518ca1f0aba111e9c7e4d1e8773b91e7de7211e77574a1e54eed61dcdaff31d18c2e81cbc460c1caf01861cadccc41c1b4f211bbca6341b887ddb1b5f839e1abab82519a372361919e216190d62d618780cfb183977af181c0ca3177f261c175808f016ebb48e16658c1a166030cc165ad6cc163044fe160187df1557faf4152e33751513d52b14a557e014a271321455064213db80c4137d159a136dfdc713525e14130fd46b
  | 7, 2 => 0x399a680e3975eaa0395be0003927368d390d6cb5390a1faa388af81737ed4d1737e6f419377d40033734ec33370cfcf836e9b4de36d70d073652973f35d2ac5935bd43ca35b2ee453593e4463582d5673548f0c934fe19b334f5a8ff3472939a343e2e1c3416267d3407c4b8336bcf10326242f332607e9c3245056c3151dea330e893b330cc821c30be633530b1fb2c30166e862fbed9f72fab20bf2f81dc8a2f7bea182f3b37e52e30869a2e2d98992e17c79a2dc2b55f2d5390b72d3c4e342d36a8552c89e7172c76e7bc2c6dcd1f2c46766c2b41ce8e2ada22932a90604b29d8b8d12931c029291d786d28a985ec2891e9e2287f38ec28727a44283e1289
  | 7, 3 => 0x4bf172314b4b224f4af7ca634ae1b0824add0e754ad4bf8d4a8dc97d4a80849f4a47ad5a4a1cc89e4a128cd649e1d71549880388497ebefa4969bd2048fb6fdc48e36a4a487a7262471f10cd470a627b46aac11546510cc945deb83b45d8022045cebaee459003fa453b51c844b6707344a198c9449cab7f446036eb44376a154434ab2043e9dcbf43dcc8b443c02be143bbe51b425cbab842281bed41d1236f41795f66416c2cd9414c2a244128b8583fea01423f61959f3ed3e4373e9706b43e87621b3e5784fc3e0c274e3d7fd1de3d6446dd3d53b7463cc63f523cb5178d3c58ab683c1464d73c01a6cb3b8dcaae3b6bad703ac8ab9f3a6dfa2b3a15bdcf
  | 7, 4 => 0x5dd98a345d2738d75cc31b125c8581a55c75eba05c19f3645bd7019d5bc4bcc95bc1c96e5bbb63e35ae63bb05a3f1ea55a25d20559fde2ca595a8fb55821f3d65783609157589504571ac8f057105f8757070c4f56b3893556831ecf5600458e55d28c7355cf124055be50ef55662b0854fc33d354afdd6d5442c4755422d80d54101a5e53f4d42852f5349d52ec0ee752b6b53d529eb812528bda6c527949cb5263eb315256988051d60f31512a4ed850f659634f6d14b64f3b85ba4f39a49c4f3155844f29e0d14f099e364ee0a3f94dd2f6ac4dac8f334da79e4e4d9eef3e4d9065bf4d849ff84d5727714cdeec904cd089404cafc42b4ca8ccdc4c87408b
  | 7, 5 => 0x70abd6ca709884206f52aa766e295eb96de78ef06d7f61fd6d25bd346cd6c8606c85ab036c35f3ef6c269d1a6c1d2efc6c0ef7276bfb4b7e6af5956d6ac05b686a9dabb86a9092d56a77f3216a7398016a40c5b769fc76466903158268fe8c8768c920746889e0736808ce9367bc2ba96770f194675cdf6966c92d046672b2086602c52a65b1479c645d12ab642d337263e0daa363da6966632f3cb562d1bbfe62ccf2c46219265d61a383066142d73a6137a54861282ace610e0eaf60ed95f0608f099e60755279604d690f5ff81b615fd6473d5f02e4255ef28c9d5eeead255ea905645e2af37d5e1f4b115e168d085e1180a65e0501665dfd2e695ddd122b
  | 7, 6 => 0x832734518303c5de8294d1fc828bbd5d8285c69181e2ca168159c9f0814a9f478141899c80b868b77fa386e27f34ac6f7f16c98d7f0d5c5f7eb5a29b7dcbe3de7d9d1b4f7d6c15fc7d2cd0197caee35a7c8e66227c5bf14e7c049b887b4e07a07b3c6fc47b2246947ae5581c7a9af9cf7a8b82d67a8977857a6cb7da7a3c7af97956c48c794846d778af36c17897571877848f7c775bb9297759e18377210dc9771bab0277189268768628ac764ed88176497d337635c756762301637609b9cf75a999bc7567283f73ed845973b93c3b73a2ad45731e70dd72ebefca72ae237d72395a887231d3ce722e46e5722a8a6e7186a60771809d0171153f28710157bd
  | 7, 7 => 0x958aec5894e3145094c06ab9940b350f92addc80927c3e889254013c91c827d091a5c6ba91a06b6c919a97cf9181ceca911ba78c9113a2ba9111ef889110daea90a7af9c8f9cdb348f4f76ac8f297f5a8f212ce38f0e14ce8f0d1f5a8eec82708ee547f88ee289038ed7b53c8ec5d16a8eb24bdd8e5016ba8e2833808e1b7a948d31ab898d0fc2b58cd699228cc67b818bee0bd78bcf54e98bb8ea5b8b4205528afb01f28ac96ee18aaf606e8a89fb078a6c67b389a815928985c13e8911868688bfa949882df26787741d358746381b8706894b868ac88b8597b3f08494ef1284648dad842f35f48418d0d183ecc9d683bdb7d783b3d109836a57f883420aeb
  | 7, 8 => 0xa71f529ca6d67604a62f43d8a61fc95ea544fc09a4d3afe8a4cde5cda4ca2b77a470f574a3c6529da378b4b9a2d4b0bba2d128c4a2b19b44a1d88848a17419bfa0b45952a08300a5a0806a56a01408eba00a0aa49f5dbb509f4083149ef5815a9e522e459e103f359dede79d9dbd96649db3b2ca9d693aad9d66ebda9d39b84f9d2c109c9d1eedb49d1992669d1829b39cb6c4159c83ed149c5450049c1267809c115c8e9bab27c59ad556c59ab5ef7f99f3d26399eba47299d39a8b99b77c19998e81dc993fbe53993a6305991a769d9907b8ee985a6d16983e43a297e462b797ae53cd97acbdb197ac487c979656a2975b89c19752cf4796908a2095faf2c5
  | 7, 9 => 0xbce877c6bcdc24c8bc405162bc1030f8bc0b478bbbfe3380bb3c340fba286b0cb9d94287b96599f6b8d73c9cb89f86c5b89a4bd5b81bab46b8160f6db7dc52c9b7abe818b7a1f54db789a7bfb777c4cfb7599c14b739b4d9b70544a2b6783b91b6223002b60cddb8b5a40fa5b57b861fb56e394bb4b03e0ab444604cb4374c41b398956eb374fb76b367914fb34acaf8b2e488ceb2df2d80b2bc8906b2b73e45b2ab3aa7b1d6f7a8b12d927fb11e3baab0cee992afc067caaef18a41ae27a039adc0bf04acc838f7ac3a708aac124d99abfe9dd5aafa63baaae116caaa7b3ef3a98fd9d3a964a337a9430d46a93de178a8bf5e89a8b2df49a7d3d57ba7ac2d15
  | 7, 10 => 0xcdd1fc9ccdcaa175cdb1a3c1cd679067cd3d5fe9ccb2b244cc3dd6abcc1f4056cc15e770cbc0b069cb82671bcb6c6a60cb503a95cae3e5e9ca9d12e7ca82e4d1ca468591c9e741a6c9e5c2adc9bb3a42c92fbc67c91f10f5c87bc2d7c861f688c81f2730c7dde41ec77d6521c75748cac6ebced0c6db6c58c6b2796bc65ac91bc65511a7c6423dd7c639282cc6380503c61e73d1c5bf53d9c5bade81c57678aac53960b9c3b5201bc3a53f24c33fdbf7c3031b4ec2b11c0dc25f657ac22a08b0c207bf66c1ecfc6ec1a029c6c18604b2c1816788c158b9cac1275bc5c11c134cc0f75b16c057779fc03691f8bdf972cbbdbbc94abdb64b1ebda6d551bd67066d
  | 7, 11 => 0xe2b088c6e293de15e25c31b0e2443485e20967a4e165d896e0f8803fe0a2eb0ae05d65ade05786c3e02ea024e01c9ac7dfcecda7dfcc4edcdf5e8ecfdde30552dda7b50cdd2a1c6bdd1950dedc77b289dc7605b3dc4e494fdc420a23dc185a64dbef145fdb8828b0db640746db5ce44bdb38df51db126aabd8d03b82d7ce34f1d7cd678fd7b762f6d7afbafdd7a57b10d786c149d74b9fccd7244ef1d723b091d6ecf6dfd6751751d633f60ad57f5945d4f9c91cd42cda16d4279a42d3b1d570d3984e2ad382c126d31fd210d31ebaeed1b12bfdd168923cd10a9143d0a00e0cd09f043ed02833bacfb91ec9cf5d67b2cee280cbce85770ace143b7dcdd59e19
  | 7, 12 => 0xf5a8419df54c801ef494a606f441931bf43eadc1f3e928d1f2ef5589f24d3e18f23d4da3f1f919cef13e1ccef0efa983f0eb88a8f0dd21bbf0cda741f024e4b7effe0a6fef7bc3b0ef78e883ef505835ef20aaeeef102628ef08c131ee5ea42fee5c41c7ee3a64e7eda63b9ded828e9eed7f06a7ed755617ecd6a87fec95637bebbf6fd7eba62559eb5b6847eacf18d8eac73b67eab87239ea993233e9a35f3de95de944e9000c28e8bdf12de7c77049e776c717e7762e8fe6e25abfe6d02b6de6c04563e65905a8e5eb0704e5df0074e563cd62e53cb0e6e51f57ffe4a1b046e44dda14e4428f14e43dce63e3e840e8e3d9d697e3c85480e3b596d1e30f56ec
  | 7, 13 => 0xffdf9f6affdf53e3ffa9fa39ffa6754effa51c9effa4c84dff68985bff5e4a71ff49b02fff3fcb85ff3d0c90fed0e117fde618fefd9364acfd8d0b63fd3b8b21fcef2995fc09642efbfce332fbdb7062fbcc198dfba17b77fb48ea22fb3647f0fac57d14faa06856f9fde3c6f9bce6f2f93bfedcf92eead1f8ecacc4f8b10098f86e9ce7f84907b6f7cea0c2f7b43823f7aedcd5f766e720f7610cd8f6be1b59f6a6a6fdf64e45d9f6371d7c
  | 8, 0 => 0x18f6971718d249fc188644d0182316f11795e89715d172871526407d13e066d31398ef5013741cbf13172ba7127e08431212504611f56dd811aa665d113370611046f5440fd78a7a0f3fa5900f3ad1d20f0eb80d0f011b9a0dc84fe20d82bce40c773f860c0d30c80bfe0a830abeb7b10ab35a530a944c7d0a7b81a90a6e173a0a4627ff0a2c1565089092cb084ce4640833f081082f42f207d6e69c074f518406f85203069910f8068a022606313f6305c70dc8053879fc04f8aa7204d9263804c06354048b09aa0449746d03c5ab72030b9f2e02b2e7c0029f3d0302364b0c01dbcf080151f42a012c9525011ae94c00e490f200e34df100ddf2a30028e6e6
  | 8, 1 => 0x375cae673674907336650291357b370535758c3a353ad8eb351f28e73517af45346eef69340a2dc333fa8a6f33dd330932624d2e321af5983211bcff31cd2cc22efde7d02efd20052efb36e42ee480802dc2dfc42d85324f2c75d4d22c15bd4a2b7606152adb030f2a709c152a4383fa2a03bd0c29c14690298a64c9292cd5a028f77bf627b71d742770017727335ae826e82b012651bd622629e4ba254a64ef24ebbc022406283b23d66c0123ba19b02337f35b22e9472922cbe4a52272cfa3224ab559209f67771f6c42e51f598dcd1e1f0c7f1de9b2d51cb620801c726da01c4f9d401bfa5e071b7a5e6c1afe2ed51aea0a4d1ab270b81ab0bdc01a3c9bce
  | 8, 2 => 0x57071c3856b3b5c655802c59551bf51d547a381d53f2a6e153af9a6d5288adbf5146eedb4fd5168d4fb656414f47666b4f3dc68f4f23b3f54ee79c974ddd2f934d4d1ae64d1f0d0a4c197ce34beff0934b8bd0864b1a6c944ad6c4c9498803884982a83a48f21333487a726248729a8747b97a1f47aa86504732c7a14719203d4674aa7a460f732745c4a49d44cc331244bce07c446b0d1e43ce3f71429c681a4273a13c41a5e61041270551404f1c0b404bf199403c12c63f96d4a93f565a033ef803273eeef4383d79f0be3d64d1663d4653de3d421e443cecc7523cc69ad73bef7fd43b833cf43b772aa23b6203c23ac240543a93fdb6378e462f37839df3
  | 8, 3 => 0x777bd8b37703944876f5200b769239d875a338447583527675799391744b2fc67433b9e774202eff73f2d57471df6540709f29e06ff842d26fefbffa6fdeeb236efb5b9c6ee24f846def1a866d9071996d097f346c3fb0cc6c2af9786c21c35c6bdfc9916a9ca6ba696c7d4d687be4eb67c38335670c27f966a83bea668492776673a3f365ac0cb8658d4dec650d018564fe0ced64ea79b164551b28640b0b2163e0daa3632cf89862e4a82462e15165629d57ab61cbcfb8611f4c9560e283725faa0f485f0070025ec4e5225e6fdd7c5df356535d9313835d2be6265d2251fb5c99a7b05bc117205b9300ff5b642e4059140b1a5843cc1457f54dac5709eed6
  | 8, 4 => 0x95dafd7595a5e4029575775e9462b9ff9430861d93ed392e92e0a5cc92b76c1d92586433916cbbed90bdf752904481bd8e8a72468dbb17a38d9263128d8d8c8c8d6196138d217f1f8c564a1f8af104c38abc432d891d8b738916220788e0c85d887d9a7e87d44ae6878f7c00878bfb77873e4523863dcb3485f394f38533b156848e7339847d64f584515c628418d0d183a7510f82bdd06b825ef9ea8162dfe3811449ba80f8674380bf2f298059a252800163fe7fd0a08c7fc58d287f3218677eb1fcf27e22d36f7e1a41d17d7af2fe7cd1c3137cc8d37b7c5b23ec7c35fc257b34b1e67b0410d47a7d51517a72d59579eed83c79eac4a479925e63789c2ad6
  | 8, 5 => 0xbb314856ba5dd02cba193071b9a9397fb917cd8fb8d96746b89cf869b787051bb6d8d75bb68da774b5f3d32ab5ae34cbb31d631cb2c3d893b2b08fa7b2716118afe6373aafb0dd90aec60e88ae42d19aade48d5aad8f2f48ac905a35ac0707d9ac03c689abd1ae2faa57ed2ba9dcb0daa87d0737a85be6eea854886da8249728a7b45779a7325707a6c36e48a641cd3da4c972f6a46d1040a437b696a4219285a2bcd0bba1f93924a1b7ccb9a08a9f8f9fb759849f9d36f59f8dc5079f7083209f586b5d9f1e214a9ea809f79d99e6009d5b9bb69d1eedb49c2db8489bab54569a6434249a2e810c99eba47299e605dd99d191d898a02c33976cea5a969dce76
  | 8, 6 => 0xe11b01c6e052c65fdd4e61d9dcae7700db22e5a3da40aaa2da3e4308d9ce1a0cd8a178c2d85ec19bd7a55292d702bf77d6069045d5a17579d56e1b5dd56a2110d5615f69d544fd3ed4faffb6d4029aa7d3770f2dd3261dd9d2cc32a8d12c9509cfe18f39cfa4eee7cf3c511ccf2bfc21cf1e1ca8cdd866edcd94c6eecd8669b3cd75390ecd087d4bccf611f9cb4cccc0cb0bf4d2cb078035caada87dc88e04d1c7b2b977c6961c3bc665ab70c5abd254c57678aac520b378c4fea445c401c7bcc3b2d527c35c2706c31a71ffc28895cfc1c961a3c1a17268c11ea7c2bf932072bee9bc69bed389eebeaa9bedbea0b357be46a967be3cff8dbda79e73bbe65413
  | 8, 7 => 0xffa59132ff59cf87ff4ee851fe02d276fdf36a02fdcbb131fdae81a5fd7c02acfb7f6cb6fb10db2cfa8ae9a3fa15893bf98187cef889789af7e6f7f4f6b1a46cf6318ff3f54c801ef50052a3f4ea3e47f4d53b27f4a87c20f3481209f2d2750bf2becd6af2355aabf1714c2bf16dda4df110d2ecf0fd7c3cf0fa02bdf0ca0198f0c94cbff02010b5ef20aaeeed560f72ed4cb68ced407379ed235708ec49cb77ec02065ceb693e5beb387d72e9ece1f0e9c11186e955a311e92f5526e90c618ae7b46f4be7919837e6593239e646e807e5df0074e5b9d19ce4f1973be45009ede2b31bb3e2699555e1daa23b
  | 9, 0 => 0xfbb07c3ff98822deebbf6fd7d292fa8ecd087d4bcbc2a3a1be137c31b2f317faaa179779a31aba40a11191f49222e7707b9511f56aa6156163e0daa35c4f4d0e5c19f364586cdc5d3f2081f13dd5d1c1343d60ba15d5932113753dcd
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1cc60416300001cc404123000010445014300001886110130000104651013000000036081201001cc404d430000189631013000001e651013000018465101300001cc4040a3000018c65101300001cc40406300001c846414300001c4254943000001265101300001cc40455300001cc405043000018c62101300001c1631013000010c6510d300000166310130000000058c82000019565101300000dc621013000000043114201821194501440082119410c04000000041114201411d4464c04008311945014400431d4464c0400
  | 1 => 0x32012200000c865101300000003201420000000650c82000005d651013000019563101300001d9430c0300000dc651013000001e63101300001c963101300001c8405043000011c354d4300001d9450143000001563101300000000011410100000600c8200001c845514300000003200620000188651013000000e6510130000119450143000000665101300001c4354c030000119410c03000010d63101300000d5651013000000a65101300001cc464143000009565101300001d4464c0300001cc45514300000c965101300
  | 2 => 0x1c5631013000011d6510130000000420c8200001c84040e3000005565101300001c836514300001c840406300000c565101300001c8464c03000011d631013000018d65101300001d46310130000185651013000001e621013000000062101200001c8631013000000042114201000dc60508300000d5631013000009c15454300000dc60504300000c1651013000008465085300001cc40495300000c963101300001156510130000119430c03000001662101300000000000000000000324c82000018c611013000009d65101300
  | 3 => 0x430c02000000000104101000000580e20000000605082000000000000001000000281420000000404122000000061101200001c8354c0300000c5631013000018d63101300000dd651013000001565101300001d563101300000003200a200001856310130000000320022000001d651013000010d65101300001086510930000000404c820000059320943000000032104200001c840412300000c163101300001d4404d4300001896510130000000320c020000115631013000011c254943000011c354c03000018962101300
  | 4 => 0x6050420000000314c420000000450142000000006904200000000010810100000455042000000000016101000004641420000000464c020000000000c810000000000121010000040416200000006110d200000000181220000000028122000000001814200000004350c200000003640a200000004341220000000360552000000006901200000004040a20000000354d42000000005904200000006050c2000000000812200000006510120000000611152000000046006200000000580a20000000631012000000016494200
  | 5 => 0x620d5200000000481420000000460552000000005812200000003000a200000004540a2000000005901200000004111420000000404c12000000045402200000004040e200000000541220000000000061010000030504200000000000a1000000060115200000000581420000000631152000000040406200000000580220000000405152000000062115200000003600220000000460d5200000004551420000000000161000000042508200000000000e101000000640e200000000381220000000410c02000000003814200
  | 6 => 0x6110920000000154c0200000003540e2000000046095200000000000a101000006540e200000006150120000000154542000000036095200000004100a20000000058c0200000003000e20000000059152000000035406200000006210d2000000000081101000006041620000000314c02000000041002200000001641220000000300062000000036085200000006510d200000002540e200000006005520000000260552000000040504200000003240e200000000010c101000003040a20000000254062000000032406200
  | 7 => 0x404552000000031402200000006010d200000003001220000000008062000000065002200000006500a2000000025494200000001550420000000404c520000000300d42000000035414200000004100e20000000600d52000000025412200000000280e20000000324122000000031504200000000000e100000000010410000000635012000000036406200000000180a200000000080a20000000065142000000006012200000000180e200000002541420000000324142000000021484200000006550420000000058c1200
  | 8 => 0x3040e20000000435042000000030406200000004540e200000000585520000000600c9200000003651420000000028d4200000004540620000000008d420000000058c5200000000580620000000321142000000041012200000006540a20000000404d420000000434c02000000062501200000004150420000000410d42000000000094100000001540a200000004101420000000068c8200000002600e20000000064062000000061095200000001540220000000610d5200000003140a2000000035412200000000080e200
  | 9 => 0x3641220000000404c920000000255042000000032504200000001540e20000000354c020000000154062000000005815200000003140e200000003140620000000254c020000000324c0200000000590d200000006550120000000060d42000000030412200000000540a200000001640a2000000045412200000003600a2000000040415200000000640a2000000041015200000004340a20000000600c5200000004541420000000360812000000043402200000006510920000000058d4200000004050d200000004640a200
  | 10 => 0x540620000000310c020000000048d4200000006541220000000320d4200000004340e2000000065406200000000589520000000058c9200000004340620000000350142000000063109200000003540a20000000214c82000000035402200000001541220000000404d520000000314122000000065085200000002540a200000003240a2000000015414200000003550420000000038d42000000025402200000000010810000000324022000000036041200000003650420000000018d420000000314142000000040495200
  | 11 => 0xc510000000000811000000000109100000000010510000000000c9100000000008410000000000d4100000000000210000000000c110000000000c4100000000001510000000000c010000000001151000000000095100000000011410000000000411000000000012100000000008510000000000141000000000055100000000010d10000000000d510000000001011000000000006100000000010c100000003209420000000434142000000060095200000000540e20000000454c0200000006341620000000058d5200
  | 12 => 0x54100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 52 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x38040002008080001000080401030000a04018080200
  | 6, 0 => 0x1188842200a07c3c1d0e06c34030c8602e160a8342014098482210078381a0c058281208
  | 6, 1 => 0x58cc64310d8684230128bc2a13170b4582b150a42a28138784c1a12828281a0d0581c24
  | 6, 2 => 0x2110480250f0fc340d0b8686e100b0f83c3d1e08806141d86c74251c8e06e36050346a34
  | 6, 3 => 0x1404ca02d0d8689e2c27134984b158a828340d10450212512490470691848450a1108613
  | 6, 4 => 0x2c05cae2a0d1581c160a840aa540a09434391f8901c37298882a0d2902ca2330f0183a0b
  | 6, 5 => 0x32114c6241c8b458621b984142a300682a340f80cbe5e22974b85b109685a1e208685859
  | 6, 6 => 0x128e4dc6d36090d637081a81c6920888661a0d85c3a1a341305e0a0819c5a2b330a09665
  | 6, 7 => 0x3b914ec3409904ea211680ce82c159cc2c72128a80615388886814381bc34060885c1662
  | 6, 8 => 0x33
  | 7, 0 => 0x47235188145a29128843a190a8437a0d0481401fca2433f1ecfa7c3c1ecf44321868f278
  | 7, 1 => 0x5210d46a242a85409f4f275389b4d26530974b2550a9428a4d02924890cf490389ecf68f
  | 7, 2 => 0x44ad944b540a2d68b342a0886b2589ed60af48a4948ae56a5558ab4daa952a853a054ca5
  | 7, 3 => 0x5410d80845faf886434090d66a45eaf086435d90c12315d0c50ab9218c4f67e28ae16eb3
  | 7, 4 => 0x4a9ed44a33daf886ca0d1ed92c86390c347b632cd3cc56226d86853da3cfca4611ed8243
  | 7, 5 => 0x21b6d0ada6cb60fcd76b0c5aad421a59a6d261a1502d1681ed9e8121b399aaa661ed48cb
  | 7, 6 => 0x73a05cc7b21b9486e43da6c869571a9d48e270b813e433f10d147e6facdbcdd189ecf2dc
  | 7, 7 => 0x3dbc1de78402c5dced2890cfe4221a5dd8eb6d9ecf68142a59a0ea5eba4f6d04290dd0cc
  | 7, 8 => 0x7d10df28140be172f75aa14a28e4abd932f57a1ed028b57220627c43bcde4f164a915ad0
  | 7, 9 => 0x8190ca2d83d90cf6a14ca820501564019ee949bfd18bf7f35d0a904ebf5f89c28a61f6d1
  | 7, 10 => 0x86c31368121ad6170a21b0d0a8142c2525084e41e0c2e82aa6087a4ca9d5a8e42a09b8f0
  | 7, 11 => 0x8a8c50a8f8a44cf64321c4902bb889ecfcbf21c40f67b87a461c852110c34433da254451
  | 7, 12 => 0x1ea050d1b18c6998d062a0df0bb65c650b1851c5d86c33e9e03485542058d16619e8f27e
  | 7, 13 => 0x8fa7dac7951b55b69f4f4799e7b3db719a4340c75a0a648a15a8db21c70fcd740a597c1a
  | 7, 14 => 0x923b0f6d691c88fc4321908a2c32190cf69f4090d14af6faba42781fa54f67e82b6d4b20
  | 7, 15 => 0x404a8fea45ebcd78c9452b54c7e94a650b287e1ed0a8581ba132436639e4f2692acd707b
  | 7, 16 => 0x3dac5d2313d945da8c6db5d0afc28bb65a8145ba1f6d17d2210ed04090d2cf85acb1092b
  | 7, 17 => 0x894cd0b09992b20a8198aa948f081b42612f618693a9c3da60630067a25b6b39710c86b9
  | 7, 18 => 0x433410a43414512ae53da66248162cd9c403214d486ed45c36687b40b60f69342a08f67e
  | 7, 19 => 0x61b18a28340a54f13a4ba151e433ea1cf0439cb6cfc9121ce10a7a3d9e4f7375fa0502e6
  | 7, 20 => 0x3da7d3d3e4aa6102a640b41873d3c215029566204f69121cf1147b65a8c867c3f10d0d3b
  | 7, 21 => 0xa2d113e995e1e15ea15010d5d4321d08fc4361b4176dc40d050aa5a024d467e3dcfda890
  | 7, 22 => 0x18a25b6bd64af0f6a25ca6d674f21d390b4da6341705da5a4a9549a42ce8ea9a329db67b
  | 7, 23 => 0x18aa102f85aa16a6e76b3192a99a910cf61a4cbcea2bb64ab675505221086813d90c6285
  | 7, 24 => 0x21d6886815f1eeb300ac33d54e9abb1486434635eac7b7e2292a5132556a8fb4cb45f47b
  | 7, 25 => 0x869ed2b5e3db89acc36aba50a4359a1612c367c15395d73335a15c6c56d48f081a65d07b
  | 7, 26 => 0x4b90c8714b210ec68589204f643219a52a43b1205ccc57690ac28a783955cdfb0292be8c
  | 7, 27 => 0x2990a85b310cd6e821d9598e7
  | 8, 0 => 0x76db8f67b3ddb4f643b63b563693f10cf67bb45a0f76b4b5aad27b76bb1d8952190ed167
  | 8, 1 => 0xbabb6e8a63dbb0f769b9a66d172b89ed627b3f5a4f64376bb2e168531ed2a96b79eddaa6
  | 8, 2 => 0xb79ed4d75bd30d636f21da0f67b3dac6f643bc36edeb1b6db6f4d0535e6f17721ddad36d
  | 8, 3 => 0x2190d32b12190d4d6fb429ad569b9bb46243761eefb7c3d9eeda7bbddaadf7585bb4876f
  | 8, 4 => 0x3ddb2ff7b21bb0f774a31ecf6ed3ddd1d8b1219f8876d3dac4f67e531eef17ebf5a0f76f
  | 8, 5 => 0xbc3b2d6a658db5dab376a6d2cdb76dbaee43b4b6ee16cb4342ce43b4340f76f3dda8f6b3
  | 8, 6 => 0x21ddef09921db4f67b21de1336d3de01da43bb5bed774b490ee47bb39eed36876292d371
  | 8, 7 => 0x3f5f12a7bb910d667bb45aefb743ddbcf64385a5ade43b4bb6eb46bd5d16243bdac6f368
  | 8, 8 => 0x7610c867b681ecfc7b76291db7e21dbedea63ddc0867b533b4f67b525a0f6b176df6f899
  | 8, 9 => 0x681ed636db41ecf6dbb52c6f0a6681eedb7821d18876fbfdfee9745336ee67b3dd1ad374
  | 8, 10 => 0x5229b0180b45a6d2b3b9acee3693d9edd96f761ecf699bcac4f6ec4b1edda95b75bee96c
  | 8, 11 => 0xb3de2d90bb59eede96badead169765a4f77b58ac4867b765b6d17858de2eca44cdd14d78
  | 8, 12 => 0x535e08778b8df94c953d90d2aa6532c4f6edb4ddee07b533b4f67bba3b0877db42c6d368
  | 8, 13 => 0x3ddbcf6b36dda6d043219eedb79bb9ed2b7f765b486a63dc2cf67bba5b5d8b1b4dd0f772
  | 8, 14 => 0xb910eed7f3dde2de7b3f290f6edb7bb4f769be5a2dd6958dcd66ecb41ed62a6765bd4978
  | 8, 15 => 0x5b6e87bbc9ecf6dba329ad27b3db42e96f58bb0f67b7690d627bbc1ecf780
  | 9, 0 => 0x1ecf643219ec8643219ec86432190c86432190c867b219ec8643
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 1 => checkCutEntry dom_125 roots_125 8 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 0 = true)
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
private theorem z5_64 : ∀ i, 64 ≤ i → i < 77 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 64 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 77 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64)))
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
private theorem z6 : ∀ i, 0 ≤ i → i < 672 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144)))) (range_split (range_split (range_split z6_160 z6_176) (range_split z6_192 (range_split z6_208 z6_224))) (range_split (range_split z6_240 (range_split z6_256 z6_272)) (range_split z6_288 (range_split z6_304 z6_320))))) (range_split (range_split (range_split (range_split z6_336 z6_352) (range_split z6_368 (range_split z6_384 z6_400))) (range_split (range_split z6_416 z6_432) (range_split z6_448 (range_split z6_464 z6_480)))) (range_split (range_split (range_split z6_496 z6_512) (range_split z6_528 (range_split z6_544 z6_560))) (range_split (range_split z6_576 (range_split z6_592 z6_608)) (range_split z6_624 (range_split z6_640 z6_656))))))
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
private theorem z7_1712 : ∀ i, 1712 ≤ i → i < 1718 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 1712 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1718 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)))) (range_split (range_split (range_split z7_208 (range_split z7_224 z7_240)) (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304))) (range_split (range_split z7_320 (range_split z7_336 z7_352)) (range_split (range_split z7_368 z7_384) (range_split z7_400 z7_416))))) (range_split (range_split (range_split (range_split z7_432 (range_split z7_448 z7_464)) (range_split z7_480 (range_split z7_496 z7_512))) (range_split (range_split z7_528 (range_split z7_544 z7_560)) (range_split (range_split z7_576 z7_592) (range_split z7_608 z7_624)))) (range_split (range_split (range_split z7_640 (range_split z7_656 z7_672)) (range_split (range_split z7_688 z7_704) (range_split z7_720 z7_736))) (range_split (range_split z7_752 (range_split z7_768 z7_784)) (range_split (range_split z7_800 z7_816) (range_split z7_832 z7_848)))))) (range_split (range_split (range_split (range_split (range_split z7_864 (range_split z7_880 z7_896)) (range_split z7_912 (range_split z7_928 z7_944))) (range_split (range_split z7_960 (range_split z7_976 z7_992)) (range_split (range_split z7_1008 z7_1024) (range_split z7_1040 z7_1056)))) (range_split (range_split (range_split z7_1072 (range_split z7_1088 z7_1104)) (range_split (range_split z7_1120 z7_1136) (range_split z7_1152 z7_1168))) (range_split (range_split z7_1184 (range_split z7_1200 z7_1216)) (range_split (range_split z7_1232 z7_1248) (range_split z7_1264 z7_1280))))) (range_split (range_split (range_split (range_split z7_1296 (range_split z7_1312 z7_1328)) (range_split z7_1344 (range_split z7_1360 z7_1376))) (range_split (range_split z7_1392 (range_split z7_1408 z7_1424)) (range_split (range_split z7_1440 z7_1456) (range_split z7_1472 z7_1488)))) (range_split (range_split (range_split z7_1504 (range_split z7_1520 z7_1536)) (range_split (range_split z7_1552 z7_1568) (range_split z7_1584 z7_1600))) (range_split (range_split z7_1616 (range_split z7_1632 z7_1648)) (range_split (range_split z7_1664 z7_1680) (range_split z7_1696 z7_1712)))))))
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
private theorem z8_768 : ∀ i, 768 ≤ i → i < 775 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 7 768 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 775 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split z8_144 (range_split z8_160 z8_176)))) (range_split (range_split (range_split z8_192 (range_split z8_208 z8_224)) (range_split z8_240 (range_split z8_256 z8_272))) (range_split (range_split z8_288 (range_split z8_304 z8_320)) (range_split z8_336 (range_split z8_352 z8_368))))) (range_split (range_split (range_split (range_split z8_384 (range_split z8_400 z8_416)) (range_split z8_432 (range_split z8_448 z8_464))) (range_split (range_split z8_480 (range_split z8_496 z8_512)) (range_split z8_528 (range_split z8_544 z8_560)))) (range_split (range_split (range_split z8_576 (range_split z8_592 z8_608)) (range_split z8_624 (range_split z8_640 z8_656))) (range_split (range_split z8_672 (range_split z8_688 z8_704)) (range_split (range_split z8_720 z8_736) (range_split z8_752 z8_768))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 41 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 9 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 41 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340256404232294545029318359610136985600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [4, 3]⟩, ⟨.and, [7, 9]⟩, ⟨.and, [4, 1]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [12, 8]⟩, ⟨.or, [5, 11]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [13, 14]⟩, ⟨.and, [16, 15]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_112494__k11_aux

theorem PEqualNP.Outside.V_meta_112494__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340256404232294545029318359610136985600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340256404232294545029318359610136985600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_112494__k11_aux.upper, PEqualNP.Outside.V_meta_112494__k11_aux.lower⟩
