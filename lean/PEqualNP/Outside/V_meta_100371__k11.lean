import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_100371__k11_aux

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

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xffaa0000a0000000ffaa0000a0000000ffaa0000a0000000ffaa0000a0000000
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_121 : Nat := 0x3030303030303030303030303030303
def goal_121 : Nat := 0xffffffffff000000ffaa000000000000ffffffffff000000ffaa000000000000
def roots_121 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xffc0c0c0ffc0c0c0a0000000a0000000ffc0c0c0ffc0c0c0a0000000a0000000
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffffffff000000ffaa0000a0000000ffffffffff000000ffaa0000a0000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffffffffc0c0c0ff00000000000000ffffffffffc0c0c0ff00000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffffffc0c0c0ffaa0000a0000000ffffffffffc0c0c0ffaa0000a0000000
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

namespace S_61
def pairsG : List (Nat × Nat) := [(13, 29), (17, 49), (21, 29), (21, 53), (24, 56), (25, 29), (25, 57), (28, 29), (28, 60), (33, 49), (37, 53), (40, 56), (41, 57), (44, 60), (45, 61), (48, 49), (48, 56), (52, 53), (52, 60)]
def r1sG : List Nat := [13, 17, 21, 21, 24, 25, 25, 28, 28, 33, 37, 40, 41, 44, 45, 48, 48, 52, 52]
def r2sG : List Nat := [29, 49, 29, 53, 56, 29, 57, 29, 60, 49, 53, 56, 57, 60, 61, 49, 56, 53, 60]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [57265270634545, 57282333061432]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3333333300000000cccc0000cccc0003300330033003300c0c0c0c0c0c0c0c2222222222222222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7fe00f03fc1e7c732c68566f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7ff5afffff5e7d732d6ad6ef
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_61 == dom_61) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_61 goal_61 := by
    have h0 : isConstB dom_61 goal_61 = false := by decide +kernel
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

end S_61

theorem low_61 : Lower dom_61 roots_61 goal_61 6 := S_61.noCircuit

namespace S_121
def pairsG : List (Nat × Nat) := [(17, 49), (24, 56), (24, 88), (25, 57), (25, 89), (32, 96), (33, 49), (33, 97), (40, 56), (40, 104), (41, 57), (41, 105), (48, 49), (48, 56), (48, 112), (64, 96), (65, 97), (72, 88), (72, 104), (73, 89), (73, 105), (80, 88), (80, 112), (81, 89), (81, 113)]
def r1sG : List Nat := [17, 24, 24, 25, 25, 32, 33, 33, 40, 40, 41, 41, 48, 48, 48, 64, 65, 72, 72, 73, 73, 80, 80, 81, 81]
def r2sG : List Nat := [49, 56, 88, 57, 89, 96, 49, 97, 56, 104, 57, 105, 49, 56, 112, 96, 97, 88, 104, 89, 105, 88, 112, 89, 113]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [80440867696992, 89168625033304, 89237766037553, 52885297049912, 80372414111832, 79337061167456]
def xsM : List Nat := roots_121.map (· &&& dom_121)
def goalM : Nat := goal_121 &&& dom_121
def NN : Nat → Nat
  | 4 => 1
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfff4aa68
  | 5, 0 => 0xe05f77b2805f60747aa9aa2177281e4345c27d023cd2cc7305a02c92
  | 6, 0 => 0xd5ba44c8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c0c0c0c0c080808080808080b030000030300000303000003030000c0000000c0000000c0000000c000002020202020202020202020202020202c0c0c0c000000000c0c0c0c00000003020000030200000302000003020000c000c000c000c000c000c000c000c03030303030303030000000000000000
  | 0, 1 => 0x303000003030000030300000303c080c080c080c080c080c080c080c080300030003000300030003000300030000000000000000c0c0c0c0c0c0c0c000000030303030000000003030303
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x314c0536b105364a05936145614805361705365405
  | 6, 0, 0 => 0x361405
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 122 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc66cf81c07c00003d990cd9003ff0600007c3c1e3dff8000
  | 0, 1 => 0x1f8fe0cf87eff87c38400ffffff801f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffef7efa9d57d544a3d991cd9aafff5ea8d57d7c5e3dffcab4
  | 0, 1 => 0x158aa0df9fefd074384006a96aa0014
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
  | 4, 0 => 0xdfcc264c
  | 5, 0 => 0xd5ba44c86966c9c14a52d1e60e10a497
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_121 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_121 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_121 goalM u ys) : RunD dom_121 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_121 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_121 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_121 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_121 roots_121 goal_121 7 := by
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

theorem low_121 : Lower dom_121 roots_121 goal_121 7 := S_121.noCircuit

namespace S_95
def pairsG : List (Nat × Nat) := [(6, 70), (7, 71), (13, 29), (14, 78), (15, 31), (15, 79), (21, 29), (22, 86), (23, 31), (23, 87), (24, 88), (25, 29), (25, 89), (26, 90), (27, 31), (27, 91), (28, 29), (28, 92), (30, 31), (30, 94), (66, 70), (67, 71), (68, 70), (69, 71), (72, 88), (73, 89), (74, 78), (74, 90), (75, 79), (75, 91), (76, 78), (76, 92), (77, 79), (77, 93), (80, 88), (81, 89), (82, 86), (82, 90), (83, 87), (83, 91), (84, 86), (84, 92), (85, 87), (85, 93)]
def r1sG : List Nat := [6, 7, 13, 14, 15, 15, 21, 22, 23, 23, 24, 25, 25, 26, 27, 27, 28, 28, 30, 30, 66, 67, 68, 69, 72, 73, 74, 74, 75, 75, 76, 76, 77, 77, 80, 81, 82, 82, 83, 83, 84, 84, 85, 85]
def r2sG : List Nat := [70, 71, 29, 78, 31, 79, 29, 86, 31, 87, 88, 29, 89, 90, 31, 91, 29, 92, 31, 94, 70, 71, 70, 71, 88, 89, 78, 90, 79, 91, 78, 92, 79, 93, 88, 89, 86, 90, 87, 91, 86, 92, 87, 93]
def mpG : Nat := 0xfffffffffff
def pool6G : List Nat := [82579589776984, 82528251500614, 29752502535709]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x6f46e7f1
  | 6, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000ffff0000ff00ff0000000000ff00ff00ff00000000000000ff000000f0f0f0f000000000f0f0f0f0cccccccc00000000ccccccccaaaaaaaa00000000aaaaaaaaffffffff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x356886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 96 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc000fffc0003ff0ffc3c000000ffc00f03c0cf03ff0f03c3ce3bbccb32a0db76ffffff00000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffeab0fffd4aafff0ffd7caaeab0ffd54f53d4ff4bff5f17cfce3bbccb32a5db76ffffffab6ab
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_95 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_95 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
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
  scr dom_95 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_95 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_95 roots_95 goal_95 7 := by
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

theorem low_95 : Lower dom_95 roots_95 goal_95 7 := S_95.noCircuit

namespace S_125
def pairsG : List (Nat × Nat) := [(13, 29), (17, 49), (21, 29), (21, 53), (24, 56), (24, 88), (25, 29), (25, 57), (25, 89), (28, 29), (28, 60), (28, 92), (32, 96), (33, 49), (33, 97), (36, 100), (37, 53), (37, 101), (40, 56), (40, 104), (41, 57), (41, 105), (44, 60), (44, 108), (45, 61), (45, 109), (48, 49), (48, 56), (48, 112), (52, 53), (52, 60), (52, 116), (64, 96), (65, 97), (68, 100), (69, 101), (72, 88), (72, 104), (73, 89), (73, 105), (76, 92), (76, 108), (77, 93), (77, 109), (80, 88), (80, 112), (81, 89), (81, 113), (84, 92), (84, 116), (85, 93), (85, 117)]
def r1sG : List Nat := [13, 17, 21, 21, 24, 24, 25, 25, 25, 28, 28, 28, 32, 33, 33, 36, 37, 37, 40, 40, 41, 41, 44, 44, 45, 45, 48, 48, 48, 52, 52, 52, 64, 65, 68, 69, 72, 72, 73, 73, 76, 76, 77, 77, 80, 80, 81, 81, 84, 84, 85, 85]
def r2sG : List Nat := [29, 49, 29, 53, 56, 88, 29, 57, 89, 29, 60, 92, 96, 49, 97, 100, 53, 101, 56, 104, 57, 105, 60, 108, 61, 109, 49, 56, 112, 53, 60, 116, 96, 97, 100, 101, 88, 104, 89, 105, 92, 108, 93, 109, 88, 112, 89, 113, 92, 116, 93, 117]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [31152273895709, 80440867696992, 84856142583904, 93653059526705, 57282450503729, 27819260076120, 27682361860152, 41047427659872, 57505742336352, 27819379286104]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 3 => 1
  | 4 => 2
  | 5 => 22
  | 6 => 76
  | 7 => 26
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe0432501
  | 4, 0 => 0xd1453a2513ae80a7
  | 5, 0 => 0xfd6cad7ee46028c8dae68a65d287b7ecc430f171c2831b7fa73c67ad97ed730f8e37b5ad881ec4d58084552a722684ee6e8e0fc85746c94647a7db5d27480f051ef256f01dad0972193d1eea1430c2400edfcdde06e64be1
  | 6, 0 => 0xde213508de0ab634dc29082cd3aa1b22cd8e383dcc8fa5d9bdfba902bdc46414bbf9d0d5b5cae217b4552c65b36399ecb2eef805ac5baa68aaf3836ca800e0369d952cbd992ff0d6969d4bd6959baac0957376018f7a337483418e9481c1113881aa9b917fe7a439736902b5731587a77151dd3871158f5c704d92e66fd08d8f69a64ff8691c0d5f663b838f6183002159897e245889470d57f791704f975d4448ea592445c5aa0344bcb20b3fe498da3cc3300e3a24a2f5397ce6d237035b0b34ca3c1f349c0543322b20f82e574ab92d94235c2666b2ef24a8426a1fa76b981a3d0cf519e070a71818d50e171a68440fa4fddf06a8ad420635c63005e6eda1
  | 6, 1 => 0xfeaf2b45fcade671fa0dd59ef67356c6f334480eefff03b6ef949e5eef75c688ef1f20c8ea548653e2330c60e04a872d
  | 7, 0 => 0xfe062aa8f476c5d5f36265a2f2c48082f0d71c25f0619e8fd61221bdce189fc0cdd223a0cccb0285ab927ca7a22344f890b8d5e98b6345508b1f343282fe92577f48a6dc62c57de85ee3a7ef5588ceb150560ced4f5118b4328aca9e3012a4f727f2bb8813fcf838
  | 8, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc00000000cccccccf3333333333333333030303030303030cccccccccccccccc88880000888800022220000202000002222000020200000cccccccccccccccc00000000000000033333333000000003333333300000000cc000000cc000000cc000000cc0000033333333333333332222000020200000
  | 0, 1 => 0x8888888888888888888888888888888b03030303030303030303030303030308888000088880000888800008888000003333330033333300333333003333330000cccc0000cccc0000cccc0000cccf3330000333300003333000033330000cc00cc00cc00cc00cc00cc00cc00cc022222222202020202222222220202020
  | 0, 2 => 0xcc00cc00cc00cc00cc00cc00cc00cf3330000333300002222000022220000cccccccc00000000cccc0000000000033333333303030303333333330303030cccccccccccccccc88888888808080822222222222222222222000022220000cccc0000cccc0000cccc0000c0c000033003300330033003300330030003000
  | 0, 3 => 0xc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cf33333333333333322222222222222228888cccc8888cccc8888cccc8888cccc0000000000000003333333333333333888888008888880088888800888888033333333303030302222222220202020cccc0000c0c00000cccc0000c0c000020222022202220222022202220222022
  | 0, 4 => 0xcc008800cc008800cc008800cc0088033003300330000003300330033000000cc00cc00cc00cc00cc000000cc0000000000000030303030000000003030303000000000000000044444444444444473333030303030303333303030303030444444444444444444444444444444473003300300030003300330030003000
  | 0, 5 => 0xcc00cccccc00cccccc00cccccc00cccf3333333330033003333333333003300cc00cc0000000000cc00cc00000000033303330303030303330333030303030cccc0000cc000000cccc0000cc0000033333333333300003333333333330000cccc000000000000cccc0000000000030303333303033333030333330303333
  | 0, 6 => 0xcccccccccccccccccccc0000cccc00033333333333333333333333330303030cc00cc00cc00cc00c000c000c000c0033330000333300003030000030300000cc880000cc880000cc880000cc880003333330033333300333333003333330000cc000000cc000000cc000000cc00000000000000000000303030303030303
  | 0, 7 => 0x33223322332233223322332233223322cccccccccccccccccc00cc00cc00cc033332222333322223333222233332222cccccccccccccccccccccccc000000033333333222222223333333322222222cc88cc8888888888cc88cc88888888891110000111100001111000011110000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x20403
  | 4, 0, 0 => 0x8118540811034
  | 5, 0, 0 => 0x8a25a0d426413c3508118d0d42281203508a6170d4204e583554138f0d5408134350813850d422894c350813920d424493c3508a40f0d4238d303508920b0d4a2481c35
  | 5, 0, 1 => 0x4e3470d5c08a248570204e3542289185508a2170d4204e6c35
  | 6, 0, 0 => 0x8a94e3c3608904e343650a24f1c3608a24f903608a04e783608a18f5c3608a24e8c360a22893c367022893a1608a2603c3608939d2c3608a7cf5c3671408a24f608938d2c36502289783608a24e7436
  | 6, 0, 1 => 0x8a39e5c3628918f1c36aa924e3c3608138f2c3628138f1c365022893436089a0f2c3608a25f3c3608a24e143608a2683c360893a12c3608a9ce3c362893a11c3650224f2c3608a98e3c3670228138f6
  | 6, 0, 2 => 0x8e3d72c3608a6493c36502289843628e3d71c360af38f2c3608a246343608abce3c36b8ab4e3c3608ab093c3608a04e343608a24e583670228e3d760ab24e3c3608918f2c3608a38f303629524e3c36
  | 6, 0, 3 => 0x8a2753c3608a2743c3670228938d60b324e3c3608a24684360b204e3c3608a04e843670224e3cb608a38d5c3670a24e3c7608939e2c365022813c3608a38fc43628939e1c36502289203608a24fc036
  | 6, 0, 4 => 0x28938d1c36002289203508a3a15c3608ae49383600204e343508a24ee0360a904e3c3650228f5c360b704e3c3608a0463c36d822893c3624e3cb1c36
  | 7, 0, 0 => 0x1c08a24e3d8008a24e783608a24138f0dc008a38f5c3608a24e3c70dea08a24e3c3708a24e78f0dc228938f2c3700228918f0dbb08a24e3c37e8228938f0dc008a04e3c360022893a10d82289b4e3c3701408a24f0dae08a24e3c37
  | 7, 0, 1 => 0x8af8938f0dc008a24e343608af4938f0dc2f0a24e3c3708aa4938f0dc2dca24e3c3700224e3cb0d8028938f1c360b228938f0dc228938f5c37
  | 8, 0, 0 => 0x8a24e3c36
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 28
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
  | 0, 0 => 0xfffff00000ffffffffe3c38e0dfffff000001cec00000000000cfffff0000000000000fffff0000000000000ff0fffff0000000c
  | 0, 1 => 0xcccca033361cff0f0ce3c38e0dcc000000001ceffffffffff00f00fff03fff001ff000fc000ffe00ff003fc0ff1c0c080333600d
  | 0, 2 => 0xff00ffc03f00eff000000001ce00000fc000000f0f0cfffffe0dfffff0333600dcccca000001ceff000fc000e0c00ff003fc0e01
  | 0, 3 => 0xfff0fffc3fe0ffffff033361cfccfff03fff1cf00000ffffffffcccc0033001cff0f0c0333600df0000fc000e0cccc0a0303600f
  | 0, 4 => 0xcc003300ff10000003fc0ff000ff000000ff00f0f3000001f200000fccc9e30f0f0cffc38e0d33335fccc9e3000f0003fc0e01
  | 0, 5 => 0xfff03fffff100ff0fffffff10000003fc0000f0f0ce3ff8e0d00000fc000ff0ff000fffffffe00000fc000000f0fffe3fffe0d
  | 0, 6 => 0xffffffc000ffeffffffffffe0d00ff003c00e01ff000e0000e0ccc00000000ffeffff0fffc0fffff000fc00000e000001c3c71f2
  | 0, 7 => 0xccffa03ff6ffffffff03fc0ff1ffccaff336fffffffffffff000ccccafffff1cfcccca03ff61cf33000fc000e30
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5555000000b65ffffff3ebdf6dfffffb7bbfbefc8400251122cffffff92aad920aaaaffffff49a5555049540ff5fffffb7bbfbef
  | 0, 1 => 0xcccca273363cff0f0ce3c38e4dcc440251123cfaaaafb6abf00a00aaf02aad000ff550fd552fff55ff04bfc0ff5c8c8a273362cf
  | 0, 2 => 0xaa00fb403f00aff550b5112befaaaaffffff49afafaffffffedffffffb7bbfbefcccca273363cfff550fd552fff55ff04bfc0ff5
  | 0, 3 => 0xfaf0ff7c3fe4ffffffb7bbfbefcceef27bbf3cf000006d5526dfcccc0273123cffafafb7bbfacffa500fd552edfc8c0a2703624f
  | 0, 4 => 0x55dd04b740ff555ff04bfc0ff555ff04bfc0ff505050000001200000048440410faf0cffd7aedf33335d8cc9c3050fa04bfc0ed5
  | 0, 5 => 0x55fff4bfedff5fffffffffffff00aa04bfc0490f0facebff8eddff550fd552ffffffffffffffffaa000fd55249af0fafe3ebde4d
  | 0, 6 => 0xffffffffffffffffffffffffff55ff043e80f65ff550f1410f6ddd5506d552fffffff0fffd2fffaa000b401200a000000c142092
  | 0, 7 => 0xddffa6fff6ffffffffdbfedff5ffddaff776fffffffffffffdbaeeeeffffff7dfcceea6fff67df33110d8440c30
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 63 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 63 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 63 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 63 then wireAt i else 0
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
  | 5 => 14
  | 6 => 71
  | 7 => 25
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xff1d22e4fb02c901e3c7c834e1f07cddbf942e6db9014a2aa313660c92c5a205817e999b76ef3e46702a52962889dd0214f0fe6e10b38c7c
  | 6, 0 => 0xda017a96d9d34855d7ca5fdad059a9f2cae32824c911c115c8f6b20cc3e03a50c3c59946c31272d4bfa28966b77b577dae0c1fceabdaa921a8e289bea455e3d39ff5a5989fee2b2c9cc79a979a86621c974c202696a7afdc92e15c96904020af8dcf156789d5874f88a8f72685f13fbb7e417bfd7df7bdbe7d33b5df7831bc0d6f59a2026cd05d226accefa65b719aa55b39f38a520262f6500a0f0c4fb7bb15488d192b488afb8c47be39184695ea463e73a5743d26b2973b42634e34311f752c07dfb329cc5ac928894ab4253815ff2253daa82034d4b71bc8de501bb0ff1312a98a2311f60a4311b3c69209dd871f0656eec80508dea804b6b3e7005fa0ab
  | 6, 1 => 0xff3036b2f391662beca01d7ceb97e42ee269e89ce1fafc93dbd7da04
  | 7, 0 => 0xe15f7ebed19c27b9cfc91526c3e03a50bdf27411bcf88b7ea916c3b2a3933c6a9b78a8689041d7e28bf79fb687b8ef6b73bf584e7225d74b68cbee9b66f7d17c5d899d494962669d459f7b623d85d3a83979f2f72b929a811a9e14f319fc30e90fb02c82
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x842008040000000001004000000000842008040000000842008040000000001004000040100941048061080201000000021080201
  | 6, 0 => 0x4008410100000004001210100210404001110100008404000a101000000040000000000384040000002000084040000002000184040000002000000080080101000000080012101000000080000000000444040084101000000000080101000484040000001000000080006101000000040080101
  | 6, 1 => 0x38404000000000000008004010000044404001210100210404000000100000000000000000044404001210100044404000000000018404008010100000004000000000000004004110100018404000000000038404000000100000008000000200000004000a10100000000000e101000000040000000
  | 6, 2 => 0x84101000284040000001000384040002101000284040000000
  | 7, 0 => 0x1000000000000001000000040000001000000080000001000000040000001000000000000000000000040000001000000040000002000000040000001000000080000002000000040000002000000040000001000000040000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 8 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 1 => checkCutEntry dom_121 roots_121 7 s ws hint
  | 2 => checkCutEntry dom_61 roots_61 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 30 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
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

theorem low_126 : Lower dom_126 roots_126 goal_126 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x44444444444444444444444444444444, 68, 70), (0x50505050505050505050505050505050, 66, 70)] (by decide +kernel) (by decide +kernel) low_120

namespace S_127
def pairsG : List (Nat × Nat) := [(6, 70), (7, 71), (13, 29), (14, 78), (15, 31), (15, 79), (17, 49), (19, 51), (21, 29), (21, 53), (22, 86), (23, 31), (23, 55), (23, 87), (24, 56), (24, 88), (25, 29), (25, 57), (25, 89), (26, 58), (26, 90), (27, 31), (27, 59), (27, 91), (28, 29), (28, 60), (28, 92), (30, 31), (30, 62), (30, 94), (32, 96), (33, 49), (33, 97), (34, 98), (35, 51), (35, 99), (36, 100), (37, 53), (37, 101), (38, 102), (39, 55), (39, 103), (40, 56), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 49), (48, 56), (48, 112), (50, 51), (50, 58), (50, 114), (52, 53), (52, 60), (52, 116), (54, 55), (54, 62), (54, 118), (64, 96), (65, 97), (66, 70), (66, 98), (67, 71), (67, 99), (68, 70), (68, 100), (69, 71), (69, 101), (72, 88), (72, 104), (73, 89), (73, 105), (74, 78), (74, 90), (74, 106), (75, 79), (75, 91), (75, 107), (76, 78), (76, 92), (76, 108), (77, 79), (77, 93), (77, 109), (80, 88), (80, 112), (81, 89), (81, 113), (82, 86), (82, 90), (82, 114), (83, 87), (83, 91), (83, 115), (84, 86), (84, 92), (84, 116), (85, 87), (85, 93), (85, 117)]
def r1sG : List Nat := [6, 7, 13, 14, 15, 15, 17, 19, 21, 21, 22, 23, 23, 23, 24, 24, 25, 25, 25, 26, 26, 27, 27, 27, 28, 28, 28, 30, 30, 30, 32, 33, 33, 34, 35, 35, 36, 37, 37, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 48, 50, 50, 50, 52, 52, 52, 54, 54, 54, 64, 65, 66, 66, 67, 67, 68, 68, 69, 69, 72, 72, 73, 73, 74, 74, 74, 75, 75, 75, 76, 76, 76, 77, 77, 77, 80, 80, 81, 81, 82, 82, 82, 83, 83, 83, 84, 84, 84, 85, 85, 85]
def r2sG : List Nat := [70, 71, 29, 78, 31, 79, 49, 51, 29, 53, 86, 31, 55, 87, 56, 88, 29, 57, 89, 58, 90, 31, 59, 91, 29, 60, 92, 31, 62, 94, 96, 49, 97, 98, 51, 99, 100, 53, 101, 102, 55, 103, 56, 104, 57, 105, 58, 106, 59, 107, 60, 108, 61, 109, 62, 110, 63, 111, 49, 56, 112, 51, 58, 114, 53, 60, 116, 55, 62, 118, 96, 97, 70, 98, 71, 99, 70, 100, 71, 101, 88, 104, 89, 105, 78, 90, 106, 79, 91, 107, 78, 92, 108, 79, 93, 109, 88, 112, 89, 113, 86, 90, 114, 87, 91, 115, 86, 92, 116, 87, 93, 117]
def mpG : Nat := 0xffffffffffffffffffffffffffff
def pool6G : List Nat := [59472917379121, 91358704261190, 29889941495864, 33085042733341, 41047391684192, 29889941489181, 55092052761905, 27818756884056, 29786996491805, 25491895050545, 82592676010054, 59490990317624, 59502864707896, 82648445044320, 57540182227505, 81493499928920, 93653026103857, 82579589776984, 29889971183672, 82580245864536, 59472919403825]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 21
  | 6 => 256
  | 7 => 1039
  | 8 => 600
  | 9 => 41
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf25abdbadd992d17d7b28861d6705e09c53f09cdc2d78bd4b64baf2b99c9b8799119bee96da2c72c65de5c93569708512f1f3d642ed988b82e33e4dd2d98bb9d1fa8347119a846ed0f7f11830eee1f6a026ae8b9
  | 6, 0 => 0x43f0d358438a473242822def3f0a667b3ea5520b3cbb57283c06c8543897c6ec373fb1ad3701c37135dfbd913578ff7f33e5935a337c427632b12236321797f331bcaba63185589830d6b87e308f4d11305801232f99d2822efd47f72d7402e62d332ccb2cebedb02cae7b8c2bc5d5e6296ce7d3259638ff242868b72340ffad2307f39f224b851e21260653203da3a21f61f9b11ea9ec001dec86631d3464c11b7c951418f7140517f6bf5a177d525a16c44f9914d380b113a3c15912ef380111bdec38114a490010eee76710ce5bea0f8c32a00c3540d20bf46ab70ac477bf0a3cfd4608dff904077ea3570621d99404ff16db049ea6cd030f926400c36fed
  | 6, 1 => 0x88adb62c889755728781bb3b8728bc3c86e394c28690ea0786438dbf84cc56cd839452c1835a551c8215d3377e39b0677d5e35217cc562b77bcfe8287b27c2e57aa6ce46791602f97875c45574bd417c747faf5072ce7ef572b9b0d2718d3c916dbe00926d88b8746d7e0e756d5937d26c8893e66a7dab5869ecb93f67f6b97e676ef41866c9b414660154326327b6a762b1c1a5605813da5fe4141f5fbcea9a5e0cd01e5cf5d9da5c6b877d59d8bc935911bc7c57e91b0f540644ce53cc7caa5016a4144ded3da04d59578f4d2e3da54be7b1dd4aefb83d4a1e79054a068fcc49f74f8049d03241491731a947046c8746b7f76a46824aac447fc1c14418f5f2
  | 6, 2 => 0xc33dede6c139ab93c11ed75ac0f35722bb431585b96108cfb8369657b779f28fb6b06e5ab68ac2ebb631306ab54d66bab490aa25b3149fb2b1ac02e0b16e40ecb16b2cc5b081960eadb73ad6ad51358dad4d589eabd09d18a89533c0a800c50da7196560a70b4a7ea5634d9aa4b3c374a48c99efa4282f4ca1905331a03c5a749fac85c99f11e7509c7499f69b74f61599b486699853d44f9794a695969c12c396566d4b9599685f939c2b0d9386f2e39347b9af933d80e2928130a592022ef09108873190f5063290b430178fb3ba7e8efd1abf8eee1b9f8e74fd408df7492f8cdb9e198c631f898c0e968a8bcf1b7c8b72df2389da3dd089327eb288e4c341
  | 6, 3 => 0xfff89809ff867af4ff05dfd9fed3f6a6fe73f0a7fe3db2e3fc607739fbea0e77f6878ed9f46fd065f2a7d4adf0b0f64af0854182ed57642decb6da62ec61e99eec2eb978ec1858beeb6af2aae97bcfe3e8fe3b32e7aed6a5e759b557e704dad0e4c531f4e4c261bfe490b85ae44672fae336f41ee2f6957fe04d03bfdf8bbdabdf4548b4df0f0278de3b7f71db233c7bd9be91f8d9aaf8a2d8ff77ead8c91769d887cbf1d691a5aed51e68b2d4dfc4d2d4a957ebd48b3a43d482d852d35ed1e2d2253d9ad12cbf30cfa55161cf467f6ece08323bcd6704c7ccc93298cb1b3b75c9ac4ac8c9439cb4c8b7c1bbc8a16101c77d7aa1c5a0c2b1c43c3657c365176b
  | 7, 0 => 0xe18e35e0e150fb00e0908ff0df55ab60d4d055b0d3044cc0cf315b10c33e2950bc6899d0bb1a2c40b802fe30b37ca880b1def470a91bd830a8a9ccb0a7fa2dc0a5779500a3f68350a15f3e709928d3a09768e8d095f58b008ff05a508c240fe089a90f10891d3ec085d631f0858b50d084fcf62081f7bf407f001d107cde05007c502a807a8ba9d06e6a5af06931115065e68670609641005cd0c7905b0d54a058c07d80502542e04d04f7504cf7e76049def26045ad59203652a720350ee2d034829b802ff5ee202f837d302f1115b02efa85b02d6b59702af43b6029be8b6024a6857022e5fef0209e45301c0a2e700babb9b002c613800173993001193ca
  | 7, 1 => 0x203127331fa5849f1f5130e61f4709081f3ad02c1ef403fe1ec9a6f71e22fe391e0eed781d73a4101d5493601d3464c11d04ddf91cfaceec1cf746f51caf01861c8e841f1c1b4f211be51b771baa94c31b675cdf1b637a221b411cdc1b2429571ae8699019f6e38119f6988819d3a8dc1960133a19574436190d6bad19011df91874ded017f36915176dceee175e0d31173fb09717319cfa16f4d725166030cc163044fe15f2029c15e7beba15c9631715a62dff158ea45c140a07a413db80c413cca60e13b60eb11385109f137d159a134094ce1335302c130fd46b1217d2181209bffe11af082f1181a7f210efa38f1021b630100e52e10f4dab8f0e68cf55
  | 7, 2 => 0x2f4f3ae72f1cdf502ec005ad2e1b004c2dfeff862dcef4e22d8fa4172d25ca112d0d35552d054bb12ceadf432cd3970b2cc663a72cbc75032cb0f75e2c46766c2c2b59052bfd326e2bb254ba2b895bc02b87e9732b1e33142b0e75fe2a9d14172a97c1d229e34875293cc1c1293bf0c22906cc1029018c1128f0bc2c28c747de287bff5628453d9727e6dd35279c0d672792ed33278b7ca5275bfc032757fe68274a0dc3274327e327085b0226ce026126c083d626aad1752619d54a245d917e2449b05c23daaaca23b65b902333e8cc22d29187227c147621fca9e321f97daf2171b849216d20eb214d3cad211c5a1e2109cec120e38a6120cc7845209f5c86
  | 7, 3 => 0x3dc54e1d3da1925e3d6d90453cf674173cd24bcf3cc63f523cabcc2d3c9c18253c8b15413c766e513bdd40a63bcfc0b43bac22e33b997b553b8dcaae3b8014423af7f12a3ae77a163aa6996f3a8a57803a7021c33a6769953a3fb75d395d73d239529d45393a194639170136390fc926390d6cb53881e66438460891381509df37ffac033798d1393760f952364a85543621d65035d31eca35c8ed593582d56734f5a8ff34ceb49e347febe2347ab70e343c0d4d33a2557d338ca333334882123315346132d8423c32c06a06328181fc327dfa053233e70f31a6a03d318250eb3135b94130c18748309f5c53305801233032fbe93029bc5c2fde5ea72f81dc8a
  | 7, 4 => 0x4c0a31dc4c04f3214bf7bf074b5bdbda4b4d97c54afb74aa4af7ca634ad913654aa28d594a80849f49f3be6f49f2ed7049e1d71549dd75b749c2e74149a100fa497e448c48fb6fdc48eba98648d1af47485aadf048471d16483e998a4801560947fa249147bf57b0472d534d472c79c2471a17ac46ccef2a462622b546115abb4603dc3044c5664a44a53e48449aec0f449028304434ab2043fcd50743f0d35843ed5e42439b689242b07a5d428bfec1428814b9425cbab8424cb66c4234e40241ee1c4e4183e57e412b806d406ff8b6406732c94062af313f66c3a93f1870c53ecf1afe3ea6761b3ea0d5ee3e8406a53e43a00d3e358df33e0b900e3df1af80
  | 7, 5 => 0x5cc5affb5cb79de15c631f915c5f392f5c5e68305bf3cfaa5be9bf4c5b839fc65b5bdba75b2a95085ae63bb05a9addfb5a7aa1765a3f1ea559de7e8959d3124059af49fa593c4cb859292b57582e95fb577b60b057105f87570ec13856cc83c6564a2530556ef3b3547a415053b74a9a53387eaa530a146a52fbda2752e892b352ab4345528bda6c52747b55525698805236a19e51ea0e2251cc636e518a81b5517d032a5171bdfd512a4ed850e9f89750d6549e50770ace5044b8934fe2b4ad4fc893494f6d14b64f0792e54ee0a3f94eb5fc344e13becf4e04f6154deb8f024d9eef3e4d974eeb4d9065bf4d4045134cc609794cbfb1264c5cf5284c44d5cc
  | 7, 6 => 0x6e295eb96cf2dada6cf2899a6bd795376baec7116b7f01cc6b7def1f6b71051d6b47c2456b12ba756adf05166ac05b686a5d6d8d6a5b11cf6a05eb4569fb154c69b666e9698a675c6931d8966903158268fe19c468f20d4768c27bcd67dfa94067a33ad967626fc1675cdf6967501ccf6747949567429e4466c92d0466ae447a669befb86688032766545b96663e0670662ec62465f834e66546d6d4653b971b6539aec463f6989a63e896a262f2ad8e628ff35b6275014362551a0361207369610e0eaf6105ed1760ed95f0607552795ff81b615f1adc205f0410315e588f0c5e2af37d5e248cf35e21f32a5e2052c05e168d085e0501665d448e255d378f39
  | 7, 7 => 0x816145a2809a22397fa386e27ebd748f7e44617c7e3f99827df65ff57d86201f7d4a1ef37d172f8c7c24a0287bf5e21c7bf4613e7b72c8097b0c71ee7af61b537a2dbd7279f7c63e79da6ed879bc33b4797e3b7678c7fc7178a437e778a2fe2178804a33785f88fd785591a87818316777e1fdbd77dab3ce770121de76edce1f763e52c07635c75675ad6749758df98c75313dfe74ffc07c74a65cec7431295d73ec8ea573728860735aef7773528da172e91992725d13127251f0aa72395a887228baab71e9d2a171d4fb0671a13f9a7199e6aa713c407e70b1481870abd6ca708d871c703d20ac6fc74e8e6f81f2e56f61bd9c6ea25b2e6e93a4626e317050
  | 7, 8 => 0x927e86e4926503fb91a06b6c916844c6912ca47d9110daea90d4009890864efd90779954901b65d28fd751e68ee289038ec54b3f8e8f31768e7adc4b8e5935b78da7c21f8da15e9c8d4c72af8d44168d8d30e9e78cbb457b8c7cc56f8c3df0498c384a368c2fde2f8c2801cb8b7186288ac96ee18aba1c4b89fbe1cc89e8d54489c800c8894eb3d18949439f890e8173880cee8687ef607b87af6dbb878029b287741d35875bae16873df4368728bc3c8597b3f08539a4078538d30885325e86851dffa684ed9e72848f9194847892e484648dad845a7d6583f8cc0c83bda70983af9dc383af0ef9834dc40283134f6283053d4882f8a7a782f8317e81d34bb5
  | 7, 9 => 0xa2836283a1c4a359a1b6913fa1b19ad6a180e481a0e07800a08d7b9ca06ecb91a03607f49f7e5b969f25729f9e88e1079e522e459e18a1319e176ecb9db3b2ca9d80c7c49d39eba59d39b84f9d1992669c5450049c1e7cf09c1b57289b7673659b1930ec9a76712c9a5745649a552cae9a3e723999eba47299be6726999e74a4998ff080998e81dc998e19b7996a544a995eda82991a769d9894ce009886f9ef983e43a297e1972497cef764979656a2975b89c197558bde9753745997332a149725561796ec295d96c9855e96c8486896c5f8259650510e96416d52961636ea95f68762957ad50394c26a9994b35c5a938157f193023c1b92cbdb9a929e47d1
  | 7, 10 => 0xb061f5bdaff6235baff5525cafddf874afaa1dc6af9c5338af750a15af24759caec80526ade2d942adcb1738adc1bc9cadc0bf04ad6ea043ad49e388acfe606daca577b9ac9d4b7eac5bd2c7ac52b293ac1fcc24ac124d99ab6b9f0daadd1ef4aa9420a4aa8805b3aa0b4670a9f31830a9e134e3a9beef19a92d2baba92d13a9a8faef52a8b2df49a80d0559a8069e47a6f4aca9a6dfbf41a6d67604a6b3d68ea664adcfa6572f44a6317da9a5f12649a5ecd2b1a54b9c4ea52e01a8a51b8a5ba50529a1a4cecc16a47cfc61a47c2b62a450281ba443ff5ca430f6cca407827ea3d3bf86a37e9414a32921f5a3120dc9a2febe36a2d71065a2d4b0bba29e7d11
  | 7, 11 => 0xbe006b84bdd6c696bdcc3961bdb05b7abd0af0f5bcc4b815bcc4201ebc21c0afbb9d753fbb3418a8bb08f23ebac6341ebabbfff4ba2102eeb9d39014b9b0e6b0b94cd0e8b9375b9fb908a40ab8e1ccfeb8d73c9cb8d0c4b4b8adcae5b89a4bd5b876b4d8b864182bb80c888cb7ac6cb9b78e6097b780820cb72c1aa2b6f86a00b6ec5d83b6b254fab6a0808bb678c9cab659775cb63c00ebb6225a98b60cddb8b5f57ea1b5f12616b5a4d64fb57b861fb56e394bb530286ab4b86120b4963ff4b4098ec8b3dd09e5b335e757b3121ee2b30ac071b2df2d80b2de4f3db2d23b4ab2a2f343b25f9167b25bfc39b2470776b1d7143db16681aab09778cab0772396
  | 7, 12 => 0xccf1fc32ccb1f89dcc7f1d10cc731093cbc5e90bcb97b22dcad1201bcac3a190ca9be243ca716375c9f7080bc9eeb17ac9bb2ccdc97b1a82c945605bc906c22ac8c49cb4c8bc9a67c861f688c83d4718c825cba5c7b683f0c76de763c6d7d67cc6629bd9c6380503c5c2c8f7c5bbbe75c5baed76c58749a2c56fb8e0c5464492c537b917c52ebadcc4c73bf0c4a27a40c45af3f8c43be9b6c42598aac4177da0c3eaac78c3d6a785c38757b6c350dc04c31497b5c2f55353c2c60f4ac285137dc27ba007c26d8dedc1dcdf04c1c84de9c1af5cdcc18604b2c16f202fc0c41093c04c40e6bfdddbd3bfdc2143bf8f9a32bea16afebe8be309be874e86be499ecf
  | 7, 13 => 0xdda0e3cbdd749ccbdd5a1a78dd4c2fc8dd455094dd0386cadc9d7196dc9b0a45dc4e494fdc4734e7dc33cd8bdbbbd8b2db57c61adb33a2eadb233c7bdae5e63fdaa84752da706628da2dc1ecda208f12d9ec8cf9d969bdaed9653f2fd9384a3cd8efed87d8c49050d855a002d82b1f97d7f2c462d74b9fccd739dc77d6f0f57fd6e62819d6c3da66d6ac7b4fd63069a2d61e9a62d600ba5dd5a9bdf7d57f5945d4a68fd9d4a27a0dd42cda16d4149cced35ed1e2d31ebaeed275bea4d1fb5ae4d1b12bfdd18a5fd0d144a0a0d0f9b3c2d0e77031d094f522cfba7bf0cf007eb0cefcf6b9ced644e2cdd53e1bcdb84aa7cda6858acd96c8f0cd12cf75cd09af41
  | 7, 14 => 0xed2a0d41ec84cd3dec833143ec1a5c24ebf182b8eba62559eb881cc9eb7a9e3eeab25453e99e7b6be99c96b3e9739715e9061e23e9000c28e8a85c02e84f7ceae7e1bd1ee7c77049e7b8b762e7b50888e776c717e761b95ee74ea068e6b13fbde65905a8e5d3c32de55976eee4e67999e4e5b263e4d8d7a5e4caa1fce490b85ae485ba91e4721336e44e0aebe43dce63e4108726e407cce0e3e35d16e3e02e5be3c85480e3ac5001e36fac04e358905ce33c102be3006fe2e2c5c393e2443485e23d0160e238abade21090ece20e9720e20967a4e1776341e13de105e10476d7e0f8803fe073acfbdfcecda7df75648ade92ec96de8e167bde8dc344de02e232
  | 7, 15 => 0xfdf39789fde618fefd9c6aa0fd8d0b63fd1ec5d8fc84f220fc5978d2fbdf11d5fb9fd784fb99fcd1fb4c1dc1fb0291e7fa6d2ca9f9dd9ba3f9573119f94aabf4f93ef24ef926833ff90d2aacf8e82114f8b10098f874c9fbf86e9ce7f8534844f8029c7af7aedcd5f78095e2f778a92bf77333cbf7361cbcf6be1b59f6878ed9f62f1631f5a78aebf55976bbf55246cef4e3d6c4f4d3bca8f48dc47df4264e6df3f424f1f3526e24f2f19ae5f2c921e4f2c91c52f293406af23e4f98f22a66b7f19ff405f0af8180f0980234f043c8f6efeb3a30ef57b508ef189e53eefaa97bee9f484bee9ac4e2ee858cb8ee587d50edb1d2a7ed828e9eed7fca7aed78abd2
  | 7, 16 => 0xffe094c3ffc092f1ffb2aaa9ffb18372ffa6754effa4c84dff4471e8ff3a73d5ff2e0c23ff26c921ff237150ff0ad47afecbb93dfe9a3438fe29e272
  | 8, 0 => 0x1d6b14241d29cf891cca14431bfa5e071bcad3701ab0bdc01a8e34071a69146e19cec22119adf713194af0fa191da05118d249fc18275124182316f1168f19c1155b231b14e4c6381499daaf13e066d313e03d4013d5d67113b9b29913b0aa6913a62290136e7e0313172ba71297dbf8127e084311afeca810fb98ac10cf47f7105fae6e0fc3b1df0f0eb80d0c96cc030c773f860c3965cf0b0609310ab35a530a7b81a90a6e173a0a1fa6d608f56b6408f35af208cc356507c4f17b07a4118e074f51840703f3cf069910f804e2615e03c5ab72039fa6b5036a1861030b9f2e02794b7801dbcf08017be39a01701e9d0109c30d00cfb35b0028e6e6001a2430
  | 8, 1 => 0x394fb8b4392c4c5d38b59803379bce513799a41a37839df33758d8c13621d650352c5bc1351f28e73517af4533fa8a6f33dd33093380ffa7335439d7333debc032ebe77732624d2e326090e2321af59831e4c1ee31bcaba63157935130f8a7682f407caf2ee480802e4ff8b42e1d54c32d8fa4172d5db3a82cfa0dc62cb9b1a42c54b4db2c05ae5b2be60a062b7606152b6a57012adb030f2ad6a3842a709c152a23fcd82a134ad929c14690299e18fb292cd5a028e43b1e26e769e82629e4ba2603f20d254a64ef24582c842456a36323c8f7f122643afd21fceae3211ed87820d44a1520c162cc1f62a8161f5f298b1f598dcd1f233dd11e52e8751dc4a91f
  | 8, 2 => 0x53a138d5536d36bc52f4ce405297923151b693ab5146eedb50770ace4fd860234fb656414f3dc68f4f23b3f54f0792e54ef8d9b44beff0934b7de2204ad6c4c94a80849f49f9435049e3d24e4982a83a48c49ed04881287347aa86504747e7a846a7880d466ebc01462e36a1460f73274601619d45c7f056454ab35b451c491b451b37f944cc331244121afd431145a442b3a25d4273a13c41bedf3841579f7d412b806d4129e34b40bb73743fa2db913f565a033f3c68383ee651823eaffdf93ea9d6383e70b6583d79f0be3d6ce5633d0801793ceb48163c4fa8a53bef7fd43b7246d03b6409d33b20111c3ae77a163acd677c39d18c6139b588833958a0f3
  | 8, 3 => 0x69a020e9697b9b7e696c7d4d68cac95767c38335670c27f966b03c9966a83bea66a00faf6633c4bb661c891c65a3f96a6589e6d0657e3cb1653f83766498198863c0dad36355735762fdb3836256236e61da8d7c61437d3a612176f45fe8db155f9c88fb5ed814615ec4e5225e46c38d5e10b92b5df356535d2be6265d220a4f5ccd19515c99a7b05c5f392f5c5e68305c13339a5be9bf4c5b9300ff5b104e755ab1743c5aa50f235aa362225a718fc25a659f515a2ad2705a10bfd65998ce0d59287c4758d9d41758afec95583a9aa157f54dac5709eed656dcfc7455cccda355802c59555817c9551bf51d547a381d546fb41b544945c95408293353af9a6d
  | 8, 4 => 0x80bf2f298065600a7fc58d287f3218677edfe1557e3282a17e29b6107e1a41d17dd906fd7dbe67387cc8d37b7be224367be06ce07b71e4607b6994847b4f81ea7b0689127b0410d47a72d5957a4fcabb7a4f051779eed83c79eac4a479e8677d79925e6378dc2667781bbe887761408c775fe21d770394487665f6b4763fb6b175ae762f75a338447506df3b74a65cec7433b9e773f2d57473effae773d654457340ec50733d97b772b08f16712eded37124643070c409cc709007b36ff842d26fe72bac6f08a1796efb5b9c6ee24f846ece9a516e9f6f316def1a866ddf391b6d7021b16d097f346ce1db266ca5b7746c7230226c21c35c6ba28d866b6945db
  | 8, 5 => 0x9cacdeca9c702a6a9c5450049a6434249a1ae87b99eba47299d191d8999323159917c93398ede31198a02c3398183d3a971b78fa969dce7695f6170295beaa3695a94f0e9579d74f9575775e956f33f79430861d93ef512a938080399258643392251e76916cbbed913ca0a890f3b9b090af3f809016997d8f7e85b78ebfc4d98ea617348d7d2b808d6196138d3fc2168d217f1f8cf5db518ca426748bfe1f158b313f378abc432d8a80765f8a59084f8a2e6d01896c9c9e891d8b73887fc317879cb8be878f7c00873abcfc873a781286b0ee8f85f394f385618e77855fe1768529b7e68494356b847427a684554d618379858d8319792381a96b4a81474735
  | 8, 6 => 0xbac7e909ba7e2584b9a9397fb95728e1b91eec95b917cd8fb91526ddb8a6039ab89cf869b7f3667ab7bcff6cb787051bb6e81122b6cc9902b54ee1f2b5416367b4c678f3b36f1e86b359fd8cb3294770b2eae545b2c3d893b2840b19b2716118afe6373aaf3dcd76af18598aadeac070adb40031ad3efc7bac4113c9ac03c689aba938e9aba72f48ab8343f3a9167427a90a9eb1a8fc6209a854886da7d6ccb2a7325707a69ea38aa6132c8fa5b90342a50c4a0fa4dddfcfa4c18116a46f7ccda46d1040a3d3bf86a2dc573ea22ad984a1b7ccb9a1227608a08a9f8fa0580e3aa01ea3699fdffdca9f7083209ee876949e937c8b9e3da5289d5b548d9cc887c4
  | 8, 7 => 0xd70629ebd64c5e49d6416443d56a2110d4e71ac7d4d908add4289873d4029aa7d35e22d2d3261dd9d303e22ad2ef6187d170931fd134612bcf7e006acf2bfc21cd75390ecd2c68a3cc5e2bf6cbf52518cb10881bcb0bf4d2caa8a944ca78034cca247a61c9ebfcccc9dc7472c963e4c0c949d226c8056c20c749d4ecc6160ec4c5c05a0ac5b466f5c5abd254c520b378c4c3a943c404d970c401c7bcc3a8c66bc397ce49c2e1d632c25b793ec24a4dcbc1d0a481c1c961a3c1c7c6d9c1a17268c13ca045c0b1d38bc0277fcec01f313fbf05185fbea0b357be91cc00be9151c1be3cff8dbceb6dddbc99bf6dbc61b383bbec2fc5bb73ec4ebaf6b536bad1e529
  | 8, 8 => 0xf617cac1f5d284e5f5a78aebf52ca743f4a87c20f49d0e79f498f3c6f3f7ad9df2d80fa1f2a17b2cf284aa95f2721ab8f0fa02bdf0f93e04f0af7675ee573222ee18f3a5ec02065cebd29a6deb6e52dfeb387d72ea5ac554e98d012ee955a311e92f5526e917f60fe90c618ae81538b7e7b46f4be7a23e5ee646e807e60659a2e5b3348ae5439b84e4f1973be4ee52bee4c69a9de3db6be9e3006fe2e2b31bb3e28d7487e27ec387e231d891e1e9a166e1b418c1e06c94e1e052c65fe02ff8c6dff6d8e6df7e4a35df752a01df632782df333469deea97d0ded08536db9cc1d4db1f1e4fda3bba91d953f517d92f797bd909a4cbd8bf007fd86244efd7575791
  | 8, 9 => 0xffa1947eff958801ff8781e4fea82cddfe27bbcafe1aa226fe02d276fdf39789fde618fefd6648a9fd3f6a72fc959272fc53be82fbdf11d5fbb7c077fb6d6566faea3f8cf886cad6f80e543ff7c4f1aef7705476f6ba45b7f6b1a46cf65a6128
  | 9, 0 => 0xf7e6f7f4f4ea3e47f1b3c92febbf6fd7dec9a6b6d54d50f2d292fa8ecd3d5fe9cbc2a3a1c2f82f95b777c4cfabfe9dd5aa83b7faa31aba40a11191f4904481bd8cbb457b7be7163e7b9511f56aa615615c4f4d0e586cdc5d51755fe34d8b8bdc3dd5d1c13d421e4436c21e2331caa44b30be63352a92cbe41b37b02519d9378515d5932113753dcd12859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ccccccccccccccccccccccccccccccccaaaa0000aaaa0000aaaa0000aaaa0000fffffffff0c0c0c0fffffffff0c0c0c0ffff000000000000ffff000000000000ff000000ff000000ff000000ff000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffff0000000000000000
  | 0, 1 => 0xc0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f0ffffffff00000000ffffffff00000000f0c0c0c0f0c0c0c0f0c0c0c0f0c0c0c0ffffffffffffffffaaaa0000aaaa0000ffffffffff000000ffffffff00000000ffffffffffffffffff000000ff000000ffffffffff000000ffffffffff000000ffffffffffffffffff00000000000000
  | 0, 2 => 0xffffff00ffffff00ffffff00ffffffaaaaaaaaaaaaaaaaaaaa0000aaaa0000aaaaaa00aaaaaa00aaaaaa00aaaaaa00ffff0000ff000000ffaa0000ff000000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0ffccccccffcccccc0000000000000000ffccccccf0c0c0c0ffccccccf0c0c0c00000000000000000ffffffffffffffff
  | 0, 3 => 0xffffffffffffffffffffffff00000000ffffffffff000000ff000000ff000000ffffffffffcccccc0000000000000000ffff0000ffff0000aaaa0000aaaa0000f0f0f0f0f0c0c0c0f0f0f0f0f0c0c0c0ffffffff00000000ffff000000000000fffffffff0f0f0f0aaaa0000a0a0000000000000ffffffff00000000ffffffff
  | 0, 4 => 0xaaaaaaaaaaaa0000aaaa0000aaaa000000333333003333330033333300333333ffff0000f0f00000ffff0000f0f00000ff00ff00ff00ff00ff00ff00ff00ff00fffffffffffff0f00000000000000000ffffffffccccccccffff0000cccc0000ffffff00ffffff00ffffff00ffffff00ffaaff00ffaaff00aaaa0000aaaa0000
  | 0, 5 => 0xffff0000ffff0000ffff0000ffff0000c0c0c0c0c0c0c0c0f0c0f0c0f0c0f0c0ffffffffffff0000aaaaaaaaaaaa0000ffffffffccccccccffffffffccccccccffaa0000ffaa0000ffaa0000ffaa0000aa00aa00aa00aa00aa00aa00aa00aa00ff00aa00ff00aa00ff00aa00ff00aa000055ffff00ffffff0055ffff00ffffff
  | 0, 6 => 0xff00ff0000ff00ffff00ff0000ff00fffffffffff0f0f0f0ff00ff00f000f000ff00ff00ff00ff000000000000000000ffff0000ffff0000ffaa0000ffaa0000ffffff00ffffff00aaaaaa00aaaaaa00fffff0f0f0f0f0f0fffff0f0f0f0f0f0ffffffffaaaa0000aaaa0000aaaa0000aaaaaa00aaaa0000aaaaaa00aaaa0000
  | 0, 7 => 0xff00ff00ff00ff00ff00aa00ff00aa00ff00ff00aa00aa00ff00ff00aa00aa000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffffff0f0f0f0aaaaaaaaa0a0a0a0fffffffff0f0f0f0fffffffff0f0f0f0ffaa0000ff000000ffaa0000ff000000ff00ff00ff000000ff00ff00ff000000f0c0f0c0f0c0c0c0f0c0f0c0f0c0c0c0
  | 0, 8 => 0xf0f0f0f0f0f0f0f0f0f00000f0f00000aa55aa55aa55aa55aa55aa55aa55aa55ccccccccccccccccffffffffffffffffffffffff00000000ffffaaaa000000005555ffff5555ffff5555ffff5555ffffc0c0c0c0c0c0c0c0f0f0c0c0f0f0c0c000000000000000005555ffff5555ffffff00ff00ff00ff00aa00aa00aa00aa00
  | 0, 9 => 0xf0f0f0f000000000f0f0f0fffff0000ffff0000000000000000000000ff00ff00ff00ff00ff00ff00ff00ffffffffffffffffffffff000000000000ffff0000ffff00000000ffff0000ffffffccccccffccccccffccccccffccccccf0f0f0f0f0f0f0f0f000f000f000f000e0c0c0c0e0c0c0c0e0c0c0c0e0c0c0c0
  | 0, 10 => 0xaaaa0000aaaa0000fffffffff0f0f0f0fffff0f0f0f0f0f0aaaaaa00aa00aa00aaaaaa00aa00aa00ffffffff00000000ffaaffaa00000000ffffffffc0c0c0c0fffffffff0f0f0f0fff0f0f0f0f0f0f0fff0f0f0f0f0f0f0ffff0000ffff0000ffff0000aaaa0000ffffffff00000000aaaaaaaa00000000
  | 0, 11 => 0xff00000000000000ff00000000000000aaaaaaaa55555555aaaaaaaa55555555ffffffffffffffffaaaaaaaaaaaaaaaa55555555555555555555555555555555ffff0000ff000000ffff0000ff000000f0f0c0c0f0c0c0c0f0f0c0c0f0c0c0c0ffff0000ffff0000ffff0000f0f00000fffffffff0f0f0f00000000000000000
  | 0, 12 => 0xff000000ff0000000000000000000000ffffffffcccccccc0000000000000000fffffffff0f0f0f0f0f0f0f0f0f0f0f0fffffffff0f0f0f0ffffffffa0a0a0a0fffffffff0f0f0f0ffff0000f0f00000fff0fff0f0f0f0f0fff0fff0f0f0f0f0ffffffff00000000ffffff0000000000c0c0c0c0c0c0c0c0e0e0e0e0e0e0e0e0
  | 0, 13 => 0xffffffffccccccccffffccccccccccccaaaaaaaaaaaaaaaa5555555555555555ffaa0000ffaa0000ffaa0000aaaa00000000000000000000aaaaaaaaaaaaaaaaff00ff00ff000000ff000000ff000000ccccccccc0c0c0c0fffffffff0f0f0f0fff0f0f0fff0f0f0f0f0f0f0f0f0f0f000000000ffffffff0000ffffffffffff
  | 0, 14 => 0xffccffccccccccccffccffccccccccccffff0000ff000000ff000000ff000000ffff0000aaaa0000aaaa0000aaaa0000ffccccccccccccccffccccccccccccccffaaff00aaaa0000ffaaff00aaaa0000fffff0f0f0f0f0f0aaaaa0a0a0a0a0a0ffffffffff00ff00ffaaffaaff00ff00ffff00000000ffffffff00000000ffff
  | 0, 15 => 0xffff0000ffff0000ffff000000000000ffffffff000000000000000000000000ffffffffffffffffaaaaaa00aaaaaa00aaaaaaaaaa00aa00aaaaaaaaaa00aa00ffccccccffcccccccccccccccccccccc0000ffff0000ffff0000ffff0000ffffffff0000ffff0000ffaa0000aaaa000000ff55ff00ff55ff00ff55ff00ff55ff
  | 1, 0 => 0xff00ff00f000f000ff00ff00f000f000fffffffffff0fff00000000000000000ff00ff00ff00ff0000ff00ff00ff00ffaaaa0000aa000000aaaa0000aa000000f0f0f0f0f0f0f0f0f0000000f0000000ffffffffccccccccaaaaaaaa88888888ffffffff00000000ff00ff0000000000ffffffffffffffffaaaaaaaaa0a0a0a0
  | 1, 1 => 0xff00ff00ff00ff00ff00ff00aa00aa00ffffffffffccccccffffffffffccccccaaaaaaaaaaaaaaaaaaaaaa00aaaaaa00000000000f0f0f0f555555555f5f5f5f00000000f0f0f0f000000000f0f0f0f0ffaa0000ffaa0000aaaa0000aaaa000000ffff0000ffff0000ffff0000ffff00aaaaaa00aaaaaa00aaaa0000aaaa0000
  | 1, 2 => 0xffffffffffffffffffff0000ffff00000055ffff0055ffff0055ffff0055ffff00000000333333330000000033333333ffffffff0000000000000000ffffffffffffccccccccccccffffccccccccccccaaaa0000a0a00000aaaa0000a0a00000ffffffffcccccccccccccccccccccccc55555555555555555555ffff5555ffff
  | 1, 3 => 0xffffffffaa00aa00ffffffffaa00aa00ff00ff00ff00ff00ff00ff00f000f0000000ffff0000ffff5555ffff5555ffffff0000ffff0000ffff0000ffff0000ffff00ff00ff00ff00ff000000ff000000555555ff555555ff555555ff555555ffff00ff0000000000ff00ff0000000000ffffffffff00ff00aaaaaaaaaa00aa00
  | 1, 4 => 0xffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000ffffffffeeeeeeeeffffffffeeeeeeeeaaaaaaaa88888888aaaaaaaa88888888ffaa0000aaaa0000ffaa0000aaaa0000aaaa5555aaaa5555aaaa5555aaaa5555f0f0f0f0f0f0f0f0a0a00000a0a00000ffeeccccffccccccffeeccccffcccccc
  | 1, 5 => 0xaaaaffffaaaaffffaaaaffffaaaafffffffffffff0f0f0f0fafafafaf0f0f0f000000000000000005555555555555555ffffffffff00ff00ffffffffff00ff000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0affaaffaaffaaffaaffaaffaaffaaffaaffffffffffffffffff00ff00ff00ff00aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0
  | 1, 6 => 0xaaaaaaaaaaaa0000aaaaaaaaaaaa0000ffffffffffffffffaaaaaaaaaaaa0000ffaaffaaffaaffaaaaaaaaaaaaaaaaaaffffaaaaffffaaaaffffaaaaffffaaaaaaaaaaaaafafafafaaaaaaaaafafafafffaaffaaaaaaaaaaffaaffaaaaaaaaaaffffffff00000000ffffffff0000fffffffff0f0ccccc0c0fffff0f0ccccc0c0
  | 1, 7 => 0xff00f000ff00f000ff00f000ff00f0000000000000000000ffff0000ffff0000ffffffffffffffffffaaffaaffaaffaaffffff0000000000ffffff0000000000ff00ffffff00ffffff00ffffff00ffffffffffffaaaaaaaaffffffffaaaaaaaaccccccccccccccccccccccccffffffffffffffffffff0000ffffffffffff0000
  | 1, 8 => 0xffffffffffff0000ffff0000ffff0000ff00ffffff00ffffff00ff00ff00ff00ffffccccffccccccffffccccffcccccc00ff00ff00ff00ff00ffffff00ffffffffffffffffccffcc0000000000000000aaaaffaaaaaaffaaaaaaffaaaaaaffaafff0f0f0fff0f0f0fff0f0f0fff0f0f0ffffaaaaffffaaaaaaaaaaaaaaaaaaaa
  | 1, 9 => 0xffff00ffffff0000ffff00ffffffffff0000ffff00ffffff0000ffff00ffaaffaaffaaffaaffaaaaaaaaaaaaaaaafffff0f0fffff0f0fffff0f0fffff0f05555555550505050555555555050505000ff0fff00ff0fff00ff0fff00ff0fffffff0000ffcc0000ffff0000ffcc0000ff00ff0fff00ff0fff00ff0fff00ff0f
  | 1, 10 => 0xff00ff00ff00cc00ff00ff00ff00cc000000ffff0000ff000000ffff0000ff0055550000555500005555000055550000ffff00ffffff00ffffff0000ffff0000fffffffffafafafafffffffffafafafafafafafaf0f0f0f0fafafafaf0f0f0f0ffaaff00ffaaff00ffaaff00ffaaff00fffffffffafafafaaaaaaaaaaaaaaaaa
  | 1, 11 => 0xccccccccccccccccffffccccffffcccc000000000000000000ff00ff00ff00ffaaaaaaaaaaaaaaaa0000000000000000aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0fff00000fff00000fff00000fff0000000ff00ff00ffffff00ff00ff00ffffff0f0f0f0f0f0f0f0f0f0f00000f0f0000aaaaaaaa00000000aaaaaaaa00000000
  | 1, 12 => 0xffaa0000ffaa0000ffaa0000ffaaaaaaaaaaa8a8a8a8aaaaaaaaa8a8a8a8ffffffffffffffff555555555555555555555555550055005555555555005500ffff0000fff00000ffff0000fff00000ffffffffffffcccc000000000000000000005555000055550000555500005555fff0fff0fff0fff0fff0fff0fff0fff0
  | 1, 13 => 0xff00fa00ff00fa00ff00fa00ff00fa00ffffffffffffffffffffff00ffffff00ff00ff00ff00f000ff00ff00ff00f000ccccccccccccccccccccffffccccffffffaaaaaaffaaaaaaffaaaaaaffaaaaaaaa000000aa000000aa000000aa00000000550055005500555555555555555555ff00aa00ff000000ff00aa00ff000000
  | 1, 14 => 0xffff0000ffaa0000ffff0000ffaa000000000000ffffffff00000000ffff0000ff00ff00ff00ffffff00ff00ff00ffffffaaffaaffaaffaaffaaffaaaaaaaaaaffffffffff00ff00ff00ff00ff00ff0000ff00f000ff00f000ff00f000ff00f0ffffffffaaaaaaaaaaaaaaaaaaaaaaaa00005555000055555555555555555555
  | 1, 15 => 0xffff000000000000ffff00000000aaaaaaaaaaaa8888aaaaaaaaaaaa8888cccccfcfcccccfcfcccccfcfcccccfcfffffaa00ffffaa00ffffaa00ffffaa00ccccccccccccccccffccffccffccffcceeeeeeeecccccccceeeeeeeecccccccceecccccceecccccceecccccceecccccc000000000f0f0f0f0f0f0f0f0f0f0f0f
  | 2, 0 => 0xfffffffffffffffffffffffff0f0f0f0aaaa00aaaaaa00aaaaaa00aaaaaa00aa0000000000ff00ff00ff00ff00ff00fff0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f500000000555555555555555555555555000000000000ffff0000ffff0000fffffff0fff0ccc0ccc0fff0fff0ccc0ccc0ffffffff0000ffffffffffff0000ffff
  | 2, 1 => 0xffaaaaaaff000000ffaaaaaaff000000ffffffffffffccccffffffffffffccccffff0000cccc0000ffff0000cccc0000ffffffffcccccccceeeeeeeecccccccc00000000000000000000ffff0000ffffaaaaafafaaaaafafaaaaafafaaaaafaff5f5f5f5f0f0f0f0f5f5f5f5f0f0f0f000000f0f0f0f0f0f00000f0f0f0f0f0f
  | 2, 2 => 0xf0f0f0f0f0f0f0f0fffffffff0f0f0f0ffffffffffffffffaaaaa0a0aaaaa0a0ff00ffaaff00ffaaff00ffaaff00ffaaffffffff0000ffff0000ffff0000fffffffffffffff0fff0fffffffffff0fff00000ff000000ff000000ff000000ff00ffffffffffffffff0000ffff0000ffffffff0055ffff0055ffff0055ffff0055
  | 2, 3 => 0xffffffffffaaffaaff00ff00ffaaffaaff00ff00ffff0000ffff0000ffff0000ff000000ff00ff55ff00ff55ff00ff55ff00ff55ccccccccccccccccccffccffccffccffccccccccccccccccddddddddddddddddaaaaaaaaaa88aa88aaaaaaaaaa88aa88555555555f5f5f5f555555555f5f5f5f
  | 2, 4 => 0x3300333333333300330033333333330000333333333333000033333333333355555555555500005555555555550000ccccccccccccccccffffffffccccccccaaaaaaffaaaaaaffaaaaaaffaaaaaaff0f0f0f0f0f0f0f0f0f000f000f000f0000ff00aa00ff00aa00ff00aa00ff00aaaaaaaaaaaaaaaaaaaaaaffffaaaaffff
  | 2, 5 => 0xff00ffffff00ff00ff00ffffff00ff00ffccffccffccccccffccffccffccccccaaaaaaaaaaa0aaa0aaaaaaaaaaa0aaa0f0f0f0f0f0f0f0f0f0fff0fff0fff0ffffffffffffffffffffffffffaaaaaaaaffffff00ffff0000ffffff00ffff0000ffffffff00ff00ff00ff00ff00ff00ffffffffffeeeeeeeeaaaaaaaaaaaaaaaa
  | 2, 6 => 0xffffffffffffffffffffffffcccccccca0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaaaaaffffaaaaffffaaaaaaaaaaaaaaaaffff0000ffff00005555000055550000cccccccccccccccceeeeeeeeeeeeeeeefffa0000fffa0000fffa0000fffa0000ffffffffffffffffaaaaffffaaaaffffcccccccccfcfcfcfcccccccccfcfcfcf
  | 2, 7 => 0xaaaaaaaaaaaaaaaaaaaaaaaaa0a0a0a0000000ff000000ff000000ff000000ffaaaaffffaaaaaaaaaaaaffffaaaaaaaaf0f0fffff0f0f0f0f0f0fffff0f0f0f0ccffccffccccccccccffccffcccccccc0000aaaa0000aaaa0000aaaa0000aaaaffffffffffffffff5555000055550000000f000f0f0f0f0f000f000f0f0f0f0f
  | 2, 8 => 0xffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff0000000000000000ddddddddccccccccddddddddccccccccf0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a000000000555555550000000055555555f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0ffaaaaaaffaaaaaaaaaaaaaaaaaaaaaaffffffffffffffffffaaffaaaaaaaaaa
  | 2, 9 => 0xaaaaaaaaffffffffaaaaaaaaaaaaaaaaffffffffccccccccf0f0f0f0c0c0c0c0aaaaaaaaaa000000aaaaaaaaaa000000aaaaa0a0a0a0a0a0aaaaa0a0a0a0a0a0ff00ff00ff00ff00ff00ffffff00ffffff00ff00ff00ff00ff00f000ff00f000cccccccccccccccccfcfcfcfcfcfcfcfff00aa00ff00aa00ff000000ff000000
  | 2, 10 => 0xf0fff0fff0f0f0f0f0fff0fff0f0f0f0ff00ff00ff00aa00ff00ff00ff00aa00005500555555555500550055555555550055005500ff00ff0055005500ff00ffffffffffaaaa0000ffffffffaaaa0000f0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a000000000000000005555000055550000aaaaaaaaaaaaffffaaaaaaaaaaaaffff
  | 2, 11 => 0xff00ff00ff000000ff00ff00ff0000ffffffffffccffccffffffffffccffccff00ff00cc00cc00ff00ff00cc00cc00aaaaaaaaaaaaa0a0aaaaaaaaaaaaa0a0ffffff00ffffff00ffff0000ffff0000ffffffffffffffffaaaaaaaaaa00aa0000ff00ff00ff00ff00ff000000ff0000ffff0000aaaa0000ffff0000aaaa0000
  | 2, 12 => 0xfffff0f0fffff0f0aaaaa0a0aaaaa0a0ffffaaaaffffaaaaffff0000ffff0000ffffffffffffffffffffaaaaffffaaaa55555050555550505555505055555050fffffffffffff0f0fffffffffffff0f0f0f0f0f0f0f0f0f0f0f0fffff0f0fffffffffffffffffffff0f0f0f0f0f0f0f0ff00ff00ff00ff00ff00ff00ff000000
  | 2, 13 => 0xaaffaaffaaffaaffaaffaaffaaffaaff00aa00aa00aa00aa00aa00aa00aa00aacccfcccfcccfcccfcccfcccfcccfcccf00550055005500550055005500550055ffffffff00ff00ffffffffff00ff00ff00ff00ff0000000000ff00ff00000000ffff0000ffff0000ff000000ff0000000000000000ff00ff0000000000ff00ff
  | 2, 14 => 0xffff0000ffff0000000000000000000000000000ffff000000000000ffff55555555555555555555000055550000ffaaaaaaaaaaaaaaffaaaaaaaaaaaaaa55555500555555005555550055555500aaaaaaaaaaffaaffaaaaaaaaaaffaaffffffffffccccccccff00ff00cc00cc00ffffff00ff00ff00ffffff00ff00ff00
  | 2, 15 => 0xff00ff00ff00ff00000f000f000f000f000f000f000f000f55555555555555550000000000000000f0f0fffff0f0fffff0f0fffff0f0fffff0fff0fff0fff0fff0fff0fff0fff0fffafafafafafafafafafafafafafafafaaaffaaff00ff00ffaaffaaff00ff00ffccccffffccccccccccccffffcccccccc
  | 3, 0 => 0xf0f00000f0f00000f0f00000f0f00000000000000000f0f0f0f0f0f0f0fff00ff00ff00ff00ff00ff0000000000ffffffaaffffffaaffffffaaffffffaa00000000aaaaaaaa00000000aaaaaaaaffffffffffff0000ffffffff000000000000000000000000ffffffff00000000fffffffffcfcfcfcfffffffffcfcfcfc
  | 3, 1 => 0xffffff00ffffff00ff00ff00ff00ff00ffffffffffffaaaaffffffffffffaaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaaffffffffffffffffff00ff0000000000ffffffffffffffffffffffffff00ff00fffffffffffffffffafafafafafafafaffff0000ffff0000f0f00000f0f0000000000000ffff000000000000ffff0000
  | 3, 2 => 0xffffffffffffff00ffffffffffffff0055005500550055005500550055005500ffffaaaaffff0000ffffaaaaffff0000fffffafafffffafafffffafafffffafaffffffffffaaffaaffffffffffaaffaaffffffffaaaaaaaaffffffff00000000ffffffffff00ff00ffffffff0000000000000000ffffffff0000000000000000
  | 3, 3 => 0xff00ff0000000000ff00ff00ff00ff00ff00ff00f000f000f000f000fffffffffffffffffffff0f0fffff0f0fff0fff0fff0fff0f0f0f0f0f0f0f0f0ffffffffffffffffaa00aa00aa00aa00ffffffffffffffffaaaaaaaa00000000fffffff0fffffff0fffffff0fffffff0ffaaffaaffaaffaaff00ff00ff00ff00
  | 3, 4 => 0x55555555000000005555555500000000fffafffafffafffafffafffafffafffafffff0f0fffff0f0f0f0f0f0f0f0f0f0fffffffffffffffffff0fff0fff0fff0ffffffffffffffffffffffffffff0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xd0081a01002838040f0280141c020306400a020681430005070340a17002838040d0b00141c020685400a0e0a01826005070080e0c0928382202028014200e010340aa10070081e055070081a0c00282c14070301541208038180aa040180802005
  | 5, 0, 1 => 0x4070080a0050f8780e0602a83804070287541c020687000a0e0106c0a005
  | 6, 0, 0 => 0x70080e061800181c2f0103c02006080385e2417005804070307030006018900e06168018580e0101c2a0061603856071500183e0e0101c0c0c60803852070301581c070300450006070080e061380181c02038144c0060709448060088d81c220101c0200607084040d0080181c020381840006
  | 6, 0, 1 => 0x70ac7c07030018580e010147a006070780e060280181c2f0106c02006070bc04061e0018202f1203c021861d86804060080181c3a03818020061603804070b00181c2f1c8e002006178dc0e060080181c2f1b01802356070d048060980181c020381866006070c804060280181c020381862006
  | 6, 0, 2 => 0x70080e06028018760e0101838006070bc0e062300181c07030302e0060d0080e060080181c02030307a006228401c02038158200e0101c0c156080385607030a9888240381838006160380407218018200e1789084016070080e062080181c340381880006070fc0e060e0018580e038142e006
  | 6, 0, 3 => 0x70080e060e0018200e010180a3d6070080c052780181c0203818184e6160385e241e0018200e0101c0c166070bc1e012680183e2f0f01c0c0160713048070307181c2403818024b60712804070600181c02248180a006070bc04480080181c02238180a006070bc040700875834022381802006
  | 6, 0, 4 => 0x71644806009618200e0101c0c436020385e020080181c0203818ae0062b06804060080181c0203818aa006070bc0c3c2680181c24010340a006070bc1a01268018200e250080e0561795048060980182053070bc48016160080e050c00181c52010180a006080380e060285d8a22403818a0006
  | 6, 0, 5 => 0x1d8b01c020280181c62010180a006308080e06008018200e17890c00160497c0e060280181c2f0889002006080385e24030f18200e178901a016178900e062f00181c1403818ba006070bc040d2e00183402038182c0060716c485a0080185e5403818800060101c0c0c0c00181c2f1201832006
  | 6, 0, 6 => 0x80385e020780581c0a038180a676160680407008018760e01018180061d87c5e240099981c4a0101c2a00607008ca06028018c82f12018a00061481c0c050c0018340203818b80060701c0c150b80181c630101802006070080c151e8018162f0501c0c016048bc10070300582002038180a186
  | 6, 0, 7 => 0x80ec1c02030158200e178081a016071b448070300181c020381818006080385e24301b18200e1d01c0c016071ac0e061380181c020307026006070180a3d0b8018d40e17890020060712804070b00181c02348180a0060713004070317581c07030582e006070080c161e8018040703004d0006
  | 6, 0, 8 => 0x70bc4806390018040703054300061581c0c2a0c00181602038180a006080385e240797181c2f38818260061d83852060280181c070310c2e006380900e060080181c4a010340a0061603804070e0018de1a0101c02006070bc4807031b981c4a038142e006070bc22020080181c4a010147a006
  | 6, 0, 9 => 0x70080e063e80181c2b03818f8006070080e050004981c0301034020060806804070300581c020381400666070080e7b0280181c2407804f4006071e448070300181c0703014f0006071dc04070280181c76038180a0060712804072180181c0203818ea006071d004070280181c730101c0c006
  | 6, 0, 10 => 0x1d83856061500181c6b038180a006070bc480d2e8018940203814300060803804070307181c2f1201900586071fc48070303180e060285c30006070bc040d0280180406028f430006080385e0f0093581c24030f0f4006070901a013d00183e02038180a7e60d0900e060e001804070305830006
  | 6, 0, 11 => 0x178901a010c00181c0203819100060d0908e06009398760e010182c006070bd0e0600a1981c2f03818028560d0080e060280181c020381908006070090606028018200e0101c0c576070bc48820980185e2407804300062da040e060080181c2903818380061d83804060a801804070310c30006
  | 6, 0, 12 => 0x1d83804062180191c0e0101c0a006070080e06468018580e0101c180061d83894020280181c0206804f4006070bc480646001804060286116006070080e064500181c0703005120061d8380c050b80181c2f068042e0060700810070301588a0e0101c0a00600038040d0280145e24030f030006
  | 6, 0, 13 => 0x178900e0600a518344a0101c020060724c04070280181c07030142e0060d01c0c010b8018200e178901e0561d83804064900183402030047a006070ac48060980181c2f01034ba006070088e060b00181c0203a440a006070080e064800181c3a03818ba00617a3c0e062800181c02038182c006
  | 6, 0, 14 => 0x1d8080c050c00185e020680430006070080e064900181c02038193a006160385207028018340203818ba006070ac0e062000181c9c03818020060726c0e060e00181c020381934006070080e062180185e990381930006080b01c020381581c9701034020060701c0c2a4b00181c02038152a006
  | 6, 0, 15 => 0x8038480f009e98343903818020060728c04070300181c240381944006070080c0c5080181c0203015160060718c48060093981ca01d01c02006070bc48061e00193e0e1581c0c0060712804070e00181c2f4f018025860803804070303181c07030702e006081a81c2f1200581c02030707a006
  | 7, 0, 0 => 0x401c24038180a7a7000bc0e060085c30007000385eaa0381880007000385e771201cb800700040762c070bc48017000385ea9030047a357000385e07032a09a007000b01c24008f4f4007000401c2f310900c017000ec1c2f010180a007000bc0406008f430007000394e07030054c007000b05e240381430007000ec1c2f2509002007002941c2f1201d48007000385e3a0381802007
  | 7, 0, 1 => 0x80e06009e830007000385e240397000667002c45e240381802007000bc4807031f03000700038562403818ba00700040760e178900ca8700039602f1201c02007000401c2f1201c0caf7000385e2457018ba007000ec1c25010180200700038b624030047a007000385e24032b47a007002b01c02038180a007000385e39030047a007000385e240300556007002381c2f1201c02007
  | 7, 0, 2 => 0xbc4807032dc300070003848062e84cf400700038720703004f400700114200e17890023d7000385e24038196c007000ec1c2f120196a007000392e24038182c4e7000396829038180a007000385e24038196600700039520703004f4357000385eb2038189a007000392e0203818024e7000bc94020380430007000ec1c2f1201802237000401c2f1201c0c437000392e0203818ba007
  | 7, 0, 3 => 0x401c2f1201802137000380c011e934f4007000bc48070303030007000385ebd03818800070003978020381802007000401cbb03818027a70003848020381818007000bc0e060293430007000b01c2f121747a007002e81c02038180a007000385e6b0381802007000385e2403ae402007000380407030149a007002e00624038196e007000384807032b4f4007000394e24038180a007
  | 7, 0, 4 => 0x38484703004f400700038b62403818ba007000bc480703300300070007c5e2403818b87e7000385e3903818ba007000bc34020381802007002b05e99038180a007000385ebf03818b8007000b01c2f0101cb8007000385e024181802007000b01c2403974f4007000bc04070317430007000397c0203818020070027c1c2f5501c0c00700114200e1201c027a700040760e17818024d7
  | 7, 0, 5 => 0x401c2f1201c0ca87000385ec80381802007000384a020381802007000900e06579e830007000385e062e8f49a007000398e020381802007000398c0703004f4007000bc48062e0f43000700038fe24038180a007000398a5b1201c02007000385e07030058800700038484903004f4007000b01c2f1201c02c3700038480703308f4007000398202038180a007000bc3424038182c007
  | 7, 0, 6 => 0x399c240381802007000900e062e1e830007000ac48070300430007000385e07033349a007000399802038180a007000ec1c2f120199600700038045f038180a007000ec1c2f4d81802007000385e070300594007000b01cc91201c02007000384207030042e007000401c2f0101c0c6c7000385e24032cc9e007000385e77038049a007000ec581f1789002007000384202030047a007
  | 7, 0, 7 => 0x385e07031714c007000392e39038180200700000760e010180a00600038424a0101c02007000001c2f0103402006000385e2424818ba007000384807030059e007000401c2f590900e067000385e070093400667000398a2f1201c020070025c04070300430007000001c3a0381802006000b01c2f5f81c02007000380e062e934f4007000385e2423818ba007000392e2403818b84e7
  | 7, 0, 8 => 0x385e3f03818ba007000401c24030047a7a7000ec1c2f030042e007000381402038180a007000384806009e89e007000385e020401c0c0170034c1c2f1201950007000405e24038180a187000ec580e178900a0070003848d203004f4007000b05e24008f43000700039a2020381802007000ec1c2f12019a0007000401c240101c0c057000385e62120180a007001141c2f0101c02007
  | 7, 0, 9 => 0xec1c0203004f4007000b01c2f6b81c0200700038420203818ba007000b01c971201c024e7000b01c2f5501c54007000bc342403818b8007000385e63120180200700038480703005ac007000ec1c2f12018f8007000bd52070300430357000b04807009e830007000385e020381838007000385e0203819aa007000384829038180a007000bc0406008611600700039a807030049a007
  | 7, 0, 10 => 0x2381c2f0101c02007000385e24031749e00700039760703014f4007000385e2403005b2007000398e2403818b8007000b01c2f038054c007000ec1c2f120196e007002e85e07033609a007000385e2469018ba0070007c5e07030049a7e70016c48070300430007000bc4807032b430007000ec1c2f2500802007002e006390381802007000bc48062e84c30007000bc72070300430007
  | 7, 0, 11 => 0x385e9b2381802007000401c2f3b8900e017000ec1c2f1201818007000385ebb038195e00700114202f1201c02187000385e240381996007000385e9b0381802007001901c2f12018ba007001105e2403818ba007000401c2f12018ba3d7000ec1c2f030149a007000385e0703005b4007000bc0c011e93430007000385e24328180a007000385e24038050400700038480703054f4007
  | 7, 0, 12 => 0x392e07030049a4e7000385ebb03818b8007000401c2403818ba7a70001c0c01269e830007000bc4847030043000700038b62403818f8007000ec1c2f01018ba007000401cdf178900e017000b01c02038040a007000385e0703005bc357000385e0203818badd70000034020381802006000b05e240397430007000385e0203819b8007000385e0203a440200700039b624038180a007
  | 7, 0, 13 => 0x399825120180200700038480703394f4007000385e4c1201c0c5d7000385e2403819c8007000385e07030042e007000ec1ce31201802007000384807031b0f4007000385e39038196e007001141c2f1201cb8007000b01c2f1201c02e2700038480703015c2007000bc48490300430007000ec1c2f1201980007002b05e99030047a007000385ee04381802007000401c2f0101c0c5c7
  | 7, 0, 14 => 0x385e2403bb00200700038040703004f4007000385eeb03819d4007000385e02038052a007000bc48062e06116007000385e2403819d2007000385ee80381802007002b1320703004f400700038480703005ce00700039262f0101c0200700040580e178900e6c7000385e2903818b8007000b01c2f1201dcc007000395402038180a007000385e24038044c007000ec1c24032bcf4007
  | 7, 0, 15 => 0xb01c2f5d81c02007002d0480703014300070008404070300430007071fc48020381802008000ec1c2403170f4007000b01c2f039709a007000385e0703005e4007000ec1c2b1201802007000385e0203819e2007000385e2403819e0007000385eef038180200700039dc020381802007000bc0e062e93430007000ec1c59120180200700038480703058f4007000ec1c2f7681802007
  | 7, 1, 0 => 0x398e07030049a007000bc4806008609e007000385e24038181800700039ee240381802007000bc480703005ec00700041742f1201c0cd87000385ef50381802007000385ef41201c0c007000385e240307026007000385eaa1f01c0c007000385ef303818b80070003804070300418007000401c2f5f81c0c01700040580e178080e017000ec1c970101802007000bc3407030049a007
  | 7, 1, 1 => 0xb01c2f1201daa007000385e24032bc7a007000385e02038196a00700038682403818ba007000401c2f03818d84d7000385e2403a44b8007000b01c2f1481c02007000001c020381838006000385efb1201c020070003848077d004f400700040760e178900c057000405e24030047a187002b05e9903818ba007000384806028f4f4007000385e0203be402007000385e2403005f0007
  | 7, 1, 2 => 0xec1c2f1c81802007000b01c2f1201dfc007000385e24038195add7000401c2f5501c0c2a700038a224038180200700040480703004f418700039c624038180200700038b6a90381802007000ec1c2f5481802357000ec580e12004f4007000ec5e020300430007000385e2403bf40200700038c42403004f400700039f802038180200700038060203818b8007000b01c2f1201c38007
  | 7, 1, 3 => 0x385e2482018ba007000385e731201c0c007000398e24038184e007001141c2f038049a007000385e240381a060070003848070300604007000bc48070305430007000ec1c24032a0f4007000385f011201c02007000384807032bcf4007000ec1c5b1201802007000ec1c2f120195a007000384802038182a00700400480703005fe007002e01c02038180a0070003856240381854007
  | 7, 1, 4 => 0x385e4a1201cb8007000b01c2f1201db80070003856240381802007000385e24039712a00700114203b070bc480170007c1c2f1201c0266700038b2240381802007000385eed0381802007000385e771201c0a007000385e07030060a00700039262f1201cb8007000385e2403818ea007000385e2403be8ba0070003848070310cf4007000401c2f0381802a67000397606008f4f4007
  | 7, 1, 5 => 0x385e24030061000700040580e178900e5c7000401c020381802057000385e240381400667000392e0223818020070041c1c2f120180258700000200e178901e016000385e07030709a007000385e07033549a007000405e2403818ba187000385e07034189a007000ec580e17890ba007000bc0c012686116007000392e020381802007000385e6212018ba007000b01c2f1201cbadd7
  | 7, 1, 6 => 0x385e2403818fa007000385e020300516007000384802038182c007000380e060085d4c007004381d0d1201c02007000385e9b038182c007000385e2403c30ba0070003804070300616007000bc48070339430007000385e240381a14007000bc4807031b030007000405e1a1201c0c017000ec1c0600934f400700038486503004f4007000385e2484818b80070003848060084cf4007
  | 7, 1, 7 => 0x385ebf038180a007000b01c2f0101c0a007000ec1c2f031749a00700038b6240381802007000385e24038195a0070003a20240381802007000385e390381802007000ec5e240317030007000385e07031749add700039760703174f4007000385e07033709a007000385e07488049a007000385e24038185a007000bc48070305830007000385f0f0381802007002e006020381802007
  | 7, 1, 8 => 0xbc4806028f430007002b05e9903818f8007000384807030142e0070003848070301624007000384802030147a0070003804070300622007000401c2f5d81c0c017000ec1cb4120180a0070007c5e24038180a7e7000ec1c210101802007000385ea92481802357000401c02038180a007000394e07030149a007000401c2f03818b84d7000384807032a0f4007000385eb2120187a007
  | 7, 1, 9 => 0x405e2403004308b70003a2a0703004f4007000385e02038196e0070003894240101c0a007000385e4a038049a0070025c342403818024e7000385e07009352a007000401c2f1481c0c017000385e24031747800700039262f038049a007000b01c2f1201d6a00700039642403818f4007000385e0203818f800700038480703006280070044c1c2f4381802007000385e02038044c007
  | 7, 1, 10 => 0x385e2403c68ba007000ec5e24032a030007000bc4807032bc30007000b01c2f1201e3200700040760e12018027a700040580e1781c024d7000ec1c2f1201a30007000422e0e178900c017000385e240314026007000385e240381984007000392e24038180a4e7000401c2f1201c0c1c7000385e07033c49a007000401c2f1201c0cd57000900e06029e830007000385e240381a2c007
  | 7, 1, 11 => 0x2e0062403818b8007000385e3f0381802007000bc4807030063e7e70003a3c3a0381802007000ec1c2f120182a0070003a3a240381802007000384807030052c007000bc48070310c30007000385f1c0381802007000385e2403c6c02007000385e07030154c007000385e9b03818b800700039760703006240070003848020381886007000385e02038181800700038b6240381908007
  | 7, 1, 12 => 0x40760e178900c5d7000ec5e0600934300070003848062e8f4f4007002e81c2b1201c0c007000bc48060084c30007000385e240381a46007002ec0e06009e830007000401c2f1201c0cdc7000401c2f1201c0c577000385e240300644007000385e070300642007000385e020381980007000385e07032d49a00700038642f0101802007000385e240381a40007000385e77120047a007
  | 7, 1, 13 => 0x385e2403819caad7000398e24038180a007000b01c2f4d81c02007000245e990381802007000ec1c2f12018d8007000385e240381a4a007000385e24030049e007000385e24032a00058700038ee2403804f400700042480e178900e017000380407032bcf4007000385e07031702e007000385e24008f400667000385e02031707a007000401c030101c0c017000bc3424038180a007
  | 7, 1, 14 => 0x3806240381838007000392e02038182c00700000580e0101c0a006000401c93178900e017000401cbe0101c0c017000385e24038064e007000384807009e800667000385e4a0101cb8007000385e24038064c0070007c1c02038180a007000385ebf03819b800700038040703170f40070003856020381802007000385eeb0381854007000ec1c2f12019ca007000bca82403818ba007
  | 7, 1, 15 => 0x3a54020381802007000385e070300652007001141c2f1201c0a0070007c5e24030047a7e7000b01c2f1201e50007000b01c2f038042e007000401c2f0101c0c057000385ebb038180a007000b01c2f010047a007000385e771201cba007000385e1e0381802007000bc4807032a030007000401c2f250900e017000380407030042a007000401c2f1201c02957000ec1c2f120182c007
  | 7, 2, 0 => 0xbc48060286116007000385e020317426007002e00607030049a0070007c480703004f47e70009004070301430007000ec1c2f1201878007000385e060093516007000385e29038180a007002b0b6990381802007000385e240381914007004ac5e2403818a0007000397e0703004f4007000b01c0203804f400700038642f12018b80070003968240381838007000b01c2f1201cf8007
  | 7, 2, 1 => 0x380407030142e007000385ef3038180a007000b01c2f1201c180070003898020381802007000385e249601802007000392e24030047a4e700040762f1201802187000ec1c2403014f4007000b01c2f038149a007000900c011e9e830007000ec1c2f1201802867000001c020381818006000b01c2f1201d6e00700038b6020381802007000385e02038195a007002e8480703360f4007
  | 7, 2, 2 => 0x392e0203818b8007000395407030a8f4007000385e07031f09a0070003868240381802007000385e24820195a007000385e020381802007000ec1c2f1201a5a007000385ebf03818ba00700038562403818b8007000b01c2f0101cba007000ec1c2f1201886007000385e06008f54c007000384202038182a007000380407030042c00700114200e178080e017000ec1c2f120195e007
  | 7, 2, 3 => 0x380e06008142e007000385e241b01802007000b01c2f121707a007000ec1cbb03004f4007000380e0600a98f4007000385e07032dc9a007000380602038180a007000bc48062e8f430007000385e022481802007000385e8f03818ba007000385e240381930007000385e2403a440a007000b01c2f1201d800070003a5e0703004f4007000385e022381802007000385f2e1c81c02007
  | 7, 2, 4 => 0xb01c2b1201c02007000401c2f4d81c0c017000bc04070317030007000398e24030047a007000385e240381878007000385f2e1201c02007000900e062e9e830007000401c2f8f01c0c017000398e6b0381802007000384807034c4f4007000385e07030309a007000385e248201802007000ec1c2f124c002007000ec1c2f1201924007000bc3424030047a007000b01c2403abcf4007
  | 7, 2, 5 => 0x38b62403818b8007000385e24038152a007000385e240381a68007000401c2f12018d83d700038642f030049a007000385e3903818b8007000b01c970101c0200700068480703004f400700039262f1201c0a007000401c2f1201e66017000389402038040a007000385ea903818b8357000b01c2403970f4007000bc48070086000667000ec1c2f12019000070003a64240381802007
  | 7, 2, 6 => 0x385e02030049e007000385e240304d5a00700040580e178900e057000385e062e0f49a007000385e24038195e007002b01c2b0381802007000385e026901802007000384807034d4f400700000200e0101c0c056000385e4a1201c0a007000385e07031754c0070004170031201c0c017000385e07033009a00700038480703014f4007000401c2f12018028b7000396802038180a007
  | 7, 2, 7 => 0xb01c2f5481c02357000bd7e070300430007000b05e020380430007000bc342403818ba007000385e520101802007000001c29038180a006004dc1c2f1201c02667000380407031740a007001141c2f120047a007000401c2f0381802177000401c2403818d87a7000401c2f01018023d700114200e178900e5c7000385ebb030047a007000380e0657934f4007000385e07034d89a007
  | 7, 2, 8 => 0x385e240103402007000401c2f250080e017000b01c5b1201c02007000b01c2f1201d5a007000385e29030047a007000401c0203818027a7000b01c2f1217426007000b01c2f1c81c0200700039760703004f4007000385e24038193a007000395202038180a007000401c2f1201c0c7c7000387424038180200700038040703005fe007000380e062e134f4007000385607030049a007
  | 7, 2, 9 => 0x39a202038180a007000401c2f038180a4d700039d624038180a007000b01c2f008f49a007000385e02038182a0070003804070300674007000401c2f1201c0cb77000385e2b0381854007000385e24030707a007000385e24033547a007000ec5e240301430007001141c2403804f4007000385e2403cc002007000385e240381a72007000385e240300670007000ec1c24010180a007
  | 7, 2, 10 => 0x38040703014004e7000380407030067c0070025c480703004304e7000bd5407030a83000700038480703070f400700038480703354f4007000900c013d06116007000385e2403c695a007000384807034f4f4007000401c2f1201c0c0c700038520703004f400700038493c03004f4007000385ef3030047a007000385e240381900007000385e079d8049a007000392e9b03818024e7
  | 7, 2, 11 => 0x385f401201c0c00700038b607030049a007000385e07032b49a007000bc0e0600a9830007000385e062e84c9a00700039e60703004f4007000385e24488047a007000401c32178900c017000380407030054c007000385e240300478007000ec1c2f1201a7e007000b01c0700934f400700038420203818b8007000401c2f0101c0c5d7000401c2f7d8900e017000385ebb03818ba007
  | 7, 2, 12 => 0xbc349b0381802007000401c24038195e7a7000385e2903818ba007000385e2403d14b8007000385e24a2018ba007000401c2f12018b83d7000bc48070336286007000385e24a1018ba0070003804070317438007000385e2403c6802007000380607030042e007000385e0203819ca007000385e24031709e007000380602030047a007000385e020381a82007000385e0203818d8007
  | 7, 2, 13 => 0xb01c2f039749a007000385e24980049e007000385e2403d2402007000384807032be74007000385f480381802007000385e02038182c0070006848020381802007000b05e240397030007000080e06008143000700038480703174f4dd7000385e07030068f46700038480703370f4007000385e9b038180a00700038480748804f400700114200e1781c024d7000bc48062e86116007
  | 7, 2, 14 => 0x385f4b0381802007000385e47030049a007000385ea31201c0c007000b01cb41201c0a007002e00624038180a00700039262f120047a007000b01c210101c02007000401c2403818b87a7000385e240303142007000401c2b1201c0c017000ec1c2f120040066700038064a0101c02007000385f4a0381802007000ec1c2f01018b800700038fe020381802007000ec1c2403174f4007
  | 7, 2, 15 => 0x385e07030142e007000405e2403818d818700040580e17890023d7000245e5f0381802007000385e02030147a007000385e7103818ba007000b01c2f120049e007000385e24033c47a007000401c2f1201e666c7000385e49030049a007000385e4a120047a007000385e240381840007000385e240317556007000385e24008f52a007000401c970101c0c01700038642f1201a98007
  | 7, 3, 0 => 0xec1c2f5f81802007000ec580e1780802007000384807033c4f4007000385e620101802007000392e240381838007000bc0e062e13430007000397602038180200700038942403804f400700038060203818ba007000385e24032a09e007000384807009e92a007000ec1c02038180a007000385e221201c0200700039262403804f4007000385e4a1203402007000385e0203be802007
  | 7, 3, 1 => 0x385e240381aa0007000385e02038195e0070007c1c2f1201c0c0c7001145e240380430007000396807030149a007000385e24032d47a007000bc48070353c30007000001c02038182a006000385e2403d3802007000001c2b038185400600040580e1201c027a7000385e4a0101c0a007000385e020381a9a007000405e02038180218700038040703014f4007000bd76070300430007
  | 7, 3, 2 => 0x385e240381aa2007000bc52070300430007002b05e9903818b8007000385e06009349e00700039be2f1201c0200700039262f1201cba007000385e020381886007000385ed2030049a007000380407030300a007000b01c2f1201c2a0070003804070301430007000401c5b1201c0c017000401c2f1201c0cad7000ec1c2f0101950007000401c2f12018ba137000401c2f1c81c0c017
  | 7, 3, 3 => 0x385e24038186200700040580e178900e5d7000ec4806009e830007000b05e070093430007000385e240381aaa007000385e0703006a8007000bc48070307030007000bc4807033543000700039542b03818540070054c1c02038180a007000384807032d4f4007000385e4a1201cba0070003848020381838007000385e24a9018ba007000401c2f030047a4d7000385e24039752a007
  | 7, 3, 4 => 0x385e07030549a007000b01c2f1201dca007000385f57030049a007000401c2f121240c01700039d602038180a007000ec1c2f030054c007000b01c2f1201cd8007000401c07030049a7a7000401c2f1211c0c017000385e240381866007000385f560381802007000385e02328180200700038642f120180a007000385e020300426007000ec1c9712018024e7000ec1c2f5501854007
  | 7, 3, 5 => 0x385624038180a007000ec580e17890b8007000ec1c02030040a0070002406240381802007000385e6212018b8007000385e9b030047a007000ec5e240317430007000b01c2f1201c2c007000385e240381ab4007000bc48070317430dd7000bc48070337030007000385e0a0381802677000001c02038182c006000393202038180a007000385e0703006b20070003ab0020381802007
  | 7, 3, 6 => 0x385e0703006be007000385e0a0381802357000001c02030147a006000401cb41201c0c057000401c210101c0c017002e00624030047a007005781c2fae81c02007000385e023481802007000ec1c2f1201ab8007000385e8f0381802007000392e02038180a007000401c2f03818ba4d7000385e020381950007000405e2403818b81870003ab60203818020070025c34020381802007
  | 7, 3, 7 => 0x385eb20101c0c007000385e240381ac800700038b6aa03818020070058c1c251201802007000385e24b101802007000385e07033949a007000401c2f123480c017000380561038180a007000b01c2f120147a007000397607032bcf4007000ec1c2f4f0180200700039360703004f4007000385f600381802007000385e07031b09a007000001c07030142e0060003a3c0703004f4007
  | 7, 3, 8 => 0xec1c2f031709a00700040582f1201c021870003aca240381838007000385e2432818b8007000b01c2403814f4007000bc04070301430007000392e2423818024e700039760703170f4007000385e07030589a007000001c4a0101c0a00600039c002038180a007000bc94240380430007000385e06008f42e007000384806009e91600700040760e178900c6c7000401c2f12018024f7
  | 7, 3, 9 => 0xbd320703006d0007000b01c2f1201d5e007000380e060085cf400700038b624038180a007000385f1e03818ba007000385e240397504007000385e4a010047a007000385e240381ace007000385e39038180a00700040760e178080c017000385e240381882007000380406008f4f4007000ec1c2f5d81802007000385e07030054c0070003acc020381802007000385ea9038180a357
  | 7, 3, 10 => 0x384807031f0f4007000385e06028f49a007000385e24031751600700038040703014007e7000401c2f1201c0c157000385e4a0103402007000385e240381a62007000b01c2f1201c86007000384969038180a00700038480703006164e700114760e1789002007000385e9b03818ba007000b01d0d0101c02007000385e4a038042e007000ec580e1789150007000001c020381886006
  | 7, 3, 11 => 0xec580e178049a007000385e62030049a007000385e02031747a007000bc34242381802007000b01cbb03804f4007000384807032dcf4007000ec1c2f1201838007000ec1c2f12019aa0070002c5e02038180200700038940203804f4007000385e24030307a007000ec1c2f1481802007000385e077d0049a00700114200e178900e057000bc4807032d430007002e0062403818ba007
  | 7, 3, 12 => 0x385e2403db402007000385e07030aad8007000385e0703004f0007000ec1c2f032a09a007000385e07032bc9a00700038480703030f4007000385e24033007a007000241c02038180a007000385e9e0381802007000385e770101c02007000385e760381802007005ac5e0703006d4007000405e07030049a187000380e0602934f4007000385e740101c02007000385e07031742e007
  | 7, 3, 13 => 0xec1c2f1201966007000385ebb0381802007000ec1c2f12018badd7000385e07035bedc007000ec1c2f12019b800700038480703300f400700041582f4c81c0c017000385eaa120182600700038642403004f4007000385e020380400667000384806578f4f4007000401c2f1201c0ce57000385e4a0101cba007000385e02039ec0200700038040703174f4007000385e070310c9a007
  | 7, 3, 14 => 0x385e24b881c020070003ae0020381802007000385e2403818184e7000392e02030047a007000384807032bc0a007000385e65030049a007000384202038180a007000385e060084c9a00700040760e178900c5c70003848062e0f4f40070003834020381802007000385624030047a007000385e020380400127000b01c2f1201d50007000401c2f1201c0c167000001c2f1201878006
  | 7, 3, 15 => 0x385e240381838007000385e2403819aa0070003848070300623777000401c2f120180a3d700038642f12018ba007000385e24030149e0070000c480703006ec007000385e290381802007000385e240381aea007000385f740101c0c0070003804070300438007000385e240381ae6007000bd36070300430007000392e07030042e007000385e240381ae40070003804070301400677
  | 7, 4, 0 => 0x2e85e0203819b0007000385602038180a007000385e07035e40200700038a22403818ba0070003804070301400357000b01c240101c0a007000ec1c2f120052a007000384807bc004f4007000392e4a0101c020070007c5e0203818027e7000385ebd12018260070002406020381802007000401c2f1201df401700000040703014300060f8384802038180a008
  | 8, 0, 0 => 0x1c2f1201c0cdc003800000e178900e9100801c000e1201c0c012e1e801000073305e2403818ba008002e01c2f1201c0c05004001582f1201c0c010c0020003b070bc4806008a801000070bdd6240381802008000ec1c2f12018024f0040001c24038195e013d0020000e178080e0600ba801000000385ef30381802007000ec1c2f1201802006ec0001cfc178900e06008020000e1780c480703170010001d8385e240101802008
  | 8, 0, 1 => 0x1c93178900e010038001c2f1201c0c5d2e0020000e1201c0c013d4e801000560385e2403818f8008000401c2f1201c0c0102c0001c97178908e06008020000e1201c0c013d3fc010005d0bc4807030043000800038497a03818027a0040000010070bc480703171c002f1201c0c012686001000000380602038180200700039682f1201c0c5c004000003b070bc48062e801c0000070bc480703175bae00070bc040703004004e8
  | 8, 0, 2 => 0x202c070bc480700b8001c2f1201c0c012780200000070bc04070301400e0016039682f1201c02008000403e0e178900e0600c001702f018900e06008020000e178900e0600ab401000000385e2403819e2007000385e24bd01c0c5d0040001c2f12018ba01098020000e17aa84806008f401000000385e4a1201c02007000385ea91201c0c5c004000000e178900e014a801c00ac1789132070300401000070bc48070300616008
  | 8, 0, 3 => 0xb01c2f548900e010040001c2f1201c0c01bf0020000e178900e062e002fb000070bc480703170004e8000001c2f1201c0cb5003800580e178900e5d008020003b070bc04070300401000660bc4807030043000800038497c03818027a0040001c2f1201c0c01a18020000e17892f6070300401000070bc4807030062200800039542403818027a004000760e108bc48060080200010070bc48070301401000070bc0607030049a008
  | 8, 0, 4 => 0x401d81178900e0600c0005e2403818025c0c002000b8070bc4806008f401000560ec1c2f1201802008000385e24038180347004001580e17aa40e06008020000e17aa848070317401000048385e24038180200800000200e1781c0c0126b8001c2f0101c0c010c00200180160385e2403804010001d8385e24030040035800039682f03818024d0040001c2f125fc0e0600802000001d8bc48060086000e00070bc040703004f4008
  | 8, 0, 5 => 0x401c2f018900e0600c000580e178900e010019a0000e17bac04070300401000076105e240381802008000ed740e178900c010040001d65178900e06008020003b070bc48060093401000178900e060086306008006081c2f1201c0c01004001700e1201c0c013d0020000e1201c0c016c1e801000072ec480703004f4008000bc497a0381802180040001c2f5481c0c01268020002c070bc4807008009d000070bc0e062e8049a008
  | 8, 0, 6 => 0x385e2403818bad80040003e0e178900e06028020000e1781c0c01268009d000070bc480703170f4008000385e2b1201c0c010040000000070080e06028018000e178930a070300401000002e006240381802007002b01c5b1201c0c01004000760e178900e062e002001131d8385e240300401000070bd32020381802008000001c2f4d81c0c010038001c2f1201c0caf3d0020000e17af448070317401000000385f1e0381802007
  | 8, 0, 7 => 0xbc48070300431880040001c2f310900e060080200010070bc4806008f401000070bc4807030070e008000385e02b081c0c010040005eaa1201c0c010c0020000e178900e0600e1801000000385e07030042e007000001c2f01018023d003800200e5a0bc4807030060000e178900e062e060010000725c5e24038182c00800000580e178900e05003800200e17af84807030060000e4b8bc040703004010005c0385e2403818ba008
  | 8, 0, 8 => 0x401c2f548900e0600c000200e1201c0c013d00200000070bc4807032dc00e00838ec1c2f1201802008000b01c2f1201c027a004000760e178900e06540020000e178080e0600801bb000080385e2403818ba018000001c2f250080e010038001d2a178900e06008020003b073305e24030040100000038040703004f4007000385ee00101c0c01004000762c070bc48070080200000070bc4807031f000e00070bc48070300480008
  | 8, 0, 9 => 0x4dc580e178900e010040001c21178900e060a80200000070bc04070317400e00070bc98240381802008000385e020381802003f40001c2f122640e062e0020000e178900f890300401000070bc49690381802008000001c2f1201c0c0c0038001c2f1201c0c018f80200113070bc480703004010005c0392e240381802008000001c2f038180a4d0038001c2f2d8900e06008020012b070bc48070317401000070bc04070300454008
  | 8, 0, 10 => 0x1c24038195e7a003800120e178080e06008020003b070bc497a0300401000000385e24031707a007002e05e240381802180040001c2f03818024d3d0020000e4b8bc48070317001000070bc480703006ec008000001c2f1201c0cc00038013e0e178900e06008020000e17b0448070300401000070bc498a0381802008000ec1c2f12018025c004000000e190bc480600801c003b070bc0e060093401000070bc48650381802008
  | 8, 0, 11 => 0x39682f1201c0c050040001c21178080e06008020001f070bc4806008f401000160392e2f1201c02008000385e24c601c0c010040001c240381802053d002000000725c04070300400e00838385e240381802008000385e240101c0c5c004000000e1201c0c5c3d001c000e17b804807031700100000038562403818020070062c1c2f1201c0c010040001c2f125840e062e0020000e1781c0c012686001000070bc0624038180a008
  | 8, 0, 12 => 0xf8385e240101c0c010048001c2f4c81c0c01268020001f070900e06009e8010001d8385eaa120180200800294580e178900e010040001c2f1201c0c5c001fa0002c070bc49610380401000072a856240381802008002e01c2f1201c0cb70040001c2f120280e060080200000080385e24038180ae00070bc0e0600936dc00800000580e17890023d0038001c2f0101c0c010019e0003b070bc480600aa001000070bc4807032bc02008
  | 8, 0, 13 => 0x385e07030049b6a0040001d8d178900e0600802000000716c48070300400e00000385e24038195a007000001c2f12018ba13003800000e178e40e0600801c002c070bc480700801bb000080ec1c2f1201c0c018000385e245f81c0c010040001c2f0101c0c01000d60002c070bc48020380401000070bc4807031740a008000001c2f5481c0c011ab800002c070900e013d001c002c070bdc0240380401000000bc04070300430007
  | 8, 0, 14 => 0x39682f1481c0c01004000002c070bc48072e801c000e17b4448070301401000070bec207030049a0080007c1c2f1201c0c5d004000200e178900e060086200000228401c2f1201c02e00000385e06008f49a007002b01c2f0101c0c010040001c2fc78900e06008020018e070bc48070300401000080385e2403818027a8000392e2f03818024d004000580e178900e01150020000e17aa448070301401000080bc48070300430008
  | 8, 0, 15 => 0x38480703004f512004001703b070bc4806008020000e1781c0c011513401000070bc4807030054c00800038422f1201c0c5c0040001c2f03818024d00376000ba070bc04070300401000070bc480703014004e8000385e2403818033e0040005e24038180218006420000e178080e060093401000000380e0600934f4007000385ee003818024d0040001ca7178900e06008020000e17aa84807030a801000698ec1c2f1201802008
  | 8, 1, 0 => 0x6481c2f1201c0c010040001c2f608080e06008020000e178900e062e0006b000070900407030040a008000001c2f03818ba4d003800200e1789132070300600000178900e062e06000e00c88385e240381802008000385e07030049a003f4000580e178900e01520020000e17dec0e060093401000070bc48070317438008000385e240381803880040001c2f590900e06008020000e17892f8070300401000070bc0624030047a008
  | 8, 1, 1 => 0x200e178900c011eb8001c2f5e8900e06008020000e178907c070300401000000385e24030049e00700039682f12018023d004001580e178900e062e002000b8070bc72070300401000080392e2f1201c0c018000001c2f123480c01003800580e178900e014a8020002c070845e240380401000070bcfe24038180200800038062403818027a004000000e5a0900e0602801c00000708404070300400e00178900e060081430008
  | 8, 1, 2 => 0x2e81c2f1201c0c5c0040001c2f12018ba011e8020000e178900e062e13401000000ec1c2f0101802007000385e031201c0c5d0040001cb41201c0c013d00200193070bc48070300401000160385e240380400358000ec1c2f1201c0c05004000002c178900e010c001c0010070bc496103818030000f8bc48070300430008000385e07030068e4d004001a60e178900e06008020000e660bc04070300401000070bc045f0381802008
  | 8, 1, 3 => 0x38480703174027a0040001c2f1201c0c0c028020000e178900e060286001000080385e2403818022a8002b0580e178900e010040001c2f050080e06008020000e108bc0e060093401000000385e24038182a00700040760e178900c010040001c2f548900c011e8020000e178900e06029e801000080385e240101c0c018000385e2403818036c0040001c2f5d8900e06008020000008038480703004f4e00080385ee01201c0c018
  | 8, 1, 4 => 0x1c2f1201c0c6c003802560e178900e06008020000e178900c011e8009d000070bde6240381802008000385ebb03818027a00400058ba070bc4807008020000e1781c0c01268006b000160385e24038049a008000385e02bd01c0c010040000010070bc480703175c0153070bc48070301401000000bc0e06009343000700039522403818027a0040001cb4178900e062e8020000e1789052070300401000070bc040703004b8008
  | 8, 1, 5 => 0x760e178900c5c0038001d95178900e060080200000070bc48070305800e005d0385eaa1201c0c008000385e244c81c0c050040001c2403818027a0013a0000e17aa448070317401000070beb024038180200800001582f4c81c0c010038001ccc178900e062e0020000e17b6c48070300401000560385e07030049a00800578580e178900e01004000000e178900e0672801c000eca0bc48070300401000080385e24bf81c0c018
  | 8, 1, 6 => 0xb01ccc178900e010040001c2f1201c0c5d280020000e178900e06b780401000000385e2403be802007000001c2f120180a3d003800200e108bc4807030060000e17aa8040703004010000725c5e24038180a008000385e07030049a00a34001740e1781c0c01268020000ead8bc480703004010004b8bc34240381802008000ec1c2f1201802050040001c2f1201c0c01b40020000e178900e0600b84010000700c48020381802008
  | 8, 1, 7 => 0x760e178900ca80038001c2403818027a005de00000070bc4807032bc00e00070bc4802038180a00800000202f1201c0c010c3800000e1201c0c053d001c000e17b8048070301401000000ec580e1789002007000ec1c2f1221c0c01004000000e17988480600801c00b4178900e0600860010001d87c1c2f12018020080065c1c2f1201c0c010040001c2f125840e06028020016b070bc48070300401000070bc4807030072c008
  | 8, 1, 8 => 0xb01c2f125e80e01004000000e5d81c0c013d001c000ecc8bc4807030040100017aa448070300430008000385e24038180a003f40001ccc1781c0c01268020002c070bc48070097001000070bc4806008f43000800041580e178900e0600c000760e1201c0c013d0020002f1201c0c5d0086001000160385f0d1201c02008000001c2f1201c0c430038001c2fcc0900e06008020000e178900c011e9e801000075985e240381802008
  | 8, 1, 9 => 0x385e240381802de0040005e240381802180013a0000e178910e07030040100080038480703004f4008000ec1c2f1201c0c5d0040021c2c070bc48070080200010070bc480703004d9000070bd542403818b800800041740e178900e0600c000200e178900e06009360000e1201c0c013d06001000070bc4807030073400800000760e17818024d003800000e17890ca0600801c00b8070bc04070300401000070bc040703005b0008
  | 8, 1, 10 => 0x1c2f590900e060038001c244c81c0c013d0020000e1789136070300401000075c05e240381802008000392e2f12018023d004000580e17aa84807008020000e17c7848070300401000070845e24038180a008000385f7a03818024d0040001c2f1201c0c5d0c00200000070bc4807032a000e00070bc499c0381802008000385e244c818023d0040001c2f1201c0c01cd8020000e178900e062e9e801000070bc0e06009709a008
  | 8, 1, 11 => 0x385e2403e780c01004000000e12018023d3d001c000e178900e06028006b0001d839682f1201802008000401c2f0101c0c01004001700e178900e062e0020000e538bc0e0600934010000725c480703004f4008000005e24038180a180038001d9d178900e0600802000ac070bd54070300401000000384802038180a007000401ccc178900e0600c000760e178900c01001620000e178900e060087001000070bc480703005aa008
  | 8, 1, 12 => 0x385e4a120080e010040001c240101c0c013d0020003b070bc48062e8040100007380480703004f4008000ec1c2f128900c01004001580e178900e06028020000e660bd7e0703004010001d8bc48070300430008000385eaa03818024d0040001c24b081c0c013d0020000e1789132070317401000070bc0e06009354c008000385e240381802170040001c2f1201c0c01890020000e178900406008f40100000040760e178900c017
  | 8, 1, 13 => 0x1c2f3b8900e01003801740e178900e060280200010070bc497a0381803000070bc4807030149a008006801c2f1201c0c01004001702c070bc4807008020000e1201c0c01151e801000000385e24031747a007000bc480703004319f004000760e17aa44806008020000e4b8bc4807030049d000070bc4806008f4007e8000392e2f1201c0c5d004000200e178900e06009720002f1201c0c013d06001000070900e06009e800dd8
  | 8, 1, 14 => 0x401c2f1201c0c5c0040001c2f1201c0c5d150020003b070bc4806008009d000070bc0407030040a008000385e2403818baad0040001c2f1201c0cf1008020000e17e8448070300401000000385e240380400667000385ebe1201c0c01004000000e178080e062e001c000e178900407031740100000038480703174f4007000385ee01201c0c5d0040001c2403818027a001fa0000e1201c0c01889e801000070bc496103818ba008
  | 8, 1, 15 => 0x1742f1201c0cd8003800001f178900e06009f9c000e4b89004070300401000073305e24038180a008000001c2f5f81c0c01003800002c070bc040700801c000e4b8bd36070300401000080385eaa1201c0c0180007c1c2f0101c0c010040001c2f1201c0cb5008020000e108bc4806008f401000070bc4807031732c008000385e251201c0c010040001cc7178900e0600802000b8070bc0e060093401000070bc0e0600b609a008
  | 8, 2, 0 => 0x38480703004f4001ac000000e4b8900e0600939c0000070bd5407030a800e001789004070300430008002b01c2f12018023d004000002403818027a0c001c002f700900e06008600100017892c2070300430008000385ed11201c0c010040001c2f12018023d000d6000001d8385e240301400e00000bc4806008f430007000385ea9121240c010040001c211201c0c013d00200010160385e2403804010004b8bc48070300430008
  | 8, 2, 1 => 0x385e24030047a4d00400020b8070bc48070300600010070bc480703005b100056038480703004f4008000385e02038180217004000200e1781c0c012680200000070bc0e0600a9800e00178900e06008a830008000b01c2f125740e01004000760e178900c013d0020000eb28bc48070317401000070845e2403818ba008000385e241c81c0c01004002c63b070bc4806008020002f1201c0c010c001bb000070bd52240381802358
  | 8, 2, 2 => 0x2b01c2f1201c0c5d004001740e1201c0c013d0020000e1780c04070300401000070900e0600934f4008000b01c2f1201c0205004000002f0d0900e0600801c016b070bc0e060093401000070bf4624038180200800000580e178900e5c003800000e0101c0c0102801c000e1781c0d6f0093401000000bc480703174300070007c1c2f1201c0c5c0040001c2f126880e0600802000ba070bc4806008f401000070c85e240381802008
  | 8, 2, 3 => 0x200e178080e0600b8001cee178900e060080200000070bd76070300400e005d0385e2403818ba008000001c2f03818b84d0038001cb4178080e06008020000e178900e062e93401000070bc480703173480080058c1c2f1201c0c01004000581f070bc4807008020000e17aa848070301401000070bc480703171aa00800039982f1201c0cdc0040000010070bc4807031b1c000e178900e062e90001000000398e240381802007
  | 8, 2, 4 => 0x1c2f1201c0cd50038001c2f126280e062e80200000178900c010c22c00e00a98385e240381802008000ec1c2f125840c01004000000e178a40e0600801c000e660900e06009e801000070bc04070317402008004001c2f1201c0c010040001c2f1201c0c01060020003b0725c5e240300401000001141c2f1201c02007000845e240381802180040001c2f1201c0c01cf8020000e1781c0c0102934010000708448020381802008
  | 8, 2, 5 => 0x760e12018027a003800002c070bc0e0126801c003b070bdc0240300401000178900e060086000358000385ea90101c0c010040003e0e1781c0c01268020000e178900e066000401000000385e240381838007
  | 9, 0, 0 => 0x70bc4807030049a008560385e240381802008070bc48070300400358000bc48070300430007070845e240381802008000385e2403818ba007070bc480703004007e8070bc48070300454008070bc48070300400dd8070bc4802038180200800038480703004f4007070bdc0240381802008070bc49610381802008000385e24030047a0070725c5e240381802008070bc48990381802008
  | 9, 0, 1 => 0x70bc06240381802008000385e07030049a007000b01c2f1201c020070f8385e240381802008070bc4807030040a008000385e2403818b8007080385e240381802008000385e0203818020075c0385e240381802008070bc480703005b0008070bd54240381802008070bc497a0381802008070bc480703004b8008000ec1c2f1201802007073305e2403818020085d0385e240381802008
  | 9, 0, 2 => 0x70bc48070300430008070bc480703004f40081d8385e240381802008000385e24038180a007070bc480703004004e8070bd52240381802008070bc48070317402008000401c2f1201c0c017072d05e240381802008
  | 10, 0, 0 => 0x385e240381802007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 49
  | 6 => 58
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
  | 0, 0 => 0xfc00fc00f03f03fc03f03f003f3f03f003f00f38e3c3c38e38f83cbbe38c000000000000000000e73bc000000000003fffffffffff003c3b00000000003ffc00000000000000000000000000000000003fffc000e38ce38ccc800333336d80e73bf6ffffffffffc00000000000000000
  | 0, 1 => 0x3f03fc03f03f003f3f00000000003fffffffffc000000000000000003803c003803f003c3bffffffffffc00000000000e73bc000000000003fffffffffc0000000ffffffffffc0000000003fffc00000000000003fffffffffffffc000ffffffffffc00000000000000000
  | 0, 2 => 0xffffffffffffffffffffc0003fffe38ce38ccc800000000000e73bc0e38ce38c00000333300000e73bf4000000000000000000003fffc000fc00fc00f0000330036000003b3603f003f00f000000000000000000000000000038e3c3c38e3f003c3b00000000003fffffffffffffffff
  | 0, 3 => 0xffffffffffffffffffffc0000000000000000000000000003fffc00003f003f00f000000000000000000ffff000000000000000000e73bc000000000003f03fc03f03f003c3b00000000003ffc00000000000000fc00fc00f0000000000000003b00ffffffffffc0000000003fffffff
  | 0, 4 => 0xe38c000000000000000000e73bc0fc0ffc0ff0c71c3c3c71c0000344fc000000003ffc0000003f003f000000ffff000003fffc003fffc03cfffffc00f000000000000000000003f003f00f3ffc00000038f83c80ffffffff003ffffffc003ffffffce38cffff00000000000000e73bc0
  | 0, 5 => 0xffff0000003ffc0000003fffffc000000000003803fc03803f003c3fffff000000000333336d80e73bc003f003f00f3ffffffffff8f83cbbe38c00000000000000003ffffbc00000e38c00000333300000e700340000e38c0000033330003fffc034ffffffffffffffffffffc0003fff
  | 0, 6 => 0xffff0000ffc003fffc0000003fc3fc00fc00f00003fffc003f00003c0000ffff00000000000000000000ffff00000000000000003ffffbc0ffffffff00000333300000e73bf4fc00fc00f03ffffc03f03f003f3fe38c000000000000000000e73bc0e38c000000000333300000e73bc0
  | 0, 7 => 0xffff0000033330003fffc0340000e38c000003fffc0000e7003403ff03ff0fc0fc03fc0fc0ffc0c0fc00fc00f0000333336d80003b36fc00fc00f03fffffffffff003f3f000000000000000000003fffc00000000000000003fffc003fffc00000000000003803fc03803f003c3b
  | 0, 8 => 0xfc00fc00f03f000000003f003f001c73e38c337fff33309240e7043503f003f00f3fffffffffffffffff00000000003fff33336d800000001c73ffffffffffffffffff18c43f00000000003f03c003803f003f3b00000000003fffffffffff18c43f0000ffff00000333300000e70034
  | 0, 9 => 0x3ff03ff0fc00000000000ffc0c0ffff000000000000000000000000ffff0000fffffc0003ffc0003fc3fffffffffffffc00000000000000ffff0000000003ffffffc000003f03f003f00f38e3c3c38e3ffffcbbfc00fc00f00003fc00003f00003c00000000003803c0038038003c3b
  | 0, 10 => 0xe73bc0fc00fc00f03ffffc03f03f003f3f0000e38c00000333300000e7003400000000000003ffff6d8000000000000000003fffffffffff003f3ffc00fc00f03f03fc03f03f003f3fffff0000003ffc00000000e73bc00000000000000333336d80000000
  | 0, 11 => 0x1c731c7333400333336dbf18c409ffffffffffc00333336d80e73bf61c731c73337ffccccc927f18c40900000000003ffc0000003fffc00000000000003f03c003803f003c3bffff0000003ffc0000003f003f00fc00fc00f0000000000000000000
  | 0, 12 => 0x3f003f00f000000000000000000fc00fc00f03f03fc03f03f003f3ffc00fc00f03fffffffffc0003b36fc00fc00f03ffc0000003f003f00fc00fc00f03f03fffff03f003f3f00000000003ffffffc000000000000000000003803f003e038003f3f
  | 0, 13 => 0x3f003f00f3fffc3c38e38f83cbbe38ce38cccbffccccc927f18c409e38c000000000000000000e73bc00000000000000333336d80e73bf6000000000000000000003fffc00000000000003fffffffffff003f3ffc00fc00f03f03fc03f03f003f3fffffffffffc003ffffffffffffff
  | 0, 14 => 0x3f003f00f38e3ffff8e38f83cbb000000000000000000003fffc000e38c000000000000000000e73bc003f003f00f38e3c3c38e38f83cbbe38c0000000003fffc0000e73bc0fc00fc00f0000330036000003b360000ffff000003ffff6dbfffc03c0000fffffffffc0000000000003f
  | 0, 15 => 0xffff0000003ffc000000000000000000000000000000000000000000ffffffffffc00333300000e73bf40000e38c00000333336d80e7003403f003f00f38e3c3c38e38f83cbb0000ffffffc003ffffffc000003fffff000000000000000000e73bc0ffff1c73fffffccccfffc0003fcb
  | 1, 0 => 0xfc00000003fffc003f00003cfc00fffff00000000000000000000000ffff003ffc0003ffc0003fc30000000000000000000000e70000fc00fc00f000000000003f00000003f003f00f000333336d80e038b200000000000003fffc0000000000ffffffffffc00333336d80003b36
  | 1, 1 => 0xffff000003fffc0000e7003403f003f00f3ffffffffffffffcbbe38ce38ccc800333300000e73bf403ff03ff0ffffccccc927fffc4c9fc00fc00f000000000003f003f3fe38c000000000000000000e73bc0ffffffff003ffffffc0000003ffce38ce38c00000000000000e73bc0
  | 1, 2 => 0xfffffffffffffc0000003fffffc01c73ffffffffffffffffc000043ffc0ffc0ff0c0000000000707c344000000000000000000003fffffff03f003f00f3fffc3c38e38f83cbbe000000000000000000000003b0003f003f00f38e3c3c38e38f83cbb1c731c73337fffffffffff18c43f
  | 1, 3 => 0xe38c003fffffffffc0e700340000ffff000003fffc003f00003c0000ffffffffffffffffff18c43f00000000ffc0000003ffffffc0030000ffff0000000000003fffc0001c731c73fffffccccfffff18c40b00000000000003fffc00000000000000ffff00000333336d80e70034
  | 1, 4 => 0xffff0000fffffc0003ffffffffc3ffff0000003ffc00000000003fc0e3fce3fccfbffffffffff8ff3fff038003800c000333336d80e038b2e38c000000000000000000e73bc0e38c1c73334000cccc9240e73bc9fc00fc00f0000000000000003b0003f003f00f38e3c3c38e3ffffcbb
  | 1, 5 => 0xe38cffffffc003ffffffc0e73bfffc00fc00f03f03ff33fdbf003f3f00000000003ffccccc927f18c4090000ffff003fffffffffffffc03c03ff03ff0fc00003300d80e700c0e38cffffcc8003ffff6dbffffbfeffffffffffc003fffc003fffc03ce000e000c0000333336d80003b36
  | 1, 6 => 0xe38c000000000333336d80e73bc0ffffffffffc00333336d80e73bc0e38cffffcc800333336d80e73bf6ffffe38cccbfff33336dbffffff6e3ffe3ffcfc00333336d80fffbf6e38ce38ccc8003ffff6d80e73bf600000000003fffffffffc000003f03f00000003ffffc03f038f83cbb
  | 1, 7 => 0xfc00000003fc00003fffc03c00000000003ffc0000003fffffc0ffffffffffc003ffff6dbffffbfe00000000003ffffffc00000000000000ffffffc003ffffffffffc03fe38ce38cccbfffffffffc0e73bf603f003f00f38e3c3c38e3fffffffffff0000003fffffffffffffffc0
  | 1, 8 => 0xffff0000003ffc0000003fffffc00000ffffffc003fffc003fffc03c03f003f00f3fffc3c38e3ffffcbbffff0000ffffffffffffc0003fff03f0ffff0f000000000000000000e38cffffcc8003ffff6d80e73bfefc00fc00f03f03fc03f03fffff3fffffe38ccc800333336d80e73bf6
  | 1, 9 => 0xffffffffffc003ffffffc0003fffffff0000fffffc0000003fffffc3ffffe38cffc00333336d80e73bf6fffffc00f03ffffc03f03fffffff1c001c00303ffccccc927f000409ffff03fffffffc03ffffc0003fc303f00000003ffc0000003ffffc800000ffff0fc003fffc0fffffc03c
  | 1, 10 => 0x3f0000003fffc003fffc0380000ffff000003ffffffc000003c1c730000003ffc0000003f18c400ffff0000fffffc0000003fffffc0ff8cff8cfcbfffffffffffe73ffffc00fc00f03f03ff33fdbf003f3fe38cffff000003fffc003ffffbfcff8cff8cfc800333336d80e73bf6
  | 1, 11 => 0x3f003f00f3fffc3c38e3ffffffb00000000003ffc0003ffc0003fc3e38ce38ccc800000000000000000e38ce000c0000330036000e73bf6fc000000003f000000003fffff00fffffffffffffc0003ffc0003fff03ff03ff0fc0fc00000000ffc0c00000000000000333336d80000000
  | 1, 12 => 0xffffcc8003ffff6d8000003ee380e380cc000333336d80e03bb6fffffffffffffccccc927f18c40900001c73003ffccccc927f18c008fc000000003ffc0000003fffff00ffff03f00f00000000000000000000001c73334000cccc9240000009fc00fffff03f03fffff03fffff3f
  | 1, 13 => 0xff8c000003ff30003fffc03cfffffffffffffffffc003ffffffc0000fc00000003fffc003fffc03c03f003f00f38e3fffffff8f83cbfe38ce38ccc800333336dbffffbf60000000000000000000000e700001c730000337ffccccc927f18c409000000000000033330003fffc000
  | 1, 14 => 0xe38c0000003ffc0000003ffffbc0ffffffffffc0000000003fffffc00000ffffffc003fffc003fffc03fe38cffffcc8003ffff6d80e73bf60000ffff000003fffc003fffc03cffff0000f03ffc0003f000003fc3e38ce38ccc800333336d80e73bf600001c73337ffccccc927f18c409
  | 1, 15 => 0x3ffffffc0000000e38c03800c000333336d80e73bf203f003ff0ff8e3c3ff8ff8f83cbbffffe38c003fff3330003ffffff403f003f00f38e3ffff8e3ffffcbf03f003f00f38e3f3f3efb8f83cbb03f003f00f38e3c3c38e38ff3cbb03ff03ff0fc0fc03fc0fc0ffc0c0
  | 2, 0 => 0xffffffffffffffffffffff003f3fe38c0000cc800000036d80e73bc2ffff0000fffffc0003ffc0003fc3fc00fc00f03ffffccff27f18ff3f1c731c73337ffccccc927f18c4090000ffffffc003ffffffc000003f000003f0003f03fffff038f83c3b0000ffffffffffffffffc000003f
  | 2, 1 => 0x333336dbfffc000ffff03f00f3ffffffffffffffffb03f00000003ffc00000038f83c8003f003f00f38e3f3f3efb8f83cbb00000000000003ffffffc000003fe38ce3ffcfc00333ff6fc0e73bf6fc00fc00f03ffffccff27f003f3f03ff03ff0fc00003fc0fc0ffc0c0
  | 2, 2 => 0xfc00fc00f03fffffffffff003f3fffffffffffc00330036000e73bf60000ffffcc8003ffff6dbfffc03e0000ffffffc003ffffffc000003ffc00fffff03fffffffffffffff3f0000ffff000003fffc000000003cffffffffffc003ffffffc000003fffff0000337ffc0000927fffffc1
  | 2, 3 => 0x3fffffff0000ffff000003ffff6dbfffc03cffff0000003ffc0000003fffc0000000ffff334003fffc927fffc03d03f003f00f3fffc3c3fff8f83ffb03f003f00f3fffcfcf9e7ff8fcbb0380e38c0c000333336d80e738b61fff1fff3ffffccccc927fffc4c9
  | 2, 4 => 0xfc0ffc0ff0c71c000071c707c344fc0ffc0ff0c0003c3c71c707c3441c730000003ffccccc927f18c40003f003f00f3ffffffffff8f83cbbe38ce38cffc0033333ffc0e73bf703ff03ff0fc00003fc0000ffc000ffff0000ccbffc00036d80003fc2e38ce38ccc8003ffffffc0e73bff
  | 2, 5 => 0xffff000003ffffffffffc03c03f003f00f38e3ffff8e3ffffcbbe000e38cc0000333336d80e73b36fc00fc00f03ffffc03ffff003fffffffffffffffffffffffc0e73bf6ffff0000003ffffffc003fffffc0ffff0000fffffc0003ffc0003fc3e3fce3fccf800333336d80e73bf6
  | 2, 6 => 0xfffffffffffffffffffff8f83cbbe38ce000cc800330036d80003bf6e38cffffffc00333336d80e73bf6ffff0000003ffc0000003f18c40003f003f00f38e3f3f3efb8ff3fffff8c0000003f000000003fffffc0ffffffffffc003ffffffc0e73bff03ff03ff0ff8e3c3c38e38fffcfb
  | 2, 7 => 0xe38ce38ccc800333336d80003b3600000000ffc0000003ffc0000003e38ce38ccc8003ffffffc0e73bf6fc00fc00f03f03ffffffff003f3f03f003f00f3fffc3c3fff8f83cbb0000e38ccc800333336d80000036fffffffffffffc0000003f18c40003ff03ff0fc0fc00000fc0ffc0c0
  | 2, 8 => 0xfffffffffffffc0003ffc0003fc3ffff0000ffc0000000000000000003f003f00f3fffcfcf9e78f83cbbfc00fc00f00003fc03603f003b3e1c731c733340000000003f18c409fc00fc00f03f03fc03f000003b36e38ce38ccc800333336d80e73bf6ffffffffffc003ffff6d80e73bf6
  | 2, 9 => 0xffffffffffc00333336d80e73bf603f003f00f3f03fc03f038003c3b0000000000000333336d80e70000e000e000c0000330036000003b360000ffff000003ffffffffffc03f0000ffff000003fc00003fffc03c03f003f00f38ffc3ff8ff8fffcfb0000e38c0000000000003fffc000
  | 2, 10 => 0xfc00fc00f03ffffc03ffff003f3f0000e38c000003fffc003fffc0341c731c73337ffc0000927f18c409ffff0000fffffc00009240003fc3e38c0000003fffffffffc0e73bc0fc00fc00f03f033003603f003f3600000000003ffc0000003f18c400e38cffffffc00333336d80e73bff
  | 2, 11 => 0xffff0000003ffc0003ffc0003fc003f0ffff0f3ffffffffffffffcbf000003f0000003fffc0038f80038e38ce000c0000333336d80e73bf6ffffffff003ffc0000003fffffc0ffffffffffc00333336d80e70034ffff0000fffffc00000000003fc0e38c0000003ffc00000000e73bc0
  | 2, 12 => 0xfffffc00f0000330036000e73bf6ffffe38cccbffc0000003fffffc0ffffffffffffff33336dbffffff61c731c00303ffccc00903f18c409fffffc00f03ffffffffffffffffffc00fc00f03f03ffffffff003f3fffffffffffff03fc03f03f003f3f0000ffff000003fffc003fffc000
  | 2, 13 => 0xffffe38cffffff3333ffc0e73ff7e38c0000cc800000036d80003bc203ff03f00ff8ffc3c38ff8f83cfb1c730000337ffc00009240000401ffff0000ffffffffffffc0003fc300000000003ffc0003ffc0000000ffff00000000000000003fffc000ffff0000ffc00000000000003fc3
  | 2, 14 => 0xffffffc000000000000000000000ffffffc0000000000000003f1c731c73337ffc0000003f18c400e38ce38ccc800333336d80e73bf61c731c73003ffccccc003f18c408ffffe38cffc00333336d80e73ff703f003f00f0003fffc0038f800380000ffff003ffffffc003fffc03c
  | 2, 15 => 0x3fffc003fffc03c03ff00000fc0fc00000fc00000c01c731c7333400000000000000000fc00ffffffff03ffffffff003f3ffffffc00fffffffc03ffff003fffff8cff8cfcbf03ff33fdbfe73fffffff0000ffffff3333ffc0003fc303f003f00f38e3fffffff8f83cbb
  | 3, 0 => 0x3ff0fc00003fc0fc0000000000000000000fc03fc0fc0ffc0c00000ffff000003fffc0000000000ffffffffccbfffffff6dbffffffee38ce38ccc800000000000e73bf6ffff0000003fffffffffc000000000000000003fffffffffc0000000fff0fff0ff3ffffffffffff83fbf
  | 3, 1 => 0xffffffff000003fffc003fffc03cffffe38cccbffffffffffffffff6e38ce38cccbfff33336d80e73bf6ffffffffffc003fffc0000000000ffffffffffffffffffffffffc03cffffffffffff03ff33fdbfe73fffffff0000003f000000003f003f00ffff00000000000000003fffffc0
  | 3, 2 => 0xffffffff003ffffffffffffffffc00001c73000000cccc003f18c008ffff0000003fff33336dbfffffc0ffffff8cfcbfffff33fdbfffffffe38cffffccbffffffffffffffbfee38ce38cccbfffffffffc00000000000ffff003fffffffffc0000000ffffffffffc00000000000000000
  | 3, 3 => 0xffff0000000000003fffc03c0000ffff000003fc00003f00003cfffffffffffffffc03f03ffffffffc00fffff03f03fc03f03f003f3fffffffffffc00333300000e70034ffffffffffc00333336d80000000fffffffff03ffffffff03fffffffe38cffffcc8003fffc003fffc03c
  | 3, 4 => 0x3ffccccc9240000000ff8cfffffcbf03fffffdbffffffffffffc00f03f03fc03f03f003f3fffffffffffff03fffff03fffff3fffffffffffffffffffffffffffc0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc90fc90f53f03fc03f03f213f3f27f027f05f38e3c3c38e38f83cbbe38c410400092511112489e73bd4fedafedaffffffffffffff6b7fff924a0000003ffd555524924a52c0492549250012495554003fffc914e38ce38ccc892733336d89e73bf6ffffffffffe492aaaadb6494a42b
  | 0, 1 => 0x24902490553b03d403a03b213f3f924a924aaaffffffffffd24a52c06c906c90553a03d403803f213d3fffffffffffedb7bbbbffedf7bfffdb6fdb6faafffffffffff6ded2c0fffffffffff6dbfffedb7fffed3fdb6fdb6faaffffffffffffffdbd4fffffffffff6dbfffedb76dee42b
  | 0, 2 => 0xb6dab6daffedb6aaabffc00036ebe38ce38ccc892733336d89e73bf6e38ce38c00092733312489e73bf4db6f4925003ffd555524bfffdbd4fc90fc90f52d03b803f02d213f3f6ff56ff55f208282828a2494a42b6ed06ed05f3aebd7d78e3f6b7dbf00000000001b6d5555249b6b5bd4
  | 0, 3 => 0xfffffffffffffffffffff6def6ebdb6fdb6faaf6dbfffedb7fffc914ffffffffffe492aaaadb6494a42bffff4925002db5111124adf7bfd4fc90fc90f53f03fc03f03f213f3f924a924aaaffffffffffd24a52c0fedafedaffedb7bbbbffed633fff6db56db55500000000002db5ad3f
  | 0, 4 => 0xe38cc30c88892733336d89e73bd4900a900aa0c514282871c0000240feda4800003ffd555524bf6b7fd44925ffff00124bfffc003fffc93cffffffffffe492aaaadb6494a42bb7fab7fafffffffffffffafa7efbffffffff003ffffffd24bffffffcebadffff000927bbb924adf7bbfc
  | 0, 5 => 0xffff4925003ffd555524bfffffd424902490553a03d403803b213d3fffffdb6faaedb7bbbbffedf7bfd4b7fab7fafffffffffffffafa7efbebad4925001b6d555524bffffbd44104e38c00000333300009e709344925ebad00124b7774003fffc93434d2b6daffe492aaaadb4000242b
  | 0, 6 => 0x2490924a55124bfffc00124a6403fedafedafff6dbfffedb7f6b6d3f4925ffff000002aaa80024948028ffff4925003ffd555524bfffffd4ffffffff002db7bbb924adf7bffcfedafc90f53ffffd57f4bf6b7ffff3ced34eaaedb7bbbbffc9e73bd4e38cc30c00092733312489e73bd4
  | 0, 7 => 0x4925ffff00124bfffc003fffc93c4104f3ce00124bfffc001bef4934036f036f0ac0fc03fc0fc0dec0c0fedafedaffedb7bbbbffed633ffffedafedaffffffffffffff6b7fffcb2d4925001b6d555524bfffdbd44925db6f00124bfffc003fffc9146c90fc90553a03fc03803f213d3f
  | 0, 8 => 0xfc90fc90f53f03fc03f03f213f3f5556e38c33649333309249e70d3527f027f05f3befd7d7aebbfb7fff924a924aaaffffffffffd24a52c01c73befbfff6daeeeedb7618c42b24902490553b03d403a03b213f3f00000000001248444400120840004925ffff000003bbb8002df7893c
  | 0, 9 => 0x125012500000000000000948000ffff49250024900000002494a400b6da0000ffedb40003ffc00036c3fffffffffffffffffffff6def6ebffff49250024900000002494a4006ff56ff55f3aebd7d78e3ffffdbffc90fc90f53603fc02d03f212d3f64906490553803d0038039213d3f
  | 0, 10 => 0x92511112489631bd4fedafedaffffffffffffff6b7fffc30ce38c00092733312489e71bf4924a924aaaffffffffffd24a52c0b6dab6dafffffffffffffb6b7ffffc90fc90f53f4bfd57f03f6b7f3fffff4925003ffd555524bfffffd4924a924aaaedb7bbbbffc04212c0
  | 0, 11 => 0x1249555400124a40008e398e3999892733336da45296c9ffffffffffedb7bbbbffedf7bfff1c731c733376d8cccc927618c409db6f4925003ffd555524bfffdbd4fc906c90553f03d403a03f213f3fffff4925003ffd555524bfffffd4fedafedaffe492aaaadb6400242b
  | 0, 12 => 0x4925492500000000000024948000b7fab7faffe492aaaadb6090242bfedafedaffff93feabfb7f213f3ffedafedaffffffffffffff6b7ffffedafedaffffffffffffff6b7ffffc90fedaf53f4bfffff03f6b7f3f924a924aaaffffffffffd24a52c024902490553903d003a039213f3f
  | 0, 13 => 0xb7fab7fafffffffffffffafa7efbe38ce38ccc924a666649128c6022ebad4925001b6d555524bffffbd40000000000092511112489631bd44925db6f00124bfffc003fffc91426d026d05f3befd7d7aebb6b7ffffdb5fdb5f53f03fc03f03fb5bf3f6db56db55500000000002db5ad3f
  | 0, 14 => 0x27f0b7fa5f3aebffff8e3afa7cbbdb6f49250036d95554003fffc914f3ce4104002db511112489e73bd427f027f05f3aebd7d78e3afa7cbbe38cd34e001b6ffffd249bef7bd4fedafc90f52db7b913f4ad633fffdb6fffffaaffffffffffffffdbfc924a2490553ffd555524924a52eb
  | 0, 15 => 0xffff4925003ffd555524b6def6c0924a924aaae492aaaadb40000000ffffffffffedb7bbbbffedf7bfffc30ce38c88892733336d89e71bf46ff56ff55f38e3c3c38e3cfcbcbb0000b6daffc002aaaadb4000002bffff4925003ffd555524bfffffd4b6da1452ffedb4888bffc00036cb
  | 1, 0 => 0x4800feda00124bfffc003f6b493cffffffffffe492aaaadb6494a42b4925ffff000926aaa924a49492e8c30c410400092511112489e71bd4fc90fc90f53603fc02d03f212d3fb7fab7faffedb7bbbbffe8f23efb924a924aaaf6dbfffedb524a4000ffffffffffedb7bbbbffedf7bfff
  | 1, 1 => 0x4925ffff00124bfffc003fffc93cffffffffffffffffffffffffffffe38ce38ccc892733336d89e73bf601250125001248444400129cc0006c906c905500000000002d212d3febad4925000925111124adf7bbd4b6dab6da002db6aaa924800036e8e38ce38c00092733312489e73bf4
  | 1, 2 => 0xffffffffffffffffffffffffffff1452b6daffe492aaaadb4000042b4805480500000000000005058104924a924aaae492aaaadb49210914b7fa27f05f3fffd7d7aebafa7efbe288400000092511112489633bd4b7fab7fafffcf3ebebdf78f83cbb1c731c733376d8cccc927618c409
  | 1, 3 => 0xd34ef3ceaaffffffffffdbef5bf44925ffff00124bfffc003fffc93c0000b6daffd24aeeeedb5208402b49254925ffd2495556db7fffc9174925ffff00124bfffc003fffc93c1c731c73fff6d8cccedb7618c40b0000924a00124bfffc00124a4000db6fffffaaedb7bbbbffedf79bfc
  | 1, 4 => 0xffff4925fffffd5557ffffffffd7b6da0000002db4000124800036c0f7fef7fefffffffffffffbff7fffa388a388cc892733336d88e23af2e38c4104001b6d5555249bef7bd4e38c55563349259999b6c9e73bddfc90fc90f52d03b803f02d213f3feffd6ff55f3befd7d7aebfffffff
  | 1, 5 => 0xe38cf7deffc927bbbbffc9e73bfffedafedaffffb7ffbbffff633fff0000000000124844440012084000db6fffffaaffffffffffffffdbfc036f036f0ac0b403b80fc0d680c0ebadffffcc9b6fffff6dbffffbfefffffffffff6dbfffedb7fffed3fe288e288cc892733336d89633bf6
  | 1, 6 => 0xe38cc30c88892733336d89e73bd4ffffffffffedb7bbbbffedf7bfffebadffffcc8927bbbb6dadf7bbfeffffebadccbfff77776dbffffff6e3ade3adcc892733336d89f7bbf6e38cf3cecc9b6fffff6d9bef7bf6924a924aaaffffffffffd24a52c0b7fab5b0f53ffffd57f4bafa7efb
  | 1, 7 => 0x4925fdb500124bfd54003fffc93c00000000001b6d5555249b6b5bd4ffffffffffffffffffffffffffff924a924a003ffffffd24924a52c04925ffffffd24bfffedb7fffc93ff3cef3ceeeffffffffffdbef7bf627f027f05f38e3c3c38e39f93dbfffffdb6faaffffffffffffffffd4
  | 1, 8 => 0xffffdb6faaffffffffffffffffd44925ffffffd24bfffedb7fffc93fffff6ff55f3fffd7d7aebfffffffb6da0000ffedb40003ffc00036c3ffffffffffe492aaaadb6494a42be38cf7decc8927bbbb6d89e73bfefdb5fdb5f53f4bfd57f03fffff3fffffebadccadb733336dadf7bff6
  | 1, 9 => 0x2490b6daffc002aaaadb4000242bffff4925553ffd555524bfffffd7f7dee38cffedb73333ffc9e73ff7fffffdb5f53ffffd57f4bfffffff1c521c523376d8cccc9276084409b6da024affedb402abffc00036c3ffff4925003ffd555524bfffffd44925ffff0ad24bfffc0b7fffc93c
  | 1, 10 => 0x4925ffff00124bfffc003fffc93c0000b6daaac002aaaadb400000281c7308210036d84444003618c400ffff4925fffffd5557ffffffffd7ffdeffdeffffffffffffffef7ffffe98fe98fdbf27ff33fdbf633fffebadffff001b6ffffd24bffffbfcffdeffdeffedb7bbbbffede73fff
  | 1, 11 => 0x27f027f05f3befd7d7aebbfb7fff00000000000924000124800012c0e38ce38ccc800222224900842022e38ce184c4092731136489e73bf6fdb54925003f495555203fffff14b6da2490ffedb40003ffc00036eb036f036f0ac0fc03fc0fc0dec0c08208820888892733336d804212c0
  | 1, 12 => 0xb6dacc8002aaaa490000002ae388e388cc892733336d89e33bf6fffffffffff6daeeeedb769ce42b18631c732276d8cccc927618c008ffff4925003ffd555524bfffffd4ffffffffffe492aaaadb6494a42b0000145233400088889240000009fdb5fffff53f4bfffff03fffff3f
  | 1, 13 => 0x4925ffbd00124bff74003fffc93cffffffffffffffffffffffffffff4925ffff00124bfffc003fffc93c27f027f05f38e3c3c38e38f83cbbebadebadcc9b6f77776dbffffbf64104410400000111100009e70914145200003376d8444492520844014925cb2d00124b7774003fffc914
  | 1, 14 => 0xfbef4925003ffd555524bffffbd46db56db55500000000002db5ad3f4925ffff55124bfffc003fffc93febadffffcc9b6fffff6dbffffbfedb6fffffaaf6dbfffedb7fffc93cb6da0000f52db40003f4800036c3f3cef3ceeeedb7bbbbffc9e73bf600001452335248cccc9252084009
  | 1, 15 => 0x924aaac002aaaadb40000000e38ce38ccc892733336d89e73bf627f027fa5ff8e3c3eb8f78f83cbbffffebad003fff777524bffffff427f027f05f3aebd7d78e3bfb7dbfa7f8a7f8dfb9e7f3f3efb8fa3efb67f467f45f38e3d3d38e39ff3dbf0125012500006c01540480dec0c0
  | 2, 0 => 0xffffffffffffffffffffffffffffe38c4104cc892511136d89e73bd624900000550924000124800036c3fc90fc90f53f4bfc47f03f297f3f0c310c311112484444003618c409000024905500000000000000002bb5b0b7faf53f4bfffff03afa7e3b924ab6daffffffffffffd24a52eb
  | 2, 1 => 0xcb2dcb2d889b6f77776dbfffdbd4ffffffffffffffffffffffffffffb7fa0120003ffd555524bafa7ed0b7fab7fafffdf7fbfbfff8fa3efb0000000000000000000000000000e38ce3cecec92733bb6fc9e73bf6fcd2fcd2f77fdbfccff27f297f3f0125036f0ac00002a80b40948000
  | 2, 2 => 0xfc90fc90f53f6ffd57f4bf6b7fffffffffffffedb7bbbbffedf7bfff4925ffffcc924bfffe493fffc93e924ab6daffe492aaaadb4000002bffffffffffffffffffffffffffff0000b6da000002aaa80000000028ffffffffffe492aaaadb6494a42bffff4925337ffd5555b6ffffffd5
  | 2, 3 => 0x9210914cb2dffff889b6fffff6dbfffdbfcffff4925003ffd555524bfffffd44925ffff33524bfffc927fffc93d27f027f05f39e7c3c3aeb8f83efb27f027f05f3aebc7c78e3af87cbbe38ce38ccc892733336d89e73bf61d771d773376d8cccc92769cc409
  | 2, 4 => 0xd80f4805a0c514000071c50583444805d80fa0c000282851450581041c7318632276d8cccc927618c40027f027f05f3befd7d7aebafa7efbe38ce38cffc9273333ffc9e73bf7036f036f0ac0d803fc0b40dec000b6da0000ccadb400036d800036c2e38ce38ccc892733336d89e73bf6
  | 2, 5 => 0x4925ffffaad24bfffedb7fffc93c6ff5ffff5f3aebffff8e3ffffdbfe38ce38ccc892733336d89e73bf6fc90fc90f53f27fc03f4bf213fffffffffffffffffffffffffffffffffffdb6f003ffffffd24bfffffd4b6da924affedb6aaabffc00036c3f7fef7feffedb7bbbbffe9f73fff
  | 2, 6 => 0xfffffffffffffffffffffefefefbe288e080cc892730036d89213bf6e38cf7deffc927bbbbffc9e73bffffff49250036d8444400369ce40027f027f05f39e7d3d3aeb9fb3fffffbd4925003f6d555524bfffffd4ffffffffffedb7bbbbffedf7bfff27f527f55f38e3c3c38e38fcbcbb
  | 2, 7 => 0xe38ce38ccc892733336d89e73bf600000000ffc0000002db40000003e38cf3ceeec927bbbbffc9e73bf6fc90fedaffff03feabfb7f213f3fb7fa27f0fffdf7c3c3fff8f83efb0000a288cc800222224900000022fffffffffff6daeeeedb769ce42b036f01250ac0b400000fc09480c0
  | 2, 8 => 0xffffffffffedb6aaabffe494b6ebb6da0000ffe4900002db4000240337f237f27f7efbcfcf9e7af87cbbfc90fc90f53f03fc03f03f213f3f0c310c3111000000000024108409fc90fc90f53f03fc03f03f213f3febadebadcc892733336dadf7bbf6ffffffffffffffffffffffffffff
  | 2, 9 => 0xefbdefbddd892733336dadf7bfffb7fab7faffff93feabfb7ab03e3bc30cc30c88892733336d89e71bd4e288e080c4092731136489633bf64925ffff00124bfffc003fffc93c4925ffff00124bfffc003fffc93c27f027f05f38efc3d78eb8fa7cfb4925ebad00124b7774003fffc934
  | 2, 10 => 0xfedafc90ffffb7fc03ffff213fff4925fbef00124bfffc003fffc9341c730c313364900000926410840934d2000077649000009240002403f3ced34eaaffffffffffdbef7bd4fc90fc90f53f03fc03f03f213f3f0000000000124844440012084000e38ce79cdd892733336d89e73bff
  | 2, 11 => 0xb6da0000aaedb40003ffc00036c0ffffffffffffffffffffffffffff0120b7fa00124bfffc003afa4838e38ce38ccc892733336d89e73bf6ffffffff003ffffffd24bffffffcffffffffffedb7bbbbffedf7bfffb6da0000ffedb40003ffc00036c3f3ce4104003ffd5555249bef7bd4
  | 2, 12 => 0xfffffdb5f52db7b913f4adf7bfffffffebadccbfff77776dbffffff6ffffffffffffffffffffffffffff1c731c313136d8cc44903618c409fffffffffffffffffffffffffffffc90fc90f53f03fc03f03f213f3fffffffffffff93feabfb7fb5bf3f4925ffff00124bfffc003fffc93c
  | 2, 13 => 0xf7dee38cffedb73333ffc9e73ff7a2880000cc892400036d800032c227fa27f05ff8f7c3c38ff8f83cfb1452000033649000009240000401b6da924affffffffffffd24a76c3924a0000aaedb40003ffc00012c0ffff49250036d95554003fffed142490000055000000000000002403
  | 2, 14 => 0xb6daffc002aaaadb4000002b000024905500000000000000002b1c731c733376d8cccc927618c409e38ce38ccc9b6f77776d9bef7bf61c731c730036d8cccc003618c408e79ce38cdd892733336d89e73ff7b7fab7fafff6dbfffedb7afa6c3bdb6fffff003ffffffd24bfffdbfc
  | 2, 15 => 0x12495554001b6b4914024a00000ac0b400000fc00000c01c731c7333649088889264108409fc90fedaffff03feabfb7f213f3ffedafc90ffffb7fc03ffff213fffff9cff9cfdbf27ff33fdbfe73fffb6da8208ffedb73333ffc04236c327f0b7fafff8e3ebebdf78f83cbb
  | 3, 0 => 0x24a0ac00002a80b400000000000000000006c015404804a40c04925ffff00124bfffc0036dec028ffffffffccbfffffff6dbffffffe6184618444000000000009a52936ffffdb6faafffffffffff6def6c000000000001b6d555524924a52c0fffafffafffffffffffffffb7fff
  | 3, 1 => 0xffffffff0036dbfffc003fffed3cfffffbefeefffffffffffffffff6f3cee38cccbfff77776d9bef7bf6fffffffffff6dbfffedb76dee42bffffffffffffffffffffffffffffffffffffffffb7ffbbfffff7bfffffff4925003f915401203fb5bf146db549250000000000002db5ad14
  | 3, 2 => 0xffffffffaafffffffffffffffffc08211c73001248cccc003618c008ffffcb2d88bfff77776dbfffffd4ffffffbdfdbfffff77fdbffffffffbefffffeefffffffffffffffbfef3cef3ceeeffffffffffd2ce72e2db6fffffaafffffffffff6ded2e86db56db55500000000002494a42b
  | 3, 3 => 0x49256db50000000000002db5893c4925ffff001203fea8003fb5893cfffffffffffffffffffffffffffffdb5fffff53f03feabf03fb5bf3fffffffffffe493bbbadb6df7ad3fffffffffffedb7bbbbffe4d6b6ebfffffffff53ffffffff4bfffffffebadffffcc924bfffe493fffe93e
  | 3, 4 => 0x104210422276d8cccc9252084000ffbdfffffdbf6ffffffdbffffffffffffdb5f53f93fc03f03fb5bf3fffffffffffffdbfffffb7fffff3fffffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 112 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 112 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 421 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 421 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 421 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 421 then wireAt i else 0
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
  | 5 => 7
  | 6 => 161
  | 7 => 955
  | 8 => 661
  | 9 => 23
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xee4d44c4e571af75e46c6de7d8e6f985c98c431da6b49dcd7710430b
  | 6, 0 => 0x704e735c6f08ebb16cec1f8c6c47bdcb655227f3647a9fa3634b04fa62f0721962b0377160935df05ce8f05d5c34f45e5b5add875a651c125a17328f5982f63a574b4af056fa49b353b484b451be8ba15099a16e4e51ef034a585c5a49518e46494bde9948f87bad480bb2e0463f49a4452f6f3a4277375f42366144411cbd533fce11763deb169d3ba57d6c3b65de983a0ed9d13448732533911ca53259fcf0313631522c2646882adaf7462ad040de29e57cb725a0957923168cad225ee1f620ee2f5c1f4031bf19a84a201978eaab17cdd2d613cf386b138e6250127b9b9b11748bb90ef422fe0ac8ea0109d6b75e05e58ba505c092c90595471e058875fb
  | 6, 1 => 0xcc01d1bdc5a57b07c4177da0c3d6a785c26950a0c2508d17c069f3a9bcfc7bf1babc5ab8ba3d4ec3b99656fdb9450f5eb8574e4ab639eab0b61414d5b4d727c2af1ceb8baef6d2c9aeb7bae2acacef26ab621330a907e011a7926221a66077cba512f9f5a3c5abe4a31a00a0a0e078009f7473a69db0eaa59cf2fbec9bfd815d9b941e80952e9153941b272593a88e23935463409298b3b990ccb4f08d01cea08cf2538789da048387e03f8c86a28d2685e73d1185a666f68118885f80648c07800fbbee7f501f127f075b797e3efa887dfb50197cf9edf77c1ea29d7bd5033d7b9780c0777f1f1775fc9ee7758841897534b35874e7489873b5fd9272982f1b
  | 6, 2 => 0xfedfe4b4fcb60081fa09cc3df76338caf6962f43f58f1f61f5679377f4edeba8f3beed2ff30912a1f227c094f1b23d04f158b078f09832cbf04d9281ee843f1fead0ebb7ea11ed53e8a60516e86fde28e74e1c97e120f057e0d09429e073acfbdf411d88df042432dbb9dc2dd8a22c28d6e07707d1f9812dcf8faa8eccf2d160ccc098be
  | 7, 0 => 0x110d86001104bc0410e7060f10d7525610d0e741106c9c2c0ffd77280f951dac0eeb83030eda3acc0e3a65150d16d6460d05d0f30cfc52f40c53cede0c51f0e90c5044100bc14fd20b5267ab0ae507220ac65b250a9c659f0a899ff40a439f390a35e04f09ff173d09f56c9e0990f8f60909518d08c5f60d08c52c010894833f0877477e0854b33407cc565d0797afc7074862a9073ebfe6073101d606d02214061fa53005fc727d05ea760e05e1da6e05adbcb6056a173205154b0104f27c6e04c274a2047e33be039d8bc802fb3fde02f3ef2a02bd11b102b50720028e5f840285c8da021931bd01dd62fe01d9bbc601701e9d01452fa901261974002bd691
  | 7, 1 => 0x1f23ed1d1e8d2ca81e7de7211e6a217b1e4bb9171e2ef8a01e2e27a11de2f30b1db97ebd1d5bf2cf1d4dc92b1cf3364a1c71e4881bf5e1041be5404a1bcad3701b688d7e1b37b0251b0c98891ab409c31a8af6b41a4e36e419a3b797193520121931313f191b9f8b18fa9369187aa23a18784c76185335d2184b5e31180bc52117fb15c6179f56e0177f261c174d9cd01749637516ebb48e16d9da4615baf48d157a293415398ceb14e7194f1494f0d2148bcc92146ac20b1443a93313b0aa691360813612f4614a12dfbd1b12ba189012a578e8126ee6ee1250a6cc124f981e1246ca3f12344f22122445001218da5a120d0f3e11bc74d3116af141111164b5
  | 7, 2 => 0x3181e3483154b12130ea050630cc821c30be6335309e59c23061e1e030166e86300dcf042fbed9f72f3605002f2ce4cc2ea2529b2df9b0962db8c1c32d7813492d3c4e342cc6e9a02cb9b1a42c9af34c2c76e7bc2c51623f2bb7946e2b6264c42b00135a2a8e44632a79db8b2a2b1e112a114106290bafe228eb3d4b28e7344628d519c92899f5ac2773b8db27531fb927006b9226bde4b6268b58172648ad602604191425b09a14259602d1255ab8c6252081eb249ed59223ca97f723981680236c03ce233d998e231151c222e324e622377c3f22337945221d024921b89a8620cdd00120ae5540208cecac2014f6c6200418631ff503dc1fe02fab1f83d1e6
  | 7, 3 => 0x40b0f8cf407773e1405f465d401e74e23fea01423f5170263f0d88523f0028873ee490dc3e9ab4e33e9706b43e87bd2c3e0eeced3e06d4c33de04a3d3d79f0be3d3953f53ca53be23c1f8a2c3c0ba7ee3b7246d03b56b80b3a6750383a14a5ed3a12801f39c351b339b58883399419c339319ee8390a1faa38cfb0da38b4604b3829933637ccf382377e35a0376e87fa36fff84636fcb22836f204e136e9b4de36bd191836b8760236761c5d3674f554362166ce35e6beda35d2ac59352a871635179ab53510abc135001e8d34b1ebf233d4889233a0c5fd3347b6d5332632b232d9ddf032b82aad3293c93d327e91ab3278888632607e9c325fc72431ddb2e4
  | 7, 4 => 0x5565e3aa554ac3b755170b4054c5c3a154ac18085476faa353c58bb15346d486525f0f315240eff951bceae651b27c0b51755fe35127d96851132e965075d6a550662d4c4fee32ef4f9b58fd4f794c924f594f494f535e594f3155844ebd87044dab52544d9dd3c94d5727714d00fea84cf7253d4cc975b84cb0d6d94c9b77ea4c574a4d4b96cca04b3c5c0f4b032b994ac5b9a74a77870c4a1cc89e49df1cee49c3ddf9498de1cf4970e2f8496c782f495d7fa148a074f0484fadc8484bb68b47c39e7f470492d146a7880d46250cd245d1dfad45cf858c45c7f056455f45b6455d2da445553f88446036eb43dcc8b443c02be142b7951a421dfd1941c9edef
  | 7, 5 => 0x66ad9f406674f2766670aba765cb6ba365a37ef76599a71c6526cf0a64e4a61b64bc79c564b2fce3646f49c66451957a63e0daa363686534630aa44262ccf2c4624cbc89616029a1612176f46107235260c2b5c860b4ef9f60ad96c6607a60be60633bfc5ffeb8735f57bf115e7c9e3b5e5e75555e240f755dde03f45dd4e3c05d4a518f5d1cc4d15c6f7e7f5c6f06355c34b5515beaa7ec5bd7019d5bd210fe5bce6d9b5bbb63e35b9340275af9d14a5abda2825a42c9925a25d20559b50b98596ccb5f58ad262f5883f030587d3034583bc26957b3b76857b3aed657896fd0577cac46577415c657070c4f56b3e7e0566cd1dc563d0efb5600458e55e5f96d
  | 7, 6 => 0x7b3c6fc47b31f1ee7b2df68d7b22aca07b205a2c7b1569587a6cb7da7a6c2b387a3ecb94796f77757956c48c79166a9a78c5c47777f6ef0277f3687c776d562d7746b30e7713c9a176ff40227696386475b65fd374d774d674d11cd374bf1ee974778480740744aa73dba24373991b2e735509027347d38f7340ec507318b350730835df71bb686171865e39717cb6c070e818fb708c04e070607915705255ab6f58f7c36ed9ebf36e872d706e0f47026e0aa3406d9299316cb6ebe16c1996f76c11d7556b828e3b6b105ed16acca3e36a77f3216a2a681b69ea68f568f996fa68ba7f1368825ff8679e9220678286006777afce6713a69d66dc098066dbb401
  | 7, 7 => 0x89a8159289a4946689926ebf898c180c8985c13e896d434e896c9c9e88cdd0f988ae4774887f3abd880948ff87e64047879cb8be87552523872bef2486f595918698f625868e90528676cf718645f2558624ab3a861c2e0f860495ee85d9911b85af0b43857885dc852758b684e4168c84dd550f842f35f48418d0d183b5fb248395fa12836a64388303b93782649a208259ad8b81ced8ce81a401858174667180cee8fd80b0623380174aec7fcfd85c7f7740317f6643967f570ff07f16c98d7f0181c57ed72b9e7e36f1407e1a41d17e0913087e014e3d7d58310d7d475ee27d0d2faf7ca1df8b7ca1a49a7c7c8b577c716c6f7c5351487c4de4f57c45d2bd
  | 7, 8 => 0x9be8896a9bd756da9b23b4889b0cbe509aff38ec9ae44e4e9a9a9c9d9a3a2cdd9a383f6a9a2a8d2f99e6ba9599a96ef69995b958999572f6993a630598ede31198e9397c98d5e95c98c009e39871d7489791c134973c8cc796d51fb796b6da3896a41741969ecea096673857965f42d895e0fb9795c5ea9c95c3dd10957fab219537d78c93c9d5c8934a56b592f9946e92b9fb5e929de29c9210642891890c5590faa97290e847ba90e33b388f9568fc8f4736618f212ce38f0e14ce8ef38f198ed7b53c8eac1c1c8de5b3888da333cb8d6196138d39a9fd8d32f1478d31ab898cd964bb8c95051f8c0c10e38bef4d348bbbbc3d8b33a4318a9f34e18a6c67b3
  | 7, 9 => 0xaba94887aba17a17ab983b43ab5b74a9ab196b63ab064891aafa63baaae7b580aabb13fbaa5056b2aa1d5a1ca9e4f828a992b8c0a95088d8a91f1655a890d603a84c7657a7d8b92da7a9eb0fa6a991daa67d49c5a6778070a5d11986a5ae07a4a58a00bea56db6dba556f62fa4dddfcfa4d3afe8a4d02f53a4cde5cda4375f37a407a841a3a07408a3115b7ca2d128c4a2c013dda25afe33a2410fa2a21bb82fa1bba7cca144e972a11191f4a0ba5741a0a291f7a02ec599a01d40449fdf00ec9f73db939f3403d49ef5815a9ee8402f9ec525f09ebf4db09e937c8b9e2165459d4cdf899cc20a7c9cbdc6f39cb2a2349cacdeca9c8b4a339c542b6c9bec02c3
  | 7, 10 => 0xbda6d551bd767ab2bd3559e1bbfe3380bbd9aa7dbbb0548ebb5eaf82bb34bab4bace1b3bbab069ccba8cc0ebb9be1247b99e9bd5b94733d5b9113bbdb90aaf0db9012b50b8c6f41fb8980e8cb846c6edb8407714b8154242b7e78a32b777c4cfb7774a5cb6783b91b5e76f9bb57cd63cb5743f2fb55bb435b4c678f3b49846d8b481900fb40e8a33b354df4ab30c7f63b1e2dbb3b071a3a1b03607c1b026f193b01f7f16b01c6565b0040d53afe00e26afc067caafbaf1aeafa095e0af91e392af6a57a8af586127af1bc730ae46bcf3adf88a58adbe34a5ac65e7a8ac523555ac2a84c5ac16f3faac1622fbac013418abfe9dd5abef5dd6abcaee65abb50135
  | 7, 11 => 0xcdd1fc9ccd9d804ecd674ca4cd3d5fe9cc478247cc3dd6abcbc0b069cb774feacb214f4fcb03894ccac52ad5cabd3711ca9bf4d6ca78034cca078586c98c4d42c91f10f5c8f6e72fc8e03e5ec763f3e1c639282cc61f94d5c5ee5549c5c38ed1c56630fac53386e3c50741ccc49aaf2bc45e17b7c427aa15c3e0e389c3b3f804c33fde0ec2f8a71bc28efe32c271d4bcc244f79fc21e179cc1ef4465c19e8ce4c1816788c17153efc1609695c11c134cc07bc497c047c27ec03e47a5c03691f8bfee87bcbfc356fabfb5d86fbf96f89dbf8b3a2cbf793978bf198673bf0f29e3be86551cbe786b37be65871dbe5ac951be31eb63be0edd4dbdb613c2bdaed146
  | 7, 12 => 0xdd777b33dd3d3700dd1950dedc9f5b07dc61a627dc16dd87dbebb762db6325dcdb2d4183db2c0f0edb126aabdb0e39a9dae8fa02dad3b4f7dabef2eedabe21efda49790bda05f54ed9c529f5d9245769d8fdc39bd8f9e9eed8c55910d823e535d7f887ccd7ef4a94d7c9d0fdd7b78622d79fc674d7547389d72631afd71d3c72d6699a20d654ba97d61f72c4d5d2f3f6d5b7f70fd58069dad55aab20d53e2f9dd52ac7ead4e71ac7d4d97a80d44bf036d40d082cd3e17c61d39c51fed37baedcd34f0269d349a2bdd33c15ccd29feb48d202a09cd1a91410d126340dd10f5981cf8fac33cefdb9a1ced6c48dceaf8706ce98c8f3ce91621dce4da72fce30afc8
  | 7, 13 => 0xf0b3f493f05a6807f05528faefb97255ef7bc3b0ef5f6388ef485ecbef23c38bef04a3ddeeefc172eee682d4ee897115ee5c41c7ee573222ee4b3756ed853575ed7f06a7ed2e5410ed10be9eecfba301ecda214aec649995ec5cc121ec4ed445ec1a55b1ec0c0acfebbf6fd7eb7388ebeb5b6847eaf3ab7deadc8117eab87239ea5ac554e9d2a346e9a35f3de8d49d57e8a59ddce86fde28e7d97a98e668c321e6663b98e5eb0704e5cf861ae4d89e58e4d7559fe403b329e3e840e8e3b16424e2a40986e2269ec9e1ed1569e1510ed0e123dac1e10ba643e08e32fbe022a7e6df9f142bdf5e8ecfdf4694d9dee297f6debad3e1de8d753ade5dd1ffdd9a92e1
  | 7, 14 => 0xffd52eb8ff49b02fff206256ff17005dfed634b2fed01455fe189a75fdf433aefd9364acfd3f6a72fd0dbf9cfce43c25fcd6132afcb73987fc8ae343fc79fb90fc792c06fbb3eaeffb8547f4fb7b65c8fb1f8184fa0eb0fff9e394d8f9c94e43f9b23920f9a47232f9973a36f9494da8f92eead1f8af847af85763bff7f195c1f7f01294f7c53387f7c4f1aef7bd783cf78595cbf76c416df70c3badf6fc1b32f689f0a4f6606554f5a8419df55daa45f4c404daf4c34a57f498790ff4959a9af4694b06f4119e02f3e928d1f38c6b17f38b7a51f3643e79f30616abf2c866d9f264f621f20accbaf0f93e04
  | 8, 0 => 0x1afe2ed51aea0a4d1a8a871e1a3c9bce1a017ca419056fde17beeb92179e92531795e897165c071915ecdf7b143b447a137f559c13741cbf13451f5412afea6012034bf411aa665d1134d98b11337061100ddd37100673930fd78a7a0f5b4b4d0f3fa5900ea43b7c0e0815b50dd52f760dc84fe20d3268a60c61d3620c5d09e50c0d30c80bfe0a830b1aff3a0b15f2c70a39349c09362f25090539cd089092cb07db97c8078c2302076dbcc5072f7f9a06a7e25c068a02260650719205dedabf052a6dd704d9263804c0635403b7b6530373a7290335e21d029f3d0302364b0c0207384501b3d98b01203cb5011ae94c00e490f200e34df100ddf2a300274461
  | 8, 1 => 0x378e462f375cae6736b8da2f36a4a3bc3674907336703f8936650291360b263135d77e8e35758c3a34f24128346eef693415ef49340a2dc332f7a62631f62cad316461b030bd70413061e1e02ecb0af82e8161812e4d59812de250752dbc729b2d9c2f0a2cb507312c75d4d22c07c3d52b6edaf12b61d0852a4383fa29cf964b298a64c92946da2728e371b928d33cda281f5435278bc2742770017725050bbd248ae717242898c82406283b23d66c01237cdf7522628db6224ab55921d1e5fa217a73ff213adaef20e98c7920d53b2f209f67772073dbac1f714bb31f6c42e51e1f0c7f1dedaf2f1d6cc1251cf51ab41c8ec7671c4f9d401c4397801b7a5e6c
  | 8, 2 => 0x52c743405288adbf528778155259d3f65214412e51e8ca485169f3c250f2b44d50a5f51e4f47666b4ea4dd984e8b04ec4d654bd94d60ad1d4d4d1ae64d1f0d0a4c976bcf4c197ce34b9d19a84b8bd0864b53c2cf4a225d604999d4f84979bcf248729a87485d335648262bfc479eb2bf479b573f4729fcca4719203d46710d2045f21165455186bb4518904744fac76444bce07c44a1f912446de8f64464ac9d43007ac44210a9cf416b83fa4157e95440fbaa5140c7e707404f1c0b4004bb263ff68f7c3ef803273e95daab3e8e344a3db6d5af3d64d1663d4653de3d421e443d4090303cecc7523c82caf53b772aa23ad1ad2e3ac240543a4ff25938e13390
  | 8, 3 => 0x692997356905f1de687be4eb686b79bd67fd978d67faecc9679d2e7c67226952668492776673a3f365ac0cb865a07173658d4dec650d018564fe0ced64ea79b163e72fb763e0daa36341849a632cf89862e4a82462e1516562c0d36d623d59bb61f6fab761c4ca0961acaf4061aab76f619d587e616e6cfb611f4c9560e2837260de9ed760800df66068b1075ffebdc45faa0f485f0070025e76f40d5dfdfb1f5d9313835d2960755d17cb925cd9d4965c09abb45b642e405ad63cb15abc8ed05a3189ca586cdc5d5843cc1457d4acff57897d1857273c3756f6dacc56bc14ea5628883b55eec6f454faa4b654e7127f54e22ead53ad0ab153064a7252d9dbb3
  | 8, 4 => 0x81825f168166b81280f8674380761e008059a2527fd0a08c7fb76cb07f4e6f717e439ce07df89e587cd1c3137cc55b347c5139427ba151157b34b1e67a915ed17a73dcc57a4a86af796de2c779478440789c2ad678684b4e76f5200b76ccd572769239d87656ba3b7646b1b3762e800a761042237583527675799391756a51b3748f851c7432ac4a73f5bfea73c806ee739aba4d737e3fee7349f806716e180b703826c0701382ee6ffb47d66ffad12e6fe334a96fdeeb236f7703606ecbe70b6ddf9bf86dc9ac696c53776b6c3fb0cc6c2af9786c0355d96be59fe46bdfc9916aef6af06aad1ab56a971b296a49ed7c6a1f299669df90866990f250698745fb
  | 8, 5 => 0x9953801d9856c76d9838f144980b978697ac1cb9973ed5bb971d106396d0746a96bfd52d96207c3895cf9faa95a5e40295244d069510fdda9462b9ff94354ce0936e5d7d92b76c1d926d21cf924c0e4492271bc391d4f78c90e558af906cc8fd9052b663904481bd8fd5b8278f7b7f1a8f0d1f5a8e6174548d9263128d8d8c8c8d1ef3018cf9d90f8ca08ee28bf9ac1f8bf8ef468bd5dd3d8af523a28af104c38a31c075890870db88d988be87d44ae6878bfb7786ca8c49869920c38679d8ee863e8dca8552cf1785096e7584c7ef06848e733984833e2e845f52cd84515c6283a2a3aa838f1173834f78638335bccb8326c83f82bdd06b82912c538245fc6c
  | 8, 6 => 0xb1c7f7b8b1c03c6db1b9b89cb1b07a29b1835a13b12b8a76b0def860b0ba412eb08cb4d5b02a5e0aaf1e1cf4aedf1bd4aec60e88aec42586ae42d19aad8f2f48ad2b887fad236b49ac905a35ac857047ac0707d9aba80171aaab0016aa8f5ebaaa57ed2ba9dcb0daa8f285a3a87d0737a8249728a7b45779a787170ba7451c10a6c36e48a4df4548a4bc5e18a44f8f04a3bc95ada34e479da2856c09a1f93924a12d1aaea0996627a0879d3aa02f27be9f665d639e7fde839e6b37349e2ebeaa9db428559d99e6009d7dd3be9d74f3089d4346a79c2db8489b53d3019b2729919af4a6149a24df7599f3538199e605dd99a889eb999769e49980045f99563c29
  | 8, 7 => 0xcb9ed109cb61fcc4cb4cccc0cb078035cad798a1cacc134fcaada87dca6f605dc9a9074bc93813c2c88e04d1c7b2b977c78ef939c74fc98cc712a95cc6ff1725c6961c3bc665ab70c4d96a24c467ff31c3c94e1ec3b2d527c35c2706c31a71ffc2838668c2054b3fc1905420c05ae385bf932072bf203be4bf043721beaa9bedbe46a967bd29a123bcfc50b1bca76cc7bc493651bc358b80bc1bf5eebbfe3380bbe65413bba1d803bafd5248ba9d028bba6412eaba5dd02cb9b6b765b8c5c946b7687b7fb7304f88b6d8d75bb6c6f64cb6b9fdb8b6b87180b68da774b5f3d32ab521d7e2b4005fd8b3a73663b38388a0b30751c1b3030af2b288bb04b270e6df
  | 8, 8 => 0xe04b7191dffc3c88dfdc66f4df995cf2df3041e7def13f23de2301cdddcd5c28dd4e61d9dd2676c2dd076f96dcdb46dbdcae7700dc730046dbcd82d2dba8f6f6db22e5a3daaf06cdda67937eda40aaa2da3e4308d9d7a6ccd9d02d79d9ce1a0cd980a4dad8a178c2d8a058a1d7a55292d76b586dd744e4e4d6d9413cd6cc961cd56e1b5dd56ac50dd544fd3ed53e2f9dd513ef94d4555e61d3dcceafd3c2bc15d3360f72d2f20251d2ef3c3dd2e7ae7fd2cc32a8d220727dd18f0176d1300d07d0cad57cd0a58c92d0a04b2cd08ef8b3cfd519a2cf539ec1cf3c511ccee4c0d7ce88a557ce21b05acdfdc547ccf7257bccaea0ebcc498e70cbf8a2e1cbeb459b
  | 8, 9 => 0xf7e6f7f4f6775773f5fca222f5e2e823f589f083f4ea3e47f4e5aef1f4d53b27f4ae1d67f39a63bcf2d76f2bf2d2750bf28e22a6f27bd459f1714c2bf1585dc2f1551f9cf11ca230f110d2ecf0cb414af0c94cbff08bbb4af023cf4bef602a22ef56e089ef463ff4ef20aaeeee48f08aee43f5cfed4cb68cece089b5ecdca221ec628b55ec49cb77ebba85faeb9a0147eb94363ceb693e5bea6b2033ea52f08fe9c11186e9b49d18e945017fe92179cde905cf20e7919837e7484ecae71ca81ee6ede709e6c9add1e6b6c017e682d354e65117a9e605e7c2e5b9d19ce57b7d34e548998ee48b24f7e42de242e2699555e19a597ce18cd7c5e1693461e11b01c6
  | 8, 10 => 0xffa59132ff4ee851ff42f187ff11ddb5feb4916afe2600bafdae81a5fcfd74c7fc519ce6fbd7cab9fb8c9ad2fb7f6cb6fb443382fad91c3efa8ae9a3fa7fc083fa46cffdfa3b72c5f9f4cbb4f891dd94f8213c27
  | 9, 0 => 0xfbb07c3ff98822dee2409462ddcd7784cd087d4bc56e85b2be137c31b398956eb2f317faac905a35aa1797799222e77085e9baae6992b6f763e0daa3475dbbe84328eb013f2081f1343d60ba2efa42272eaf124025b09a14227957f7
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x20084200700c863105403000000004010100000100c82028018c3210540300000000401010000000040101
  | 6, 0 => 0x10c104000004510520300000210802000000e6010530300000000c81020001a320c0303000000000000100000000c8102000000010c104001cc655053030001e320c030300000000c8102000c8018c03030000000000001000c8600d5303000c8654c03030000000000000000c0620c1303000000000000100016320c030300000000c8102000c8600c930300080360813030018005905303000c86310530300000000c8102000000010c104000000000000500000610c8203000c8360153030000000000001000c8654c0303
  | 6, 1 => 0x100105320c0303000dc265003030000000040101000000010c104000002108020000000000c81020001a320c0303000c0620c1303000000000000000016320c0303000000000000000000000c810200000000c810200180049053030001e320c03030018003905303001806050530300000000c8102000c8600d530300055320c030300012320c03030001e320c030300000000401010000000084100000c8654c0303001cc655053030019c055053030019c05505303000c8600c9303000803608130300000000c8102
  | 6, 2 => 0xdc26500303000c8600d530300000000c8102000c836015303001c0354c8303000c8360153030019c05505303000000004010100000000c810200012320c0303001d56010530300000000c8102000c8600c930300080360813030000060105203000c0054c8303000c8460d53030019c0550530300000210802000000000000001001c5320c030300012320c030300115320c0303001c01640a3030000000040101000000010c104001800490530300000000000050001e60105303001d84141530300000000c81020000000040101
  | 6, 3 => 0x105320c0303000000004010100000000c810200000000c81020000000000000000c83601530300012320c030300012320c030300055320c0303001c06550530300105320c0303000c0314c83030019c055053030000000000001000c860105303000000010c104000000010c10400095300c8303000c8460d530300000000c0100001c06150c303000000004010100000000000000001a320c030300000000c8102001d560105303000002108020000000000c8102001c06310530300105320c03030001e320c0303000c8018c0303
  | 6, 4 => 0x180029053030018065105303000000000000000016601053030018c32105303000002108020000000000121000001e320c030300000000c8102000c8460d5303000d5320c030300085300c8303000c0620c13030011c354c830300000000c010000016320c0303000000010c104001c865505303000006101620300000000c810200105320c03030000a6010530300000300c820300000000c8102000dc265003030000021080200001d5320c0303000c8654c0303000c860105303000002108020000195320c0303001c865505303
  | 6, 5 => 0xc8102
  | 7, 0 => 0x64d420300000300122030000065402203000006150c203000000000000200000300c820300000000000020000026415203000000540a203000006001620300000000000040000032015203000000000000300000320c02030000000000001000000000000200000000061000000060508203000000000000300000654c02030000005815203000000000000500000028122030000000000002000000000000300000300c82030000000000004000004540a20300000000000040000000000004000003000a2030000000000002
  | 7, 1 => 0x380220300000300c820300000000801000000036081203000000000000500000354c8203000000001610300000028122030000006905203000000000000500000000000050000000000002000000090520300000320c02030000000000000000000180e203000000640e20300000600d520300000018022030000000000003000000000000300000154c020300000059052030000032041203000000180e203000000000000500000254c820300000425082030000046415203000001550520300000000000000000000000002
  | 7, 2 => 0x48c8203000000591520300000000000030000061508203000000000000400000058c0203000000000000300000154c8203000000685520300000210802000000065402203000003210520300000000c0100000000000610000000314c82030000000000004000000181520300000320c020300000000000040000000000002000000000000400000000021000000001815203000000000000500000354c82030000000000002000000000000000000650122030000003802203000000000000500000355052030000021505203
  | 7, 3 => 0x40000000000004000000000000300000000000040000000895203000006310920300000068152030000016015203000006210d2030000000000000000000000000200000068c02030000000000004000000000a100000000541620300000000000050000032012203000000540a2030000060105203000000640e2030000000000005000000000000400000008c8203000000000000100000000000000000003815203000000000000000000058122030000000000005000000000000500000038c02030000003815203
  | 7, 4 => 0x610000000008c5203000000380a203000000000000200000321052030000040500203000000000000100000000c81020000045115203000000000000300000610d52030000005812203000000001110000000620c520300000000c81020000000000002000004140a2030000016514203000000000a10000000000000030000016015203000002640e20300000000c8103000000180a20300000000000020000045115203000000000000000000000121000000000000004000006550520300000360552030000000000004
  | 7, 5 => 0x40000063505203000001540e20300000000000030000003812203000000540a203000001601220300000000000030000000000001000000081220300000350d5203000002048020300000038122030000065505203000000000000200000601052030000000000003000000010c10400000000000020000000000001000000008010000000048022030000000000002000000000000500000000000000000000084100000000000000500000000401010000015402203000003010520300000009052030000001812203
  | 7, 6 => 0x160122030000005412203000000181620300000210802000000000000002000003001220300000601052030000000000002000000541220300000000841000000006905203000000000000400000454c020300000300c82030000000000001000000000000400000000000020000016500203000001040a203000002540a203000000000000500000654c82030000000000002000006050820300000000c8102000003600a20300000304c020300000000000020000000000004000000000000300000324c82030000000000001
  | 7, 7 => 0x60016203000001540a2030000000011100000000000000400000600c920300000029052030000000000001000003140a20300000000021000000000012100000000008010000000000000030000036514203000000000000300000000000010000000000002000000580e20300000651052030000032105203000000000000000000000c8103000000090520300000054c0203000001541520300000460d52030000000000000000000000000200000000000040000005905203000000008010000000320c02030000000000005
  | 7, 8 => 0x214c820300000620c12030000065402203000001640a2030000005841203000000589520300000000000020000065505203000001640e203000000000000400000000c8102000006001620300000601052030000000000001000002108020000000008c82030000003815203000000000000100000000000050000002812203000000000000400000058c82030000000000004000002640e20300000000000040000000000004000000080a20300000300122030000000000003000000480a20300000000000020000000000002
  | 7, 9 => 0x405002030000000006100000000590520300000058c52030000045115203000000000000400000320c020300000620c520300000000401010000000000002000004140a203000000000000300000000000000000026514203000000010c104000000090520300000000841000000000000002000001541220300000000000030000003905203000000000000400000600d520300000068c82030000036015203000003600220300000600d520300000425082030000016012203000000000000400000354c82030000036015203
  | 7, 10 => 0x3812203000000008010000000620c520300000039152030000000000005000000581220300000000000030000000084100000000000000400000038c02030000000000000000000181520300000615082030000000000002000000580220300000000000020000000000000000003210c2030000005505203000000481620300000000c8102000000000000500000414c020300000000c01000000005414203000000550520300000600c520300000019152030000005414203000001541620300000018c0203000000000e100
  | 7, 11 => 0x16514203000000541220300000000000040000000000004000002640e20300000454152030000000000005000000000a10000000000021000000000000002000000181220300000320c020300000000000030000006514203000000000000100000000000020000000000004000003600a203000000001610300000354022030000000000004000000540e2030000021402203000006010520300000068c020300000000c8102000000000a10000000601052030000000000002000000640e20300000350d52030000020480203
  | 7, 12 => 0x80a2030000000000004000000000000000000000000020000060105203000000580a2030000000000005000001550520300000600162030000000000004000000000000300000000111000000004905203000000000000100000365142030000000000005000000000000000000064942030000000012100000000000000500000000000030000003812203000000000000200000254c020300000460d520300000000111000000000000000000000590520300000320c0203000001650020300000029052030000000000003
  | 7, 13 => 0x200000000c810200000000000020000000006100000000491520300000000000000000030012203000002108020000000620c1203000000000000400000300c82030000000000004000000000000400000000d010400000320c0203000003540a2030000000000004000002140a20300000048c0203000006050820300000000000040000000000004000000000000400000154c020300000058c8203000002640e20300000000000040000030105203000000541220300000314c02030000000000002000000000a100
  | 7, 14 => 0xe100000000000a1000000000000004000000000000500000000000050000000000005000000000000400000320c020300000320c0203000004350c2030000000000001000002651420300000000000010000005412203000000000000500000000000030000000000003000000000000200000000000000000000000002000000000e1000000003905203000000008410000000620d5203000000000000500000000c81020000005905203000000000000300000265002030000036015203000000180e2030000036002203
  | 7, 15 => 0x2000006210520300000000801000000001895203000000000000300000601092030000000000002000000580220300000000000000000016012203000000000000400000000000010000060016203000003210c203000004141520300000654c020300000000000050000000006100000000000000500000000000040000005414203000000000000400000414c020300000068c820300000600c52030000001815203000000000000500000018c82030000000000005000000001210300000000000030000000000003
  | 7, 16 => 0x4000003201520300000320c020300000320c02030000032015203000000000000400000065142030000000040101000000000e100000000001210000000654c0203000000384120300000038952030000000000001000003000a203000000000000400000600c5203000000000000200000000000040000000000005000000000000200000601052030000035416203000006010d20300000058852030000000011100000001649420300000320c020300000008c8203000000381520300000038c82030000000000002
  | 7, 17 => 0x455052030000030105203000001540e203000000181220300000320c020300000000000040000000000002000000640e203000000649420300000039052030000000000005000006050520300000038c520300000018022030000000000004000002605520300000405002030000005441203000000549520300000048062030000000000003000000000000500000620c520300000000841000000000000000000000000000400000064d4203000006250520300000000000020000000000005000006150c203
  | 7, 18 => 0x1000000000000200000055052030000000000001000003141520300000000000040000000000002000000000e1000000000000004000002048020300000038022030000003812203000000000000500000354c82030000005505203000000000000200000350d5203000000580a203000000380220300000000000020000000000002000003608120300000000000020000000000002000000480e20300000000000050000000000005000000490520300000601052030000000000005000000001210000000000c8102
  | 7, 19 => 0x320c0203000006210d20300000154c820300000214c020300000265002030000006815203000000000210000000320c0203000001601520300000460d52030000025095203000000541220300000049052030000032012203000006010520300000000000020000000000003000001651420300000000c8102000006010520300000000c81020000004815203000000000000200000000000050000062105203000000000000200000068c8203000000000000400000058c0203000003600a20300000000000010000015415203
  | 7, 20 => 0x68c82030000061508203000000000000400000000000040000000084100000000000000200000000000010000036514203000000000000300000320c02030000000000005000000000a10000000000801000000000000000000000180a20300000631052030000000080100000004350c20300000000000050000010412203000002541220300000000000000000000000004000000390520300000460d5203000006310920300000068152030000000000003000000000000300000620d5203000001601520300000354c0203
  | 7, 21 => 0x812203000000540a20300000000000030000000012103000006010d2030000000011100000000000000400000000000040000000000005000000000000200000000c81020000015412203000006150c20300000038c8203000006540e203000000001110000000000c01000000000000005000000490520300000314122030000000000001000006010920300000058c8203000000080a203000002640e203000000080a20300000000000000000041415203000000010c104000000380a20300000000000040000000000002
  | 7, 22 => 0x265142030000016500203000006010520300000320152030000000000005000001640a20300000000061000000000040101000000000000200000039052030000000006100000000000000300000304c020300000324c820300000000000040000000000002000001540220300000360152030000036002203000000000000400000654c02030000000084100000000000e1000000016012203000000540a2030000000000002000000010c10400000000000050000000000002000006540a203000003000a20300000620c1203
  | 7, 23 => 0x600c920300000038022030000036081203000000581220300000018d5203000000580220300000000000020000063105203000000580e2030000004905203000003210c203000000000000000000055052030000000114103000003210520300000320c020300000600c52030000000000002000000640e20300000320c020300000000021000000000000005000002504120000000164d42030000001816203000000001610300000064d420300000000000040000006905203000006150c20300000000000040000000105103
  | 7, 24 => 0x320c0203000001540a2030000000000003000000010c104000000000a100000000651420300000000000050000000000000000000000000100000000841000000000000000000000581520300000028122030000000000004000000000000500000058c0203000000000000400000000000000000005815203000000000000200000038d5203000002140e2030000000000000000001640e2030000000011100000001050520300000354c820300000255052030000000000005000000000e10000000000000040000036415203
  | 7, 25 => 0x4000000000000400000600d5203000000000610000000654c02030000000000004000000000000400000054c820300000354152030000000000000000000000000200000320c02030000042508203000002141520300000631092030000006815203000006210d203000000008410000000000121000000065402203000003150520300000614c82030000025095203000000010c10400000320122030000000000004000000000000200000000000030000025095203000006001620300000000121000000032115203
  | 7, 26 => 0x4000000581220300000038c02030000000000000000006150820300000000000000000000000005000000000000400000000000020000000000001000000000000000000320122030000061095203000000380a20300000018c020300000000c8102000000580a2030000000000001000000000000100000000c8102000000000a10000000000000040000000000004000000490520300000000000020000000000003000000000000000000000111000000000000002000000001210300000009052030000006494203
  | 7, 27 => 0x35412203000002141220300000210802000000000815203000000000000100000620d5203000000000000000000304c0203000000000000400000324c8203000000000000000000265002030000000002100000000000000400000068c020300000620d52030000000000001000000540a2030000000000004000000000000400000000000000000060105203000000000000200000008122030000015416203000000640e20300000018c0203000000091520300000000000020000000084100000000010c1040000000000003
  | 7, 28 => 0x8122030000032105203000000000000400000068c8203000001640e203000000010c104000000001610300000000c81020000000000005000001640a203000000000000000000018c8203000000010c1040000000000000000000008010000000164152030000002905203000000010c10400000000000040000016514203000000000e1000000000000002000000000210000000320c0203000002640e20300000160152030000006905203000004350c203000000001210000000000121000000000000005
  | 7, 29 => 0xe100000006010d2030000000000005000000000000300000000000000000060105203000000008410000000000000040000000000002000000000e1000000000000002000000000000400000320c020300000038c8203000002008420000000600c920300000000000050000000000000000006010920300000000000000000000000002000000008410000000320c0203000000580e2030000000000000000000010c1040000000000004
  | 8, 0 => 0x3000000001210300000000c810300000000000040000000002103000000000000400000000000040000000000003000000000000000000000801030000000000004000000000a10300000000c8103000000000a103000000005510300000000000000000000105103000000000000300000000000000000000000000000000000000200000000000050000000002103000000000000300000000121030000000000000000000000000400000000121030000000000002000000000000200000000000010000000006100
  | 8, 1 => 0x21030000000000002000000000000500000000021030000000000002000000000a103000000000a1000000000000005000000000000300000000000000000000012100000000000e100000000000000100000000161030000000105103000000010c10300000000c9103000000000a1030000000016103000000000000300000000000000000000012103000000010110300000000c5103000000000000300000000161030000000000000000000000000300000000c010300000000c010300000000000010000000085103
  | 8, 2 => 0x20000000000000000000011510300000000d4103000000000000200000000000000000000016103000000009510300000000c8103000000000000500000000000010000000000003000000000000300000000c81030000000015103000000010510300000000c0103000000001510300000000111000000000000005000000000a103000000011410300000000021030000000000004000000004110300000000000000000000000005000000001610300000001051030000000016103000000000000000000000c1103
  | 8, 3 => 0x30000000000002000000000210300000000000020000000000002000000000e10000000000161030000000012100000000000a103000000000000200000000000000000000080100000000000e1030000000000005000000000000000000000c0103000000000a10300000001051030000000000000000000001610300000000d410300000000021030000000000005000000000000200000000551030000000105103000000008110300000000c8103000000000000500000000000050000000015103000000010c103
  | 8, 4 => 0xc01030000000000000000000000000300000000000000000000000002000000000e10300000000000020000000000005000000000000000000001091030000000105103000000010c10300000000061030000000000002000000000a10000000000000040000000000000000000000000200000000000000000000000005000000010d10300000001001030000000000003000000000a10300000000151030000000000003000000000000000000000c010300000000c0103000000008110300000000000040000000002103
  | 8, 5 => 0x121030000000006103000000009510300000000000040000000016103000000000e103000000000000000000000151030000000000002000000000a103000000000000100000000c81030000000000004000000000000400000000c0103000000000a103000000000a100000000004110300000000161030000000000001000000008410000000000c11030000000002103000000001110000000000000040000000000005000000000000500000000121030000000000005000000001610300000000061030000000000003
  | 8, 6 => 0x10d103000000000000200000000c810300000000000040000000002100000000000e10000000000551030000000000005000000000000200000000d410300000000c81030000000000004000000000610300000000061030000000000004000000000a10000000000d51030000000002103000000000e10300000000c8103000000008410000000000000000000000000000000000000000500000000000040000000000002000000010810300000000c010300000000c810300000000951030000000000002000000000a103
  | 8, 7 => 0x4000000000000400000000000020000000000000000000000000000000000c8103000000000000000000000000040000000006103000000000000200000000c0103000000000000000000000801030000000016103000000000000200000000c0103000000001110000000000000030000000000000000000001410300000000161030000000002103000000000000200000000c81030000000000004000000000e1030000000000002000000008510300000000000040000000015103000000000e1030000000000002
  | 8, 8 => 0x2000000000000000000000000030000000000000000000000e1030000000105103000000000e103000000000210300000000841000000000105103000000000000400000000000020000000000000000000000000200000000000040000000000004000000000610300000000000000000000115103000000000e103000000000210300000000c810300000000000000000000002100000000001510300000000c51030000000000000000000001510300000000c0103000000001510300000001141030000000000000
  | 8, 9 => 0x9410300000000c0103000000000e10300000000121030000000002103000000001210300000000000000000000000004000000005510300000000000020000000000005000000001510300000000021030000000000001000000000e1030000000016103000000000000000000000c9103000000000e100000000000a103000000001610300000000000040000000012103000000000000000000000000030000000000005000000001210300000000000020000000006100000000000000200000000061030000000015103
  | 8, 10 => 0x55103000000000a1030000000000004000000000e10300000001051030000000012100000000000000200000000121030000000000005000000000000000000000d5103000000000a1030000000000003000000000210300000000d51030000000109103000000000610300000000000020000000000000000000010c1030000000002100000000000000100000000151030000000000002000000010810300000000c01030000000015103000000000000500000000121030000000000003000000000a1030000000006100
  | 8, 11 => 0x50000000016103000000011410300000000121000000000105103000000000000500000000951030000000000002000000000a103000000000000500000000000030000000000003000000001510300000000c0103000000001510300000000801030000000094103000000000a103000000008410000000000121030000000000005000000001410300000000c8103000000000e10300000000851030000000016103000000000000400000000000000000000016103000000000000200000000c11030000000101103
  | 8, 12 => 0x2100000000000000400000000000000000000000004000000000e103000000008410000000000000050000000006103000000010510300000000d410300000001051030000000000001000000000000000000000000050000000000000000000000000400000000000020000000016103000000000e100000000000000400000000c510300000000000030000000000002000000000000500000000061000000000000000000000009510300000000121030000000000000000000001510300000000000010000000000005
  | 8, 13 => 0x400000000000020000000000005000000000000000000000000040000000000000000000001510300000000121000000000000004000000009410300000000121030000000100103000000000000200000000c8103000000000000300000000c0103000000000000200000000000020000000006103000000001610300000000411030000000105103000000001210300000000000040000000080100000000000e10300000000c910300000000161030000000002103000000000e10300000000000000000000000004
  | 8, 14 => 0x10000000006100000000000000400000000000040000000000000000000010110300000000c010300000000121030000000000001000000000a1030000000084100000000010510300000000000000000000081103000000001210300000000000020000000000004000000000000000000000c01030000000000004000000000e10300000000000000000000080100000000000000000000001091030000000000005000000000000400000001051030000000015103000000010510300000000000030000000000004
  | 8, 15 => 0x10d1030000000105103000000010010300000000c010300000000000030000000000005000000000000500000000d5103000000000000400000000000050000000012103000000000000300000000000000000000000004000000010810300000000c010300000000000020000000012103000000010510300000000000040000000000000000000000000400000000c1103000000000210300000000000020000000000005000000000000500000000000010000000000003000000000000200000000000000000000000002
  | 8, 16 => 0x1210300000000841000000000014103000000000000000000000c510300000000c8103000000000e1030000000085103000000000000000000000c81030000000012100000000000000500000000000030000000000004000000008510300000000000050000000000001000000000a10000000000000000000000055103000000010510300000000000020000000080100000000001210300000000000040000000006103000000000000400000000c0103000000000000000000000d5103000000000000300000000c5103
  | 8, 17 => 0x200000000161030000000000004000000000000500000001081030000000000002000000000000400000000000020000000000003000000000e1030000000015103000000000a100000000000610300000000c810300000000c81030000000114103000000000a1030000000041103000000000000400000000000000000000000000000000004110300000000111000000000000002000000000a1030000000000002000000000610000000000801030000000006103000000010510300000000021000000000002103
  | 8, 18 => 0xc910300000000000040000000105103000000000610300000000151030000000000003000000000000200000000000020000000002100000000000000500000001051030000000000005000000008110300000000061030000000002103000000010510300000000c81030000000000004000000000000400000000000030000000015103000000001110000000000061000000000000004000000000000500000000000000000000000001000000000e1030000000015103000000004110000000000000030000000000003
  | 8, 19 => 0x121030000000015103000000000000000000000c8103000000000a100000000000e1030000000115103000000000000200000000000000000000094103000000000000400000000c01030000000012103000000000000200000000801000000000000004000000000e1030000000000003000000000000200000000000000000000002103000000000000200000000021030000000014103000000000e1000000000016103000000000000300000000c81030000000000005000000000e10300000000551030000000000002
  | 8, 20 => 0x1011030000000000003000000000a103000000000a10300000000111000000000000003000000000a103000000011510300000000111000000000012103000000000e10000000000121000000000002103000000000000300000000000030000000015103000000010d1030000000115103000000010010300000001091030000000000004
  | 9, 0 => 0x30000000000003000000000000300000000000030000000000003000000000000300000000000030000000000003000000000000300000000000000000000000003000000000000000000000000030000000000000000000000000300000000000000000000000003000000000000300000000000030000000000003000000000000000000000000030000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_121 roots_121 7 s ws hint
  | 1 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 2 => checkCutEntry dom_126 roots_126 7 s ws hint
  | 3 => checkCutEntry dom_125 roots_125 9 s ws hint
  | 4 => checkCutEntry dom_95 roots_95 7 s ws hint
  | 5 => checkCutEntry dom_61 roots_61 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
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
private theorem z6 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 z6_240))))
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
private theorem z7_1024 : ∀ i, 1024 ≤ i → i < 1039 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 1024 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1039 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 z7_240)))) (range_split (range_split (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304)) (range_split (range_split z7_320 z7_336) (range_split z7_352 z7_368))) (range_split (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432)) (range_split (range_split z7_448 z7_464) (range_split z7_480 z7_496))))) (range_split (range_split (range_split (range_split (range_split z7_512 z7_528) (range_split z7_544 z7_560)) (range_split (range_split z7_576 z7_592) (range_split z7_608 z7_624))) (range_split (range_split (range_split z7_640 z7_656) (range_split z7_672 z7_688)) (range_split (range_split z7_704 z7_720) (range_split z7_736 z7_752)))) (range_split (range_split (range_split (range_split z7_768 z7_784) (range_split z7_800 z7_816)) (range_split (range_split z7_832 z7_848) (range_split z7_864 z7_880))) (range_split (range_split (range_split z7_896 z7_912) (range_split z7_928 z7_944)) (range_split (range_split z7_960 z7_976) (range_split z7_992 (range_split z7_1008 z7_1024)))))))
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
private theorem z8_592 : ∀ i, 592 ≤ i → i < 600 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 8 592 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 600 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 (range_split z8_112 z8_128)))) (range_split (range_split (range_split z8_144 z8_160) (range_split z8_176 (range_split z8_192 z8_208))) (range_split (range_split z8_224 z8_240) (range_split z8_256 (range_split z8_272 z8_288))))) (range_split (range_split (range_split (range_split z8_304 z8_320) (range_split z8_336 z8_352)) (range_split (range_split z8_368 z8_384) (range_split z8_400 (range_split z8_416 z8_432)))) (range_split (range_split (range_split z8_448 z8_464) (range_split z8_480 (range_split z8_496 z8_512))) (range_split (range_split z8_528 z8_544) (range_split z8_560 (range_split z8_576 z8_592))))))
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

def target (x : Fin 7 → Bool) : Bool := (340282366920862002465481381517098745856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [3, 10]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [5, 12]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [11, 14]⟩, ⟨.and, [4, 15]⟩, ⟨.or, [9, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_100371__k11_aux

theorem PEqualNP.Outside.V_meta_100371__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920862002465481381517098745856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920862002465481381517098745856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_100371__k11_aux.upper, PEqualNP.Outside.V_meta_100371__k11_aux.lower⟩
