import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_100704__k11_aux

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

def dom_87 : Nat := 0xff00ff0000000000ff00ff
def goal_87 : Nat := 0xf8f8c0c0f8f8c0c00000000000000000f8f8c0c0f8f8c0c00000000000000000
def roots_87 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfffffffffff00000ff00000000000000fffffffffff00000ff00000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xfff8c0c0fff8c0c00000000000000000fff8c0c0fff8c0c00000000000000000
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xfffffffff8f8c0c00000000000000000fffffffff8f8c0c00000000000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffffffff880000ff00000000000000ffffffffff880000ff00000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffffffff0c0c0ff00000000000000fffffffffff0c0c0ff00000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffffff8c0c0ff00000000000000fffffffffff8c0c0ff00000000000000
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

namespace S_87
def pairsG : List (Nat × Nat) := [(6, 70), (7, 71), (19, 83), (20, 84), (21, 85), (22, 86), (23, 87), (66, 70), (67, 71), (67, 83), (68, 70), (68, 84), (69, 71), (69, 85), (80, 84), (81, 83), (81, 85), (82, 83), (82, 86)]
def r1sG : List Nat := [6, 7, 19, 20, 21, 22, 23, 66, 67, 67, 68, 68, 69, 69, 80, 81, 81, 82, 82]
def r2sG : List Nat := [70, 71, 83, 84, 85, 86, 87, 70, 71, 83, 70, 84, 71, 85, 84, 83, 85, 83, 86]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [76155429540934, 89357924124244]
def xsM : List Nat := roots_87.map (· &&& dom_87)
def goalM : Nat := goal_87 &&& dom_87
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xa038f174
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000000000ff0000f000f00000000000f000f0cc00cc0000000000cc00ccaa00aa0000000000aa00aaff00ff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 88 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_87 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_87 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_87 == dom_87) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_87 goalM u ys) : RunD dom_87 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_87 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_87 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_87 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_87 roots_87 goal_87 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_87 goal_87 := by
    have h0 : isConstB dom_87 goal_87 = false := by decide +kernel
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

end S_87

theorem low_87 : Lower dom_87 roots_87 goal_87 6 := S_87.noCircuit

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
    [(0xff00ff0000000000ff00ff00, 80, 88)] (by decide +kernel) (by decide +kernel) low_87

theorem low_119 : Lower dom_119 roots_119 goal_119 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00ff0000000000ff00ff00000000, 64, 96)] (by decide +kernel) (by decide +kernel) low_87

namespace S_123
def pairsG : List (Nat × Nat) := [(19, 83), (24, 56), (24, 88), (25, 57), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (32, 96), (33, 97), (34, 98), (35, 99), (40, 56), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (48, 56), (48, 112), (49, 57), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (64, 96), (65, 97), (66, 98), (67, 83), (67, 99), (72, 88), (72, 104), (73, 89), (73, 105), (74, 90), (74, 106), (75, 91), (75, 107), (80, 88), (80, 112), (81, 83), (81, 89), (81, 113), (82, 83), (82, 90), (82, 114)]
def r1sG : List Nat := [19, 24, 24, 25, 25, 26, 26, 27, 27, 32, 33, 34, 35, 40, 40, 41, 41, 42, 42, 43, 43, 48, 48, 49, 49, 50, 50, 51, 51, 64, 65, 66, 67, 67, 72, 72, 73, 73, 74, 74, 75, 75, 80, 80, 81, 81, 81, 82, 82, 82]
def r2sG : List Nat := [83, 56, 88, 57, 89, 58, 90, 59, 91, 96, 97, 98, 99, 56, 104, 57, 105, 58, 106, 59, 107, 56, 112, 57, 113, 58, 114, 59, 115, 96, 97, 98, 83, 99, 88, 104, 89, 105, 90, 106, 91, 107, 88, 112, 83, 89, 113, 83, 90, 114]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [82648514443360, 56192421879864, 82683140530259, 89177267058776, 80440899359584, 47396228194360, 81544707520864]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 4 => 1
  | 5 => 8
  | 6 => 8
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x535d4855
  | 5, 0 => 0xfb5c8ea6f15ec3438f08449c86d829fa7ddfb68f7ae0c8df77a67ebb6629a672
  | 6, 0 => 0xd717d1f4cd1a06918519e59a739f5dad599af9dd569c0c2d41e4e9c037f61ac4
  | 7, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf080f080f080f080f080f080f080f08f0f00000f0f00000f0f00000f0f0000808080808080808080808080808080800f000f000f000f000f000f000f000ff0f0f0f000000000f0f0f0f00000000f0800000f0800000f0800000f080000f000f000f000f000f000f000f000f00f0f0f0f0f0f0f0f0000000000000000
  | 0, 1 => 0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0000000000000000f0f0f0f0f0f0f0f0000f0f00000f0f00000f0f00000f0ff0f0f0f080808080f0f0f0f08080808f0a00000f0a00000f0a00000f0a0000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cf0000000f0000000f0000000f00000000000000f0f0f0f000000000f0f0f0f
  | 0, 2 => 0xf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0aa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x188204
  | 5, 0, 0 => 0x70cc12a8c256815833040a3585405199250298254014663840a3314805
  | 6, 0, 0 => 0x70cc1541861541a0600cc12816233054061992a8018c154100619950201866785406
  | 7, 0, 0 => 0x660aa006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 34
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc607fc7fffc001fe001ff00c0c60604607fc03ffe01e01000007ffff8000000180001ff00ff0007f87fbffffe0000000
  | 0, 1 => 0x1cffd667fd7fc00001fffffff00fff807ff80003031fffff811c000660007ff83c39e1e19e100000000007fbffffe00001ff
  | 0, 2 => 0x1cccd7ffffe64733359999599
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6dffc6affc7fffd551feaa1ff24c0c60604606d803f5401e0192aabfffffaa9b5551aaaa1ff49ff02aff87fbfffff5555f55
  | 0, 1 => 0x7dffd6effd7fc00000aaaa0aa00aab80557802dbabffffffab7d5546eaa87ff93c39e1e19e1495502aaa87f9b55500000155
  | 0, 2 => 0xbeeeffffffeecf33359999599
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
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
  | 5 => 6
  | 6 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfb8327d1
  | 5, 0 => 0xd7c05a15aff4d6466ec591036a336ce13a117fb71f14a971
  | 6, 0 => 0xc71ce7d4a8c1c4c760d528e8530637b920203355
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x40100
  | 5, 0 => 0x2008000000
  | 6, 0 => 0x0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_123 == dom_123) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_123 goalM u ys) : RunD dom_123 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_123 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 8 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 0 = true)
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
  scr dom_123 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_123 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_123 roots_123 goal_123 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_123 goal_123 := by
    have h0 : isConstB dom_123 goal_123 = false := by decide +kernel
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

end S_123

theorem low_123 : Lower dom_123 roots_123 goal_123 8 := S_123.noCircuit

theorem low_126 : Lower dom_126 roots_126 goal_126 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x44444444444444444444444444444444, 68, 70)] (by decide +kernel) (by decide +kernel) low_124

namespace S_127
def pairsG : List (Nat × Nat) := [(6, 70), (7, 71), (14, 78), (15, 79), (19, 83), (20, 84), (21, 85), (22, 86), (23, 87), (24, 56), (24, 88), (25, 57), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (32, 96), (33, 97), (34, 98), (35, 99), (36, 100), (37, 101), (38, 102), (39, 103), (40, 56), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 56), (48, 112), (49, 57), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (52, 60), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (64, 96), (65, 97), (66, 70), (66, 98), (67, 71), (67, 83), (67, 99), (68, 70), (68, 84), (68, 100), (69, 71), (69, 85), (69, 101), (72, 88), (72, 104), (73, 89), (73, 105), (74, 78), (74, 90), (74, 106), (75, 79), (75, 91), (75, 107), (76, 78), (76, 92), (76, 108), (77, 79), (77, 93), (77, 109), (80, 84), (80, 88), (80, 112), (81, 83), (81, 85), (81, 89), (81, 113), (82, 83), (82, 86), (82, 90), (82, 114)]
def r1sG : List Nat := [6, 7, 14, 15, 19, 20, 21, 22, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 64, 65, 66, 66, 67, 67, 67, 68, 68, 68, 69, 69, 69, 72, 72, 73, 73, 74, 74, 74, 75, 75, 75, 76, 76, 76, 77, 77, 77, 80, 80, 80, 81, 81, 81, 81, 82, 82, 82, 82]
def r2sG : List Nat := [70, 71, 78, 79, 83, 84, 85, 86, 87, 56, 88, 57, 89, 58, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 96, 97, 98, 99, 100, 101, 102, 103, 56, 104, 57, 105, 58, 106, 59, 107, 60, 108, 61, 109, 62, 110, 63, 111, 56, 112, 57, 113, 58, 114, 59, 115, 60, 116, 61, 117, 62, 118, 63, 119, 96, 97, 70, 98, 71, 83, 99, 70, 84, 100, 71, 85, 101, 88, 104, 89, 105, 78, 90, 106, 79, 91, 107, 78, 92, 108, 79, 93, 109, 84, 88, 112, 83, 85, 89, 113, 83, 86, 90, 114]
def mpG : Nat := 0x1ffffffffffffffffffffffffff
def pool6G : List Nat := [76155429540934, 89194512277593, 82665761159264, 89392418080340, 50707681337656, 60607665037368, 89383861765715, 82597309200472, 90392407652704, 89194514036825, 84899410763860, 84856192845664, 82700387508307, 83882075837254, 51811454574648, 82648579720800, 51811487866936, 84899143235680, 80440966530656, 50707647652152, 49608137069368]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 1
  | 5 => 12
  | 6 => 298
  | 7 => 1956
  | 8 => 843
  | 9 => 49
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x24f62736
  | 5, 0 => 0xcbcc8e4cc38786bcb7582b06ab0a51e7a2699c9aa0c465d36f99a405584da7204e5bc9dd3f16105d160852be11588c3c
  | 6, 0 => 0x3871e6373701c37136bd170835d1591b347aa6c6336ec9d731e1b69f2ff6ce3d2f8f9a762d8a946c2bd108bf298b476b2972f8c42888626f27f5a2dd27cf3649274facbf271594f626d8908424d2b39224a77fc92471af5a245b68982377ca552216cea121e6d25d21728c372161bc5e2092aea61fc5dd621f8dc9211d8054871d1aaaa11b2ffadf1abf09b1174a0c9016cbddbb1586c8b0156f613014e0377a12222f9410f35785103602e41000a1840fcf029f0daae2440d5d17ce0d2b097d0bf4ffab0becc5ab0b14d9c70aa8067808b24a830809b4630610eaab060697f1056b6bf80500e53e04ff16db04c3f0f8047c4d10020a4ffb0114896b00081f56
  | 6, 1 => 0x687efcb866c58175667c039a6540eab4650d161864f673c561d46ce961b95a86611c13a66084c3526047f7d0603d38f85f3f26a75f1af2665e026ef55df56a2f5d7195825d6039695cf82f0f5cec9bce5cd00d775c646bbf5c5acbbe5bde2b9a58a636275608e31e55fec48355aa1a6754f0e02a547ebf1f545b5d9c5447c6bf526105ad515e4e8c50694a5d5016a4144f06a9364c52352d4b96f4354b46871c4ad20c694ac13d354a825cb649ef50fe493464f1490f44fa483cd3db46c3e13845d1bcad42431ab04196a3d9418be50141773684411d703b407cda104072008a404d9a80404348043e4dfd893deb169d3d4b0fe63be6f78d3ad36c413aa2c716
  | 6, 2 => 0xa101eba2a00ed7609f7694099d666f0b9d1a52819c796d9e9ad892739a79b65f99b285d9995ea6fc968d292894f7478293a5e634918200c9915396899066a38a90635dc9903a8f918eed41c28dc988528d5506f28cef75218cdb9e198c5255388bc8a18a8ad0b00b8811616287df8f4c831dacde81a4c1be812efffb80fef47e80f435a67fc2e6ea7f54d1e87efe3e9f7dcf14d17d8a4aed7bfcbbac7bea158a7b846e13772cdd2576030670747faf507424d54673baed47739fc7c1725ca03271fefbf771ba493170abf72c6f1c74b16e2d22776d0d9db36caa28ce6ca86b316c1f5c146c1cdcaa6b3959646b0aef246af7fc7d6a0d61d96a00cedb68c94fed
  | 6, 3 => 0xdd9c6cefdcf0a085da40e318d720cb0dd54c8377d4f17843d481b5a8cfaa30fdcf4daee4cd8e6525cd6c64ebcd2a9104ccc58ffacbbfea9dcb95e278cb78c11acadd328aca177b52c9b94259c856e95ac7d6d1d5c79d2df2c5cea3d3c33fd469c1837241c11ed75abf5a2a13bdf32779bdb7e2e2bc44da16bc3a1b3ebbd49a40ba60f7d1b9beb982b989e66ab96108cfb8fa43d0b82ae85ab7aef793b6353f5bb62c403ab5c9dff9b52cc010b4844177b432cc8cb3a9d350b1ab8f04b087d4a9b020667eaf17f781aedd112eaec06733adb1f6ffacb5683da92d7f37a7479be3a69493d4a5c2a19ba5ab598aa517a725a326f3fca2d21e4aa1e95c79a1a79f1c
  | 6, 4 => 0xfdcbe31bfcdb637dfcbc35acfc7ea6e8fc607739fc4ee5a5fb3b5fa9fb23decafa9ac4b2fa451e10f7d7c7bbf7a5e79bf78b24f8f725b6bdf6bf20f4f5d78a13f490ecd5f3bcb36cf36addbaf31c340bf2bfdd2cf1864492f09f5b66ef49a4d6ef26b9cbec174b38eb945ae4eaf3f1daead72c7be82c7cb6e704dad0e701596ae6f69a92e6a12c3ce47ff7cae34db345e3028b5ce08cd42ee0851564dfd7dfabdf4548b4dea10f39
  | 7, 0 => 0x929abb708ff05a508e5d1c10898c72f0891d3ec087567170858b50d0846faa1081f7bf40802870e07c8a35407c60d1107c502a807b3f6a507a8ba9d0797afc707392e7e06eb86ba06e6a5af06d3820c067b72fa064eee3f05cd0c7905b0d54a059a1c9705494b4d05356f3f0513ab5c049e4094048598db047e33be045ad592044817e303d63cb303ac647f03a63c32037b8987036f2d9903652a72034829b802f77a0f02f1115b02efa85b02d6b59702bd11b1029be8b6029260bc024a6857022e5fef02287e6b0217f6ea0209e45301d9bbc601cb171101c7c30c0184448500e6e35400d3b94b00bd337000babb9b00b0dc9300a9a47500a6187500296a2e
  | 7, 1 => 0x1010e1a3100754e30fdd602f0fca442a0fbcc5970f944e600f6004aa0f4dab8f0f4c529b0f3775340f2a234b0ee0f71e0eda3acc0e9ae28d0e68cf550e3a65150e262e370e18e35e0e150fb00dfe314d0daa57250d943bdc0d8014360d65691d0d3044cc0d0f35060d07549a0ca2e5a90c965ca70c8d03de0c63c9de0c5d4fda0c5044100c3c827c0c33e2950c22cb6f0bfaef7e0ba052fb0b8b2b4e0b37ca880b0bcbd80ad0f4b90ac3c2f00ab1d04f0a91bd830a899ff40a8682730a5779500a43427b0a40b7300a3bd57e0a35e04f0a15f3e70a106d070a03363809ff173d09f56c9e09e9056909e815d909cbe13e09ab299e09928d3a0947328e09451ef7
  | 7, 2 => 0x17a26f38179f56e0175f864b175e0d3116f4d72516a86d3f16995465168c013616672ff0166030cc163044fe15ef054815ec30af15e1007b15d297c915cc094115c96317158ea45c155b231b1545b6f71527cf5b1524509814eff6b114e9bf2214c8653814a27132147ae8ee1443a933143cdd4213db80c413cca60e13aface3137d159a13525e14133f340b132087721313846d130fd46b12cdc2011295148f125b67c512473506123adc0e1217d2181217d09b120d0f3e1209bffe1206bda91205f30a11afeca811af082f119cb106119c0cd81198e55d11949130116af141115b7150115859261100ace410d0e74110c2f505109319551092fa65107ee145
  | 7, 3 => 0x20beddf120ae554020a3fdbf209fd9b1209f5c8620917237208cfc25207ba2a3204a2fe5203127331ffdbfd21ff503dc1f8edde81f72cf5a1f0aba111e81f2f81e22fe391e15127d1e106b711e0eed781e01f7391dff544b1db97ebd1d8ba0af1d8628481d2513cb1cfffb461cfbd5e31cdf080d1cda30641cc097de1caf01861ca7503e1c355ec21c1b4f211c0c404f1bd7173a1b8667f21b688d7e1b5f839e1b436b241b21a7d31ae3db291a8af6b41a5e9e631a39ebfb19e1f3a119a027c11910df2a190d6bad190d62d619011df918e4ea4e18b8204618b17776185335d2184dc4d1184137a0181c0ca31815c0da1806591117f3691517dcf0d817b87737
  | 7, 4 => 0x299decba2931c0292904cf2528f9aa7628f20b2728e7344628b5ac2028b48a2f289969d0287bff56284d88c32839bed8282935fc28115a822802ed4327e6ad5c27e586f3279c0d67278b7ca52773b8db275bfc032757c51527240e7a27085b0226c083d626668a432608a2b82604191425fe02b425c8bcd8255ab8c6251ff9a024fefc2624c6e285249ed592245a8f7724226c1b2415a746241397e423daaaca2346bf0422fa8dcb22e9948c22e8322522d2918722cbbd5722b6f4382295363722732d06226c1c44223b413321f97daf21e8668921b89a862192358f2171b8492171a688214d3cad214186472132c3372109cec120d9d26220d44a1520cc7845
  | 7, 5 => 0x30ea050630c1874830a4d5ff3096061d3029bc5c300cc547300855542feb76542fa77c282f81dc8a2f6a5a242f5f6fd42f4f3ae72f3605002f3496002f30353c2f1cdf502f01caf22f001df12ee83a8a2ec3067e2ea2529b2e62bb862e5aef112e5488252e2d98992e25c9652e1b004c2dfeff862de8c92b2de1a7bd2dce62892da28bf22d6574822d1ff4002ceadf432cc663a72cbc75032cb0f75e2cb0a78b2c46766c2bebff812bdcf09b2bb254ba2ba56a5f2b895bc02b87e9732b6ded562b57f9062b40d7532b33cd122b1e33142b0e75fe2b067f2b2ae9ebb22ae907422adb17f52a79db8b2a5c92ff2a23f4e02a23f1f72a1bc42929f8957f29c92c4f
  | 7, 6 => 0x395d73d2395d477e395041b73927368d38d819b0384608913826bd7338153caa381509df37ffac0337f4cfd037f398a537ed4d1737d1d902377e35a0372af2c3371bbcba36c2c61036bab2ed36ae23583684790b36761c5d365aa9d4365a7f0e3652973f35decc093582d56734f5a8ff34ceb49e34b1ebf234a6bbf3347ab70e3449995d3441319e340bbd9233f944ca33d4889233ab5f9133a2557d33a14aa833a0c5fd33754981336bcf1033488212332092d73315346132ead7df32d8423c32cecd4932b82aad3293d33a328181fc327dfa05326a6037325fc724323d584732111a5b31da03f431d1db6931c4d864318250eb3154b121314a16033109063e
  | 7, 7 => 0x41e6734e4198a8d84183e57e40e77b5b40d2088b40b4bc8040a8b003406732c94062e765405990f43f8ec7693f84e48c3f66c3a93f61959f3f0028873ec585cf3ea0d5ee3e7ea2cb3e43a00d3e358df33e0eeced3e0109173dff59f23deb169d3dc54e1d3db7b0323da6c0433d98530b3d8a41553d3953f53d30a39d3d2edc593cf239d73cd24bcf3cc63f523cc33cfd3cbe34743cabcc2d3c94d2bd3c763adf3c5936f63c2cc8ec3c1f8a2c3c09677a3bc6ce883bbfd1513ba5b52b3b997b553b8dcaae3b8ab2743b614e5e3af7f12a3ae77a163a8a57803a7944eb3a7021c33a6769953a4c7bb53a18d2d13a1647b43a15bdcf3a12801f39ab11f4396f1cf4
  | 7, 8 => 0x4b93572b4b5bdbda4b56c73b4b4d97c54b4b224f4b1ddb444b0f9b704afb74aa4af7ca634a80849f4a77870c4a3d53c249dd75b749c2e74149b2314149a907d5498c6bec496b86dd4873e2ea485aadf0484b38dc48471d164842a79c4841fa03483633aa48171bd147bf57b04767001747608f3a472ee203472c79c2471a17ac4699e12446250cd2461875a54603dc3045cf858c4598f8e7459003fa4581bb164575c7ca455f45b645117b4044ff4dfa44f1bd3d44c5664a445e0ad84434ab20442856a043bd80ee4371731e436df6ca434e2aa443442cca430dda2242cc11f342b07a5d428bfec14283469f42669154425cbab84234e4024214259341f812fb
  | 7, 9 => 0x529eb812528bda6c5288d817527bd5125263eb3152569880523518725229e09251ea0e2251d4154e51d1e6ce51bb169f517d032a5172d6705127d968511e4df0511d5c4e51187d6150c3c1f5508fed59507963dd503ee0055025c54b50216f3b4fe731ea4fce385c4fc893494f9b58fd4f594f494f4a9ac84f475a144f0b84d34ee6b9a24ee0a3f94eb5fc344ea2c82e4e3a08e74e13becf4e04f6154dd2f6ac4daf738d4d9eef3e4d9065bf4d7ce0cc4d745a754d4ed7674d4045134d00fea84cf7253d4cdeec904cb0d6d94ca8ccdc4c9e3ebe4c83a5fa4c5cf5284c55cdc74c44d5cc4c3562914c1f5fb94c0ef5b44c04f3214bf7bf074bea8d404bda97b4
  | 7, 10 => 0x5beaa7ec5bb8ca865b8b3dc95b839fc65b7021465b6903ba5b2f385c5b1afdf35ae63bb05ad4c3805abeb49d5abda2825a3f1ea55a2ad2705a1bef2859b96e7759a76ea1599b44fb59936b9e595a8fb5593190ac58924e1e587d30345821f3d6580195ae57c6087657b3b768577b60b057105f8756cf2e8f56b5173b56b3893556a8cd6156996fef56719112566e4b1d564bb9e4556ef3b3554a7fa65503964854ff352254c5c3a1549072755463fdb5545847565452cfc05422d80d541c01f0541639a453fe502253d021ab53caa52a53b74a9a53ab03fa539ee2765374d844536a91e253387eaa5336fdd7530a146a52e892b352e854d052c314aa52ab4345
  | 7, 11 => 0x65a3f96a65a37ef7654ca8196546d6d4653b971b6526cf0a6508fb0964c51370646f49c6643bb93664271bc1640ea77363da69666368653463598c06632f3cb5630a18df62f2ad8e62d1bbfe62af0fa9627501436252acaa6236c44d622ef63a61f799d661e772176176ff93615284dd612176f4612073696119dcfd610e0eaf60fcf78960fb732f60dc0132606f4e125f8fe6f15f6610775f4173ee5f0410315e7a70745e5e39bd5e2af37d5e240f755e21f32a5e1f4b115e087dba5e0842b65e0501665dfd2e695ddd122b5d9bce225d8126cb5d774cf85d3864b65d378f395d04cb7e5cf3b5ca5cdf973d5cc5affb5cb79de15c9683485c6f7e7f5c6f0635
  | 7, 12 => 0x6cae71b66ca2f2a26c9e0db56c97ebc66c8ffb9b6c7766d76c5f0b096c55282c6c1996f76c11d7556bf1dd566be197186baec7116b99a8e66b828e3b6b7f01cc6b47c2456b34f9f16b1610486b12ba756b0090816af45aa56adf05166acca3e36ac05b686a5d6d8d6a5568536a43689a6a2a681b6a246d9a6a0cd278698375266931d89668fe19c468f5899b68f20d4768c9207468c8a28a68b734a46875f8cb681dfcc567f8662167dfa94067bf8cc6675cdf6967506bad67429e44670e1cb866fc8cd366e9484066e9167166e391a566dc098066d5d53766c92d0466b815de66ad9f40669befb866812b1b66545b96662a61c76620dbfc65f834e665da0a87
  | 7, 13 => 0x747e9d50746eb0957430d2da73ec8ea573a2ad4573728860735aef7773528da172e9199272dac8d272b15712728b6a447288e37c72723b47725d1312725c1e6272395a88720bcf6a71ee1d6671d1ec5d7199e6aa715f0c54713c407e7124b1a171176da871153f2870e66c6970bbaed670b1481870b0c74f70abd6ca708f8134708c04e070607915705bd5bb705255ab7041b6be703e3a6a703d20ac702138a7701d973e6fe18a426fc74e8e6fb99b076facc9a36f0d31046f0c8e906ea2cc196e9fc14b6e93a4626e3170506e295eb96e14b2e16e0aa3406e0351376de78ef06dd47e7a6da1d0876d95e93e6d5cf94d6cf638bd6cf2899a6ce4a5b76cdf75ad
  | 7, 14 => 0x7c09507f7bfaa2187bf4613e7be6350a7bd4fcb57bb9b36b7b6994847b6690d07b643d287b5428607b2246947b205a2c7b1a1ca07b0c71ee7af61b537ace96237ab762d07a9d79747a9af9cf7a8977857a33cbf27a1a57b17a181bda7a0d4db779f31e1879bc33b47970089479241d717900302378cfeaa478c7fc7178c5d11c78b1654178a437e778a2fe217897571878804a33787d85aa78639acb785591a878183167780b4f00776d562d775abe1277353d237734fe5277235fb0770960d076f2570576a18abe769638647695f685768628ac7635c7567613468f75d8b59375d3217675be4e06754e146e7533679174ffc07c74f9ca9174b5028c74a65cec
  | 7, 15 => 0x84e4168c84de186f84c119b284b16c7584b0128484964c16847892e4845f39ac845e76be83bb23a983b4117e83af0ef9836a57f883134f6283053d4882f8a7a782efcd1082cf0947828bbd5d828287ca8278d83b82688dbc8266625e82649a208259ad8b821ac346821844638211b84281bd6e2381b2137381aa4a1781780950813e467881141d29810d294c80e6c36080dbab6280b062338096d1e37fa386e27f0d5c5f7ebd748f7ea358697e70ae527df65ff57dd76e347da4d4247d86201f7d4a1ef37d475ee27d2177ed7d13eaf27d0d2faf7cf66cc87cf299247cf068a87cd6b4a87cc47f257caee35a7ca1a49a7c9094a27c8e66227c856ed27c4de4f5
  | 7, 16 => 0x8eb62a0d8e8f31768e7adc4b8e6aeefe8e51afca8e2367cb8dea01ac8dcebdaf8dc931fe8dc1baaa8db185918d5e7dd98d580b3b8d4523778d44168d8d32f1478d20592c8c85d2718c09a78d8c0003358bd8e1a98bce22d18b7186288b2d17828ac96ee18a9f34e18a55d2268a516a6b8a3a558d8a36db318a344baf89fbe1cc89e8d54489e5ab7189d827e989517772894eb3d1893746ee89253eea88f805f588dc4f8288a91eb6883da61f883a1e28880cee8687ef607b87bc1b0787af6dbb878029b287741d35875bae168754db4c86db185886c23900868ac88b8654e1e88647bd1d860e251085d9911b859142d4856969d5852758b6851dffa684eeed6d
  | 7, 17 => 0x991a769d98d132359886f9ef984822e4983e43a298349cdc981f8bc4981c1dba979656a2975b89c19758876c97558bde974c7aef974009a197332a1496ffd3bf96ec295d96c9855e96c8486896b6da389672941d966c1a70957fab219564ff67950e8f5a94f65d6094e1a58794b35c5a948a098a93f85ae6937bc7e4936a6f3e935fb0669303171f92cbdb9a929e47d1926503fb92562fbc9254013c920711b691eef7d391d10b0191cc3bd691a06b6c919a97cf91945fd99191ea2f916844c69162ab09912d0121912ca47d9126fbd291238f3e9110daea9099f79e90779954900d9bf08ff34ee78f9e2cee8f7be49c8f5a87fa8f5371058f4736618ee28903
  | 7, 18 => 0xa08d7b9ca05aed1ea03607f49f8d98769f7e5b969f73db939f7181e09eecf1c19ed2da6d9ebae6bd9e88e1079e522e459e28e6169e18a1319e176ecb9e103f359e0341399df4f5419d80c7c49d4cdf899d4562d09d39b84f9d1992669d16f8909cfce74e9cea299f9cc20a7c9ca0039b9c8b4a339c5450049c1a0d029c0cd8479be130f59bd8e9f99bd756da9bab27c59b9549589b92527f9b7d68289b7a60479b78c7539b7673659b680f909b56ddee9b3dfa729aff38ec9ad556c59abc16a09aabf60f9a76712c9a552cae9a383f6a9a2705429a1ae87b9a1a2efb9a057c5799d39a8b99be6726999572f6998e81dc9964da9a9950a611994f05359927118b
  | 7, 19 => 0xa966df96a95088d8a92d13a9a92903cba9287ba8a8dbced6a8c8c70fa8b65b9da8b2df49a881cff4a855b37ba816a15ca8069e47a7beda6da7a959eca79333fca75ba966a7501816a736751fa71a47eba6f4aca9a6d67604a6b7216ca699e0a7a69833a6a6572f44a6317da9a6206683a6182c32a5f12649a5bae45ca5894e32a56f79faa52e01a8a5037e37a4f6b60ba4d9f0aca4d55030a4d02f53a4cecc16a4c9cd0ba450281ba443ff5ca3eec838a3e62296a3d9a470a3d3bf86a3c6529da3b43106a3b4049ba3663a25a363e25da342ba0ba3307e98a30fcab5a2d7f20ba2d4b0bba2349ef6a1d49452a1805d3ea14e09a6a0e5b9d8a0ba5741a0a291f7
  | 7, 20 => 0xb026f193affe681aaff3f7a7afddf874afbaf1aeafb28417afab6cc1afa095e0af9c5338af82b266af7c2f46af750a15af6debc9af52cb6aaf24759caee092f6aecd5a69ae96cd4fae5397bfae322b3fadf88a58ade460c9ade2d942adcb1738adc1bc9cadc0bf04adbe34a5adbdb9d1ad49e388ad3ccf1fad166f31ad121609ad051304acc2a15daca577b9ac9d4b7eac9565f9ac82173dac5bd2c7ac2d1129ac2a84c5ac124d99abc3169aaba17a17ab983b43ab915a7fab739c09ab6b9f0dab4cffe7ab443c5aab40f1f2ab392a54aaadbb11aa9420a4aa706fdcaa5056b2aa4ecee6aa1d5a1caa0b4670a9f54c86a9f31830a9e134e3a994c2c5a9713cbb
  | 7, 21 => 0xb8cb82f2b89a4bd5b88eb957b88b3d03b87e39feb84bc6d0b846c6edb81bab46b80c888cb7e78a32b780820cb7774a5cb72c1aa2b72bcdb7b7071ed1b6d0dfbbb6c626e1b6a0808bb63c00ebb60cddb8b609db63b5e996d6b5b984eeb599ab0eb57b861fb56e394bb55bb435b54488cab5410638b53e23dab5371cfab530286ab50de9bfb50cda0bb50a61c8b4b86120b4b13997b4a22ac5b47928f6b3fe77f4b3dd09e5b3bfe351b35a91ceb30afdeab2e6f780b2e488ceb2df2d80b2b73e45b25f9167b219a7b7b2115aa0b20a6775b1ea7882b1da8becb1d7143db1a6cc0fb1a32fb5b14e0abcb12eba5eb123c7cdb11291a2b0eb5c7fb0d83faab08b6749
  | 7, 22 => 0xc16f202fc15d3254c14a74a5c1384c06c0f11e14c0c99b53c0c41093c0b09d64c047c27ec02a7d50c023fe07bff03c62bfdc2143bfd91259bf9e4578bf3fd4d6bf16cc31bf0f29e3bf0c4115bea16afebe8be309be140749be006b84bdf972cbbdf32779bdcc3961bdc78934bd67066dbd58cf16bd3de92cbd0af0f5bcc4201ebcb8b0f6bcb49530bc7dd573bc7cbc86bc53f60abc21c0afbbfa41b6bbc3745abb62f2bdbb3418a8bb174d9cbb08f23ebad1e529bace1b3bbac6341ebabc7905ba8f6825ba8a9739ba5aac42ba2102eeba1d6aceba0ae387b9ef4e69b9d7a6b0b94cd0e8b9375b9fb9113bbdb908a40ab9000e94b8d73c9cb8d0c4b4b8cdb9bf
  | 7, 23 => 0xc83d4718c82a35d5c825cba5c7d6f5bac7c61fb2c7560acdc7383d11c731dc37c71ad989c70350eec6ea729bc694e9fcc66d6c3bc66150c4c5eadf37c5d810bac5ab5ab7c59b4121c57107dbc56d8e55c5687563c56630fac56404d6c5469705c5464492c537b917c53386e3c52ebadcc5186684c4cca68cc4a27a40c4852277c47e3942c465a25dc45e17b7c4427a68c43be9b6c4198dc8c4104d41c3ede37cc3eaac78c3c6c763c38757b6c350dc04c33fde0ec3246cf4c2f96f19c2f55353c2db7a5ac2c60f4ac2b50eb4c2b11c0dc2a73ab7c285137dc248e519c23759ecc1dcdf04c1daefc6c1a9f9e5c1894602c187f59dc18604b2c17e92afc17153ef
  | 7, 24 => 0xd020475cd000c238cfe00e55cf7d6142cf765337cf741beacf64d7cccf03fb04cf007eb0cefcf6b9ceaf8706ce98c8f3ce860bb7ce85770ace43d518ce2d735ace2061b1cdd8c93ecda6858acd96c8f0cd8d7ed0cd37f8cbcd2dcdf1cd203388cd12cf75cd12216eccf1fc32cce34eafccccd2a2ccb0237dcc8bc1fbcc88d239cc7f1d10cc669e25cc446739cc432170cc34ea2ccbc5e90bcbaf31f0cb82671bcb6ff940cb4a570dcb37e1d1cb214f4fcb176c72cad384d9cac3a190ca8794b4ca78034cca67c5dfca413250ca31ef17ca078586c9f7080bc9bb3a42c945605bc8c84686c8b49515c8b17495c8af9a56c8a798c7c8a2afbdc861f688c860569a
  | 7, 25 => 0xd8d973fcd8b3a6c1d8b2ae45d888c4b4d8465216d83a1e93d7b762f6d79fc674d7835ce7d74b9fccd725df11d723b091d71d3c72d6c3da66d66f72fcd66a4724d654ba97d61e9a62d61739f7d6037abbd600bbaed600ba5dd5fe0f03d5dd21aed58069dad56ceadad5221d85d4f17843d4a2d4acd476dfffd46a395dd42dbc0fd42cda16d4279a42d40d082cd3c73abbd39c51fed3984e2ad37de3dad3628d8ed32939bed2ba8ec5d29e6d04d295f810d28a48fcd27a56d6d275bea4d2514c02d202a09cd1ffc9acd1f00881d1d3c1d7d1b12bfdd1a23c66d168923cd0f9b3c2d0af28cfd0a890fed0a6de54d094f522d06dcc28d0563805d04e8caed045cd86
  | 7, 26 => 0xe13de105e10476d7e0f8803fe0dd078ce0db54b5e0a2eb0ae02fe6a6e0268d43e022a7e6e00646dadffcea8ddfd7dfabdf7e4a35df675661df358e02df25a9e8deea97d0debaf748de92ec96de8e167bde8d753ade889fa3de770fafde50faa1de4f996fde297fe9de096a95de02e232dde744e3ddbba01fdd9a92e1dd7ee344dd749ccbdd6b91dedd4c2fc8dd455094dd29083cdd17d239dcc2863adcae06e2dc71d6f2dc4e494fdc4734e7dc198727dc185a64dbdadf04dbbbd8b2dbb49797db3988a3db357291db2e107ddafbac7adae8fa02daa84752daa64b17da8dfd71da010b13d9fe32a5d9ec8cf9d99397fcd969bdaed8fdc39bd8efed87d8dc97a7
  | 7, 27 => 0xe988f496e984d8d0e95de944e9000c28e8eb90d0e8bdf12de8a59ddce882b4b7e81a3faee7d97a98e7c77049e7911db5e776c717e702f557e69d1a69e696a1f6e6904ae3e6753491e65905a8e6422b07e61f7211e603d098e5f107d1e5e99108e5d3c32de5abbc3ae59bc692e55976eee523c675e4e6e788e49b19a4e4721336e45caeaee459506ae44e0aebe4205b86e3e5fccbe3e35d16e3c85480e3ac5001e358d785e358905ce33c102be32084a6e3006fe2e2a785dae2a5312be2a40986e293de15e28e07fae2443485e24042b0e23d0160e23cc773e23a6eefe238abade22c6feae2279065e2225662e20e9720e20967a4e1e899f6e1776341e1664c1b
  | 7, 28 => 0xf21c923ff1ee5b8bf1e1c55ef1a46b17f14fc0fbf10f8f43f0bfdb39f0bb5d0ff0b3f493f0a4b23ff0a15c78f0970b03f0934123f086ebd0f008d9a9effe0a6fefeb3a30efd70c9eefd50b66ef63cd83ef5f6388ef59e4f5ef2bee39eefe3d26ee616020ee50e382ede0a3acedc161b4edb5ee6dedb54efbedb1d2a7edab5e4fed853575ed828e9eed5f8d4fed4a3ecaed207184ed11b001ecda214aecb0f16cecac5dd8eca9b022eca061deec26a709ec1a5c24ec1a55b1ec0c0acfebf182b8ebc656c8ebb33cbeeba62559eb7a9e3eeb477ce2eae07d5beac969e7eac536a7eab89a10ea67d144ea4dbb54e9f35729e9f30323e9d2a346e9c8c069e99e7b6b
  | 7, 29 => 0xf9f6ba5df9dc8960f9a9375ef93ef24ef93cf710f8d869e2f88e1954f86e9ce7f8534844f84907b6f8452433f8029c7af7f7b3a0f7f195c1f7daad3ff7cea0c2f7c4f1aef7b43823f7aedcd5f7ae3510f79fce03f78595cbf77333cbf766e720f6fc1b32f6eb728af6be1b59f6941e5cf6767b64f6316362f617cac1f6025e9df5ef30d3f5d73308f5d07cd1f5c285e8f5a78aebf5a78820f5788333f55d2894f55a9251f52ec368f51b9b1bf4f61812f4e3d6c4f4c404daf4b04334f4959a9af48dc47df4809262f44badfaf44aa8f3f4264e6df4216b0bf3f424f1f3ca1819f3c522d2f3a0b23af38b7a51f3667ca4f3526e24f33dafdbf2f19ae5f2c866d9
  | 7, 30 => 0xffba6adbffa1947eff8e5b83ff8e117aff797c13ff64392eff5f177aff4471e8ff3d0c90ff3a73d5ff15095eff0cacfbfedb5971fed7e13afdd433f4fd9c6aa0fd8d0b63fd7d3f84fd5aec58fd115b82fcf489eafcef2d78fccf5712fcb73987fc84f220fc792c06fc6db308fc64944efc5978d2fbe50d2bfbc92630fb9fd784fb4c1dc1fb44f4a7fb0291e7fa06cc4f
  | 8, 0 => 0x1499daaf144d75e413e066d313e03d4013d5d67113b9b29913b0aa6913a62290139e092c1398ef50136e7e0313525e1413451f5413172ba712afea601297dbf8127e084312125046120d0f3e12034bf411afeca8117210dd1134d98b10cf47f7105fae6e100673930ff72b020f5b4b4d0e5087eb0cd5cba30c5d09e50c3965cf0b0609310abeb7b10ab35a530a7c280e0a7b81a90a79ceff0a6e173a0a4627ff0a2c156508ff991c07a4118e072f7f9a0703f3cf06f8520306e1b52406a7e25c068504fc0681adb4048b09aa040b579703c5ab720335e21d030b9f2e030285c302c61e3b02b2e7c002794b7801dbcf0801701e9d0163536b006724390028e6e6
  | 8, 1 => 0x28f9aa7628f77bf628e43b1e28d33cda286ba29d283e128927fb74ab26e769e82629e4ba2603f20d25eb3ab625cf8ed225050bbd24c6e28524b741472472386924582c84242898c823c3d3e622cbe4a5227c5c6322643afd21fceae320d7c66920d53b2f20d44a152073dbac1fdcceb81f62a8161f598dcd1ee09f861e52e8751dc4a91f1d6cc1251d6b14241d29cf891cf51ab41ceb37d71ca7503e1c8ec7671bfa5e071bcad3701b2c93f61ab0bdc01a8e34071a8a871e1a69146e19cec22119adf713191da051190c087619056fde18d249fc18be3e0018275124182316f1179e92531783eafc177f261c166078f415c9f8f4155b231b14e4c63814d87607
  | 8, 2 => 0x379bce513799a41a37839df33758d8c13621d65035fd6649357b3705352c5bc1351f28e73517af4534a6bbf3348ca9593415ef49340a2dc333fa8a6f33dd33093380ffa7335439d732b0d2f13271372f32624d2e326090e2321af59831fa58a831e4c1ee316461b03158e5f7313616a930f8a76830be633530bd70412efb36e42eeb9d9e2ee480802ecb0af82e8161812e4ff8b42e33970b2de250752d9c2f0a2d8fa4172d8ab2772d5db3a82d3767d92d137bb42c54b4db2c07c3d52c05ae5b2be60a062b7606152b6a57012b61d0852b1fd4852ae1f8ba2adb030f2a92cbe42a68cb132a23fcd82a134ad92a0de9f82a03bd0c29cf964b299e18fb292cd5a0
  | 8, 3 => 0x49e3d24e49ae78a44982a83a48c49ed048812873485d3356484a46c948262bfc47aa8650479eb2bf4747e7a84729fcca465611ed462e36a1460f732745c7f05645c4a49d454ab35b453a4809451c491b451b37f944cc331244a1f9124464ac9d44542e9c443d19be43b590c34340ea8c431145a44273a13c423aaae84210a9cf41dca50e41bedf38416b83fa41579f7d4129e34b411db98440bb73743fb6052e3fa2db913f565a033ea9d6383e8e344a3e70b6583db6d5af3d6ce5633d0801793c47a3c83bef7fd43b7246d03b6409d33b20111c3ae77a163acd677c3ac0c3fa3ab9038339d18c61394fb8b4392c4c5d38fa1ff638bf936638b5980338066d96
  | 8, 4 => 0x5d220a4f5cf92bd15c99a7b05c1482955c09abb45be9bf4c5bd7019d5bbbe13e5b5f44915b104e755b03cc9f5aec5f875aaf22835a659f515a5db14f5a3189ca5a2ad2705a10bfd659e3bf545998ce0d58afec95583a9aa157f54dac57d4acff5709eed656dcfc7456cab36255802c59555817c9551bf51d54faa4b654e22ead546fb41b53fc49d053af9a6d5398c6f2536d36bc53580fea5320374052f4ce4052c7434052979231528778155214412e51e8ca4851b693ab5193eedc51755fe35132e2df4fd860234fb656414f3dc68f4f2eb7bd4f23b3f54ef8d9b44e8b04ec4d7b386b4d2c78994beff0934bda97b44bb054c54b8cf7014ad6c4c94a80849f
  | 8, 5 => 0x71d18b37712eded371246430709007b370253891700d6a296fed42076f08a1796efb5b9c6e9f6f316def1a866ddf9bf86d0443e06ccba2d86c7230226c53776b6c21c35c6c0355d96ba5f3e66ba28d866b6945db6ab65cf36aad1ab569f4777369a020e96990f250697b9b7e68cac95767c3833566c3c21666b03c9966a83bea66a00faf6633c4bb65c297b665a3f96a6589e6d065386bc564f452d764e74fd26498198863c0dad3632f3cb56256236e6252acaa623d59bb61c4ca0961aab76f6176ff93615cecf961437d3a612176f4610b409960de9ed75fe8db155ed814615ec4e5225e7a70745e76f40d5e46c38d5e2929975e10b92b5d5a6afc5d2be626
  | 8, 6 => 0x814eb24380bf2f298096d1e380761e008028538a7fc58d287f4caa8d7ee8f9c37e64327c7e5546467e439ce07e3282a17e29b6107dd906fd7dbe67387cc8d37b7caee35a7be7163e7be224367be06ce07b71e4607b6994847b4f81ea7b0410d47adff66a7a915ed17a8977857a72d5957a4fcabb7a4a86af79fcbc3979eed83c79eac4a479925e637947844078dc2667781bbe8877f911f877d54625778082467761408c7718055977039448768099a47665f6b47656ba3b75ae762f75a33844751a8a6974a65cec748abf9d7433b9e774202eff740f0c9873f2d57473effae773d65445739aba4d737e3fee736600f4733d97b7731551ac72ddcc4d72b08f16
  | 8, 7 => 0x971b78fa96bfd52d969dce769631d63d95a94f0e946db52f9430861d93ef512a93808039936e5d7d9292db56928887e592586433924c0e4492251e76916cbbed913ca0a890f3b9b0904481bd90063eec8f9deae28f7e85b78f0d1f5a8ea617348e51afca8d3fc2168d217f1f8cf9d90f8cf5db518cbb457b8ca131358bfe1f158bf9ac1f8b46ae338b313f378b240d1c8abc432d8a80765f8a31c0758a2e6d018a2c30a9896abc1d891d8b73887fc317887d9a7e878f7c00873abcfc87229b2986b0ee8f869920c3867a87588679d8ee863e8dca85f394f38529b7e684f45e3c84c7ef0684554d61843c13038379858d8335bccb82912c5381825f16815e91d7
  | 8, 8 => 0xa89c5e09a8836763a7325707a69ea38aa6762c30a6132c8fa5efcd55a53e5d47a50c4a0fa4dddfcfa4c18116a46d1040a437b696a408e3d7a3d3bf86a3bc95ada3a5a005a34944c9a2dc573ea2bcd0bba2b5914ca2856c09a230c1eda22ad984a1b7ccb9a12d1aaea1227608a0df5038a0996627a0580e3aa01ea3699fdffdca9f7083209ee876949e80c2f39e7fde839d5b9bb69d5b548d9d4346a79d1eedb49cf9dcd99cf57c319c8471599c702a6a9c5450049c35912b9b2729919a6434249a1ae87b99f3538199eba47299d191d8999d40fd9993231599563c299953801d98ede31198a02c339856c76d98183d3a9749932f973ed5bb973e1753971d1063
  | 8, 9 => 0xbe9151c1be3cff8dbcfa3e40bceb6dddbc61b383bbfe3380bb314856baf6b536bad1e529ba7e2584ba193071b9b6b765b9a9397fb95728e1b91eec95b917cd8fb8a6039ab89cf869b88be143b816bc4ab7f3667ab777c4cfb6e81122b6cc9902b6b9fdb8b5ae34cbb54ee1f2b4c678f3b38388a0b36f1e86b34acaf8b3491b5db3030af2b2eae545b2de2e72b2c3d893b2716118b1b9b89cb1902a73afe6373aafb0dd90af54f230aec42586ae97cbcaadeac070adb40031ad3ccf1facfa78fdac928002ac857047abfe9dd5abb93d63aba938e9aba72f48ab8d39dcaaab0016aa913bfaaa83b7faaa3c91deaa2928b5a9c4022ca9a9ef92a9167427a8fc6209
  | 8, 10 => 0xd134612bd08ef8b3d0198869cfe6e6c3cf7e006aceca382dce984a8ace791111ce21b05ace077de0cdce6d7dcd8669b3cd75390ecd3d5fe9cd27f3c5cd1d64afcc5e2bf6cc498e70cb9ed109cb61fcc4cb510693cb4a5d35cb0bf4d2caada87dcaa8a944ca78034cca6f605dca30b375ca247a61c9ebfcccc9819739c954b4f9c93813c2c8755623c8056c20c7ac80f8c749d4ecc712a95cc5c05a0ac5abd254c57678aac520b378c50d2899c4d96a24c4c3a943c4852277c44606acc404d970c2e1d632c28f7a3bc25b793ec24a4dcbc249bed2c2054b3fc1e4520dc1c7c6d9c18d666cc0b1d38bc0277fcec01f313fbfa849dfbf05185fbea0b357be91cc00
  | 8, 11 => 0xe646e807e60659a2e5b3348ae548998ee5439b84e5427ecae4fa4eb6e4ee52bee3e7eb29e3db6be9e3006fe2e27ec387e15a8946e06c94e1e00c7aa9dffc3c88dff6d8e6dfae7212df7e4a35df333469df3041e7deea97d0ded08536dec9a6b6dd2676c2dc730046dc2535d0dba8f6f6db9cc1d4dacbd15ada3bba91da117184d980a4dad953f517d92f797bd909a4cbd8bf007fd86244efd76b586dd7575791d744e4e4d702bf77d64c5e49d6324223d56a2110d553ab03d54d50f2d513ef94d4f91132d4f48d21d4e71ac7d4d908add4a2d4acd4555e61d4289873d4029aa7d3dcceafd3c2bc15d35e22d2d3261dd9d303e22ad2e7ae7fd170931fd157a9bf
  | 8, 12 => 0xfcfd74c7fc566e63fc53be82fbdf11d5fbd7cab9fbb7c077fb6d6566fb688e2afaea3f8cfa3b72c5f9eda84ff891dd94f88aecd1f80e543ff7e6fda7f7c4f1aef7705476f617cac1f5d284e5f5b7f4c5f5a78aebf52ca743f4ea3e47f4e5aef1f4abbd70f4a87c20f49d0e79f39a63bcf2d80fa1f2a17b2cf28e22a6f2301733f22eb883f16dda4df1551f9cf0fa02bdf02010b5efd70c9eef463ff4ee5c5056ee573222ee48f08aee43f5cfed529dd5ed235708ed11c5d7ec628b55ec02065cebedfa60eb9a0147eb96dffceb6e52dfea5ac554e9f35729e9ece1f0e9b0e5b2e955a311e92f5526e92c52d1e8083267e7b46f4be7a23e5ee6e25abfe6666fb2
  | 8, 13 => 0xffa1947eff958801ff8781e4ff11ddb5fe27bbcafe1aa226fe02d276fde618fefd95197efd7c02acfd3f6a72
  | 9, 0 => 0xfb97cd91f7e6f7f4f4ea3e47f1b3c92febbf6fd7dec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cbc2a3a1c9544dabc56e85b2c2f82f95b777c4cfb398956eb34acaf8abfe9dd5aa83b7faa4f402a5a11191f4904481bd8cbb457b867a875885e9baae7be7163e6aa6156163e0daa35c4f4d0e5c19f36451755fe34d8b8bdc4328eb013dd5d1c13d421e4436c21e2331caa44b30be63352efa42272a92cbe425b09a1419d9378512859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffffccccccccffffffffccccccccffff0000ffff0000ffff000000000000ff00ff00ff00ff00ff00ff00ff00ff00fffffffff0f0f0f00000000000000000ffffffffffff0000ffffffff00000000fffffffffff0f0f0ff000000ff000000ccccccccccccccccccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 0, 1 => 0xfffa0000fffa0000ffaa0000ffaa0000ff880000ff880000ff880000ff880000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0ffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000fff0f0f0fff0f0f0ff000000ff000000ccc8c8c8ccc8c8c8cc888888cc888888ffffffffffffffff0000000000000000
  | 0, 2 => 0xff000000ff000000ff000000ff000000fffff0f0f0f0f0f0ffff000000000000ffffffffffff00000000000000000000ffff0000ffff00000000000000000000ffffffffc8c8c8c8ffffffff88888888fffffffff0f0f0f0ffffffff00000000fffffffff0f0f0f0fffffffff0f0f0f0ffffffffcccccccc0000000000000000
  | 0, 3 => 0xcccccccccccccccccccccccc00000000ffffffff000000000000000000000000ff00fa00ff00fa00ff00fa00ff00fa00c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c80000ffff0000ffff0000ffff0000fffff0f0f0f0f0f0f0f00000000000000000ffc8c8c8ffc8c8c8ff000000ff000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 0, 4 => 0xccccccccc8c8c8c8ccccccccc8c8c8c8000000000f0f0f0f000000000f0f0f0fffaaffaaffaaffaaffaaffaaffaaffaaffccccccffccccccff000000ff000000ffff0000f0f00000ffff0000f0f00000fffffffffffff0f00000000000000000ff88ff88ff88ff88ff88ff88ff88ff88ffffffff00000000ff00ff0000000000
  | 0, 5 => 0xccc8ccc8c8c8c8c8ccc8ccc8c8c8c8c8fffff0f0f0f0f0f0fffff0f0f0f0f0f0ffcc0000ffcc0000ffcc0000ffcc0000fffffffff0f0f0f0f0f0f0f0f0f0f0f0ccccccccc8c8c8c8c8c8c8c8c8c8c8c8fffa0000fffa0000fffa0000fffa0000ff00ffffff00ffffff00ffffff00ffff8888cccc8888cccc8888cccc8888cccc
  | 0, 6 => 0x55555555555555555555555555555555fafafa00fafafa00fafafa00fafafa00ff00cc00ff00cc00ff00cc00ff00cc0088888888888888888888888888888888ffccccccffccccccffccccccffccccccffaaffaaffaaffaaff00ff00ff00ff0033333333333333333333333333333333fff0fff0f0f0f0f0fff0fff0f0f0f0f0
  | 0, 7 => 0xfff0f0f0fff0f0f0fff0f0f0fff0f0f0ffff0000ffff0000ff000000ff000000ffffffffffff0000ffff0000ffff0000ffaa0000ffaa0000ffaa0000ffaa000000ff000000ff000000ff000000ff0000fafafafac8c8c8c8fafafafac8c8c8c8ffffffffccccccccffffffff00000000ffffffff8888ccccffffffff8888cccc
  | 0, 8 => 0xfafa0000fafa0000fafa0000fafa0000ff00ff00ff000000ff00ff00ff0000008888cccc8888cccc8888888888888888ffffffffffffffffff00ff00ff00ff00ff00ff00ff00ff000000000000000000fffffffff0f0c0c0fffffffff0f0c0c0ccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc800000000ffffffff00000000ffffffff
  | 0, 9 => 0xffffffffccccccccccccccccccccccccffffffffffffffffffffffff0000000000ff00ff00ff00ff00ff00ff00ff00ff000f0f0f000f0f0f00ffffff00ffffffffffffffaaaaaaaaffffffff00000000ffffffff00000000ffff0000000000000000000000000000ffffffffffffffffc8c8c8c8c8c8c8c8fafafafafafafafa
  | 0, 10 => 0xccccccccc8c8c8c88888888888888888fffa0000fffa0000ff000000ff00000000000000333333330000000033333333ff00ff0000000000ff00ff0000000000ffff0000ffff00000000ffff0000ffffffffff00ffffff00ffffff00ffffff00f0f0f0f0f0f0f0f0fffffffffffffffffafafafafafafafa0000000000000000
  | 0, 11 => 0xfffafafafffafafaffaaaaaaffaaaaaaccccccccc8c8c8c8cccccccc88888888fffffffffffafffa00000000000000000005ffff0005ffff0005ffff0005ffffaaaa0000aaaa0000aaaa0000aaaa0000ffffffffff88ff88ff00ff00ff00ff00ffffffffc8c8c8c8ffffffffc8c8c8c800000000373737370000000037373737
  | 0, 12 => 0xcccccccccccccccc0000000000000000cc88cccccc88cccccc88cccccc88ccccfffa0000fffa0000fff00000fff00000c8c8c8c8c8c8c8c8ffffffffffffffffc8c8c8c8c8c8c8c8ccccccccccccccccffffffffff00ff00ffffffffff00ff00fffffffffafafafaffffffffaaaaaaaaffff0000ffff0000ffff0000f0f00000
  | 0, 13 => 0xffffffffc8c8c8c80000000000000000ffff0000fffa0000ffff0000fffa0000ffffffffaaaaaaaaffffffffaaaaaaaafff0fff0fff0f0f0ff00ff00ff000000fafafafafafa0000fafafafafafa0000fac8c8c8fac8c8c8fac8c8c8fac8c8c8fff80000fff80000fff80000fff80000aaaaffff8888ccccaaaaffff8888cccc
  | 0, 14 => 0xfafaf0f0fafaf0f0fafaf0f0fafaf0f0ffff000000000000ffff000000000000ffffffffaaaa0000ffffffffaaaa0000fffff0f0f8f8f0f0fffff0f0f8f8f0f0ffffffffffffcccc0000000000000000ccccccccc8c8c8c80000000000000000ffffffffaaaa0000ffffffff00000000ffaaffaaffaaffaa0000000000000000
  | 0, 15 => 0xffff0000fafa0000ffff0000fafa00008888cccc8888cccc0000000000000000ffaaaaaaffaaaaaaff000000ff000000ccc8c8c8ccc8c8c8ccc8c8c8ccc8c8c8fff0f0f0fff0f0f0ff00f000ff00f000fff8f0f0fff8f0f0fff8f0f0fff8f0f0ff00ff00ff00ff00ff00ff0000000000fff00000fff00000fff00000fff00000
  | 1, 0 => 0xccccc0c0ccccc0c0ccccc0c0ccccc0c0ffffffffffffffffff000000ff000000fff0f0f0fff0f0f00000000000000000ffff00000000ffffffff00000000ffffffc8c8c8ffc8c8c8ffc8c8c8ffc8c8c8ffffffffffff0000ffffffffffff0000cccccccccccccccccccc0000cccc0000fafafafafafafafafafafafafafafafa
  | 1, 1 => 0xffffffffffffffffffff0000ffff0000ffffffff0a0a0a0affffffff0a0a0a0affaaffaaff88ff88ff00ff00ff00ff00ffaaaaaaffaaaaaaffaaaaaaffaaaaaaffffccccffffccccffffccccffffccccfffffffffafafafafffffffffafafafaffffc8c8c8c8c8c8ffffc8c8c8c8c8c8ffffffffccccccccffff0000cccc0000
  | 1, 2 => 0xf0f0f0f0f0f0f0f0f0f00000f0f00000c8c8ccccc8c8ccccc8c8ccccc8c8ccccccccccccccc8ccc8ccccccccccc8ccc8ff00ff00ff00ff0000ff00ff00ff00ffffc8ffc8c8c8c8c8ffc8ffc8c8c8c8c8aaaaaaaaaaaaaaaa000000000000000000ffffff00ffffff00ffffff00ffffffffffccccffffcccc0000000000000000
  | 1, 3 => 0x3333333300000000ffffffffffffffffc8c8c8c8c8c8c8c8c8c8c8c8ccccc8c8c8c8c8c8ccccc8c8c8c8c8c8c8c8c8c8c8c8c8c80000000000000000ffffffff88888888ffffffff88888888ffffccccf0f0c0c0ffffccccf0f0c0c00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffffffff00ff00ff00ff00ff00ff00
  | 1, 4 => 0xfffaff00fffaff00fffaff00fffaff00cccccccc8888cccccccccccc8888ccccff0000ffff0000ffff0000ffff0000ffffff0000cccc0000ffff0000cccc0000fffafffaccc8ccc8fffafffaccc8ccc8000000000f0f0f0f00000000ffffffffffffffff0000000000000000ffffffffaaaaaaaa88888888aaaaaaaa88888888
  | 1, 5 => 0xfffffffff0f0f0f0ffff0000f0f00000fffffffffafa0000fffffffffafa0000ff88ff88ff88ff880000000000000000ffff0000ffff0000ffff0000cccc0000ffffffffffaaffaa00000000000000000000ffff0000ffffffff0000ffff0000f0f0f0f0f0f0f0f0f0f0f0f000000000ff00ff00ff00ff00ff000000ff000000
  | 1, 6 => 0xf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0affccffccccccccccffccffccccccccccffffffffccccccccffffffffffffffff00aa00aa00aa00aa00aa00aa00aa00aafafafffffafafffffafafffffafaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaaaaaaaaaaaaaffffffffffffffff05050505050505050505050505050505
  | 1, 7 => 0xffffffff00000000ffffffff0000fffffffff0f0ccccc0c0fffff0f0ccccc0c0aaaa0000aaaa0000ffff0000ffff0000aaaaaaaabbbbbbbbaaaaaaaabbbbbbbbffaaffaaaaaaaaaaffaaffaaaaaaaaaa33333333333333330000000000000000000f0f0f000f0f0f000f0f0f000f0f0ff0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0
  | 1, 8 => 0xcccccccccccccccccc00cc00cc00cc00ffff0000aaaa0000ffff0000aaaa0000ccccccccccccccccfffffffffffffffffffafffafffafffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000aaaa0000ffffccccccccccccffffccccccccccccffff0000ffff0000fffffffffffffffffffffffffafafafafafafafafafafafa
  | 1, 9 => 0xccccccccccccccccccccccccffffffffaaaaffffaaaaffff0000ffff0000ffff00000000555555550000000055555555ffffaaaaaaaaaaaaffffaaaaaaaaaaaaffaaffaaffaaffaacc88cc88cc88cc88aaaaaaaaaaaa0000aaaaaaaaaaaa0000fffafafafffafafafffafafafffafafa8888888888888888aaaaaaaaaaaaaaaa
  | 1, 10 => 0xffff888888888888ffff888888888888ffffffffffffffffaaaaaaaaaaaaaaaa0000000055555555fffffffffffffffff0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0ffffffffaaaaaaaa0000000000000000ffffccccfcfcccccffffccccfcfccccc00550055005500550055005500550055fffffffffffffffffafafafafafafafa
  | 1, 11 => 0xffffffffffaaffaaffffffffffaaffaaff00f000ff00f000ff00f000ff00f000f0f0f0f0f0f0f0f0f0000000f0000000ffaaff00ffaaff00ffaaff00ffaaff00fffffffffffffffff0f0f0f0f0f0f0f0aaaa0000aaaa0000000000000000000000000000aaaaaaaa00000000aaaaaaaafff0fff0fff0fff0fff0fff0fff0fff0
  | 1, 12 => 0xffffffff8888888800000000000000000f0f0f0f0f0f0f0f0f0f0f0f0000000055555555555555550000000000000000f0f0f0f0f0f0f0f0f000f000f000f000aaaaffaaaaaaffaaaaaaffaaaaaaffaaaaaaaaaaaaaaaaaaaaaaaaaa00000000000000000f0f0f0ffffffffffffffffff8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8
  | 1, 13 => 0x50505050505050500000000000000000f0f0f0f0f0f0f0f00000000000000000000ffff0000ffffffffffffffffffffffffffffffffffffffff000000000000ffaaaaaaffaaaaaa0000000000000000ff00ff0fff00ff0fff00ff0fff00ff0ffffffffff8f8f8f8fffffffff8f8f8f8ff00ffffff00ffffff00ff00ff00ff00
  | 1, 14 => 0xf0f0f0f0f0f0f0f0fffff0f0fffff0f0ccccccccccccccccccccccccc0c0c0c0fffafffafffafffafffafffafffafffaf0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a00000ffff5555ffff0000ffff5555ffffff888888ff888888ff888888ff888888ffff0000aaaa0000ffff00000000000055555555444444445555555544444444
  | 1, 15 => 0xffff000088880000ffff000088880000ffffaaaaaaaaaaaa0000000000000000000000000a0a0a0a000000000a0a0a0af0faf0faf0faf0faf0faf0faf0faf0fa00000000cccccccc00000000ccccccccfffffffffafafafaaaaaaaaaaaaaaaaaffaaffaaaaaaaaaaff00ff0000000000000000000f0f0f0f0000000000000000
  | 2, 0 => 0xff88ff8888888888ff88ff8888888888fffffffffafafafa000000000000000000050005000500050005000500050005fffafffafafafafafffafffafafafafaffffffffaaaa0000000000000000000055550000555500005555000055550000ffff0000ffff0000ff00000000000000ffaaffaaffaaffaaffffffffffffffff
  | 2, 1 => 0xddddccccddddccccddddccccddddccccffffffffccccccccaaaaaaaa88888888aaaaaa00aaaaaa00aaaaaa00aaaaaa008888888888888888ffffffffffffffff0f0f0f0f0f0f0f0f0f0f00000f0f0000ffff0000ffff0000fff00000fff000000000000033333333000000000000000033333030333330303333303033333030
  | 2, 2 => 0xccccccccccccccccffffccccffffccccccccccccccccc0c0ccccccccccccc0c0ccccccccccccccccc0c0c0c0c0c0c0c0000000000000000000ff00ff00ff00ffaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a033333333333333333030303030303030fafafafafafafafaffffffffffffffffaaaaaaaaaaaaaaaaaa00aa00aa00aa00
  | 2, 3 => 0xf0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c055555555555555555500550055005500555500005555000000000000000000000000ffff0000ffff0000000000000000cccccccccccccccccc000000cc000000fffffffffffafffafffffffffffafffafffafffafffafffafafafafafafafafafafafafafafafafaf0f0f0f0f0f0f0f0
  | 2, 4 => 0xf0f0f0f000000000f0f0f0f000550055005500555555555555555555aaaaaaaaaaaaaaaa0000aaaa0000aaaa00333333003333330033333300333333aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0fffff0f0fffff0f0fffff0f0fffff0f0fffffffffff0fff0ff00ff00ff00ff00aaaa0000aaaa0000aa000000aa000000
  | 2, 5 => 0xffffffff0f0f0f0fffffffff00000000ffffffffff88ff88ffffffffff88ff880f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0cff00aa00ff00aa00ff00aa00ff00aa00ffffffffffaa0000ffffffffffaa000000ff00f000ff00f000ff00f000ff00f0ffaaffffffaaffffffaaffffffaaffffccccccccccccccccccccffffccccffff
  | 2, 6 => 0x8888ffff8888ffff8888ffff8888ffff000000000f0f0f0f0f0f0f0f0f0f0f0fffffffff0000ffffffffffff0000ffffaaaaffffaaaaffff000000000000000000000000ffffffff00000000ffff0000ffaaffaacc88cc88ffaaffaacc88cc88ff00ff00ff00ffffff00ff00ff00ffffffffffffaaaaaaaaf0f0f0f0a0a0a0a0
  | 2, 7 => 0xffff0000ffff0000ffff0000ffff000000000000ffff00000000ffff0000ffff0000ffff0000aaaa0000ffccffccffccffccffccffccffccffcccccccfcfcccccfcfcccccfcfcccccfcff5f5f0f0f5f5f0f0f5f5f0f0f5f5f0f0ffaa0000ffaa00000000000000000000aaaaaaaaaaaaaaaaaaffaaffaaffaaff
  | 2, 8 => 0xaaaa0000aaaa0000aaaa000000000000ffffffffaaaaaaaaffffffffffffffffffff0000aaaa0000aaaa0000aaaa0000ffaaff00aaaa0000ffaaff00aaaa0000aaaaaaaaaaaa0000aaaa0000aaaa000000000000555555555555555555555555f0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0ff88ff88ff88ff888888888888888888
  | 2, 9 => 0xfffcccccfffcccccfffcccccfffcccccfffffffffffffffffffffffff0f0f0f0fffffffffafafafaf0f0f0f0f0f0f0f0ffffffffffffccccffffffffffffccccffff0000ffff0000cccc0000cccc000000555555005555550055555500555555fffffafafffffafafffffafafffffafafff8fff8fff8fff8fff8fff8fff8fff8
  | 2, 10 => 0xaaaaaaaaaaaaaaaaffffaaaaffffaaaafffffffffafaf0f0fffffffffafaf0f0aaaaafafaaaaafafaaaaafafaaaaafaffffc0000fffc0000fffc0000fffc0000ffaa0000ffaa0000ff000000ff000000ffffff00aaaaaa00ffffff00aaaaaa00ff00ff00ff55ff55ff00ff00ff55ff5500000f0f0f0f0f0f00000f0f0f0f0f0f
  | 2, 11 => 0xffffcccccccccccc0000000000000000ffffffffaaaaaaaaaaaaaaaaaaaaaaaaffffffff0000ffff0000ffff0000ffffffaaff00ffaaff000000000000000000ffffffaaffffffaaffffffaaffffffaafffffffff0f0f0f0ffffffffffffffffffffaaaaffffaaaaffffaaaaffffaaaaff55ff55ff55ff55ff00ff00ff00ff00
  | 2, 12 => 0xffff0000ffff0000ffff0000ff000000ff00ff55ff00ff55ff00ff55ff00ff55ccccccccccccccccccffccffccffccff0000ff000000ff000000ff000000ff00f0f0f0f0f0f0f0f0fff0fff0fff0fff0ffaaffaaffaa0000ffaaffaaffaa0000f0f0f0f0f0f0f0f0fffffffff0f0f0f0aaaa0000aaaa0000ffffffffffffffff
  | 2, 13 => 0xffff0000ffff0000ff000000ff00ffffffff33333333ffffffff00000000aaaaaaaaaaaaaaaaaaaaffffaaaaffffffff0000aaaa00000000000000000000000000000000000000000000fffffffff0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0ffff0000ffaa0000ffff0000ffaa0000ffaaffaaffaaffaaaaaaaaaaaaaaaaaa
  | 2, 14 => 0x55555555555500005555555555550000ccccccccccccccccffffffffccccccccfffffffffafafafaffffffff00000000ffffaaaaaaaaaaaaffff000000000000aaaaaaffaaaaaaffaaaaaaffaaaaaaff0f0f0f0f0f0f0f0f0f000f000f000f0000ff00aa00ff00aa00ff00aa00ff00aaffffaaaafafaaaaaffffaaaafafaaaaa
  | 2, 15 => 0x333333333333333333003300330033000033003333333333003300333333333300003333333333330000333333333333f5f5f5f5f5f5f5f5f0f0f0f0f0f0f0f033333333333333333333000033330000ffccffccccccccccff00ff0000000000ffffffffaaaaaaaacccccccc8888888805050000050500000505000005050000
  | 3, 0 => 0xffffffffffaaff00ffffffffffaaff0000003333000033330000333300003333ffffffffaaaaffffffffffffaaaaffffffffffffaaaaaaaaff00ff00aa00aa00fffff0f0fafaf0f0fffff0f0fafaf0f000000000fafafafa00000000fafafafa00770077007700770077007700770077ffaaffaaaaaaaaaa0000000000000000
  | 3, 1 => 0xf0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ffff0000ffff0000ffff00ffffff00fffffafffafffafffa0000000000000000f0f0f0f0f0f0f0f0f0fff0fff0fff0ffffff0000ffff0000f0f00000f0f00000005500ff005500ff005500ff005500ffffaa0000ffaa0000aaaa0000aaaa00000000000000000000ffff0000ffff0000
  | 3, 2 => 0xaa888888aa888888aa888888aa888888ffccffccaa88aa88ffccffccaa88aa88ff00ffffff00ff00ff00ffffff00ff00aaaaaaaaaaaaaaaaffffffffaaaaaaaa000000000000ffff000000000000ffffffff0000ffff0000ffaa0000ffaa0000fffff0f0f0f0f0f00000000000000000fffaaaaafffaaaaafffaaaaafffaaaaa
  | 3, 3 => 0x5500550055005500000000000000000055ffff0055ffff0055ffff0055ffff005500550055005500ff00ff00ff00fff0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f50000ffff0000ffff0000fffffffffffffffffffff0f0f0f0ff00ff00f000f00000fa00fa00fa00fa00fa00fa00fa00faffff0000ffff0000ffff0000ffffffff
  | 3, 4 => 0xf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cffffffffffffffffffffffffcccccccc0000000033333333ffffffffffffffff00000000ffffffff00000000ff00ff00ffccffcccccccccc0000000000000000aaaaffffaaaaffffaaaaaaaaaaaaaaaaaaaaaaaa88888888000000000000000000550000005500000055000000550000
  | 3, 5 => 0xffffccccffffccccccccccccccccccccfffffffff0f0f0f0ccccccccc0c0c0c000000000555555550000000000000000000f000f0f0f0f0f000f000f0f0f0f0fffffff00ffffff00ff00ff00ff00ff00f0f0f0f0fafafafaf0f0f0f0fafafafa00000000005500550000000000550055ffffccccaaaa8888ffffccccaaaa8888
  | 3, 6 => 0xaaaaffffaaaaaaaaaaaaffffaaaaaaaafffff0f0aaaaa0a0fffff0f0aaaaa0a0f0f0fffff0f0f0f0f0f0fffff0f0f0f0fffafffafffafffafff0fff0fff0fff0ffaaf0a0ffaaf0a0ffaaf0a0ffaaf0a0ffffccccccccccccffff000000000000fffafff0fffafff0fffafff0fffafff00055005500550055ffffffffffffffff
  | 3, 7 => 0x555500000000000055550000fffffffff0f0f0f0aaaaaaaaa0a0a0a0aaaaaaaaaaaaaaaaaaaaaaaaa0a0a0a0ccccccccccccccccffccffccffccffccffffffffffaaffaaffffffff00000000000000ff000000ff000000ff000000ffffffffffffffffffffffffffaaaaaaaaffaaffaaffaaffaaf0a0f0a0f0a0f0a0
  | 3, 8 => 0xa0a0a0a0a0a0a0a0000000000000000aaaaaaaaaaaaaaaaffaaffaaffaaffaafffafffafffafffaf0f0f0f0f0f0f0f0ccccccccccccccccddddddddddddddddffffffffffffffffffaaffaaffaaffaaffaaffaaff88ff88ffaaffaaff88ff88ffffffff55550000ffffffff5555000055555555555555555050505050505050
  | 3, 9 => 0xffaaff00ffaaff00aaaa0000aaaa0000fffffffffafafafafffffffff0f0f0f0ff00ff00ff00ff00ff00ffffff00ffffcccccccccccccccc0000cccc0000ccccffaa0000aaaa0000ffaa0000aaaa0000ffffffff00000000ffffffff00ff00ffaaaa888888888888aaaa888888888888cccccccccccccccccfcfcfcfcfcfcfcf
  | 3, 10 => 0xaa88aa8888888888aa88aa8888888888ff00ff00ff00ff00ff00ff00ffffffff00000000050505050000000005050505ffffffffffaaffaaff00ff00ff00ff00ffffff00ffffff000000000000000000fff0fff0f0f0f0f0ff00ff0000000000ff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00
  | 3, 11 => 0x5555ffff000000005555ffffaaaaaaaaaaaaffffaaaaaaaaaaaaffff00005555555555550000555555555555ffaaffaaffaaffaaffaaffaa00000000ff00ff33ff00ff33ff00ff33ff00ff33ffffffffccccccccf0f0f0f0c0c0c0c0aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbb00aa000000aa000000aa000000aa0000
  | 3, 12 => 0xfffafffafffafffaff00ff00ff00ff005555555555555555555555550000000000550055555555550055005555555555ff55ff00ff55ff00ff55ff00ff55ff00ffffffffaaaaaaaaffff0000aaaa0000fffaf0f0fffaf0f0fffaf0f0fffaf0f0fff0fff0fff0fff00000000000000000000000005555555500000000ffffffff
  | 3, 13 => 0xff00ff00ff00ff00ff000000ff0000aaaaffffaaaaffffffffffffffffffff00000000777777770000000077777777aabbaabbaabbaabbaabbaabbaabbaabbffccccccffcccccc0000000000000000ffff0000ffff0000ffcc0000ffcc0000f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffffaaaa0000aaaa0000aaaa0000
  | 3, 14 => 0x33333333333333333333333300000000f0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f500ff00ff00ff000000ff00ff00ff0000aaaaaaaaaaaaa0a0aaaaaaaaaaaaa0a0fafafafaf8f8f8f8fafafafaf8f8f8f8ffffffff55555555ffffffff00000000ffffffffffffffffccccccccccccccccfffffafafafafafafffffafafafafafa
  | 3, 15 => 0xf0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f50000ffff0000ffff00ffffff00ffffff00ff00cc00ff00cc00ff00cc00ff00ccaaaaaaaa888888888888888888888888aaaaaaaaaaaaaaaaaaaaaaaaffffffff55555050555550505555505055555050fffffffffffff0f0fffffffffffff0f0f0f0f0f0f0f0f0f0f0f0fffff0f0ffff
  | 4, 0 => 0xff00ff00ff00ff00ff00ff00000000f0f0f0f0f0f0f0f00000f0f00000f0f000000000333333333333333333333333ffaaffaaffaaffaaffaa0000ffaa0000ffaacc88ffaacc88ffaacc88ffaacc8800000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafafff000000ff000000ff00000000000000
  | 4, 1 => 0xffffffffccccccccff00ff00cc00cc00aaaa0000aaaa0000aaaaaaaaaaaaaaaaffffffff00550055ffffffff00550055ffffffffffaaffaaffffffffff00ff00ffffff00ffaaff00ffffff00ffaaff00ffffffffffffaaaaffffffffffffaaaa0000ffff0000ffff0000ffff00000000bbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaa
  | 4, 2 => 0xffffffffffffffff0000ffff0000ffffffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000aaaabbbbaaaabbbbaaaabbbbaaaabbbb55555555555555555555000055550000ffff0000ffff0000aaaa0000aaaa000055555500555555005555550055555500fff0fff0f0f0f0f00000000000000000
  | 4, 3 => 0x5555555555555555ffffffccffffffccffffffccffffffccfffcfffcfffcfffcfffcfffcfffcfffcffffffff888888888888888888888888f0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3ccccffffccccccccccccffffccccccccff000000ff000000ff00ff00ff00ff00aaaaaaaaaaaaaaaaaa000000aa000000
  | 4, 4 => 0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffffffffeeeeeeeeffffffffeeeeeeeefffffffffff0fff0fffffffffff0fff0ffffffffffffffffffffaaaaffffaaaafffffffffcfcfcfcfffffffffcfcfcfc000f000f000f000f000f000f000f000ff0f0fffff0f0fffff0f0fffff0f0ffffffccffccffccffcc0000000000000000
  | 4, 5 => 0xffffffffffffffffffffffffff00ff00ffffaaaaffffaaaa0000000000000000ffffffffffccffccffffffffffccffcc00ff00ff00ff00ff0000000000000000ffffff00ffff0000ffffff00ffff000000000000ffff000000000000ffff000000000f0f00000f0f00000f0f00000f0f00000000000000000f0f0f0f0f0f0f0f
  | 4, 6 => 0xffffffffffffffffffffccccffffccccfffffffffffffffffcfcfcfcfcfcfcfc00330033003300330033003300330033fffffcfcfffffcfcfffffcfcfffffcfc00000000ffffffff000000000000000000000000000000003333333333333333ccccffffccccffffccccffffccccffffffffffffffffffffff00ff0000000000
  | 4, 7 => 0xfff0fff0fff0fff0f0f0f0f0f0f0f0f0fffffff0fffffff0fffffff0fffffff0ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00ffccffccffccffccccccccccccccccccffffff00ffffff00ffff0000ffff000000005555000055550000555500005555ffeeffeeffeeffeeffeeffeeffeeffee
  | 4, 8 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffffffffffffffffffff00ffffff00fffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0fffff0f00000000000000000fffffffffffffffffff0fff0fff0fff0ffffffffffffffffffffffffffff0000fffffffffffffffffffff0f0fffff0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc02004004
  | 5, 0, 0 => 0x300a0040005541205c010001550300b0641802140305c01000045058050040005540c0080100014504c1202c05021411018050001050300f0280102140c038050340850300b0280902140701805000045
  | 6, 0, 0 => 0xc0b80b0141c0218000302d0140d000086000110300b05c270218000300b0142c0ac0860000c0a8170600102180002c0508018070086000070300b028000218000300b0a4180a00860000c02c0509c260218000300b094240600860000c08c050040008980002c2108018004086000060141807c000798000300b074180700860000c05c180701b02180003017004000541a6
  | 6, 0, 1 => 0x420300b0143402180002c05060411000860000c0fc3e004000218000483d014010000860000c0f0180043b0218000300b05c3a0600860003902c05000080118000e00c0141806c086000070480b01437021800030170d8180040860000c02c35034340218000440c0142806c0860000c02c330c8180218000300b028000c40860000c02c25028010218000300b0c0050bc086
  | 6, 0, 2 => 0x490300b028010018000440712c0b0140860000c05c010000405180012805004000501a60000c0143e0601c0218001240c02c05120186000070480b094050218000303f014470040860000c02c460601c0218000302a0fc050040860000c014181141b021800030210f8180040860000c02c440601c10d80002c170601c10008600006014010001e0698000300b05c1809c086
  | 6, 0, 3 => 0x300b0385406001021c0003005060010005360000c148170601c0218000440c02c27134086000510300b014011418000302a060011340860000c01805060000418000480b0144f0000860000c0a8050603102180001c4e02c050000460000c0601c1341b0218000300b05c0d0d00860000c0f0290600102180001c1202c00134086000070302a014180218000300b00400130086
  | 6, 0, 4 => 0xc02c0a0045b0218000300b1681800408600049030050601c06d8001640c0141806c0860000c02c050605802180002c0506028100086000110300b05c1c0218000483902c050000860000c02c0515c080118000300b0e8181340860004901c1202c050018000443902c050000860000c01456060010218000440c02c051040860000c02c05070260218000480b01400154086
  | 6, 0, 5 => 0x70301711c180218001880b15018070086000071841202c0502180003060014010000460000c02c5f028010218000303f05c47004086000490440c02c0509d800030170602806c086000120300b0145e0218000302a0fc170040860000b0601c134400218000440c02c050045d6000490302a0141800580003005060011700860000c02c1809c4d0218001440c02c05070086
  | 6, 0, 6 => 0xc02c171a8180218000302a014180700860000c1a40506001021800030050606806c086000070480b0145b02180003017060000546760000c02c0506001175800030290606606c0860000c19405060010218001240c02c050e81860000c02801000080518000300b028010d0086000641240c02c050618000300601418070086000510300b014630218000300b03434134086
  | 6, 0, 7 => 0x110300b014081c98000443902c17000086000111c40b014010218000300b014010107060000302c05004000118000300b014180206f6000110300b014280218000440c1b8050040860003902c05000260218000446d0e40b0140860004902c050601c1018001640b014181000860000c02c6c004000218000300b0c005070086000490300b0141809d800030171ac18004086
  | 6, 0, 8 => 0xc02c7a014010218000300b1e4180700860000c1e0051dc010218001d805004000541a6000750480b014010218000307402c050040860000c02c330280002180001c1202c050d00860000c028010001b0218000300b0fc05070086000110300b0704d0218000300b0142c0700860000c02c05060341cd8001240c02c050343460000c0a4180701b0218000440c02c0515c086
  | 6, 0, 9 => 0x111640c02c050218000300b028000206760004a01418204000518000443902c05200086000110307f05c010218000480b014010001560000c0141806c081f980001805060000786760000c02c3f1f4010218000300b05c181040860000c060281341b0218000444e02c050001060000c1b805060010218000300b05c181f0086000490301711c180058000300b1ec01000086
  | 6, 0, 10 => 0xc01805004000118000307f05c180040860000c1e00521c000218000300b21801000856000110e40b094050218000300b0fc051f00860008401418004000218000300b20c0506008600049030050602806d80002c0a0040010008600082030170601c021800030050a01b0201a600007048050001b0218000302a014181040860004a014180001419d800124110300b0141c6
  | 6, 0, 11 => 0x490300b0141818d8000448e02c050040860000c02c8d060080418000300b230240600860000c02c17060280218001380b014180701e60000c0143a0601b0218000308b038050600860008a0443902c050218000308902c050600860001100c17004000218000300b0fc170700860000c22005060000518000443902c001340860003902c050b0000218000440c0142706c086
  | 6, 0, 12 => 0x511240c02c050718000440b014271000860000c0140d0d01b0218000300b014181a00860000c02c29060660218000a805060011000860000c02c180703b021800124110e40b0140060440c02c050d008241c000300b2300a0040860000c23c050601c051800014180701b1000860000c02c3f0c801021800030050602706c0860000c02c181044d0218000302a01418020676
  | 6, 0, 13 => 0x110300b014950218000300b014270200460000b0143a060400218000300b060010009460000c0cc1711c180218000300b24c05060086000490300b014181058000303c0140d0040860000c02c0a004082498000300b0fc171f00860000c02c8305c180218000303d014180700860000c0a4180a01b02180003047060012440860000c02c210140d02180002c4a01418070086
  | 6, 0, 14 => 0xc014282641b021800030050606606c08600082058050040002180003017060000401460000c02c180a04d0218000300b2601807008600011030050701b0218002380b014010980860000b0141809c400218001280525c010001460000c014182581b0218000300b02801000086000511240c02c0518d8001240c02c170601c6000590300b05c180218000300b0a418070086
  | 6, 0, 15 => 0x490300b014180a18000300b01418280736000110300b0143a02180005c47060011000860001102c050009f02180001c1202c050000860000c02c050609e0218000302e02c052740860000c02c170600827180002c0503434100086000110302a0140102180001c1202c050209260009b0300b0140d0218000300b008010000860000c2680b014340218001d80506000054676
  | 6, 1, 0 => 0x640300b01418021800030170601c0201460008204817004000218000300b0cc7d0600860000c29418004000218001240c02c180704d6000590300b0604d0218000303f218010001460001102c0507040021800030a4014180007360000c02ca3014180218001b40c02c0a0040860000702c05000a20218000302a014180040860000b014180040028580001c1202c05280086
  | 6, 1, 1 => 0x110301711c010218000300b0fc24000086000071b41202c0502180020876014180700860000c02c05004ab069800030aa0141800400600006014a9004000798000300b2a0180700860001202c05000080418002080c028010000860000c29c170600102180003005060a606c0860009b0480b01401021800014180a01b1000860000c02c0507008011800044390140006c086
  | 6, 1, 2 => 0x70480b05c000218000440701805000086000491640c02c05061800030050604106c0860000c2bc05004000518000300b0601c244086000ae03017060010218000300b028010dc0860000c02c44060012b5800030ac01418000106
  | 7, 0, 0 => 0x110300b05c0116c08700012030050040006c0870006d0308f014180041470000b05c01000991000870000c02c1807c001340870000c014b30600106c0870000c02c05004b20201a70006d014180041b100087000b10440c02c050040870008a0440c02c011340870004e01805060010001e70000702c050605b100087000000300b0140d0d00860000712c0c02c05060087000490300b01418004b070000c02c2106001134087
  | 7, 0, 1 => 0xc02c0500099020ba70000c02c05004002e40870000b01420060000206770000c02c1706001020507000490300b014012e00070000c02c050601c1340870000c02c05004002dc08700049030050600116c1b70008203017200180040870000c02cb6014180dc08700049044070300b0140070000c02c4400400264437000b50300b0141800008700007030050009906c0870000c02c01134b40201a7000490300b0c005004007
  | 7, 0, 2 => 0xc02c05300180040870000c0143e00400264087000bf02c05060010000870000c02cb601480060087000490300b06001134b470003902c05060000201e70000c2f80b01418000087000490300b01418004b270006d0300b060010ec0870000c02c050602806c087000490300b2f405060017000110e40c02c050000870000c02c05060bc1540870000c22c0b014342640870000c02cbb014180c40870000c02c4600400264087
  | 7, 0, 3 => 0xc02c05060013100870000c23c050600130c1470300b01805060010d00880000c3080b014180209270000c110180040006c437000510300b0140116c0870000c23c17060010001470000c14817060010d0087000110300b01401000227000c103017060010000870008a0300b0141809c0870008a01c0c02c0506008700017060010001b100087000490300b014a90040070000c02c05060370201070000c0b80b01400020677
  | 7, 0, 4 => 0x301711c180040860000c22c050603406c087000490440c02c250140170000c014000c49906c0870000c118180040006c0870000c02cc9014180040870000c014180001b020ba7000c51240c02c05060c870000c02c17060c70000870000c02c05060550209270000c094050049906c08700082030c601418004087000070300b01408068927000c51240c02c050009970000c0a4010001b0201a7000070300b060a0134087
  | 7, 0, 5 => 0xc014182c81b0206770000c02c05340180700870000b0600116c4d1000870004b0300b060011340870000c02c3f05c010dc0870000c02c05004990207070000c02c05200180201070000c02c05060cf0000870000c01418004ce06c0870000c02c33014180209270000c02c05004993340870000c3300b014010201a7000821d80506001328087000490440c02c050003170000c02c050600132c0870000b01418004ca100087
  | 7, 0, 6 => 0xd50300b01418004087000490300b01401000d470000c004002644d06c0870000c02c17004000208570000c02c050600834c6770004901c0c02c050609270000c02c8c01418020677000490300b014010d09970004903029060010001b70000c22c0b0840506008700011030d202c05000087000070300b014183440870000c2301706001020147000511246d0300b014017000070300b014470600870000c02c0500434098087
  | 7, 0, 7 => 0x110300b01480070087000110300b01401020da70000c02c3f05c800040870000726c0c02c050600870000c02c3205c18004087000490300b01418004d970008a0300b014180c4087000c51240c014180001b7000490300b0fc050040070000c014010d01b0201a70000c02cd80c8180040870000c35c0b014180040870000c02c050600135870700049030cc02c05060017000490440c02c010004d7000490300b0142c004007
  | 7, 0, 8 => 0xc02c21014010201a70000c02c05060001540870000c02c17374010000870000c02c3f218010000870008203017060000c40870000c22c3c014180040870000c02c4401418004707000110300b014810000870000c014180041b020707000110300b370050040870000c02c79004000201a70000c02c0536c010000470004e02c052a4010001e70000702c0506034100087000c52c4490300b0141870000c014180041b334087
  | 7, 0, 9 => 0x4e02c05060010dc1e7000b10300b014180040870008a0300b060011340870004903005060010d01b70000c014e00600106c0870006202c540600116c087000511240c02c170040070000c0f00506001020147000110301700400020147000df0300b014180c40870000c014182c82806c0870000c02cde060010dc0870007502c05060011000870000c014180040006c087000070300b05c180dc087000110300b05c010d0087
  | 7, 0, 10 => 0xc014e40040006c0870000c01418004e306c0870004901c0c02c05060007000070300b014770600870006d02c05060400206770000c02c01134080689270000c014800601b020677000490300b1e4180040070006d0300b05c010201a70000c02c7906001388087000513140c02c050000870000c02c17060870000870000c02c05060313440870000b128050600130c0870000c014970040006c087000e10300b01401000087
  | 7, 0, 11 => 0x440c02c05070086000490300b0141807c0070004e02c05200180041e700005060012c81b1000870000c3a0180040006c0870000c02c0506001020e7700049228110300b0140170001102c05004400209270000c02c05060000546770000b014010dc991000870000c018050600116c087000490300b08405060017000070300b05c800600870000c02c0500400398087000110300b01401020e57000120300b01400020677
  | 7, 0, 12 => 0xc02c0500408248ee70001101c4e02c05000087000490300b060011349270000c1481700400264087000ed03017060010000870000b0141800440020d37000491b40c02c170600170000c23c0506001000157000510300b014010d00870006d0300b0a4180040870000c02c180044d3440870000c3b005060010001470000c02c1706001020eb70000c02cea060010000870000c02c4706001134087000e90440c02c05004087
  | 7, 0, 13 => 0x490300b094050600170000c02c440600010c67700005060010dc1b1000870000b060010d04d1000870000c02c35004002640870000b01401264403640870000b05c18000400206770000c02c05060a01540870009b0300b06001134087000070300b014a00201a7000070300b014183c00870000c02c0506001000227000c51b40c02c050600870000c02cbb014010201a70000c02c25014180201070000c02c0506001020ef7
  | 7, 0, 14 => 0x490300b2ec050600170006d0300b014f40040870000b0140116c400201a70000c02c180004d0201070000c02c05060013cc0870004b0300b014010201a70000c02c46060000206770000c02c25014990206770000c02c17200180c40870000c02cf205c180040870000c05c18004080509270000c02c8c05c012640870000c02cf1014180040870000c02c0e01418004087000070300b318050600870000c23c05060010dc147
  | 7, 0, 15 => 0xc02c77060011340870004e02c050601f0001e70000c02c053e4180040870000c02c0500400020f87000c50300b05c180000870000c23c05200180041470000c02c18004e21340870000c3dc0b014010000870000c0143e060000206770000c02c18004370ec08700005200180041b100087000110300b014f6000087000110300b3d4050040870000c3480b014180000870004901c0c02c05060a070000c02c3f05c000c4087
  | 7, 1, 0 => 0xc02cfc0600113408700000030050602806c086000111b40c0140106c0870004902c050600116c4070004912c0c02c050600170000c02c002644d0206770000c0d4180040006c0870001101c0c02c0516c0870000b01400100fb0201a70000702c0500099100087000050600106c403640870000c02c0500408010927000110300b014013e80870001202c0500400100087000490300b060010004d70000c02c300140116c087
  | 7, 1, 1 => 0xc02c05060081c06770000c05c18004000201470000c02cde060000c40870000c02cc6014180c40870000c02c05060cd0206770000c02cff014180040870000c02c80060010ec0870004903005004002641b70000c094050601b0206770000c02c3c01401264087000070300b014180205070006202c54060010d00870000c014010001b0980870000c02c0506001020fe70000c230170600106c0870000c02c05004263f4087
  | 7, 1, 2 => 0xc02c0506001021037000070308f014180001470000b12805060010dc0870000c060001341b0206770000c02caf014010000870008203017004000201a7000511240c02c0500437700007014180001b1000870000c02c17060014080870000c01501060010000870000c01805060010d00870004e02c05060000c41e7001000300b014180040870000c02ca8060010209270004902c0506000100fb7000b11240c02c05004997
  | 7, 1, 3 => 0x110300b01401021067000821d80506001020927000492280c02c050600170000c02c05004000200470008b02c05060341000870000b014000c4991000870000c0f0050600106c0870000b0141800040020ba70000b094050049910008700011030170040006c0870440c02c05004000209080000c02cc6060011340870009b0308b02c050600870000c02c0506001414087000df0300b014010201a70000c02d0401418004087
  | 7, 1, 4 => 0x50f81800400100087000492080c05c180040070000c02cb6014000201a7000070300b060000ec087000110300b01401328087000511240c02c05200017000490300b014010689270000c4280506001000087000b11240c014180041b70000c02c05060000210970000c01486060010001470000c02c0506000420087000e90300b014180040870000c02d07014180040870000c02c05004d10201a70006d0300b06031134087
  | 7, 1, 5 => 0x490300b014470600170000c02c17004990209270009b0300b014010201a7000110300b0045b1340870000b004002644d1000870000c02c050b00116c0870000c02c05060004380870000c02c17004002e40870000c014180050d06c0870004937c0c02c050600170000c02c2505c180c40870000c0a4180045b06c0870010c1240c02c050600170000c02c050040042c0870000c0f405060010dc0870000b1280520018004087
  | 7, 1, 6 => 0x490300b2d8050600070000c02c3206001020437000070300b0c8050600870000c23c250141800414700051030050040006c08700005060000c41b1000870000c02c180044d0205070000c02c180049102092700025014180041b1000870000c014180051006c0870000c02c050610f4080870000c02c29060012c8087000c51240b014180004070000b014010d0400201a7000490300b01418004d170000c02c3f0140116c087
  | 7, 1, 7 => 0xc014184540006c0870000c02c18004004504370000c02c30014010d00870000c0140d0040006c0870000c02c170600144c0870000b0141800440020707000512c40c02c050040870000c02c05000080401a70000c02c05060004480870000c1e0050600116c0870000c0f405200180040870000c02c17004370201a70000c02ca825c010000870000c23c05060000c4147001111240c02c050600170000b0141800440334087
  | 7, 1, 8 => 0x111d40c02c050040870000c02c18000310ec0870011a0440c02c0500408700018004001341b1000870000b01497004001000870000c02c25060010ec0870000c14817060000206770000c02c054641800408700051124070300b0140070000c02c17460180040870004902c05060010d04070000b014e006001100087000490311702c05060007000110300b015160000870001101c0c02c050d00870004926c0c02c05060017
  | 7, 1, 9 => 0x6d0300b014181540870000c05c18004000211c7000071b40c02c050201a7000620300b0c818004087000490300b014180001070000c02c3305c180209270006202c54004002640870000b01480060400206770000c02c170611b0000870000c02c05060013e80870000c02c790600116c087000490300b05c180043770000c05c180041b0209270000c23c18004001341470000c02cc905c180040870000c02c29060010dc087
  | 7, 1, 10 => 0x70300b0151f0000870000c01805004002640870000c02c29200180040870000c02c0506001478087000490300b014770600170000c02c05000260206770000c02c05060010211d70000c02c8c05c18020677000490300b01418004e27000111b40c02c050206770000c02c4606001328087000c50300b014180dc087000070300b014180007370000c02c1831c001340870006d030050600106c0870000b014e400400100087
  | 7, 1, 11 => 0x62150180040006c087000511240c02c250140170000c0140006c080686770000c014180041b494087000c50300b014800600870000c02c0506000490087000490300b0fc170040070000c02c170600148c0870001103005004b206c0870000c48823014010000870004901c6d0300b0141870000c02d21004000200470000c0143e06001480087000110300b1fc05004087000490300b01400264677000490300b05c80060017
  | 7, 1, 12 => 0xc01418004c306c0870000c0a4180043406c0870000c02c05090180000870000c02c05061280000870000c05c180040006c0870000c02c17060001540870000c02c32060011340870000b014010dc4049c0870000c02c0506001498087000070300b05c000201a70006d0e40c02c050600870000c02cc6014010201a70000b01420060010209270000b12805060000c4087000511240c02c05000317000110300b01401020d37
  | 7, 1, 13 => 0xc02d2c2001800408700011030050043706c087000070300b06037134087000110300b004341340870012b0300b014180040870000c02c18004004a80870000c02c050b0010d0087000050803e060010000870000c02c3c01418020677000b10300b05c18004087000110300b05c000206770000c02c05060010210670000c02d29014180040870004e02c05004000781a70006d0300b014310201a7000110306001401000087
  | 7, 1, 14 => 0xc02c98060010dc087000b11240c02c05060677000490300b378180040070004901c0c02c170600070000c0f405060000c40870000c0b80b01401020927000490300b31805060017000000443902c05000086000070300b0a4180000870012f0300b014010000870000c02c3f014010d00870012e0300b01418004087000511240c02c010004d700049030050600006c6770008a0300b014180700870000c02c05004004b4087
  | 7, 1, 15 => 0xc02c17000310201a70000c02c2505c010201a70000b01401000400980870013503017060010000870000c02c050600102134700011030052000106c087000070300b200181340870000b01418004004cc087000070300b4c805060087000390300b05c18000087000491b40c02c050603170006d0300b0044d0201a70000c02d31060010000870004e02c05060013881e70000c02c1821c001340870000c02c0506130004087
  | 7, 2, 0 => 0x490300b014180045070000c02c05028010000870006d0300b01401020ee7000491b40c02c180044d70000c02c05060014e00870000c02c79060010d00870000c014180053706c0870001202c05004000201e7000490440c02c050045b70004902c05004002644070000c02c9820018004087000510300b014000206770000c0140116c9906c0870000c02c05004004d8087000820300b014180700870000b0940506040020677
  | 7, 2, 1 => 0xc02c054e8180040870000b06000134400206770000c02c0506001021397000070300b01418408087000490300b05c180003170000b01420390010000870000c02c012644d2d0087000490300b094170600170000c01418004b006c0870000c02c29060000c40870000c02c250a4180040870011a0300b014180040870000c23c05004000501a70000c02c05004b2264087000050040006c400201a70000c02c050604f0dc087
  | 7, 2, 2 => 0xb11240b01418004407000110300b01400020ba70000c02c010003b0201a70000c4f405060010000870000c014012e00006c08700049014180040006c4070000c02c80060311340870000c02d3c0140d0000870000c02c053002c0040870000c02c052001813c0870001101c0c0140006c0870000b0f005060011000870006d0301706001020147000c50300b094050600870000c02c050613b0000870000c0c0050040006c087
  | 7, 2, 3 => 0x6d0300b01401020047000c50300b060001340870000c02c17200180700870000c02c05060015080870000c06001134b406c0870000c02c25015410040870000c02c05060015000870000c01418004004fc0870000b014180050d1000870000c01418004b206c087000490300b0141831c0070000c02c7f014180040870013501418004004f808700082030170600116c0870000c02c1700400020ee7000110308b02c050d0087
  | 7, 2, 4 => 0xb014000c44049c0870000b01418005101000870000c02c1706081000087000070300b014990209270000c02cdc05c180040870000c014a90040006c087000490300b060010003b70000c02c32014010201a70000c0a4010009906c087000120300b014010209270000c02cc90fc0500408700011030050f8010000870000c02d44014180040870000c0f4050600150c08700111144490300b0140170000c02c0506001020d37
  | 7, 2, 5 => 0xc02d48014180040870000c02c0506037154087000c5124110300b014007000070300b014370201a7000070300b0143a0600870004e0300b014180001070000c18005060010000870000c018050600151c0870000c3300b014012640870000c02cb60141816c0870000c3080b014180dc087001461240c02c050600170005102c05004001000870000c2680b014010000870000c02c05060015140870006202c5406000020677
  | 7, 2, 6 => 0x70300b015180600870000c02c1706001020e57000110300b014010207070001100c0b014010000870000c05c180054b000087000490300b0c8050600170000c02c05060015280870000c0180506000020677000110300b014013340870000b12805004000201a70000c02c33014180dc0870000b014184540010008700011030050003106c0870000c5240b014180700870000b0140d0040010008700011030250140106c087
  | 7, 2, 7 => 0xc02c440600110c9270004901c0c02c05060377000490440c02c05004347000110300b014e000408700007030050601b0209270000c02c050605b0201070000c014010d09906c0870000c02d4f014180000870014e0300b014010000470000c02c17004000200470000b05c18004400209270000c02c05534180040870000c02c18005021340870000c3080b014800600870000c02c98060000c40870014c0300b01418280087
  | 7, 2, 8 => 0xc02c0554c180040870000c02c79004002640870000c5480b014180040870000c0f405004000201a70004902c4a014180040070000c02c33014800600870000c02c052cc180040870000c02d51014180040870000c330050600106c08700011030010004d06c0870000c21817060010001470000c0142c0040006c0870000c01401000d406c087000000300b05c180700860000c02c05200181540870000c02c0500400540087
  | 7, 2, 9 => 0xc02c3f05c0116c0870000c02c2506031134087000490300b014180700870004901c0c02c05200187001560440c02c050040870000c02c0506001554087000491b40c02c050041a70000c02c21014012640870000c1103e06001000437000490300b0141821c0070000c55005060010000870000c014180041b364087000110300b014800206770000c02c0506001020ab70000c02c46060010209270000c0fc050040006c087
  | 7, 2, 10 => 0xc564c6014180040870008203017060010d00870000c02d5801418004087000c51240c02c05060927000490315702c05060017000390300b01480060087000490300b01418000fb70000c02c012644d0209270000b01400100080686770006d0300b05c01264087000490303d014180040070014c030a4014180000870000c02ca80600130c0870000c02c05060012f00870000c2b005060010000870000c0143e06001020927
  | 7, 2, 11 => 0x4902c05060001006770000c02c1601401000087000490300b05c010001a70001102c0500437100087000b101c0c02c050600870008a0440c0140106c0870000601418004001000870000c02c29004000201a70000c02c18005131340870000c02cf505c180040870000c084050600106c0870000c02c30014000206770000b01418004c310008700007030050600006c0870000c02c010dc4d0201a70000c1e4180040006c087
  | 7, 2, 12 => 0x490300b060010dc4d70000b01420060014400870000c060011341b0209270000c05c18004000201570006d030170600106c0870000c02cb6014180d0087000c50300b014000201a70000c02cbb014012640870015a0300b014010000870000c02d040c0050040870000c02c05060013380870000c02cde0600116c087000070300b05c1816c0870000c02d18060011340870000c02cde060870000870000c0141807c0006c087
  | 7, 2, 13 => 0x4b0300b014012640870000c02c05060010215c7000070300b094050201a7000110300b484010000870000c02c05004002880870001102c05200011000870000c56c3c01418004087000490300b0a4180040070000c0143e060010000870000c1483c014180040870004e02c050600116c1e70000c02c05060b20206770000c02c4439001000437000070300b014a02640870000c02c0500437020ee7000490300b01480060317
  | 7, 2, 14 => 0xb10300b014180c40870000c2ec050600106c0870000c02c1800523134087000110300b094050206770000c01418004005740870000c02c05060013340870000c0143e390010000870000c02c05060340201070000c05c1800437020147000490300b200180044d70000c094050600106c0870000c02d2c004000201a7000c51240c02c050600070000c02c17060004900870000c02c25014181540870000b0140116c99100087
  | 7, 2, 15 => 0xc060010004d06c0870000c0a4180001b0206770000c3d42a014180040870000c02c180004d154087000490300b4b0180040070000c02c05060000215f7000070300b0004d0201a70004901c0c02c250141870000b01400264403ec0870000c02c2405c180000870000b01418004b01000870000c02c05060b20a00870000703005060a006c0870000c02c050615e0c40870000c02c05005020201a70000c02c0506001020707
  | 7, 3, 0 => 0xb014012e000100087000b10300b06001134087000390300b094050600870000c02c98004000201a7000110300b0004d0206770000c0fc1700400020147000050600116c1b1000870004b030050600106c0870000c02c050b0000206770004902c05004001012770000c02c3f05c010d00870000c02c17060013280870000c02c0500437020047001600300b014180040870008f12805060010001470000c05c8006001020147
  | 7, 3, 1 => 0xb01418004b2100087000490440c014010001b7000070300b01400020ee70004901c0c02c180004d70000c14817060010209270000c02ce806001000087001560300b014180040870000c02c25014310201a7000110300b0f0050040870000c02d6201418004087000495840c02c050040070000c02c3f014000206770000c23c050600116c1470000c22c2d01418000087000490300b014180050270000c3300b01418020677
  | 7, 3, 2 => 0xc02d66060010000870000b014a900400100087000390300b060001340870000c02c0506165000087000df0300b014012640870006d0313d014180040870000c02c180045b0ec087000490300b260180040070000c02ca8060010dc0870000c0a41800400590087000820301700400264087000b1124110300b014017000050600006c403ec0870000b36020060010000870000c02c0520001020047000490300b58c05004007
  | 7, 3, 3 => 0xc31805060010201470000c02c000c44d0201a70000c02cde060010d00870000c02c0a05c01000087000070300b05c180d00870000c02c0513c000201a7000490300b094050603170000c02c250044d0201a7000b51240c02c05060007000070300b0156a0000870000c02d6901418004087000070300b37005060087000110300b014014340870000c22c0b0d4180d00870000c02c05061680c40870000c59c0506001000087
  | 7, 3, 4 => 0x16e0300b014180000870000c02c05060015b40870000c02cb601400264087000821d805060010dc087000750300b05c180040870001102c05000311000870004e02c05060010d01e7000490300b014012649270008a030050600106c0870000c02c05060010216c7000110300b014014400870000c02c79060000206770000c02c05004993440870000b01418004005ac1e70000703017060000201470000c02c0500426020927
  | 7, 3, 5 => 0x490300b060000c44d7000490300b0141813c007000070300b01418020e57000110300b015150000870000c02c2501401020ee7000490300b094180044d70000c02c05004005c80870000303017060010000870009b0300b01401264087000490300b014010dc1a70000c02c18004005c40870000c0140106c08068927000110317002c050040870000c01418004005bc0870008a0440c02c050206770000c02ca820018004087
  | 7, 3, 6 => 0xb128050600116c087000821d805200180040870000c02d7401418004087000511240c02c050045b70000b01401000d4100087000c11240c05c180040070000c02c05060015cc0870006d0300b05c18020677000070300b014000200470000702c05060400209270000b014010d099100087000df030050600106c08700029060010001b1000870004e0300b01418070087000490300b014180051370000c02c0500031020ee7
  | 7, 3, 7 => 0xc05c18000310201470000c02c010004d020ee70000c09417060010201470000c2d8050600006c08700049030050600106c927000495d80c02c050600070000c05c18004b206c0870000c02c18004372440870000c02c05000990201070000c02d21060010000870000c01418004d106c087001750300b01418004087000110300b05c010209270000c014470600106c0870000c02c1700437264087000490300b01518060017
  | 7, 3, 8 => 0xc02c05060005ec08700005060010d01b1000870000c02cbb014180206770006d0480c02c050040870000c02c44060014404370000c0f4050600116c0870000c02c800601c1340870009b030050600106c0870000c3080b014000201a70000c02c055e8180000870000c02c05060015e40870000c02c05060015e00870000c02c05060015dc0870000c02cc90fc170040870000c02c1706001020d370000c02c0500400098087
  | 7, 3, 9 => 0xc02c05000310200470000c014180001b0201070000c02c3305c180dc087000490300b014180052370000c02c05060005f40870000c02c055f0180040870000c02c25014010200470000c02cde0600144c0870000c05c180043706c0870000c02c33014000201a70000c02c18204001340870000c02cdc060011340870000c23c05060010d01470000c02c80060012440870000c02c05000550201a7000071b40c02c05264087
  | 7, 3, 10 => 0xc02c18004340ec0870000c22c0b0140d0d00870000c0143e060014400870000c02c3c014180040870000c02c05060010218070008a0440b01401100087000070300b3d4050600870000c02c170045b0201a70000c02c05060005fc08700049030c202c050600070000b08405060011000870000c02c050055e0201a70000c02c1706001528087000510300b014010209270000c02c05060005f8087000b10300b014010201a7
  | 7, 3, 11 => 0xc02c05610180040870000c05c800600106c087000490300b0cc050600070001103006014010000870000c02c180044d020e570000c4a4290600106c0870004903005060010001b70000c60c0b014180040870000b01418004406080870000c014770600106c0870000c01418004e206c0870000b0141807c001000870000c02c0506001604087000490300b01418000557000110300b0140130c0870004901c0c02c050001a7
  | 7, 3, 12 => 0x70300b05c002640870000c02ca8060000c40870000601418004000201e70000c02cc601401264087000490300b014180055e70000c0fc170040006c087000390300b014000201a70000c02c1d20018004087000120300b05c01000087000071b40c0141806c087000b11240c02c05060017000490440c02c050006770000c02c010004d0200470000b06001134400209270000c02c3305c800600870000c014002641b020677
  | 7, 3, 13 => 0xc02c05005680201a70006d030050f8180040870000c02c050603461808700185030050600106c087000490e40c02c05060007000821d805060000c4087000510300b01401000087000c50300b0141816c0870000b01420060010dc0870004e02c05004002641e70006d0300b014312640870006d0300b01418020ba7000490300b05c180045b700051314490300b014007000000300b0601c1340860000c02c290600116c087
  | 7, 3, 14 => 0xb01420200180040870000c318050600106c0870000702c05060a01000870006d0300b00499134087000110300b0141809c087000490300b014000c41a70004a0141800400020147000c103188014180040070000c02c0506000040147000490300b094050041a70000c5c00b014180040870000b12805060010d0087001870300b014180040870000c02cf5014180c4087000511240c02c050043470008a0300b01418020677
  | 7, 3, 15 => 0xc02c1700031264087000110300b014012c00870008a0300b014010200470000c02c1706000020ba70000c02c05060016280870000c02c2505c012640870004e014180040006c1e7000df0300b014180206770006d030050603106c087000c51246d0300b0141870008203017060000206770000c02c05060016240870006202c54060010209270000c378180040006c08700007030170600006c0870000c0b80b014010dc087
  | 7, 4, 0 => 0x11030050045b06c087000070300b0605b13408700005004002641b1000870000c0f817060010000870000c0b80b014800040870000c3603e060010000870000c01805060010209270000c02c05060d1020677000490300b004001341a70000c0f405060010d00870000c02c18000312440870000c02cf5060011340870004b02c0506001100087000490300b014180056870000b0140116c4049c0870000c22c0b05c180d0087
  | 7, 4, 1 => 0x110300b014012c80870000c02c17004340201a700049030f702c050040070000c02c0563c010000870000c02c980600116c0870000c02cdc014010201a70000c02c76014180700870000c014180041b0205070000c63805060010000870000c02c05060010218d70006d030180044d06c0870006d0300b014970040870000c02c05630010000870000c23c05004002641470000c05c1862c01000087000490440b01401000407
  | 7, 4, 2 => 0x490300b370050600170008a02c05060011000870000c02c17060010207070000c02c0500400021917000490300b014800601c7000590300b014800600870000c02c01000990ec0870000c02c17060013340870000c14817060014340870000c05c180003106c0870000c02d90014180040870000c094170600106c0870000c05c01000080501a70006d0300b014e4004087000490300b01401000ee7000c51240c02c17060007
  | 7, 4, 3 => 0xc02d96014180040870000c654180040006c0870000c02c1725c010000870000b01401100080689270000c01805060010000870004903017060010001470000c0a8d801418004087000490300b05c18004347000496500c02c050600170000c02c17380180040870000c02c0500408068e570000c02c29060010d0087000071d40c02c050600870000c05c180040064c0870000c6480506001000087000490300b01418204007
  | 7, 4, 4 => 0xb01418004d1100087000120300b014010dc0870000c060010003b06c0870000c02c30014010209270000b01447060011000870000c02c18004ca1340870000c02c3f05c000206770000c02c17390010000870000c0141711c180040870000c02c330141865c0870000c02c1720018020677000c50300b014180d0087001001240c02c050600170000c02c32014012640870000c0141831c0006c0870000c02c050604f16c087
  | 7, 4, 5 => 0x1640c02c050600860000c02ca8004000201a70000b12805004002640870000703005060b206c0870000c02c0566801000087000490300b014010000470004902c05060011009270000c02c180044d6640870000c02c35034010000870000c66005060010000870001101c0c02c05020927000070300b01437264087000490300b01418004e570000b01420060000c40870000c02c3f1100100008700011030290040006c087
  | 7, 4, 6 => 0x490300b2a0180040070000b05c18004371000870000c0f405004002640870000c02cde060000206770000c02cc601418020677000821d805004000201a70000c0b80b014000c40870000c02c05060016740870000c0c8050600106c0870000b014010d04049c0870000c02c05060014dc0870000c02c05670010000870009b02c0506001100087000070300b01418020d370000c014180040066c087000001240c02c050601c6
  | 7, 4, 7 => 0xc02c46060010dc087000750300b060011340870004a014180040006c087000491b40c02c050049970000c3080b0141816c0870000c02c2111018004087000511240c014010001b70004e02c05060000786770000c02c44060010dc43700007030050603706c08700011030050043406c0870000b0141800040020107000070300b060341340870006d0300b014010980870000c0a805060010000870000c02c0506001678087
  | 7, 4, 8 => 0xb05c80060011000870000c02c330141816c0870004920876014180040070000c014182c83106c087000110300b084050040870004902c05060010004070006d030050041b0201a70000b01477060011000870000b01418004e2100087000490300b014010012770000c0141821c0006c0870000c02c050605b154087000512c4490300b014017000070300b0145b0201a70000c02c05060010219f70000c02c98060010d0087
  | 7, 4, 9 => 0x6d0300b0604d0206770000c02cbd01418004087000110300b0141f0000870000c0143e060010dc0870000c02c01000910201a70000c02c0506031020d370008203017060013280870000c02c44014180700870000c02c44200180044370000c01418005a206c0870000c02c8c014180c4087000490300b3d40506001700007030052001806c0870000b01400264400206770000c02c0506008041a170000c02c0506001680087
  | 7, 4, 10 => 0x491b40c014180041b70000c02c2505c180206770000c02c17004000980870000c014180001b3ec087000110300b0044d0209270004901c0c02c050605b70000c02c010dc991340870000c02c050b0010209270000c02c46200180040870000c02c0520018020ba7001a50300b014180000870000b01418004006900870000c02c0506000021a370000c02c05060012c8087000070480c02c050000870000c0a4180041b020927
  | 7, 4, 11 => 0x1a60300b014180001070000c05c010001b0201a7000c50300b014002640870000c0143e20018004087000490300b060010009170000c23c05060810001470000c02c180044d020d37000070300b014182f008700007030ac014180000870000c02c050604f0d0087000490300b05c01000997000c51240c02c050603770000c02c3f014010209270000c02c29004002640870000c060012c84d06c0870000c23c0506001050da7
  | 7, 4, 12 => 0xc6a00b01418004087000120300b014000c4087000120300b094050040870000c02c3c05c180040870001101c0c02c05280087000511b40c02c050040870006d02c05060311000870000c014800603106c0870000c060010dc4d06c087000c51240c02c052001870000c02c050040069c0870000b31805060011000870000c23c05060000506770000c02c3305c000201a7000050600006c40020677000c50300b01418320087
  | 7, 4, 13 => 0xc02c0506001021ad70000c02c05004006b00870006d0300b0140d0040870000c02c050601c020147000820480b014010000870000c6ac17060010000870000c02c180003b020677000490300b0cc170600070000c02c0116c4d0201a70000c02d2c004002640870004903017060010001b70000b015aa060011000870000c02c05060016a4087000070300b094052640870000c0a4180040006c0870000c02c7906001020927
  | 7, 4, 14 => 0x4b02c05060010201e70000b01420004000201a7000c52c40c02c050600870000c02c05061af0d00870000c02c1706001434087000490300b01418004ca70000c200180044d06c0870000c0f8180040002043700007030050f8180000870000c02c05005022640870001102c050045b1000870001112c0c02c050040870300b1e05406001000088000c5030050600006c0870000c02c05005ae000087000b11240c02c17060017
  | 7, 4, 15 => 0xc02c05060341540870000b05c18000311000870000c23ca806001000147000070300b014340201a70000c02db4014180040870000c02c17060014400870000c02db3014180040870000c02c050045b020ee7000490300b0600116c4d70000c02db2014180000870000c02db1014180040870000c3080b014180d0087000070300b00099134087001b00300b014180040870000b0141800440020507000120300b00400134087
  | 7, 5, 0 => 0x70300b014180207070000c02c17034010000870000c02c2501418020ba70004902c0508018004007000750300b014010201a70000c01418005b706c087000070300b014183340870000b12805060810000870000c02c33014180d00870000c02c44060000c44370000c4b0180040006c0870000c6d80b014180040870000c015b50040006c0870000c02c980040026408700007030250141806c087000510300b05c01000087
  | 7, 5, 1 => 0x70300b014e00600870000c02ca7014180040870000c05c180045b0201470000c05c18004006e80870004e0300b01401000047001b90300b01418004d370008f01418004001001470000c02c05061b80040870000b12805060000206770000c014180050206c087000511240c02c050006770000c02c46060000c40870000c02c1706115000087000620303e060010000870000c02c2501431264087000050040006c4049c087
  | 7, 5, 2 => 0xc02c05060016fc087000491d40c02c050600170000c4880b014e00040870000c0143e060000c40870000b0141831c001000870000c094050f8180040870000c02c05004006f8087000110300b014016f408700007030180004d06c0870000c14817060010dc087000070300b014970000870006d0300b01408068677000490300b6f0050600070008a0440c02c05004087001bb0300b014180040870004901c0c02c05060347
  | 7, 5, 3 => 0xc0f40506000020677001c10300b014180040870000c014012c81b0201a70000b060010003b100087000070300b014e4000087000820303c014180040870000c22c0b060341340870000c02c000c4991340870000c260180040006c0870000c02cf5014180700870000c02c05060017000870000c02c0513c002640870000c02c180004d020ba70000c02c2500499134087000490302e02c050040070000c02c050600027c087
  | 7, 5, 4 => 0xc02c05061c4000087000110300b014013440870000c0f818004001340870000c02c05060313340870000c02dc301418004707000110300b014470040870000c02c0500437098087000491b40c02c050606770000c14817200180040870000c02c050040834c1a70000c094050603106c0870000c02c8c014010201a7000070300b708050600870006d03006014180040870000c02c050045b020047000c51240c02c25014187
  | 7, 5, 5 => 0xc094180044d06c087000490300b230050600170000c02c2501497004087000c51240c02c180004d70000c014010dc1b0201a70000c02c010d04d0201a70000c02c35200180040870000c02c17000080686770004903005060012c81b70000b0c805060011000870000c02c0571418004087000490440c02c050049270000c02c0506031020707000490300b01418004b47000490300b014010dc9970000c014012641b020927
  | 7, 5, 6 => 0xc02c180044d0207070000c02c05061c80000870000c02c170600130c0870000702c05060371000870001102c05004341000870000c02c180044d3340870000c02c05200010980870000c02c05004083b9c770000c014180051306c0870000c02ca80600116c0870000c060000c44d06c087000490300b718050600170001126c0c02c05004087000ae0300b01418004087000490300b01418004d370000c0141813c0006c087
  | 7, 5, 7 => 0x6d02c05004400201a70004903005060010dc1b70000c02c0500434020ee7000490300b060010d04d70000c02ce006001134087001ca02c05060010000870000b0141821c001000870000c3080b01418724087000110300b01400020107000490300b05c18000677000110300b05c010dc0870000c02c29060000206770000c01817060010000870000c015180600106c0870000c02c25014e4004087000511240b01401000407
  | 7, 5, 8 => 0x490300b0140116c1a7000110300b014013880870000c02c800604d0206770000c02c05000991540870008203017060010209270000c02c05004000541a70000702c0520018100087001ce0440c02c050040870000c02dcd060010000870000c02c97004001340870000c014180001b7300870000c02dcb014180040870000c02c0506034020907000821d8050600116c0870000c3080b014002640870000c02c3305c1865c087
  | 7, 5, 9 => 0x6d0300b014012e0087000491b40b014180044070000c05c18004340201470004903005200180041b70000c05c1800400021d370000c02c050055e2640870000c02c0574801000087000b10300b01401264087000110300b05c800040870000c02ce4004001340870000c02c050601c06c0870000c02c3301400264087000490440c02c05004007001d10300b740180040070000c02c050600173c087000110300b01477004087
  | 7, 5, 10 => 0xb01420060c70000870000b01400101270206770000b05c01000400201a70000c02c88014180000870000c308050600006c0870000c02c050601c1000870000c02c180045b2440870000c02cb601418020927000000300b028010000860004901c0c02c05000997000510300b014010dc0870000c014180052306c087000490480c02c050040070000c02dd4014180040870000c02c170045b264087000070300b01400098087
  | 7, 5, 11 => 0xc0a417060010000870000c02c46004000201a70000c02c0500008068ba70000c02cb60141875c0870006d0300b014a90040870000c02dd6060010000870000c0cc050600006c0870000c02c05004340200470000c14817060000c4087000110300b014017540870000c02c17060012c0087000390300b014002640870000c014180001b1540870000c02c440040010c1a700007030050001b0201a70000c02c051f418004087
  | 7, 5, 12 => 0xc02c180043b7600870000c05c180045b06c0870000c02c2a014180040870000c02c0506008040927000070300b0f0050600870000b0a418004001000870010c0300b01418004087000110300b318050040870000c014180055e06c08700c0c02c05060010d0088000510300b014800040870000b01480060311000870000c22c0b014340201a70000b060010dc4d100087000b1030050600106c08700011030050001b020677
  | 7, 5, 13 => 0xc02c05060017740870000c02ddc014180040870000c02c05000310980870000c02c8c05c180c40870000c02c05005682640870000c02ddb060010000870000c02c25014010980870000c0143e004000201a70000c02c05061da000087000111b40c02c050c40870004901c0c014180001b70000c02c3305c1816c0870000c02c98060000206770000c02c05060017640870000c02c17004b80000870004902c1706001000407
  | 7, 5, 14 => 0x39030050600006c0870000c2a01800400020147000490308b02c050603470000c02c050600177c0870000b200180044d100087000490300b014000c49970000c22c0b014e00600870000c02ca8060010d0087000490300b118180040070000c02c0506001778087000490300b01418000ba70000c02c17060012c8087000490300b09405004997000b1124070300b014187000c502c05060001000870000c02c0506001344087
  | 7, 5, 15 => 0xc02c010004d0980870000c02c21150180040870000c45c0b0141800008700049030050f8180040070000c02c05004cd0201a70006d0300b014013500870000c014000c41b0201a70000c02c172a4010000870000c02c4406001001e170000c02c3f05c010209270000c094050041b0201a7000c51240c02c050001a70006d030290600106c0870015a1240c02c050040070000c02c0506001780087001110300b01418004087
  | 7, 6, 0 => 0xc02c0506000020107000490300b014010d01a70000c02c3c014180c40870000c02de201418004087000110300b05c000c40870000c014180056806c0870000b014200600116c087000490300b004002644d70000c018052a4010000870005101c0c02c050000870000c02c250604d020677000821d805060010d00870000c02c180043b2d00870000c02c05004081c01a70006202c54060010dc087000110300b01401020507
  | 7, 6, 1 => 0x11014010001b100087000b11240c02c050603170006202c5420018004087001ce0300b014180040870000c02cdc014012640870000c02c0506001794087000490300b01418004cd70000c01805060010dc0870000c02c05150180700870000c02de4014180040870000c02de3014180040870004903005060000c41b70000c004001341b0201a70004903025014180041b70000b0141800502100087000070300b0140d000087
  | 7, 6, 2 => 0xc02c3c060011340870000c02c18004342440870000c0b80b0140116c0870000c02c17004003500870000c02d290a4180040870000c05c01000990201470000c02c057a4010000870000c02cde06001020927000110308f01401000147000070300b05c180209270000c02c05060017a00870000c02c17004342640870000c02de701418004087000760141800400020157000490300b014180047070000c02c0506001798087
  | 7, 6, 3 => 0x490300b01480060677000510300b094050040870000b0940506031100087001601240c02c050600170004e0300b01418004d37000610480c02c050040870000c01805200180040870000c014010001b020ee70004903018004001341b7000490300b01497004007000110300b014c70000870000c02c0506000021eb70000c7a805060010000870004e02c0506001078927000490300b014e00600170000c0600100091020147
  | 7, 6, 4 => 0xc014182040006c0870000c02c0506001020ad70000c370050600106c0870000c02c250140d0040870000c02c180050d1340870000c02c05060017b40870000b0140126440020927000490300b014e40040070000c02c0500499020e570000c014800601c06c0870000c23c0b01418070087000110300b004000ec0870008a0300b014010980870000c02c05060017b0087000510300b014000c4087000b11240c02c180044d7
  | 7, 6, 5 => 0xb01418005131000870000c02c05060a00201070000b060000c44d1000870000c02cf501418104087000ed0308f014180040070000c02c18005101340870000c0cc17060000201470000b014010dc400201a70000c02c3305c180d0087001850300b014180040870000c05c180043406c0870000c02c05060017540870000c02c05061f10001070000c7c02e02c050040870000c02c18004007bc087001ee0300b01418004087
  | 7, 6, 6 => 0xc02c18454001340870000c02c30014010dc0870008a0440c02c170040870000c14817004000201a70000c02c0d004001340870000c02ca8004002640870000c01879060010000870000b01518060011000870000c02c050615e0206770000c02c2105c18004087000b10300b014180206770000001c1202c050000860000c02cc601418004087000110300b0c8050040870000c22ca401418000087000510300b00400134087
  | 7, 6, 7 => 0xc02c35004000201a70000c018050601f0000870000c02c0505c180700870000b01401100d90201a70000c0a8052001800408700000030050601c06c0860000c23c05060010509270000c02c44060c7000437001f20300b014180040870004902c05060010dc4070000c014010001b020047000050600106c400209270000c02c170601f0000870001101c0c02c050dc0870000703006014180000870000c014180041b020e57
  | 7, 6, 8 => 0xc02c180043b0209270000c02c057d8180040870004902c05200180044070000c02cd8014770040870006202c54060000c40870000c02c18004007d40870001101c0c02c052000870000c02c25014080686770000c02c30014800040870000c02c8c05c010201a7000490305205c180040070000b01420060010d0087000821d80500400264087000110300b01487000087000110300b014017d0087000070300b015f3060087
  | 7, 6, 9 => 0xc02c05060017e8087000490446d0300b014017001f903023014010000870000c02c057e0010000870007502c76014180040870006d030050049906c087000490300b0d4180040070000c09592014180040870004902c0506001100d97000070300b0145b2640870000c0a418004b206c0870000c02c05060007dc0870000b0141800523100087000120300b0140116c0870000c2a0180040006c0870000c0143e060c7000087
  | 7, 6, 10 => 0x5060010001b1000870000c02c00134080686770000c02c01000992440870000c014010001b49c0870000b0141800040154087000070300b05c18280087000490300b094050606770000c02c05060017ec0870000702c05000400201a7000110e40b014180000870000c01805060000c4087000490300b01401000267000490300b230170600170000c01825014180040870000c02c05061680206770000c0b80b014010d0087
  | 7, 6, 11 => 0xc23c0525c010001470000c0a4180043706c0870000c02c18004c313408700049030050040006c1a70000c02c05004000101470000c02c050604f7f0087000b102c05060011000870000c3d4050600106c0870001102c05000400206770000c02c050601c0201e70000c02c3c014010201a7000000302a014180040860000c23c0506001000147000070300b014182c0087000031d805060010000870014c0300b014180d0087
  | 7, 6, 12 => 0xb1280506001020927001111440c02c050040870000c02c440600116c437000110300b014800c4087000110300b00437134087000070300b014b8000087000000440c02c0509c0860004901c0b01418000407000511240c02c050049270000c02c18004007f4087000b11240c02c050041a70000c02c050b0010dc08700007030050605b06c0870000c01818004001340870000b05c180045b1000870004b0300b05c18004087
  | 7, 6, 13 => 0x3902c05060001000870000c02c057fc180040870000c060010009106c087001460300b01418004087000490300b0f0050600170000c02c3305c002640870000c02c460600116c087000490440c02c170040070000c05c1800408050da70000c05c010009906c087000110300b0a4010000870000c02c3f014010dc0870000c02c18004000ec0870000c02c050000819cee70000c01418004007f8087000490300b06000134677
  | 7, 6, 14 => 0xc0f40506001020927000070300b014a90000870000c0143e0600116c0870000c02e0301418004087000110300b200011340870000c02c792a4010000870000c02c052002c0040870000b014000c4400201a70000c01418004008081470000c02c05060018040870000b09405004400201a7000c50440c02c050000870000c02c05004000208570000c0a4800600106c0870000c01a0006001000087000070300b014182c8087
  | 7, 6, 15 => 0xc02c25014012e00870004902c2501418004407000490300b01418005107000c51240c02c050605b70000c014010001b8180870000c02c79060010dc0870000c02c30014000c40870008a0300b05c180040870000c02c7d05c180040870000c02c05060008140870000c02c0116c991340870000c02e0401418004087000490300b014180050d70000c02c3f014800040870000c0a825014180040870000c05c1800008050677
  | 7, 7, 0 => 0x490300b0140d004007000120300b014010d00870000c01418004ca06c087000110300b014014080870000c01418004008240870000c02c18004b01340870000c02c05000080106770000c02c0506208020ba70000c02c180040081c0870000c02c17004080689270000b0142000400264087000511240c02c050040070000c4a4050600106c0870004902c05060000c44070000b00400134400201a70000c0cc170600006c087
  | 7, 7, 1 => 0xc02ca8060810000870000c0600116c4d06c0870000c02c17060013440870000c02c05060016880870000c02c1711c180040870006d0300b01418020107000070300b014003500870000c02c0506001000737000000300b0143a0600860020a030c6014180040870000c02c7920018004087000070300b014342640870000b1280525c01000087000490300b014184540070000c02c05060b20c408700007030290600006c087
  | 7, 7, 2 => 0xc02c18004b2134087000491b40c02c050600170000c55c0b014180040870000c82c0b014180040870000c02ca8060000206770000b014800601c1000870000c02c0506001020eb70000c014180041b021347000070480b01401000087000490300b05c180049270000c02c29060010209270000c02c25014a90040870000c02c012e0001340870000b0140100040020ee70004902c1800400134407000750300b01401264087
  | 7, 7, 3 => 0xc02c44060010d04370000c02ca90040013408700007030050603406c0870001706001000400201470000b05c18004341000870000c48878014010000870000c1480b014180700870006d0300b014990206770000b01418204001000870006202c54004000201a70000b3700506001100087000110300b094050c40870000c7c00b014180040870009b0300b05c1800408700005080180040006c087000c50300b01418020927
  | 7, 7, 4 => 0x491880b15018004007000490300b014000686770000c02c0500499020d370000c02cf2014180040870000c02c25014013500870000c02c8c014012640870000c0b8050040006c0870000c02cf5014180206770000c01805004000201a70000c02c46060010d00870000c0a4180003106c08700075030050600106c0870000c02c17060000201070000c094290600106c0870000c014012c89906c087000821d80506000020677
  | 7, 7, 5 => 0xc02c790601f0000870000b01401000400200470000c02c17060013880870020d0300b014180040870000c02c29060010000870000c02c3f014000c40870000b01401101270209270008a0440c02c0509c0870008a044070300b0140870020c0300b014180040870000b0141800440020e570000c3300b014180c4087000110300b0140144c087000110300b00031134087000070300b084050600870000c02c050b0000c4087
  | 7, 7, 6 => 0xc50300b014180000870000c01418004b406c0870000c014010dc9906c0870004903006014180040070000c02c010d0991340870000c02c0506001358d370000c02c1706000021eb70000c01805060013880870000c02c17000990206770000002c050601c100086000490300b01418004c37000110300b015180040870006d030050601b0206770000c0143e060010d0087000490300b05c180040070000c02c171dc18004087
  | 7, 7, 7 => 0xc02c05004000221070000c230050600106c0870000c02c98060010209270000c02c0583c180000870000c02cd801487000087000c51240c02c050603470000c02c05004fa0200470000c148170600116c0870000c02c01000d4134087000490300b014180060e70000c02d3201418004087000490440c02c050043770000c02c050601c0204370000c02c180009102067700011030050041b020927000070300b0604d020927
  | 7, 7, 8 => 0x8a0440c02c050c4087000620300b01418070087000110300b0140148c0870000c05c180001b0206770000c02c050045b098087002168540b014180040070000c02c05060018500870000c02cd80141810408700076014180040064c087000490440c02c052000170006d02c05004991000870000c02c050600184c0870000c05c18004008480870000c02c79060000c40870000c02c05060018440870000c014180041b020d37
  | 7, 7, 9 => 0xc02c0586c01000087000110300b014013f40870000c0140116c1b0201a7000110300b014001540870000c02c050604f0209270000c014188680006c0870008203017060010dc0870006d0300b05c180c4087000490300b864180040070000b3d405060011000870000c02c17060018600870000c014180040085d1c7000490300b0140116c9970000c02cc605c180040870000c060010d04d06c0870000b01480060403ec087
  | 7, 7, 10 => 0xc02c050600187008700011030050040006c0870004902c05004001001a70000c5643c01418004087
  | 8, 0, 0 => 0xc02c05004370201a701c0c02c05200180040880000c02c05004990209270300b1d805200180040882080c02c050600116c0880300b0141800400020d380300b23005060010000880000c02c25014180c40870300b01418004006180880308f02c05060010209280440c02c050040009808803005060012c80006c0880000c02c98060010000871b40c02c05060010201481b40c22c0b014180040880300b1d805060010dc088
  | 8, 0, 1 => 0x3005060010001b4f80880300b01417060010209281b40b01418004001000880300b014180054b00008803005200180040006c0880308f02c0506001000088000490300b014180043770000c014180041b0209270300b36005060010209280000c02c05460180040870300b05c18004000201480000c02c18000311340870000c02c050604f0000870300b014db060010209280000c02c25060011340870308b02c1706001000088
  | 8, 0, 2 => 0x300b11005060010dc0880300b01418004080789280000c014180040006c0870321e02c05060010000880000c02c0506000154087000070300b014000201a73140c02c05060010000880300b01418004008080880000c3080b0141800008702d3c01418004001000881380c02c05004000201a80312202c0506000020678000490300b014800600170315902c05200180040880300b87405060010000880308f02c0525c01000088
  | 8, 0, 3 => 0xc02c170600116c0870446d0300b0141800408801c0c5640b014180000881244e0300b014180040082080b1d805060010000880300b014180040087c0880000c02c05060015780870300b01480060013580882080c02c05060010d00881380c02c05060013880880300b0140135800350088000b10300b01418004087000110300b014000206770300b09405004002640880300b1d805060000c40880000c02c3301418000087
  | 8, 0, 4 => 0x300b01418004003340880300b014180040085c0880000c02c05000310201a701c0c02c180040013408803025014180040006c0880000c02c25014010201a70440c1480b014010000881240c02c050600116c0880300b01418004000201581b40c02c050600106c088000390300b014180000870300b11005200180040880300b01418004000222080004901c0c02c050600070300b014180040009808801c0c02c2501418004088
  | 8, 0, 5 => 0x300b05c180040006c0880300b110180040002043801c0c02c44014180000880300b0141800400888088000490300b014180003170000c02c010004d0201a7000490300b094050600170440c02c057c4010000880300b01418004370201480000c02c05060015a00870315902c250141800408801c0c02c05060d60000880440c02c17060010000880300b01418004000207084880b014180040010008803005884180040006c088
  | 8, 0, 6 => 0x2080c02c0500400264088314490300b014180000880000c02cdc014180040870305202c05060010209280000c02c05200180700871880c02c44060010000880300b09405060013580880000c02c0500400020ee71440c02c0506001000088000490300b060010004d70300b0141813c010000880300b014800600102014888c070300b014180000880315902c18004001340880308b02c05200180040880001102c0500400100087
  | 8, 0, 7 => 0xc02c05004000200470000b01418004400209270300b11018004001340880300b014186bc010000880300b1d805004000201a80000c02c0506001020e571240c02c05060010d008801c0c02c05060000201480300b06001358001340881240c8540b0141800400801c0c22c0b014180000881b40c02c0506001020d380300b11005060000c40880000c05c18004000201470300b09444014180040880000c02c17060010d0087
  | 8, 0, 8 => 0x300b23017060010000880315b02c05060010000880446d0300b01401000088304490300b014180040080300b014180040015408801c0c02c05004000201a80322402c05060010000880305202c05060010000880300b3d4052001800408800c0c02c05060010000882080c014180040006c088000000300b014180700860300b014180040810c928030c202c050600100008803029014180040006c08802c052001800400100088
  | 8, 0, 9 => 0x6d0300b014012640870440c02c05060010dc088124070300b014180040080300b0141800031020148894110300b014010000880300b09405060010201488580c02c05060010000880300b014db061150000880000c02ca8060010000870300b36054060010000880300b01418004b206c0880308b02c25014180040881b40c23c0b014180040881240c02c76014180040080300b0cc050600100008801c0c02c0506000020108
  | 8, 0, 10 => 0x1240c02d88014180040080308f02c1706001000088000490300b014010001a78986d0300b014180040881380c02c050600116c0880300b060010004d0201480300b014180043706c0880000c02cf5014180040870300b0f005060010000880308b02c18004001340881b40c02c0536c180040880315902c05004000201a8000821d805060010000870000b01418004001000870440c02d3c014010000881880c02c0506001020928
  | 8, 0, 11 => 0x300b01418004008a40880300b05cdb0600100008802c2501418004001000880300b01418004008a00880000c02c18004002440870300b014800600106c0880300b014180044d0209280000c02c17004002640871240c5640b014180040080300b01418004371000880006d030050600106c0871b40c02cd8014180040880300589c180040006c0882c4490300b014180040080308f02c050600130c088000070300b0141816c087
  | 8, 0, 12 => 0x1b40c02c05060013340881240c02c05060013580080000c02c3305c180000870322b02c05060010000880440c4880b014010000880000c05c180040006c0870300b36017060010000880300b11005004000201a80300b0141800400020908044070300b0141800008802c0506001000408a80880300b0c005060010000880300b01480060011000880300b3d425014180040881240c02c05004002640880300b01401358000201a8
  | 8, 0, 13 => 0xb01420060010000870300b0141862c010000880440c02c05060000c40880300b0143e060010000880300b01418004005ac0880440c02c25014180040888940c02c05060010000882c4490300b014180040882080c23c05060010000880000c02c180045b1340871240c02c44014180040080300b01418004000222c81240c014180040006c0882080c02c0506000020678538110300b0140100008801c0c02c050600006c088
  | 8, 0, 14 => 0x312202c05060010209280440c02c1800400134088000750300b014180040870300b0142c06001000088698070300b014180000880305202c05060014340880300b014180003106c0880300b01418004000222e80300b094050600106c0880300b01401000080501a8000070300b014180d00870308b02c05004000201a80300b3b005060010000880300b01454060010dc0881380c02c05060010d00888b40c02c0506001000088
  | 8, 0, 15 => 0x440c02c0520001000088000110300b014010209270000c02c05004372640872080b01418004001000880300b060010004d06c0887440c02c05060010000880006d0300b014180206771240c02c05060010001480308f02c05060010dc0880300b01418000311000880300b014180040064c0881240c22c0b014180040080300b01454200180040880300b0fc05060010000880300b014d0060010000880000c0b80b01401000087
  | 8, 1, 0 => 0xc02c050045b0201a75380c02c05060010000880300b01417060010dc0880000c014180043706c0870000c02c18004341340870300b36005060010dc0888bc0c02c05060010000880000c02c1706000020677228110300b014180040881b40c1480b014180040880300b014db060010dc0880000c02c0506001020d370000c02c8c014180040870308f02c05200180040880300b1d8050600116c0880000c01418004b206c087
  | 8, 1, 1 => 0x70300b01400264087000120300b014010000870300b01418004b20000880300b01417200180040880305202c17060010000880006d02c05060011000870000c014800600106c0871380c02c050040026408802c0589c180040010008801c0c23c0b014180000880300b11005060c70000881240c02c050600002067803005062310040006c0880300b01630060010000881b40c02c05061f1004088000110300b01401000087
  | 8, 1, 2 => 0x7030050600006c08701c0c02cd8014180000880308f02c25014180040880000b05c18004001000871380c014180040006c0880440c02c2501401000088898070300b014180000880300b05c187c4010000880300b01418004370201e801c0c02c0536c180000880300b29005060010000882080c02c05060013280880300b0148606001000088000490300b014180045b70300b01454060000c40880300b0cc1706001000088
  | 8, 1, 3 => 0x1240b01418004001000880300b01418004008c8088030cc02c05060010000880000c22c0b014180d00870000c02c05000312640870000c02c46060010000870000c02c0506000020ba70000c02c25014012640870312202cd801401000088124110300b014180040080307601418004000201480300b01480060010201e80300b1d805060010d00880000c02c44060010004370300b014010001b0201a80308f02c05060000c4088
  | 8, 1, 4 => 0xc094050600106c0870300b36025014180040881240c02c0506001000408000c51240c02c050600070000c02c05004340201a75300c02c05060010000880000c02c01000991340870300b6ac05060010000888280c02c05060010000880000c0143e060010000870300b014db060000c40881240c02c05060010001b80300b0940536c180040880308f02c18004001340880300b01401000400201a80300b110050600116c088
  | 8, 1, 5 => 0x300b01418004006e808802c0506001000400223381b40c02d3c014180040880000c060010004d06c0870300b36018004001340880300b015f1004b8000088000490300b014180043470000c02c0538018004087228110300b014010000880315902d2c060010000880000c02c05060010207070300b36c18004001340880000c02c05060013340870300b01417060000c40880000c014180003106c0870300b36005060000c4088
  | 8, 1, 6 => 0x300b2ec05060010000880300b4f017060010000880305202c05200180040880300b01621060010000880300b1d805004002640880300b01454004000201a80323402c05060010000880300b094050600102070803005060010001b5900880300b01418000310201e8208110300b014010000880300b01418004000ec0880305202c05060010dc0880000c02c05200180206771b40c02c17060010000880300b014180045b020148
  | 8, 1, 7 => 0xb01480060011000870300b018050600100008803076014180040006c0880000c14817060010000871b40c4880b014180040880300b01480061f10040880308f02c05004000201a80300b0fc17060010000880300b01418004370204381240c02c05150180040080000b014180043710008701c0c02c05004002640880300b11005060010d00880300b01418004008d40880300b01418004008a80881380c02c0506000020678
  | 8, 1, 8 => 0xc02c25014180206770000c02c05004000980870000c02c8c05c180040870315902c05004002640882080c02c0506001020928000111b40c02c050040871880c02c05060010dc0882080c02c46060010000881240c23c0b0141800400801c0c014180040006c0880440c02c0589c010000880000c02c350600100008701c0c02c05060001540880000b01418004403640870300b014800600102043801c0c1480b01418000088
  | 8, 1, 9 => 0x37c0c02c05060010000880440c02c050600116c0880000c02c180004d0206770000702c05060001000871240c02c0536c180040080300b01417004000201a81880c02c05200180040880000c014010001b0201a71380b014180040010008801c0c02c05061f10000882280c02c05060010000880300b01418004340201480312202c17060010000880300b0141800400021d38000490300b014010009970300b70c0506001000088
  | 8, 1, 10 => 0xb11240c02c050600172080c02c05060010000881240c02c0505c180040080300b01418004003440880300b0a405060010000880004903005060010001b71240c02cd8014180040080300b01401358002640880315b02c2501418004088314490300b014180040080000c02c3c014180040870300b0141800437134088000110300b05c010000870305202c05060000c40880305202c250141800408803159014180040006c088
  | 8, 1, 11 => 0x300b0943c0141800408803005060013580006c088000510300b014010000870000b01418000311000870000b09405060011000870300b014180045b1000880300b01401000080781a81b40c02c05200180040880300b09405061f10040880300b01480060011340880300b01636060010000880300b21817060010000880305202c1800400134088124110300b014010000880300b11005004002640880300b014180045b06c088
  | 8, 1, 12 => 0x300b0a4180040006c0880323702c05060010000880006d0300b014180040871880c02c05060000c40880308b02c050040026408801c6d0300b014180000880300b05c80060010000880000c02c17060010209270300b1d805060000206780000b060010004d1000870300b4f0052001800408803044014180040006c0881240c02c05060010001e80300b061f1004001340880300b01418000310204388286d0300b01418004088
  | 8, 1, 13 => 0x308b014180040006c08801c0c02d3c014180000880006202c54060010000870000c02c05000080686770312202c05060010dc0880300b1e00506001000088144490300b014180040088b4070300b014180000880300b8e025014180040880440c02c05060010d00880314902c05060010000881240c02c05740180040081240c02c05060010209286e40c02c05060010000880300b01401000990201480300b014d020018004088
  | 8, 1, 14 => 0x323a02c050600100008823c0b12805060010000881240c02c05060010000880305202c05004000201a80300b01418004341000880300b01418004008e4088000490300b01418000677000110300b014010dc0870000c01805060010000871b40c02c25014180040880300b014540600116c0880300b014180003113408803005060010001b0201480000c02c17060010000870300b014180043406c0880300b3180506001000088
  | 8, 1, 15 => 0x8f00c02c05060010000880300b4f018004001340880300b014db0600116c0880000b01401000400201a701c0c4880b014180000880300b015f1004000201a80000c02c050045b2640871240c1480b014180040080300b09417060010000880300b014188ec010000880300b4f02501418004088000110300b014800040870308f02c050600116c08801c0b01418004001000880300b060010004d0222c81b40c02c1800400134088
  | 8, 2, 0 => 0x4902c05060010004070300b8f405060010000880000c014180045b06c0870300b360050600116c0882286d0300b014180040880001101c0c02c050000870300b01418004000223381380b01418004000201e80000c02c30014010000875640b01418004001000881240c02c05061f10040080444e0300b014010000880000c02c05060012c0087858490300b014180040080300b014010000810c1a80300b1100506000020678
  | 8, 2, 1 => 0x2c05060013580010008801c0c02ca4014180000882086d0300b014180040880300b0141800400021e180300b0141800408050da80300b014010009906c0880312202c05060000c40880000c02c180044d2d00870300b01454060010d00880312202c250141800408837c6d0300b0141800408803005060010001b0211c80000c02c05060012c80871880c02c05004000201a81240c02c05060010004380300b014170600116c088
  | 8, 2, 2 => 0x308b02d3c014180000881b40c02c05004000201a80323e02c05060010000881380c02c05060010209280300b014010004d0201a80308f01418004000201480308f02c05060010d008802c4401418004001000880300b014180045b0201e8000110300b014000c40870312202c1800400134088000110300b094050040870300b01418000080506780300b0140100099100088124620300b014180040080440c014180040006c088
  | 8, 2, 3 => 0x300b4f005004000201a81b40c02c0589c180040881246d0300b014180040081240c02c05060010004d80300b014db060010d008803005060010001b1000880000c02c3f014010000870000c3300b01418004087000110300b004001340870000c02c050b0010000872080c02c170600100008801c0c02c0520018000088000070300b014180209270000c02c05004342640870000c0a4180040006c0870300b014188c401000088
  | 8, 2, 4 => 0xc02c21014180040871240c02d3c01418004008000070300b014180000870300b09405200180040880300b014180040045008802c0506001000400201480000c02c790600100008722c0b01418004001000880300505c18004000201481380c02c05060010000880300b01417060010d00886e46d0300b014180040880000c014180043406c0870300b36005060010d00884d40c014180040006c088530070300b01418000088
  | 8, 2, 5 => 0x44070300b014010000880308f02c05004002640881246d0300b0141800408801c0c02c25014180000880305202c050600116c088744490300b014180040080300b01418004340201e80300b20018004001340880000c02c180044d0209270006d0300b05c180040870300b05e27060010000881b40c02cc6014180040880300b0163f060010000880300b01454004002640880008a0440c02c05004087144490300b01401000088
  | 8, 2, 6 => 0x308f014180040006c0880000b014180045b1000870004b0300b014180040872280c02c05200180040880324002c05060010000880000c02c18004001340871240c4880b014180040080440c02c05004000200480300b014180001b020678000070300b014182800870300b01418004008480880000c02cbb014180040870440c02c050600002067803005150180040006c0880000c02c250141800408702c440142006001000088
  | 8, 2, 7 => 0x440b01418004001000880300b09418004001340882080c02c05200180040880300536c180040006c0880300b060010004d0ec0880000b01418000403ec0870300b1d805060010209280300b0141700400264088000490440c02c050040070000c014010009906c0870300b014db0600148c0880300b01418000400206780300b014180045b0204380440c5640b014010000881240c02c17060010000882080c02c05060010dc088
  | 8, 2, 8 => 0x440c02c4401401000088000df0300b014180040870308f02c05060010001480300b01401000990201e80305202c05060010d00883040c02c050600100008800082030170600100008702c05060010001b1000880000c02c05004080689270300505c180040006c0880440c02c05004d6000088030d8014180040006c0880008a0300b014180040870440c02c23014010000881880c02c050600116c0880312202cde06001000088
  | 8, 2, 9 => 0x300b01418004000200480000b014180043410008703005060010001b0201e80009b0300b0141800408703005060010021706c0880300b01454060000206780000c02cb6014180000871240c02c0520018004008000490300b014180049270300b014180045b1340880300b70c250141800408888c110300b014010000889040c02c05060010000880000c02c05060013440870000c02c0511c18004087208070300b01418000088
  | 8, 2, 10 => 0x440c02c05004000201480308f02c05060000206782080c02c05060000c40880440c22c0b014010000882080c02c25014180040880300b09405060013440880300b014180055e0000882c40c02c05060010000880300b90805060010000880000c02c05060000201070308f02c05060810000880314902c05200180040880300b62005060010000880000c02c17060010dc0870300b014180043402043837c0c02c2501418004088
  | 8, 2, 11 => 0x303d02c05060010000880300b014db060000206780300b09405004000201a8030440143e060010000882080c02c18004001340880000c02c3f05c01000087000071b40c02c050600871880c02c05060010d00880000c02c050009902067701c0c02c0589c180000880000c02c17200180040870300b11005060010209281240c02c05060010dc088000490300b014180040070000c02c051dc180040871b44e0300b01418004088
  | 8, 2, 12 => 0x300b01418004341340881380c01805060010000880000c02cde06001000087000070300b05c180000870000c02cc6014180040870300b01417060000206780308f02ca8060010000881240c02c25014180040080000c014180001b0206770300b36005060000206781380c02c17060010000880300b01418005680000880305202c05004002640883b40c02c05060010000880300b08c05060010000881240c02c0520018004088
  | 8, 2, 13 => 0x300b89c1800400134088000110300b0140116c0870000b01401000991000870300b110053900100008803052014180040006c088124070300b014180000880300b015f10040026408823c0b014180040010008888c0c02c05060010000880300b01418004080509280004e02c05060010001e70006d0300b014180c40870312202c050600116c0880300b0940589c180040880300b11005060010000880312202c0506087000088
  | 8, 2, 14 => 0x3005060010001b0204381240c02c25014180040880000c23c05060010001471880c02c05004002640880300b2d8050600100008800005060010001b10008702cd801418004001000880300b014180040002014803005061f10040006c0880000c02c17060000c40870000c02c2505c180040870300b014180000807867802c0536c18004001000880000c02c05060010205070300b01401000990204380006d0300b06001134087
  | 8, 2, 15 => 0x1b40c02c05004002640880302e02c05060010000880300b01401000991340880300b0141800400022438124820300b014180040080312202c05060010d00881380c02c052a4010000881880c014180040006c0880300b01418004000201081240c02c18004001340880000c02c18004000ec0870440c02c050040006c0882080c02c05004000201a87e4110300b014010000880300b3d4d8014180040881240c02c05060000c4088
  | 8, 3, 0 => 0x6d0300b014010201a70300b4f005004002640881380c02c052001800408803005060010004d06c0880000b1280506001000087000511240c02c050040070440c02c05060010209280300b0b405060010000880300b3d40506001000088000070300b014180dc087000110300b014010d008701c6d0300b014180040881380c02c05060010dc0880300b01644060010000880000c02c32014180040870308b02c0589c18000088
  | 8, 3, 1 => 0xc02c17004000201a70300b11005060014400880313c014180040006c0880312202c050600144c0880300b0141800440020928000491b40c02c050600171240c02c0589c180040081b40c5640b014180040880000c0f4050600100008701c0c02c17060010000880300b01418004000211c80308b02c35060010000880300b014180041b020928000070300b014800600870305202c05060000206781b40c014180040006c088
  | 8, 3, 2 => 0x1480b0141800400100088000490300b05c180040070324502c05060010000881240c02c05004000201a80000c02c29060010000871b40c02c05060013580880300b014180040006c0881380c02c050601f0000880000c02c05200180c40870000c02c18004371340870315902c17060010000880300b014180000810c6787e40c02c050600100008801c4e0300b014180000880000b01418000400206771380c02c7906001000088
  | 8, 3, 3 => 0x6980c02c05060010000880308b02c05034010000880440c02c0536c010000880000c02d2c0600100008702c05061f10040010008803122014180040006c0880300b05c18004d6000088000070300b094050600874d40c02c05060010000881380c02c05060000c40881380c02c25014180040881880c02c05060000206780000c02c80060011340870440c23c0b014010000881b40c02c4401418004088000c50300b01418000087
  | 8, 3, 4 => 0x11030050040006c087000070300b060001340870440c02cd8014010000880300b014180004d0206780300b11017060010000881380c02c18004001340880300b01418006460000880000c02c05060014080870300b36044060010000880300b01454060010209280000b014010004049c087
  | 9, 0, 0 => 0x1b40c02c05060010000880300b01418004001340881880c02c05060010000880300b01418004000204380000b01418004001000870300b014187c4010000880305202c05060010000880000c02c05060000206770300b01418004000201e80300b01417060010000880000c014180040006c0870300b36005060010000880300b014db060010000880000c02c05004002640870308f02c05060010000880300b0145406001000088
  | 9, 0, 1 => 0x70300b014180000871380c02c05060010000880000c02c05200180040870000c02c05060010dc0871240c02c05060010000880000c02c17060010000870006d0300b014180040870300b01627060010000882080c02c05060010000880300b09405060010000880000c02c05060010000870300b01480060010000880000c02c0506001020927000110300b014010000870312202c05060010000880300b4f00506001000088
  | 9, 0, 2 => 0x300b01418004001000880300b014180040006c0880440c02c05060010000880000c02c050600116c0870300b01418004000201480308b02c05060010000880300b11005060010000880300b01418004d6000088000490300b014180040070315902c05060010000880000c02c05004000201a701c0c02c05060010000880300b1d805060010000880000c02c18004001340870000c02c05060000c40870000c02c2501418004087
  | 9, 0, 3 => 0xc02c05060010d0087
  | 10, 0, 0 => 0xc02c0506001000087
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 44
  | 5 => 54
  | 6 => 74
  | 7 => 84
  | 8 => 84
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
  | 0, 0 => 0xf0007e007cfffffffffff0f0cffff00000007fff8000000000000007fff80000003fffc03fffc18003f003f000000000000000000ffe0000000ffffffffff000000000fc00fc000000000007fff803c001f801f3c3c3c3c333c3c33e1e38e338e5999999995599995a
  | 0, 1 => 0xf00000000cccc000000ffffa8000000000060600000007fffc400000000003fc03c00303fc03de0000000001fffffffffe000000ffe0000000ffff000000fffff8000fc00fc000000000007fff8000001c001c30303030223c3c235fffffffffe0000000000000000
  | 0, 2 => 0xffff00000fc00fc07fff8000000000003ff800000000000000000000001ffc000000000000000000000000000700070ffffffffffc0c08d000fc00fc07fffffffff8000000007e007e03fffffffffffc03dfe000fc00f80000000000000000
  | 0, 3 => 0xf0007e007cf0f0f0f0cc000000000000000000000000000000000007fc600000003ff3003fffc180000e000e1e181e18191e1819f001fffffff0000ffffff000007800fc00fc0000000000000000000001c001c00000000003fffc00003f003f01fe01fe01e1fe01ef
  | 0, 4 => 0x700070f0f0f0f0ccf0c0cffff03ff03f8000000000007f8403c7ffff1cb3333fffeabfffebde000fc00f80000000001fffe000000000000ffff000000ff00f07fffc00fc000000000000000000007fff81c30303fffe23fffe3c00000000000001fffe00000000
  | 0, 5 => 0x700070f0c0f0f0c8f0c0cf800fc00fc07fffff80787f807bfc000000003c3c0000003ffff20003f003f01fe01fe01e1fe01ef0000700070f0c0f0c0c8f0c0cf87800000007fe60000007ffffc0007ffffffc0003fffffffffc1e0000fc00f98181e1e19981811f
  | 0, 6 => 0xf0e38e638d3333333355333352878ff8c0007fe67fe6007fe67f00001f800000003c3c003fffc180000e000e1818181811181811af0007e007cf0f0f0f0ccffffcf878ffffe3900007fff807fff8303ffe07fe0c3c3c3c3ccc3c3cc0003f003f01fe01ffffe1fe01ef
  | 0, 7 => 0x1f801f80ff00ff00f0fffff7fff000000000000000007fff803ff80000003fffc000003ffffe01e000000019998000001ffff50ffe0000000ffff0000000000f800003800387fe67fe67d786067fc001f801f3fffffffffc0000000000fc00f9ffffffffff81811f
  | 0, 8 => 0xf00000000ffcc000000ffccf8000000000000007fff807fff8000001f801f30303030223030235fffffffffe0001fffe01fffe0c001fffe000000000000000000000000000007fffffffffff807bc0001f801c3c303c3c323c3c33ffffffffffe0000000001ffffff
  | 0, 9 => 0xf0007e007cf0f0f0f0ccf0f0cfffffffffffffffffffff8000003ff80007ffffffc0003fc0003e7ffc0ffc0fffffffffffe0001ff0f1c719c72ffffffffff00000000000000007fff80000000000000000000003fffffffffffffffe0000e000e1ff99ff99f5ff99ff
  | 0, 10 => 0x700070c0c0c0c088c0c08d078000000000000000007fff8003ffe07fe0c00000000003c3cc000000000000001fffe00000000ffe00000000000ffffff000007fffffff0007fffffff807fffff0007e007e03fffffffffffffffe1e3fe33fe40000000000000000
  | 0, 11 => 0xf1ff19ff2ccccccccaaffffad0000380038787878786660604683c7fffffc80000000000000001e1fffffffe0067fffffe00000f0f00000000cccc000000cccca8000ffff03800007fff807fff8300001c001c3ffffffffffc3033fffff1fff1e00000000001e7e60
  | 0, 12 => 0xf0007e007c000000000000000000003f003e6060787866787847c3c00000003fc00000003ffffc00000e000e1ffffffffffffffff0000700070f0f0f0f0ccf0f0cf800ffff0007fffffffffffff8303c7fc67fcbffffffffff3332b5ffc0000001fffe000001fe01e0
  | 0, 13 => 0x700070000000000000000007800000007fff8000007ffffc03c71c671cbffffffffff3332b4003f003f000001fffe01fffe000f00000000ffccffccfaffccf8000038003878607860647fe667c0000000003ff00000003ffffe00000fc00f99999ffffff81811f
  | 0, 14 => 0xf1f801f80ffccff00f0ffccff80000000007fff80000000000003c00000003ffffffffff3332a0003f003f01fffffe01e1ff81ffffe07e007c00000000000000000000380038000000000000000003c00000003fffffffffc0000001e3ffff8e40000000000000000
  | 0, 15 => 0xf00000000ffff000000ffccf800003f003e000000000000000003c71c671c80000000003fffc000000e000e1e181e18191e1e19f001f801f800000ff0000ffff06000fc00fc07fe07f80787fffffc007fff80000003fffc000000000000000001fe00000001ffffe0
  | 1, 0 => 0xf000000000f0f0f000c0f0f0cfffffffffff80000000007fff800007e007e000000000000000000003ffffffffffe00000000000f0000700070f0c0f0c0c8ffffcffff00000007ffffffffffffffc3c001f801f3c3c0000003c3c3201e3fe33fe5ff99ff99f5ff99ff
  | 1, 1 => 0xffffffffffffff000000fffff8078038c0397fffffffff8066040007fff81c00003fffc03fffc181e38e338e59999999955ffff5affe07e007cfffff0f0ccffffff878ff8cff97fffffffffffe67fc0001c001c3ffffc30323c3033fe000fc00f9fffe000001e1e190
  | 1, 2 => 0x1f801f80ff00000000ff00f000003f003e7860787866786067c0001f801c3c3c3c3c333c3c33e003fffc001fffe0001fe0001f30000700070f0c0ffffc8f0c0cf878e38ce3900000000000000003fffffffffffffffffffc0003ffffc0fc00f80000000000000000
  | 1, 3 => 0xfff81ff830000000000ffffff80003800387860786064786067c0001c001c3c3c3c30323c3033e0000e000e000000000000000000000700070ffffffffffc0c08d00000000007ffff878667f807bfff81ff81fc03fc03fc3c03fc20003fffc0000001fffe01fffe0c
  | 1, 4 => 0xf1fffe000ffccffff00fffffe00003f003e7878787866606047c0000007ffc00000003fffffc07e000000001fffe000001e1e19000007e0070ffccfffffaf0f0cffff03ff03f80000000007fffffc00000000000000000003fffffe0000e000e1999999995581811a
  | 1, 5 => 0x1f801f80ffff000000ff00f007800000007fffffffffffe67c0007fff81c00000000000000001ffc0000001fffe000001e1e1900f1ffffc720000000000000000000fffffffffff8000007ffffc0007e007e03fc03fc03c0000000003fffc0000000000001fffe00
  | 1, 6 => 0xffe07fe07f00cc00cc0a00cc0878003f003e78787fffe6787867fc001f801f3fffffffffffffffe1e000038e599980001540001520f1fffffffffccffffffffccff878fffffffe6667fffffe66657c3c71c671cbffffffffffffffffe1c01cc01a006600660a006600
  | 1, 7 => 0xffffffffff000007f8000000007fffff8078787867c3c00000003fffc000003ffffe01fffe3ffe799999999559f9f7a0f1c719c72ccccffffaaccccad07ffc0ffc180000000000000003ff81ff81fc03fc03fc3c000020003f003f01e001e00181e0018f
  | 1, 8 => 0xf0007e007c0000f0f000f0f00607800000007fff8000006666543c001f801f3fffffffffffffffe1e3fffffe5999999995599995a0f1c719c72cccc000000cccca878003f003e7ffff87866787867fff80000003fffffffffffffffe1e3fe33fe5ff99ff99f5ff99ff
  | 1, 9 => 0xf0007e007cf0f0f0f0ccffffff878fffffff80007fffff800003fc38e398e340000000000cccd4a1e38e338e5ffff99995599995a0f1ffffc72c0c0f0f088f0f08f0780000000666666665566665403c7fc67fcbff33ff33ebfffffe0000e000e1999999995599995a
  | 1, 10 => 0x700070ffffc0c088c0c08d7fffffffffe666666655666656bc38e398e37fffffffffffffffe003f003f01980198014198014a0f1c719c72000000000000000078003f003e7ffff878667ff87ffc380000e34cccc000154000143ffffffffffff99ff99f5ff99ff
  | 1, 11 => 0xf1ffffc72ffffffffffffffaf000fc0000000007f80007fff830007e007e000000000003fc00001e3fffc0019999fffe01ffff5cffffffffffff00ff00f0ff00f78780000000000000000000000003c71c671c800000000033332b4003fffff01fe01ffffe1ffffef
  | 1, 12 => 0x70007000000000000000007ff03ff03f807f807f878000003c38e398e340000000000000000003f003f000001fe0001fe000c0f1ffffc72ccccffffaaccccaf078e38ce3966666666550000003ff81ff81fffffffffffffffffe003fe03fe1ff81ff81f1ff81ff
  | 1, 13 => 0xf0e00e600d00000000000000007ff03ff03f80000000000000000007ffffffffffffffffffffffffffffffffffffe0000000000000f1c719c720000000000000000000ffff03f80007fff87ffff830007fc07fc3ffffffffffff03fe003ffffffe0001fffe01fffe0c
  | 1, 14 => 0x1f801f80ffffff00f0fffffff8003f003e7878787866780063c3c7fffffcbff33ffffebfffffe003f003f01fe01fe01e198014af0ffffffff0000ffffff333357800038003860606060447fffc683c00000003fffc000000000001e0001c001866666666aa606085
  | 1, 15 => 0xffff000000c0c088078e38ce39000000000000000003c01c601c800000000000330201e3f003fe5ff99fe01f5fe01fff0007e007c0000000000f0f0cf878ff8cff9666666665566665683c71c671c80003fffc00000001ffc0ffc0fe0000000000000000
  | 2, 0 => 0x700070c0c0ffff88c0c08d078ff8cff900000000000000003c38000003400cc0000140000001e3fe33fe5ff99fffff5ff99ff0f000000000000000000000000787000000019998000001999a83ff8000000000000000000000001e3ffff8e5ffffffffffffffff
  | 2, 1 => 0xf0e07e007cf3f3f0f0ccf3f3dff8003f003e666666665560604683c71c6000333333330033332b00000e000e1ffffffffffffffffffe07fe07f00ff00000000ff087ff00000007f800000007ffff803ffe07fe0c00000000000000001fff003f001e1e1e00601e1e60
  | 2, 2 => 0xf0007e007cfffff0f0ccfffffff8000000007878787866787867fc001f801f3c003c00303c0031e0000000001fffe0001fe0001f30f1c001c00cccccc00a0ccccad07ffc0ffc1878007801807801803c7fc67fcbfffffffffffffffe1e38e338e40001999801999808
  | 2, 3 => 0x1f801f80ff00ff00f0f000c7f871c731c680001999801999813c3800000000000000000000000003ffffffe0000000000000000f0007e007c0000000000f0f000078ffffff97fffffffffffffffc3c7fffffcbff33ff33ebff33fe1e3fe33fe5fe01fe01e1fe01ef
  | 2, 4 => 0x1f801f800000000000ff00f7f8700001c699999999aa9999a943c71c671c800033332a80000141fff03ff061e1e1e1e660000600f1c719c72cc00cc00a0cc00a57fffc00fc07fffff80787fffffc007ffffe000003fffc03fffc181e000000000000000001999800
  | 2, 5 => 0xffe07fe07fffffffffff000000000ffff0387fffffffffffffc7bff81f801f003fc03c03003fc200038e300000001999801fffe080f00000000ffffffffffffffa87ff0000fc07fff80007800007cc3c7fffffff3333fffffffffebfe000fc00f9e1e1ffffffe1e19f
  | 2, 6 => 0x1fffffffc0c0ffffffc0c08ffff03ff03f807f807f87807f840007ffffffffffffffffc00001e1e3ffffffe0000000000000000ffffffffff0000000000fffff800003f003866667fffd57878478007ffffffc0003fffc03fffc1e1e38e338e5fe01fe01e198014a
  | 2, 7 => 0x1fffffff0000ffffff000007800000000000007fffff8000003ff80000003fffc0000033332a1e03fffc0f9e1e1ffff99ffff9ff0007fe07ff0f0f0ffcff0f0cff87fc00fc07f99ff80787f99fbc3c0000000000000000000000001e38e338e5ffff9999ff9999fb
  | 2, 8 => 0xf00000000cccc000000000000078e38ce397fffffffffffffffc3c0000000333300000033332a01e000000019999fffe019999500f00000000cccc000000cccca87871c731c699999999aa9999a94007e007e033003fc0283fc029c003fffc0e1818181811181811a
  | 2, 9 => 0xf0007e007cfff0f0f0ccffffffffffffffffffffffffffff807bc3c7fc67fcbfc03fc03c3fc03dfffc0fc00f9ffffffffffffffffffe0000000f0f0000000f0f0c87871c731c699999999aa8000297ffffc67fcbffffff33ebfffffe003fffffe1ff81fffff1ffffff
  | 2, 10 => 0xf1c719c72ffffccccaafffffd078fc00fc07fffffffffffe67fc3c71fff1ff333333febf3332b5e000000001ffe0000001fffff00f000000000000000000ffff00078e38c0007fffffff806666563c3ffff8e340003fffc03fffd5bffc0ffc0fe000001fe1e01fe10
  | 2, 11 => 0xf0007e007c0000000000000000078e38ce3966666666556666568007ffffffc0003fffffc00001e1e3fffc0000000000000000000fffffffc72ffffffffaaffffff000fc00fc07fffffffffffffffffff1c671cbffff3332abfffff5e1ffffc71a0001fffe01fffe0c
  | 2, 12 => 0xffe0000000ffff000000ffff00000ffff1c680007fffaaffff837c001f801f3ffffc3c3ffc3c3fe003fffc0000001fffe0000000c001f801f80ff00fffff0fffff7878000000066667fffd57fffd40007e007e03fffffffffffc03de1e00000001ffffffffffffffff
  | 2, 13 => 0x1fffffff0000ffff0000000607ffc0ffc1ffffffffff80000003c71c671cb3333ffffff3332be1e00000000000000000000000000000000000000000000ffffff80000000007f807f80787f807bc3c00000003fffc000003fffea01e3ffff8e5999999995599995a
  | 2, 14 => 0xf0e0000000333333335533335078003f003e7ffffffffff87867c3c7fc67fcbfffffffffc0000001e38e338e5fffe0000000000000f1c719fffccccccccffccccadfff03ff03f8000007f80007f803ff800071cbfffc0002a80003e41e38e338e5ffff999955ff99fa
  | 2, 15 => 0xfff81ff8300000f0f000f0f0007ffc0ffc1878780001987879803ffe07fe0c00003c3ccc3c3cc1e1ff1cff1bfe01fe01e1fe01ef0fff81ff830f0f0000000f0f3078003f003e00007fff8000000003c71c671cbc3c3c3c333030235e1c00000000066000000006600
  | 3, 0 => 0xf1fffe000ffffffffffffffae000fc0ffc1800007879980000003c7fffffffffffffffff3332be1e38e338e40001fffe019998080f1f801f80ffffff00f0ffccff878ff8cff900000000007fe67ffff80007e3cfcfc0001dc0001c21e38e338e40000000000000000
  | 3, 1 => 0x1f801f80ff0fff0ff3ff0ff7fff00000007fff80007ffffffcc3c7fffffc80000000000000000003f003f01fffffe01fffe01ffffe0000000ff00000000ff00f07870000fff999980007f800028c3c0000000333300000033332a00000000001fffe000001fffff0
  | 3, 2 => 0x700070c0c0c0c088cccc8d000e38c03878787fffe66666468007fff80000003fffffffffc181e38e338e5ffffffffff99995a001fffffff0000000000000007fff000000066660000007fffd40007e007e0000000000000000001e38e338e5ff99999955fffffa
  | 3, 3 => 0xf0e000038d0000000000000000787fffffff9999ffffff80002bfc380000e37fffc0003fc0003e6003f003f01fe67fe67ebfe67ef001fffffff0000ffffffffffff800fc00fc000007fff807f800303c00007fcbff300003e80003e7ffc0000001fffe000001ffffff
  | 3, 4 => 0xffe07fe07f00f000f00c00f0087ffffffffffffffffffff87867c3ffe07fe0ffffffffffffffffffffffffffe0000000001fffe0cf0007e007c0000000000000000078fffffffe66666665566665680001c001c00000000000000001e1c000000066660000000000a0
  | 3, 5 => 0xffe07e007cf0f0f0f0ccf0f0cf800fc00fc07878787866780063fc38e398e340000000000000001ffc0ffc0fe01fe00001e01fe10ffffffe0000000ffff00ffff06078ff8cff97f807f80787fe67ffc380000e3400000000000001421e00e000e1ffffe1e19999995a
  | 3, 6 => 0xf1c719c72ccccffffffccccad078e000e007fffff80786666568007e007e03fc03fffffffc03de1e3fffffe5fe01ffffe1ffffef0f1f801c00ccccff00a0ffffaf78003f003e7fff80000000000003c7ffffe03ff33ffffc3ffffffe1c000071bffffffffffffffff
  | 3, 7 => 0xf0e00000000000000000333350000fc00fc0666666665566005283c71c671cb33333332ab300295e000fc00f9e1e1ffff99ffff9f0f1ffffc72ffffffffff0000000000000fff800000007f800000fffffffffffffffffffff3332b41e3ffff8e59801fe0141fe014e
  | 3, 8 => 0xf007180720000000000000000078e38ce3966667fffd57fffd783c7fffffcbfc03fc03c3fc03dfe000fc00f9e7e7e7e7bbe7e7bfffffffffffccccffffaaffffaf000ffff03866667fffd57fffc7bc380000003fffffffffccccd41e1c71cc71a66006600a06600a5
  | 3, 9 => 0xf1fffe000cccc000000cccca8078ff8cff97fffffffffff807bc007fff80000003fffffffffc1fe000fc00f80001e1e19800000f0f00000000cccc000000cccca800000000007fffffffff80007cc0001c001c33333030223030235e000fc00f9e1ffe1ff9fe1ff9f
  | 3, 10 => 0x700070c0c0cccc88c0c08d000ffff00000007fff807ffffffc380398034000000000000cc001e3ffff8e40001fffe01fffe0cffffffe0000000000000000000000fc00fc000007fff800000000007fff8003fffffffffffffffe00000000000001fffe01fffe0c
  | 3, 11 => 0xf0ffffffff0000000000333357878fffffffe666666655666657fc38e398e340000cccd54cccd4a1e3ffff8e59999ffff54000000001fffff830000ffff33ffff0678003f003e7f807f8078780063c3c71c671cb3f3f3f3eef3f3ef41e000000019998000000000150
  | 3, 12 => 0xf1ffffff20000ffff00ffff067871c731c699999999aa8000003c38e398e34cccc000154cccd4be1ffffc0006667fffe01fffeac0f1c719c72ffff000000cccca8078fc00fc07fe67f80787fffffc007ffffe000000000000000001e1c71cc71a0000000001ffffff
  | 3, 13 => 0xffe0001fffffff0000000000f8078fffffffffffffffffffffffffffe3ffe3c0000000000fcfdca1ff8e33fe79f9f99997799997af0007e007c00000000000000007ff000000078780000007fffe40007e007e03fc03fc03c3fffffe1e000000019998000001999950
  | 3, 14 => 0xfff81ff830f0f0f0f33000000787fc73fc6ff807f80787f99fbfff80000003fffc0003fc0003e01e38003801999999995599995a001ff01ff0ffccffccfaffc0fff871c731c6ffffffffff8000003ffffffffffc3c3c3c333c3c33e1e3fe33fe5ffffff99f5ff99ff
  | 3, 15 => 0xf0ff801f8dff33ff00f5ff00f7800fffffffffffffffff80007ffff800001f3fffc0003300003e60000e000e1818181811181811a0f1c719c72ccccccccaafffffff871c001c019999980281999a97fffe007e03fffffffffffffffe003f003f01fe01fffffffe01ef
  | 4, 0 => 0xffe0001fffffff0000ff000000000fc00fc000007f8078000003c3ffe07fe0c3c3c3c3ccc3c3cc01e3ffff8e59998000001ffff500f007e0070ccccf0f088ffffaf000000000000007fffff800003c3c71c671cb33ff33febf33feb400000000000000000000000000
  | 4, 1 => 0xf0007e007c0000ffff00f0f00607800000006666666655666656bc380000e37fffffffffc0001421e3ffff8e5fffffffffffffe0c0f1fffe000ffffffff00ffffae7ffe38ce397ffffffffffffffe8007ffffffc0003fffffc0000001fffe3ffe7999999995599995a
  | 4, 2 => 0xffffffffff0000ffffff00000780000000007fffffffffffffffc0000000003fffffffffc0000001e3fe3ffe799999f9f7799995af0e38e638d33330000003333507ff000000066660000006666543c38e398000cccccccc00cccd48003f003f000000000000000000
  | 4, 3 => 0x3333333355333352fffffff03e7fffffffe67ffffffc07ffffff3ffc3fffff3fffffe0000e000e1818181811181811a001f81ff83ff00ff0ff3ff00f7f8003f003e78787ffffff87867c00000000000003fffc03fffc181e38e338e40000000001999800
  | 4, 4 => 0xf01ffe1ffcfff0fff0fcfff0ffff8e3fce3f7ffffffffffe7e77c007ffffe03ffffffffffffffdfffffffffffffff999955fffffaf01ffe1ffcfffffffffffff0fffff000003f807f8000078000040007ffffffffc03fffffffc03dfe03fffc0f80000000000000000
  | 4, 5 => 0xffffffffffffffffffffffff067ffe38ce3900000000000000003c07fff81f3ffffffffffffff3fffc0003ffe0000000000000000ffe0000000ffffffff00fffff87ff000000000000000007ffffc00001ff81fc000003fc3c000000000000000001fe01fe1e01fe10
  | 4, 6 => 0xfffffffffffffff0f0ccfffffffffffffffffff87ff87e7ff87fc3f80007e0c3c3c0000cc0000c1fffffc3ff9ffffffe1f9ffffffffffffffff0000000000000000000000000007878787998787983c07fffffffc3c3ffffffc3c33ffffffffffe0001fffe00000000
  | 4, 7 => 0x1fffff80ff00ff00f0ff00f7ffffffffc07ffffffff87ffffffffffffffffc3c3ffff33ffff3fffffffc001fffffffffffffffcf01fffe07cf0f0f0f0ccf0f0cffffffff0007fff8000007ffffc0000e398e340000cccd5400000bfe3ffff8fdf9f9ffffddffffdf
  | 4, 8 => 0x7ffe38ce396666666655666656bfffffffffffffffffc03fffff9ffff003f01fe01fe01e1fe01efffff801f8000000000000000007fffffffffff807ffff87ffffbfffffffffffffffffffffffffe1fffffffffffffffe01e1ffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf996ff56fffffffffffff5f5cffff49254907fffaaaa807ffffc1117fff80015557fffc03fffc19557fb6bfbf55555555ff5401effffb6dfb6bfffffffffffffff8777fffffeffffffffffffffffbfc413f813f3c3c3c3c333c3c33e3e38e338e5999999995599995a
  | 0, 1 => 0x7f6924a920ffdd555500fffff82aa49250106aeaaaaa807fffc4088b6483653fc03d40303fc03df112492a497fffffffffeaaaa00ffe924a920ffff555500fffff8333fdb5fca7faaffaaf87ffffbdc413d813d3c343c34323c3c33fffffffffff55555555ff5555ff
  | 0, 2 => 0x444924a0005555555500ffff00555fc90fca7fffffaaf87faafbfffedb7edaeaaaaaaabfeaaabe1ffd249524155540000015555f0b996fb56fffffffffffff5d5cfd55fedafefffffffffffffaafbeaaff6d7f7ffffffffffffd57dff32dfeadff55555555ff41419f
  | 0, 3 => 0xf104fe04fcf0f0f0f0ccf0f0cfc44924a925d55555557f8000001117fde80015557ff7403fffc186209e409e9e181e18191e1819f0016db56df0000aaaaff000007911fc90fca550055007855007bdd537da93d3d757d75723ffff3e447f243f29fe01fe01e1fe01ef
  | 0, 4 => 0xb104fa04fcf0f0f0f0ccf0d0cfaaa0125010000000000000550417d7ffff1cb7777fffeabfffebdea9bfd49f9ebebebeb99ffff9faaa9000900ffff555500ff55f07fffffffffd55555557fd5557fd557fff91c35757fffe23fffe3d112492a497fffffffffeaaaa00
  | 0, 5 => 0x3104fa04f4f0d0f0f0c8f0d0cfd55fc90fca7fffffaaf87faafbfd524928083d7d5555403ffff21557fb6bfbfff55ff55fffe01efb104fa04fcf0e0f0e0ccf0c0cfbfb49254907feeaaaa807ffffc1117fffdb7d5557fffffffffc1e2209f409f98181c1c19981811f
  | 0, 6 => 0xe0e38e638d33333333553333529f9ff9c4907fe67fe6007fe67f11137fa80015557d7d403fffc182208e008e1818181811181811af54dfea4fcf5f5f5f5ccffffcfafaffffe396eeeffffd57fffd783bec07ec0c3c3c3c3ccc3c3cc0447fb6bf29feabffffe1feabef
  | 0, 7 => 0x667fb6bf94ff55ff55f0fffff7fff49254907fffaaaa807ffffc3ffedb7edafffffffffffffffe0be92495041bbbaaaaa01ffff50bba0000920aaaa0000000000f81c8b798b7b7fe67fe67d7ae267fe65bfd5bffffffffffffd7d73f332df6adffffffffffffabab1f
  | 0, 8 => 0x3f29208920ffcc554400ffccf8222db6f0002aaaffff807fff8004413e813f3030383833303023fffffffffffffffffffffffffff445fffe0000000aaaa00aaaa06555fedafefffffffffffffaafbdc413f813d3c343c3c323c3c33eeedb6d5b6800000000015555ff
  | 0, 9 => 0xf996ff56fffafafafafff0f0cfffffffffffffffffffffffffffeee80007ffeaaa80003fc0003e733009280d6015401541e0000109f9e79de7bffffffffffddddad444924a925ffffffffffaaaa800000000000155555554015554006209e409e9eb89eb8991eb899f
  | 0, 10 => 0xb104fa04fce0e0e0e0cce0c0cfbfb49254907feeaaaa807ffffc019a402a40000000000002828c00024928000aaabfffe00aaaa00ffe924a920aaaa000000aaaaf87ffffff4907fffffff807fffff088fe487e53fd57fd57c3fd57de7e7fe73fed55115511f55511ff
  | 0, 11 => 0x7f7ff7bff6ffddffddfaffffffd8827d027e7878787866786867ffffffffffeaaaaaaabfeaaabff012db6adbe00455555fe00000f1f08208820cccc444400cccca86eeffffb3dffffffffffffffc7ae65bed5bffffffffffffd7573e8cd20952000000000000145460
  | 0, 12 => 0xf104fe04fca0a0a0a0cca0a0cfa8827f027e6868787866787847dfda492a483ff75555403ffffe06209e409e9ebabebab91ebab9f3104f204f4f0d0f0d0c8f0d0cfe66ffff925ffffffffffffff832feffef7fffffffffffffff77ffffd2495241fffeaaaa01fffff0
  | 0, 13 => 0xb996fb56ffaaaaaaaaffa080cffff49254907fffaaaa807ffffc27e79e779efffffffffff7776b4ccffffff29feabffffe1ffffef3f3b619b62ffccffccfaffccf81a86f9427a7ae27ae2647fe667ddda492a483ff55555403ffffe0322df6adff9999ddddff89891f
  | 0, 14 => 0x3f3fb29fb4ffccff44f0ffccffc4400000007fffaaaa802aaa8027e69a769afffffffffff7776a1777f643f69fffffeabe1ffabffffffffffffaaaaaaaaffaaaaffd8827d027e5050505066504067e7e69a769afffffffffff7776a0bebffff8e5111155555555555e
  | 0, 15 => 0xbfa9208920ffff555500ffddf808827d027e4040505066404047d7d75d6f1cb77777776abfffeb4e209ec09e9e1a1e1a191e1e19f667fb6bf94ff55ff55f0fffff7bbbfdb5fda7feaffaaf87fffffd117fff80015557fffc03fffc18ccd2495201feaaaaaa01ffffe0
  | 1, 0 => 0xf104b604b4f0f0f050c0f0f0cfffffffffffffffffffffffffffd99fedafe52a802a803c2aaabdf1109240929fffeaaaa00aaaa0f754df6a4f4f5d5f5d5c8ffffcffffdb6fdb5fffffffffffffffc3c413f813f3c3c3c3c333c3c33e7e7fe73fedff99ff99f5ff99ff
  | 1, 1 => 0xffffffffffffffffffffffffffcec934e935ffffffffffaaee841757fffd1cb7777fffeabfffe3cbebaeb78e5bbbbbbbb55ffff5affedfeadfcfffff5f5ccffffffdfdffdefffffffffffffffeeffee613c813d3ffffd75723d7573ff32dfeadffffffffffffebeb9f
  | 1, 2 => 0x223f921f94ff00ff00f0ff00f798827d027e7860787066786067fc413f813f3c3c3c3c333c3c33e88bfffc000000155540155540c3116fb44f4f5d5ffffc8f5d5cf8f8e38ce394444444455444456aeedb6d7ffeaaaaaaabfc0003ffffdbfd5bf955554141995555ff
  | 1, 3 => 0x66900a90000000000000a0a305ccb7dab7ffd757d757ff86067ec413c813d3c3c3c34323c3433e6209e409e9410141019141019f999679567bffffffffffd5d58d5556ed06ee7ffffafae67faafbf7701b781ac03fc03fc3c03fc2199bfffe497fffffffffffffe0c
  | 1, 4 => 0x7f7fffe920ffddffff00fffffe48827d027e7878787866686847d112492db7d55555557fffffc07f300480041fffeaaaa01ebeb907916ff56f6ffddfffffaf5f5cfaaa012501000000000000055042224925492eaaaaaaabfc0000003228e228e5999999995589891a
  | 1, 5 => 0xaabfdb5fdfffffffffffff55f7dfddb4edb5ffffffffffffeefc1557fff91c20202aaaa22aaaa3dffd2495241fffeaaaa01fffff0dfdffffe7baaaaaaaaffaaaaaf000b6dab6faaaaffffffaaaa83c88fe487e53fc03fc03c3fc03de88bfffc000aaabfffe01fffe0c
  | 1, 6 => 0xddc06de06b00ee00ee0f00ee08788b7fa27e7afaffffe67afae7fe65bfd5bffffffffffffd7d73e36000038e511100001540001523f3ffbdfffffccffeeffffccff8f8f7def7fe66677777fe66657c7c71c671cb77777776ab7776b5818018c012006600660a006600
  | 1, 7 => 0x889249524bffffffffff5555007ccb5b0b5a7fffffaaf87afae7c7c2082208377755554037776a03efae37ae599999999559d9d7a1f1e79dc72ddddffffaaddddad077d80fd818505050519850518266012501ac02a802a83c000020447f243f29f401f401e1f401ef
  | 1, 8 => 0xf104fe04fcf0f0f0f0ccf0f0cfcfc41044107fffaaaa806eeed43c413f813f3d7d7d7d733d7d73efeffffffeddd99ddddf5ddddff1f1c719c72ccccccccaaccccad7cc27f027e7ffffafae67afae7fffa492a483fffd555403ffffe17f7ff7bfffffddffddffff99ff
  | 1, 9 => 0xf104fe04fcf0f0f0f0ccf0f0cf8f8f7def7fc44455557fc44457d8186188610000000000088894b3f38e338e5ffffbbbb55bbbb5a5f5ffffc72d8d8fafaaafafaaf0f8c30cc3166666666556666541fdffdeffdbff77ff77ebfffffe2208e008e1898989891189891a
  | 1, 10 => 0x9984700470ffffd5d588d5d58d7ffffffffff77777777ff7777fd81861886115555555401dddd4a447f243f29dc01dc01e1dc01ef9f9e79de7baaaaaaaaff8888ad7dd6ff06fe7ffffafae67ffaffe8280000e348888000154000143ffffffffffffddffddffffddff
  | 1, 11 => 0xdfdffffe7bffffffffffffffaf222fdb50002aaaffaa807fff83088fe487e53fc03fc03c3fc03debebfffd041bbbbfffe01ffff5cffffffffffffaaffaaffffaaff8f84104410444400000044445405c30c230c000000000022222b4ccffffff29feabffffe1ffffef
  | 1, 12 => 0x999679567baaaaaaaaff80808d6ee036f035807f807f87807f843838e398e34888888895488894a447f243f29fe01fe01e1fe01ef1f1efbdc72cccceeeeaaccccaf0f8e38ce39666666665566665695500928081555555540157fc20667fe43fe9ff81ff81f1ff81ff
  | 1, 13 => 0xc0c00c600900220022050022006ee036f03580550055078055040005b6d5b7d5557fffffd55541fffffffffffffffffffffffffff5f5d75bc7288888888aaaaaaad222ffff025aaaaffff87ffff832eeffed7fffffffffffffff57fe88bfffedbeaaabfffffffffe0f
  | 1, 14 => 0x223f921f94ff55ff55f0ff55f7f8827f027e7878787866787867dfdffffffdbff77ffffebfffffe447f243f29fe01fe01e1fe01ef6077df77df0000aaaaff222257aaa6ba52386aeaeaeac47fffc6a7e20822083fffd5554037776a1c1051c851a66666666aa626285
  | 1, 15 => 0x9980200020ffff555500d5d5884fce38ce395555444455444456854008200800000000000022020767f243fedff11fe01f5fe01ff7104b604b40000000000a0a0cfdfdffdeffff77777777ff7667fc7c79e771cb7777fffeab7776b4aa804940400000000000015410
  | 2, 0 => 0x1116794470d5d5ffff88d5d58d5fdffdefffd55555557fd5447fe020000002400880000140000007e7ff7bfedffbbfffff5ffbbff9f9a69da6baaaaaaaaff8888a8707082108019998888801999a83ffa492a483fffd555403ffffe0bebffff8e5bbbbffff55ffff5e
  | 2, 1 => 0xf1e5fe25fcf3f3f1f1ccf3f3dffccb7fab7ff77777777ff27267c7c71c6208333333330033332b02208e008e1abababab11abab1addc06de06b00ff00ff0f00ff087ff49254907fffaaaa807ffffc019a402a40000000000002828c01df60176001e1e1e0a601e1e60
  | 2, 2 => 0xf104fe04fcf5f5f5f5ccf5f5cff8827f027e7878787866787867fc413f813f3c283c28333c2833e000000000000000000000000001f1c309c30cccccc44a0ccccad077d80fd8187850785198785180fcffce7fdbff77ff77ebff77fe3e38e338e5999999995599995a
  | 2, 3 => 0x223f921f94ff00ff00f0ff00f7f071c731c699999999aa9999a9783841084008888000000888940002db6adbe00015555fe00000ff104fe04fcf0f0f0f0ccf0f0cfffffffffffffffffffffffffffdfdffffffdbff33ffbbebffbbfe7e7fe73fedff11ff11f5ff11ff
  | 2, 4 => 0x222d920d940000000000aa00f7d0500001c699998888aa8888a847c71c671ca22222222aa2222b4156402b60614141414660000601f1c719c72cc88cc88aacc88ad7fffdb5fda7fffffaaf87ffffffbbffffff7fffffffffffffffde3e104110419998888801999950
  | 2, 5 => 0xddd26df26bffffffffff55ff086eeffffb3dffffffffffffffc7b7701b281a003fc03d43003fc2088baeb4000aaabbbba01fffe08dfdb6dfa6bffffffffffffffa85dd0000fda555500007800007cd7d7ffffbff7777fffffffffebfe209fc09f9e1e1e1e199e1e19f
  | 2, 6 => 0x1116fb56ffc0c0eaeaffc0c08faaa0125010002a802a80007f842225b6d5b7ffffffffffd55541e3e3df7bdff11115555ff11115f776db6adb40000000000aaaaffac8b7faa396eeeffffd57afac79117fff92515557fffc03fffc1f3f3cf3bcf7ff55ff55ffbb115a
  | 2, 7 => 0x49204940000000000000007800924a925800055557f8000003ffa492a483fffd555403ffffe1eabfffc9f9ebebffff99ffff9ff104ff44fff0f0f0facff0f0cff17fcb1fca7f99ff88f87f99fbd7d2492a0822220000002aaaaa03e38e338e5999999995599995a
  | 2, 8 => 0x1f08208820cccc444400cccca84fcf3cef3dffffffffffeeeed6a7e20822083bbb91110033332a03e34d39041bbbbfffe01bbbb501f18619862ccccccccaacccca83030c310c208888888801999a9488fe487e53fc03fc03c3fc03deaabfffc8e18181d5d511d5d51e
  | 2, 9 => 0xf76dfeadfcfff5f5f5ccffffffffffffffffffffffffffffffffefeffef7ffffeabfeabfffe23ffffffffffffffffffffffffffffffe924a920fafa505000fafaf850514521c6911111112a8000297ffffdeffdbffffff77ebfffffeeeffffffe9ffabfffff1ffffff
  | 2, 10 => 0x1f1c719c72ddddddddaaddddad5fdffdefffffffffffffffeeffc7c71e771ef333333babf3332b5eed2495241ffeaaaaa01fffff05f4924a820dddd555500ffffa84fcf3ce4107fffffff806eeed6191ffff86115557fffc03fffd5aaa80dbc0d6000001541e015410
  | 2, 11 => 0xf984fe04fcaaaaa0a0cca0a0cfcfcf3cef3df77777777fe66656a225b6d5b7eaaaaaaabfc00001ebebfffd041111155540155555cfffffffd72ffffffffaaffffff555fedafefffffffffffffaafbffff5d6f5cbffff7776abfffff5c9ffffc71aeeeffffeabfffead
  | 2, 12 => 0xffe924a920ffff555500fffff8222ffff146aaaaffffaaffff837c413f813f3c3c3c3c333c3c33e002db68000000155540000000c223f921f94ff55ff55f0ff55f7afadb6fc316eeeffffd57fffd4088fe487e53fd57fd57c3fd57de3e10411041bbbaaaaa01bbbb50
  | 2, 13 => 0x16db56df0000aaaaff000007c77da4fda5ffffffffffafaf9807c71c671cb33333332ab3332b53f10411041555400000111115000000000000000000000000000111fc90fca7f807f80787f807bf7f2492a083fffd555403fffea0bebffff8e59999dddd55dddd5e
  | 2, 14 => 0xe0e30c6309333333335533335078827f027e7afafafae67afae7efeffef7fffffffffffffff77ff3f38e338e5ffffbbbb55bbbb5a1f1c719effccccccccffccccadeee036f035807f807f87807f842ee800075caaaa80002a80003e57f7ae33ae5ffffbbbb55ffbbfa
  | 2, 15 => 0xefb01fb030f0f0f0f330f0f300774805d818505000019850518019ec07ec0c00002828cc2828c1c5ff3cff3bfe45fe45ebfe45ef0efb01fb030f0f0f0f330f0f30788b7fa27e7afaffffe67afae7e7e79e779efebebebebff6362b581800840000066002200006600
  | 3, 0 => 0xdfdffffa6bffffffffffffffae000900a901800005051980000027e7bef7bffffffffffff7776bf3f3cf3bcf7ffffffffffbbbb5abfbfb29fb4ffffff55f0ffddff9b96d946da000000000055447feaa80006e3ca8a80001dc0001c23e3cf3b8e5111155555511115a
  | 3, 1 => 0x223f921f94ff05ff05f0ff05f7fff49254907fffaaaa807ffffc1fdffffffdaaa22aaabeaaaabfe447f243f29fe01fe01e1fe01efffe924a920ffaa550000ffaaf85050000bef911100007f800028d7d2492a0833331111003bbbaa00000000000aaaaaaaa00aaaa00
  | 3, 2 => 0x150c708470c4c4c4c488cccc8d4a8f3ce23c7afaffffe66eeec69117fffc92d5557fffffffffc183e38e338e5bbbbbbbb55bbbb5a00049204940000000000000007fff49254907fffaaaa807ffffc2aafe487e52aaaaa803c2a803defefaeb7ae5ffbbbbbb55fffffa
  | 3, 3 => 0xa0a000038d2222000055000050d05b6dabef911155557f80002be8280000e348888000154000142447f243f29fe23fe23e1fe23ef0016db56df0000aaaaff000007d55fedafefffffffffffffaafbcec80007fdaaa200003e80003e7ffd2495241fffeaaaa01fffff0
  | 3, 4 => 0xddc06de06b00fa00fa0f00fa087fffffffffffffffffffffffffc19a402a40155555554017d7cc0eedb6d5b6800000000015555fff116ff44fca0a0aaaacca0a0cf8f8f7def7fe66677777fe66657c6451c451ca22222222aa020235414000020044440000000000a0
  | 3, 5 => 0xffedfeadfcfafaf0f0ccfafaffd55fedafeffd7d7d7d7ffd287bd8186188610000000000088894bbb804940d6015400001e015410ffffffe920ffffffff00fffffe1b9fd94fda7f807f80787fc47fc808000061000000000000001433f18f118f1ffffebeb99bbbb5a
  | 3, 6 => 0x1f1e79de7bcccceeeeffccccad4fcf184f187fffffaaf86eeed6888ff6d7f7ffc03feabfffc03defeffffffedffbbfffff5ffffff5f5fb6bc30ddddff55a0ffffaf7cc27f027e7ffffafae67afae7dfdfffffed3ff77ffffc3ffffff414000071aeeeeaaaaaaaaaaa1
  | 3, 7 => 0x60610421000000000000222250555fedafeff77777777ff7227bc7c71c671cb33333332ab3332b5e209fc09f9ebebebeb99ebeb9fdfdffffe7bffffffffffffffaf0000000b6f800000007f800000ffffffffffffffffffffffffffebebffff8e5bb11ff5555ff555e
  | 3, 8 => 0x1d00618062008800880a0088080f8e38ce396eeeeeeed56eeed69fdffffffdbfe23feabebfeabffe209fc09f9e3e3e3e399e3e39fffffffffffffffffffffffffffaeaffffa396eeeffffd57fffc7ba3cd35cd2ffffffffffddddd41c1c71cc71a66446644aa6644a5
  | 3, 9 => 0x5f5fffe820cccceeee00eeeeae5fdffdefffffffffffffffeeffd117fff80015557fffc03fffc19e209fc09f9414141419941419f1f08208820dddd555500dddda8444924a925ffffffffffaaaa8006411c011c33333131223131235e209fc09f9e1ebe1eb99e1eb9f
  | 3, 10 => 0x1114710470c4c4cccc88c4c48d222ffff0002aaaffff807fff83101001080000000000000008801bfbffffcf7ffffffffffffff5effffffe920aaaaaaaa00aaaafe111fedafca7faafffff87faafbd117fff80015557fffc03fffc180000000000aaaaaaaa00aaaa00
  | 3, 11 => 0x606596259400000000002222578f8e79ce7b6666666655666657d818e398e34000088895488894abebffff8e5bbbbffff55ffff5e445ffff2035555ffff33ffff067ccb7fab7fffd57fd57ffad067c7c71c671cb37373736ab3736b436000010411110000000000150
  | 3, 12 => 0x7f7ffffff6ffddfffffafffffff071c731c699999999aa9999a978386188e34888800015488894bc9ffffc200eeeffffe01fffeac9f9e79de7bffffffffffddddad3fbfdb5fda7feeffaaf87fffffd99fffffe52a802aaabc2aaabdec0c30c430800000000004444a5
  | 3, 13 => 0xbba0001fffaaaa0000ff0000f98f8f7def7feeeeffffffeeeed7d99a61aa6100000000000a8a9ca3f78e33ee79d9d99997799997af54dfea4fca0a0a0a0ccaaaacffff49254907fffaaaa807ffffc088fe487e53fc03fc03c3fc03df3f34d3b4d7ddddddddff999950
  | 3, 14 => 0xefb01fb030f0f0f0f330f0f30313fcb1fca7f807f80787f917beee80006daeaaa80003fc0003e03e38e338e5999999995599995a3b3ff31ff6ffccffccfaffc4fff479e7b9e7ffffffffffbbbba97ffffffffffebebebebffebebff7f7fe73fedffffffbbf5ffbbff
  | 3, 15 => 0xa2bf921f9dff22ff00f5ff00f7800b6dab6f800055557f800003eee800037f2aaa80003300003e63228e228e5919191915581811a1f1c719c72ccccccccaaccccad7071c311c219999988a81999a97fffffffffffffffffffffffffe447f243f29fe01fe01e1fe01ef
  | 4, 0 => 0xbba0001fffaaaa0000ff0000f9911fc90fca550055007855007bc19a402a40014141414003c3cc0bebffff8e5bbbbffff55ffff5e5f4dfeac70ddddf5f588ffffaf0000000000000000000000000007c71c671cb33773376ab3376b48892494000aaaaaaaa01fffe00
  | 4, 1 => 0xf996ff56fffffffffffff5f5cf8f8410441066662222006666542a2c9254f3ffffffffffd555543bfbffffcf7ffffffffffffff5edfdfffe820ffffffff00ffffae7fffbeffbdfffffffffffffffe8005b6d5b7c0002aaabfc00001e3ffee3fee79d9d9d9d779d9d7a
  | 4, 2 => 0xffffffffffaaaaaaaaffaaaaffc44924a925ffffffffffaaaa800000000000155555554015554003e3ce3bce799999d9d7799995ae0e38e638d3333333355333352fff4925490777722220077777c3838e398400cccccccc00cccd48447fb6bf2954015555e15401ef
  | 4, 3 => 0x11111111001111007ffffff6fe7fffffffe67ffffffddfffffff3ffd7fffff3ffffff332cf2acf7d5d5d5d5ff81811a223f935f97ff00ff0af3ff00f7f88b7fab7ff8787d7d7ff87867d11249280015555555403fffc003e38e338e5999999995599995a
  | 4, 4 => 0xf33ffe1ffcfff0fff0fcfff0ffffcf7fef7ffffffffffffefef7fbbffffff7fffffffffffffffdffffffffffffffffffffffffffffbbfff5ffffffffffffffff5ffccc00000358055000007800004088ff6d7f7ffc03feabfffc03dfeabfffc9f9414155559955559f
  | 4, 5 => 0xfffffffffffffffffffffffffffffebadeb9555544445555557ebf77fffdbffffffffffffffff3f7740003fff55540001fe0001f3fffb6de920ffffffff00fffff83bb4925490000000000055557c0000125012c000002a83c000000000000000000aa00aa0000aa00
  | 4, 6 => 0xfffffffffffffffffffffffffffffffffffffffd7ffd7ffffd7fc2a80006c0c28280000cc0000c1fffffd7ff9ffffffebf9ffffff776db6adb40000000000aaaaff800000000002828282800282803c45bfd5bffc3c3ebebffc3c33fffffffffffffffffffffffffff
  | 4, 7 => 0x667fffff94ff00ffaaf0ffaaf7ffffffffda7ffffffff87fffffffffffffffffffffffffffffffffffffff6d7fffffffffffffffcf55fffe4fcf0f0fafaccfafacffffffff4907fffffff807fffff0000a290a34000088895400000bfebffff9fdfbfbffffddffffdf
  | 4, 8 => 0x7ffebadeb9777766665577777ebffffffffffffffffffffffffffffff6d7f69ff55fe01e1ff55ffffffb6bfb4aaaaaa00f0aaaafffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 105 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 105 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 583 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 583 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 583 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 583 then wireAt i else 0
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
  | 5 => 5
  | 6 => 187
  | 7 => 1680
  | 8 => 869
  | 9 => 19
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfcec35c2d8d390afaeb1453f84e112673b197f82
  | 6, 0 => 0x5045a2854fc08e324ecee09c4e52724d4db4dc5e4c314a3e4ae0826f4ab994464a1afe80499a1edf454b52b3435a0ff741c3ee013dad919b3be3069c3bdb85843bd0c6ac3bca9f273a9b0dd439931049396dfba537af83c037a5665c36242f5e34f3f92c34972aaa344097ed343736b132fbce5e32b1c2e832af7688317f439c3073a6ac2dca3dd12d080a152bcd80c82a0de9f82747f88926d327e0261d6b822615ea6a242aaec2226c1c44215505bb1ed588591cb0fdef1beb46b71a16ed8f17a26f381433c33c112df5781129a4fe10f94e430fe628d70fcfc9520a43427b0a3779d80978b8540845426a07d02ca5077fe6a605aed4160100b666009e090d
  | 6, 1 => 0xac65258ba82a65eea4136fd1a4024db0a23b1f34a164fcd3a12a092a9f6409e89f5c88d09d1d05c199c4b34c97ec637e969f8a71965bd351951d741e942ed1b99407c94c936a6f3e935fb06692d654e08f89439b8f11dd5b8e536a118bc3bc848a4bbf028848f5f187cb9c3987576aa7874740ef80b2b5f180ab34d97da4d4247c3fe4e77b34caad7b1bcdee7aea777879670ed57448c65d743fe7a97350cc9e7346579c72a9809b70a953be6fb6b5836be30b1d6a005ed4682315be648480b4640de011632c46d3627be56e621cfa945f8409ae5eee0c9d5c9aeb535c5ee5925b92f40f5b64e6e159fafd4659f59f4e57937d60549f78a752e854d0521fd0e0
  | 6, 2 => 0xfe8ebb75fe213e4bfb60ec2efb596b16fa0a2e38f8dde246f8d3236ef6eb728af68ef135f52de24af4a5e9aff42f9dc3f134d4e0f067712ef0339f1befd6185aef30c7b5eef20231edc31b4aecac5dd8ec2b445ae9120d69e318472ce2c8de61e23a6eefe1ecb516e0cefb00dd689e08dd5b36b7dbd89dc3d9b35ab1d83a1e93d81e010fd722280fd6804541d4f2a517d23b298ecef19440ce356180cdd08711cdd0402acccc7291cc1301ecc9ab014cc5c9abd1c4fe7073c36c79c7c20c212ac11182b6c01b0696bd52def2bb152a14b9653da6b85bc7d8b5379310b3d07793b2b458c1ae3a9792ad0f2a27
  | 7, 0 => 0xa02153f09a9e51609886791095f58b00955fa5609085715090035de08ff991c08d2564308c240fe085d631f0854b334084fcf6208439c0e07f001d1076ca8b5074862a9072f7f9a070a077a0703f3cf06e1b52406a58873069ee05906702c4b062261d5061fa530061c45b5060df97305ea760e05de29be05adbcb605809f57057cac94051f44d704c274a204bc783904a619a80406ef930402e11603f344bf03b4ae7b039d8bc8036ac1880350ee2d030285c302ff5ee202f837d302b1b4e602862a770285c8da01ff728b01f2ab5901dfd2d501c0a2e701701e9d01520e1401452fa90126197400e3454100ddacaa00bd49f700957acb002c613800173993
  | 7, 1 => 0x13fdc17713b89b3113b644a213b0aa69136dfdc713451f541335302c1302a25012dfbd1b12a578e81297dbf8126ee6ee124f981e12373fbc12344f22122445001218da5a11cfb3ee117210dd114e426211452137110d860010fe772e10f0ded710e7060f1090d493105fae6e105b5a671014415a0ffd77280fb83edd0f951dac0f34d85c0f00e8f20e657e930e5087eb0e15d18c0e02eb100d8acb3d0d5866180d1f9b0c0d1c85c60cf472090cbe7aec0c51f0e90c3670f10bab3c220b9cd77b0b802fe30b7e38150b6823d50b6370810b57c2f90b5267ab0b1cf3e20ae507220ac65b250aad3d6d0a9c659f0a6e173a0a61ec200a4627ff0a439f390a16b86a
  | 7, 2 => 0x1d04ddf91cf51ab41ceb37d71cdfae901cbc460c1cbc0e2b1cadccc41c71e4881c1fbec51c0f84c21bf5e1041be5404a1be0860e1bd8fca61bcad3701bbca6341b5765041b2429571ae869901abab8251aa0e7c51a74c3591a5924cb1a42a17d19f6988819a4fbc219a3b79719574436193520121931313f192abdeb18fa936918be3e00188ddd57182d10ee17fc2e0c17f82e6017dbd64a177f261c17643bc3175808f0174e236c1749637517319cfa16f60d7916ebb48e16e7fb5f16d9da4616a70093165ad6cc1629b54d16266467161547e0160187df15fa42c915e7beba1557faf4154ba2b4153fddbe152e3375152a4a5f1513d52b14d1eced1499daaf
  | 7, 3 => 0x2619d54a260f2fa525b64e9e25b09a14259602d12592bbe8251bbce724f5ea6824a81ff22472386924510b1c2442f9022409cb5223f4142323d66c0123c3d3e623bd7fd623b65b902362218523576d9f2341c0f2231151c222ee679722db000a22861e72227764612272cfa3222f34b6222e29c8221d0249220049b521fca9e321fc0c0b218e6eda2165feb721377e6e20e5525020d7c66920bf63c920b904b820a45b0a2086e9f02014f6c6200418631fd917271f83d1e61f4709081f3d62c71f23ed1d1e9c7e4d1e8d2ca81e7de7211e78be8a1e6a217b1e52e8751e4bb9171e3428821e12f9cd1df8bd821df150721dcbd4a91d74b63d1d5bf2cf1d18c2e8
  | 7, 4 => 0x3033d2f030166e862fde5ea72fbfc64c2fbed9f72f996bda2f97392e2f712a4e2f3b37e52f2788eb2eeb9d9e2e44bd4a2e17c79a2dc2b55f2d9ecf902d8fa4172d3c4e342d2583f22cd3970b2c89e7172c76e7bc2c51623f2c2b59052c2442da2c0bc31d2b9b32122b6264c42af239c12ac92e7d2a9d14172a838c252a57f2012a3f643f2a0de9f829e3487529b979b429acf089299da084296ceded290bafe22906cc1029018c1128f77bf628d519c928c747de28a985ec289afaa12899f5ac2891e9e228727a4428453d97283e12892823bbeb2792ed33277030e42755dd07274327e326cf67d326c4f62126c4124826b70f43268b5817265d765726360693
  | 7, 5 => 0x3944da05393e2975393a1946393070e1390fc926390d6cb5390a1faa38e40d9c389f2402386169bc3786d8fd375409f4373c43c536e9b4de36b87602369a158a367e9fd23674f5543642a918362e5c243621d650362166ce360ef7a2360e644d35d2ac5935ad2d643535c065353188ad352c5bc1352a871635001e8d34fe19b334f8f66034e5111d347febe2343e2e1c342ef2dd33dd330933c0807b338ca3333386d2de336af7b63341e085330fd5ca32f95b2332b0d2f1329b66cd32958d94327888863269850132607e9c3245056c31fa58a83181e348315b24cc3112571530f8a76830e893b330d324b630cc821c30be6335309f5c533084f21b3061e1e0
  | 7, 6 => 0x440e6a4d43fcd50743dcc8b443c02be143bbe51b437dd1d54308a04541ee1c4e41dca50e41d1236f41ce606a41aeb7604168482f412de94d4128b85841240f5640ec952a4062af31406011a840438986403f44623fea01423fbaa9753f9658e93f565a033ea6761b3e9ab4e33e9706b43e70278a3e5784fc3e5292743e47ef593e06d4c33df1af803dc122773da1925e3d7fd1de3d79f0be3d6d90453d6b85a73d53b7463d41f7523c8b15413c799cf33be97a793bdd40a63bdc04213b8770e43b8014423b7246d03b71b4d33b5279633ad32eb03abf5c353aa6996f3a6e72be3a6dfa2b3a5a8dcf3a0ea20039c4b5a939c351b339a231d3399a680e399419c3
  | 7, 7 => 0x4dabed604d9dd3c94d974eeb4d5727714d3068584cc975b84cbfb1264cafc42b4ca95ac74c87408b4bbd63774bb054c54b96cca04b4d3a7b4b49022a4adab48d4ad8304c4ad4bf8d4ac5b9a74ac1297b4abd17144a50ca2949ff594849d14abc49ae78a4498de1cf49880388497e448c495953bc494aa0a148fb6fdc48eba98648e27d6448d1af4748a074f0487a7262484a46c9482c689d481ce8154817cd9f47fa2491472d534d470492d146d50fe246c41dad46c0e4b8468e74ce467018b646401453460c3ab745f9c48845d30e8d45d1dfad45c7f056455d2da445553f88453b51c8453a480944e89d0944cc1fc544a53e48449cab7f446036eb442e6dcc
  | 7, 8 => 0x585f81d558542b18582e95fb5801f3c35758950457070c4f56b3e7e0569d4a9c566de4245644c5d0563cbfc7562a450e56156b0c5600458e55e5f96d55919f6c551bf51d5517ad0b54edeb3854afdd6d54941df65476faa3546fb41b5442c47554101a5e53fc49d053f4d42853b5266e5392541d53580fea5320374052ffcd5b52f5349d528538df5282debb51b27c0b51755fe351133db950f6596350d6549e5091884c5075d6a5505c8c79502950cc4fe2b4ad4fdce9894f794c924f6d14b64f3dc68f4f3155844f2eb7bd4eff78564ef26a844ebd87044ea8df604e8b04ec4e6f646e4e6d26c04e52724d4e2918924e062f8e4deb8f024deb255e4dd8066a
  | 7, 9 => 0x62551a03621f44dd620adbb96201cc4d61dfb50661c4ca0961109d0b6107235260fa863460c2b5c860b4ef9f60a9d6ec607aee0f602730d05fe8db155fd8f5d75fd6473d5fc99ec35f58cc9f5f57bf115ef28c9d5eeead255e5e75555e588f0c5e248cf35e0bf3855dfe5fd95dd98a345d2a089a5d2738d75d1cc4d15c8581a55c7888225c45c1fc5c35b7855c19f3645bf34b495bea40a25be9bf4c5bd7019d5bd210fe5bce6d9b5bc1c96e5bbbe13e5bbb63e35b5bdba75b24f6d95af9d14a5ac5551e5a9addfb5a9ace705a659f515a25d2055a1f30785a18f8a05a0cd13059fde2ca59d312405998ce0d591952a058d1285458bb830558b753e75889655a
  | 7, 10 => 0x6dbcd8ca6db07f1a6d9299316d3864836cf6ca2c6cf5228b6cf2dada6cb71cf26c895a616c85ab036c583cad6be08eaa6b9f19b56b93c19d6b7413c26b71051d6b4ae2e26b1e92b06b141f176b00bbd16ab70fe66a9092d569fc764669cebe9e697ec2f16903158268f996fa68ca45766889e07368619d0b681960256811d6916807888b67c25a2a679e9220679d2e7c678c0c90674794956732cddd66cbbb606670aba7665c3713662ec6246602c52a65d8a34865cb6ba365a07173658549d7655ad61764f452d764e9940364e4a61b64e1c785647651c36451957a6401096263f6989a63e896a263e0daa363d7187c62ccf2c462c3733962b8b0a9629bc29f
  | 7, 11 => 0x7780824677454c1d77210dc976ff402276b79a6b7679e2cb76689af4763f83c3761b00327609b9cf75b65fd375ae762f75ad674975990a0b759330d27567283f754a76b3751a8a6974fcac3d74d11cd3748abf9d746f70fc746a552e744c28c0743fe7a97429f334740f0c9873dba24373cc9d9e73c3faf3737b8eb1736600f47347d38f7340ec5073405c567318b350731551ac72fb49e772cd55e772bd698a729ab36a72562a0c722a8a6e721be5d971e9d2a171d18b3771bb686171ad561171809d01717509e27154dd3a709b5362709007b36f61bd9c6f14064c6ed9ebf36ed607c66eccc5766ec677196ea25b2e6e7efb006e730c246e623f736def1a86
  | 7, 12 => 0x816145a28159c9f0814e34138141899c8090e31c80761e00806297bd8028538a80199cab800163fe7ff077797f7740317f6643967f570ff07f544fe57f4cf4837f19fcc57f16c98d7ed72b9e7e836c017e3f99827e36f1407e1a41d17e0913087dbd17867d8a0d707d8139827d7f39fa7d6c15fc7d58310d7d3460b47d2cd0197cff4c067cf9946c7caa47f77c5bf14e7c327ac27c23b9497b51cb1e7b4e4f277b4e07a07b3c6fc47b32f8117b2d98fc7b1569587af6e92c7a6cb7da7a5ba0b47a4fcabb79decae4796f7775796ca7a079478440792cbe247929a61479166a9a78dc266778d1f4b478af36c1788830f1786ac26e7830c90277f5cd5477dab3ce
  | 7, 13 => 0x89fa684089a81592898d9a64898c180c8985c13e897c40698949df09893e637788de689b88816c49887f3abd88718ff1880948ff87efcf6b87e642ab87e6404787cb40058746381b86d79ddc86c4cffe86a6bff686a4b7d68698f625868e9052867a87588676cf718645f255861c2e0f8615c61d8597b3f0858bc6a585820d04857d0f57857a9b8085325e8684f45e3c84d1ef8584c8a231848f9194846045eb84554d61842f35f4841b59318418d0d183bdb7d783bda70983b60a8a83b5fb248395fa12837e504a837178e8836a6438835d25dd833ce7a0832734518320314982be731782b9ab55820e257e81eee4a581bdfde081b2eb5a81a629c481a40185
  | 7, 14 => 0x93ce17f793cbe0d2939604c3933652cc9329b46892d2e287929de29c91efb2f69181ae30914695639113b1af9113a2ba910cf41090faa97290bc7cdf9063591e9041c92b903a895d8fe4f7088fa43def8f9568fc8f815d008f6d02cd8f212ce38f15c2b78f0e14ce8f0d1f5a8ef7b3368ef38f198eef412e8eec82708ed7b53c8ec5d16a8ec1da9f8ea617348e5935b78e112fb38deb1aab8de5b3888dafcf868da15e9c8d6196138d5841f38d40570f8d31ab898d2a907c8d289ce68ce575f98cd57b3f8cc75b0d8cbb457b8c3f7de58c2801cb8bcf54e98bbbbc3d8b9b95078b4205528b02c9b08afb01f28adc37258ab372f48a6c67b38a45159489fc1541
  | 7, 15 => 0x9dede79d9dbfc3e49d693aad9d2794039d1eedb49d1cd3b69d16fe069ce977709c9b90cb9c77b90e9c6c5b109c542b6c9c115c8e9befbc849be8896a9ba7c0bf9b75d31c9b23b4889ad50d409a5d01ff99ffa31e99eba472999e74a49995b95899932315996acc799966336f995eda82993fbe53993a63059921bf1c9907b8ee98ede31198c009e398935c5e98840e31988348d297ee712497e462b797acbdb19791c134976dcbb09752cf479714bc01970def0e96e4dc7b96c3f03e96a4174196908a20966adc71966738579631d63d962b347495ffada995faf2c595f6876295dcf3a89582dc1d957ed42b95738f3a9537d78c9531e0ab94f202d4949afbf3
  | 7, 16 => 0xa6eefa16a6b9f95aa6b3d68ea6b39975a6b27d86a67bea5ba673440ca668c145a637c91aa6340c05a628c0c7a616e4bfa6076445a5efcd55a5577d20a544fc09a53e5d47a50c4a0fa4f402a5a4dddfcfa4d3afe8a4cde5cda48c7509a437b696a411b0a7a407a841a407827ea3fa86d9a357bc29a31ddd0da2ed63c6a2d1f228a2d128c4a28cf627a2836283a25afe33a2410fa2a21e5207a21bb82fa1d88848a1c4a359a1bba7cca1b6913fa17419bfa12d1aaea113d58ea11191f4a0fc0317a0ef45dfa0ea9daaa0df5038a0ab992ea01d40449fd19a899f5dbb509f473ef19f34cacf9ef5815a9ee672889ee33ce79ee1b6779e97a83f9e937c8b9e57715f
  | 7, 17 => 0xb4541452b4374c41b4098ec8b3dc40a1b398956eb374fb76b354df4ab350a29bb34acaf8b30c7f63b2de4f3db29efa65b26f6bf1b1e2dbb3b1d6f7a8b170af62b0f9b8a0b0d92a91b0c2fb64b096b845b03607c1b023ff7bafb0dd90af78d74daf54f230aefb7690aef18a41aedefe89aec80526ae86b496ae46bcf3ae42d19aadede56aadadf519ad71511cacf33ba9acda571bac928002ac65e7a8ac52b293ac013418abfe9dd5abb50135aba94887aba21d90ab8d39dcab53afa1ab2b35feaafc1242aafa63baaa6a355faa10cf39a9cf8fa6a9c4022ca9b9bcbfa9b3cc2fa992b8c0a964a337a902be62a8b21a30a8b0567ea868787fa7f0e008a6f39fdf
  | 7, 18 => 0xbdb67b22bdb64b1ebdaed146bda6d551bd816734bd49aed6bd3a3532bd339cbebca882cfbc9c0c5fbc2ccfcabc193fb4bbfe3380bbed5815bbc864ccbb907953bb8d5eefbb8c09eebb878fc6bb83c426bb34bab4bb33d263bb3314debab69fccba7e2584ba2a447db9a197a3b954e260b9042b79b8e1ccfeb8adcae5b89f86c5b89cf869b893aa48b88be143b8407714b7f02d8fb7e0d884b7a1f54db7a087e6b78e6097b777c4cfb7599c14b754e947b739b4d9b6f69a11b6cbfd99b6c19e31b699b24fb697b0b6b678c9cab6783b91b5f12616b5e76f9bb5ae34cbb5a4d64fb5a40fa5b5663557b55e57c8b55c4863b5582c3eb4c678f3b4ac0da2b49f0a9d
  | 7, 19 => 0xc84616bcc81f2730c818d4cec7ac80f8c7a5f6c4c7778c84c76de763c75404f1c6ac3bd8c675d919c65ac91bc639282cc6380503c5fd51b4c5c05a0ac5bf53d9c57678aac55a2346c52bf8d3c4c92326c4a4259ec49aaf2bc47709d4c45af3f8c44606acc412c2bac3e0e389c3b5201bc3a503cdc37cf984c3418c63c31dbbbfc2cff149c2cd0c77c2a30e25c28f84f6c28f7a3bc27ba007c26d8dedc1ef4465c1e4520dc1dd8b94c1c84de9c1ae50e5c19e8ce4c1878328c1816788c16dc736c1609695c1275bc5c11c134cc0babac4c03e47a5c03691f8bff9f808bfee87bcbfe32be9bfd66a53bfb5d86fbfa849dfbf96f89dbf42b562bf40bc43bf198673
  | 7, 20 => 0xd10a9143d0dc7e4fd09f043ed06fa669d02833bad008803ecffe75a4cfb91ec9cf1008b0cefdb9a1ceca382dcebd5b67ce9ae0cdce984a8ace4da72fce3ec4abce26e691ce18c81fce143b7dce0d269dcdf784aecdd53e1bcdd1fc9ccdce6d7dcdb84aa7cd8e717ccd77485ecd679067cd654347cd413f46cd3d5fe9cd27f3c5cd09af41ccf611f9cc731093cc478247cc3dd6abcc37351ecc15e770cbc0b069cb503a95cb321656cb1388dccaf61bb6caf4f3c1caed72a9cae3e5e9cacf588dca82e4d1ca5ac2daca3cff01c9ebfcccc9e741a6c9b9bb10c9911ba5c96a27d9c9544dabc91f10f5c8f25432c8bc9a67c8897a0ac8863ca7c8755623c854c46d
  | 7, 21 => 0xda706628da6b6eeeda208f12da117184da05f54ed9c766add9c529f5d9bea2ced9653f2fd9541a87d953f517d9521e35d92f797bd8c49050d8c02ba6d8726130d8200bf9d7ef4a94d7afbafdd7989f31d744fe3fd743ead6d739dc77d73385e9d72631afd6ecf6dfd6cee20ad6699a20d64c5e49d64aff8ed6377cd4d633f60ad6324223d5db0910d57f5945d53e2f9dd52267b9d4f9c91cd4ec4897d4eb6a13d4e71ac7d4d97a80d4d908add4b9852cd4ac1907d4a27a0dd4149cced3e17c61d3dcceafd3c5372bd3bf3db6d3bef083d382c126d31ed56bd303e4a1d2f411f7d2868156d27f003ed227c0c0d17678aed14ba1afd12d17d1d126340dd10f2d3a
  | 7, 22 => 0xe406020be3e840e8e3d9d697e3b596d1e3ae8bf7e3a2571ce38db4d9e3540c96e3470991e30f56ece2bad37ce2acace3e26fa990e241f56be2326e0de182da1be179f19de15d0f00e154300ae13c4d92e13c0a65e123dac1e11b01c6e10ba643e0e4ca1ce0c3e70de08e32fbe02ea024e0277a65e01c9ac7dff0c459dfcc4edcdf75648adf6be908df6a9961df5e8ecfde97e035de842ec3de6f68a2de5dd1ffde5c4386dda7b50cdda0e3cbdd777b33dd53bd86dd3d3700dd1950dedd18b4c9dc9f5b07dc730046dc33cd8bdc2535d0dc16dd87dbef145fdbebb762db8828b0db80ec10db6325dcdb57c61adb322c43db126aabdacbd15adaa35497da7d8061
  | 7, 23 => 0xecfba301ecdf4bdaecd6a87fec84cd3debf2933debedfa60ebbf6fd7eb8207cdeb7388ebeb69e513eb5b6847eaf3ab7dead7139aeac73b67eab87239ea7e5a58ea5ac554ea0dd1fae9dfdecfe9a35f3de98c43d9e9739715e95d0352e92f5526e92c52d1e8fd136ae8d49d57e8b96856e8a85c02e8a6674ce87e4c4ee85a06bfe857d366e7ed8c62e7627b59e75ca57ce759c3afe73c13c8e7014dfae6e25abfe6d02b6de6b13fbde668c321e641f7dae5eb0704e5dd8716e5cf861ae5939357e574d706e55f3bdfe53cb0e6e5272d10e51bf545e51ad043e4d8d7a5e4d89e58e4d7559fe4ca4778e4b2b810e485ba91e4802607e47dfec2e4428f14e4107ca4
  | 7, 24 => 0xf527517cf4dc2195f4b52652f4a87c20f4a5e9aff49dd205f498790ff494a606f48935bff4763a64f447d024f4182a96f3ebb465f3e928d1f3c09ea2f3aafd0ef39be306f383f695f3643e79f342bbfbf330b8e6f3061b36f2d5091bf28e22a6f270447af264f621f231a151f22eb883f22a66b7f1f919cef1aa0670f163e4e2f0efa983f0eb88a8f0ca90eaf0af8180f0980234f06eead0f05528faefc08131ef9277bbef7bc3b0ef55f99cef505835ef20aaeeef04a3ddeefdf988eee682d4ee9f484bee9ac4e2ee858cb8ee5c41c7ee573222ee39fae2ee0f2c2aee0d9087edaa811fed7f06a7ed755617ed5c2079ed2a0d41ed145c1aed11c5d7ed10be9e
  | 7, 25 => 0xfde618fefdd56a8efdacc1effd576461fd3f6a72fd3b8b21fd0dbf9cfcef2995fcead502fce43c25fcbd0637fc4a3acdfc09642efc05117dfbdf11d5fbc7885bfbb3eaeffbaa56ccfb97cd91fb914d86fb7b65c8fb688e2afb5e3d05fb449628fb3647f0faf72a31faccf6ddfaa06856fa6d2ca9fa5a98b7fa0eb0fffa03ea7bf9f3480af9b23920f9b12052f986b781f97bbcf7f9664453f9494da8f92eead1f8e60afef8d54773f8b10098f88b93dff88aecd1f874c9fbf87247fdf838a23cf7d7dc52f780c77cf772b562f72a3f4ff724aca4f719cb24f70c3badf6d1ef86f6a6a6fdf6819ca5f64e45d9f5fc8564f5ef83e5f5a8419df559bdaaf55976bb
  | 7, 26 => 0xffed5e5cffe094c3ffdf9f6affd52eb8ff958801ff68985bff5e4a71ff54216aff49b02fff3f7254ff26c921feeafb53fed634b2fe5521f7fe189a75fdf433ae
  | 8, 0 => 0xf3ad1d20f0eb80d0ebf39420e6e27760e1ba54d0e0815b50dc84fe20d7d6c860c773f860c61d3620c51f0e90c0d30c80bfe0a830bb540450b15f2c70a944c7d0a6775ad0a39349c0a1fa6d6098434f409362f25092d7b59091c8009090539cd08f35af2089092cb088e2d48084ce4640833f081082f42f207db97c807c4f17b076dbcc5074f5184069910f8068a022606313f63060e483705dedabf0542e9eb053879fc052a6dd704f8aa7204d9263804c063540455b2390449746d03b7b653039fa6b5036a1861034fb32f029f3d03025d084f02364b0c02073845017be39a0149a9e501203cb5011ae94c0109c30d00e34df100ddf2a300274461001a2430
  | 8, 1 => 0x2337f35b22e9472922e2f89f22a83ace227957f72272cfa322628db6224ab55921d1e5fa21bca959213adaef211ed87820c162cc209f67771f6c42e51f5f298b1f233dd11f150aab1e4a28f41e1f0c7f1dedaf2f1de9b2d51da0ad9c1cca14431c726da01c4f9d401c4397801c21cf931b7a5e6c1b23c1681afe2ed51aea0a4d1ab270b81a80a4a91a3c9bce19d93785194af0fa18f6971718668b021849a47e17beeb921795e89716bebe4f168f19c1165c071915ecdf7b15d593211526407d143b447a13753dcd13741cbf136fccfe12859ef012621fea11f56dd811f2fca411aa665d1133706110fb98ac100ddd370fd78a7a0fc3b1df0f8b0a810f3fa590
  | 8, 2 => 0x36c21e2336b8da2f36a4a3bc36703f8936650291360eea82360b263135758c3a353ad8eb351f4ba534f24128346eef69343d60ba330fd5ca32f7a62632c6f131327bf05331f62cad31caa44b315793513061e1e02f2788eb2efa42272eaf12402eada9342e5ad0f42e4d59812e1d54c32dc2dfc42dbc729b2d8692982d85324f2cb507312c76797b2c75d4d22b6edaf12b6276682b44983c2ad6a3842aa02e0c2a709c152a4383fa29c14690298a64c92946da2728c93b4a281f543527dc96a027b71d742770017727335ae826e82b012651630825b09a142592bbe8254a64ef24ebbc02248ae7172456a3632406283b23d66c0123c8f7f123ba19b02386ef39
  | 8, 3 => 0x47aeab82475dbbe84750e8494732c7a14719203d4674aa7a46710d204601619d455186bb451304ac44fac76444bce07c44474d2343ce3f7143baff44437dd1d54328eb014319324343007ac442b3a25d41ce8a6741a5e6104127055140fbaa5140c24e17404f1c0b404bf1994004bb263ff68f7c3f96d4a93f3c68383f2081f13ef803273eaffdf93e95daab3dd5d1c13dd234a33d79f0be3d64d1663d5b38783d4653de3d421e443cecc7523cc3a4413caadeff3c82caf53c72e43a3c4fa8a53bec44403b772aa23b6203c23ac240543a9b4ae03a5d6d8d3a4ff2593a3de66b39c157c73958a0f3393070e138e13390386f3fd6378e462f375cae6737599ab2
  | 8, 4 => 0x5ad63cb15abc8ed05ab1743c5aa50f235aa362225a718fc259ae2624595bcad858d9d417586cdc5d5843cc1457897d1857273c3757071c3856f6dacc56e8bb2356d70d6f56bc14ea5679e50d563eb4525628883b54e7127f54acda40549491a2548865cf547a381d546451005459f5dc544945c95408293353f2a6e153a138d5530624a652d9dbb35288adbf5259d3f65169f3c25148bef55146eedb4fd261444f47666b4ee79c974ea4dd984ddd2f934d8b8bdc4d654bd94d6518eb4d625a1e4d60ad1d4d4d1ae64d1f0d0a4c976bcf4c197ce34b8bd0864b7de2204b53c2cf4b4f885c4b1a6c9449f943504988038848f21333487a726248729a8747b97a1f
  | 8, 5 => 0x694327da692997356905f1de687be4eb686b79bd6820446d67fd978d67faecc9679d2e7c67226952670c27f9668492776673a3f3661c891c65ac0cb865a9e55465a07173658d4dec657e3cb1653f8376650d018564ea79b164bf7039640b0b2163e0daa3638c7ff96379968f6341849a632cf89862fdb38362e4a82462e1516562df2e22628e8b8f61f6fab761ef8f4561cbcfb861ba2ea661acaf40619d587e611f4c956119ebcc60e2837260b4fdac60800df66068b1075ffebdc45fdbcaf95faa0f485f9c88fb5f0070025efb95e65dfdfb1f5df356535df314645d9313835d2578a05d17cb925cd9d4965ccd19515c4f4d0e5c19f3645b9300ff5b642e40
  | 8, 6 => 0x7c5b23ec7c5139427bf5a68f7ba151157b9511f57b4906297b34b1e67b0689127a7d51517a73dcc579f7875079e8677d796de2c778e8b0d578bbf1df789c2ad678684b4e77666fac775fe21d76f5200b76ccd572769239d8763fb6b17610422375846a727583527675799391755088bc7506df3b744b2fc67432ac4a73f5bfea73c806ee723112c271e3484c716e180b70c409cc709f29e0703826c06ffb47d66ff842d26fe334a96fc23a426f7703606ecbe70b6e6019a66ddf391b6dc9ac696dbc6b376d9071996d7021b16d097f346ce1db266c3fb0cc6c2af9786be59fe46bdfc9916aa615616a971b296a49ed7c69f7689d6992b6f7698745fb696c7d4d
  | 8, 7 => 0x8e6174548dbd45de8dbb17a38d9263128d8d8c8c8d7050208d6196138d2ca4e58cac0e998ca08ee28c564a1f8c2c63ac8bd5dd3d8bbd1c568af104c38a59084f890870db8870e3ea87d44ae6878bfb77873e4523873a781286ca8c49862c0e7885e9baae85618e77855fe17685096e75848e7339847d64f5847427a684515c628418d0d183a7510f838f11738326c83f82bdd06b8269d1828245fc6c81a96b4a8166b8128162dfe381474735813494a080f867438065600a805cdfa18059a2528033a9f3800163fe7fd0a08c7fb76cb07f4e6f717f3218677edfe1557eb1fcf27e66cd0b7e22d36f7e1a41d17e1902957df89e587ddf8e827d7af2fe7cd1c313
  | 8, 8 => 0xa44f8f04a34e479da31aba40a250b03aa1f93924a11191f4a08a9f8fa0879d3aa02f27be9fe86e8d9fabd1cf9f9d36f59f665d639f1e214a9e937c8b9e6b37349e57715f9e2ebeaa9d99e6009d7dd3be9d74f3089c2db8489be8037b9af4a6149a6fb1559a2e810c9a24df759a1f044199e605dd99b0d3c29980045f9917c933980b978697ac1cb997a08bf0971576b396d0746a96c7ac3d9676bde995f6170295dafd7595a5e4029575775e9570bdbb9510fdda9501a0859462b9ff93ed392e93676f2d92e0a5cc92b76c1d926d21cf92271bc39222e770913f15cc90bdf75290af3f809016997d8fd5b8278fb8059a8f7b7f1a8f15c2b78e9eb3de8e8a7246
  | 8, 9 => 0xba304ae5b94a71c2b91526ddb8fca74cb89f86c5b893fc46b7687b7fb7304f88b6d8d75bb6b87180b68da774b5f3d32ab4bc9425b3f98d29b3a73663b398956eb359fd8cb3294770b2fefee4b2f317fab288bb04b270e6dfb1c7f7b8b1c03c6db1b07a29b1835a13b12b8a76b0ba412eb08cb4d5afdf0f0daec60e88ae42d19aad8f2f48ad2b887fac905a35ac6a2aeaac0707d9ac03c689abd1ae2faba80171ab8343f3aaa5def9aa8f5ebaaa57ed2baa179779a9dcb0daa87d0737a873edcca854886da8249728a7d6ccb2a7b45779a787170ba7451c10a6c36e48a637c91aa58c2264a4f402a5a4df6420a4df4548a4c972f6a4bc5e18a493f4f9a46f7ccd
  | 8, 10 => 0xcbf8a2e1cbf52518cbf453a8cbc2a3a1cb4cccc0cb078035caff024acacc134fc9a9074bc9544dabc88e04d1c7b2b977c78ef939c74fc98cc6ff1725c6fce2b0c6b13515c6961c3bc666052ec665ab70c5b466f5c56e85b2c541960cc4fea445c467ff31c401c7bcc3fbbc62c3c94e1ec3b2d527c397ce49c35c2706c31a71ffc2f82f95c2838668c1c961a3c1c2c016c1a17268c188a4c0c13ca045c11ea7c2bf932072bf203be4bf043721beaa9bedbe46a967be137c31bde04f65bda79e73bd678d02bd29a123bcfc50b1bcb47917bca839f7bca76cc7bc493651bc1bf5eebbec2fc5bbe65413bb73ec4ebafd5248bac7e909ba9d028bba6412eaba5dd02c
  | 8, 11 => 0xe0ad28e6e052c65fe02ff8c6dfdc66f4df752a01df632782df14aed6de2301cdddcd7784ddcd5c28dd4e61d9dcdb46dbdccf8335dcae7700dbcd82d2db22e5a3dadfddefda67937eda40aaa2da3e4308d9d7a6ccd9ce1a0cd8a178c2d8a058a1d7a55292d70629ebd6d9413cd6d774dfd6069045d5a17579d58cc4afd56e1b5dd56ac50dd544fd3ed53e2f9dd4faffb6d4950c5cd3770f2dd33a43c5d3360f72d2f20251d2ef6187d2ef3c3dd2cc32a8d292fa8ed220727dd20732cdd0a58c92d0a04b2ccfa4eee7cf3c511ccf2bfc21cf2a06eacf1e1ca8cee4c0d7ce88a557cdfdc547cdf784aecd221a8ccd087d4bccf7257bccf611f9ccb1442eccaea0eb
  | 8, 12 => 0xf3481209f2d76f2bf2d2750bf2becd6af284aa95f2721ab8f2355aabf1c13b9ff1b3c92ff1714c2bf1585dc2f110d2ecf0cb414af0ca0198f0c94cbff07ed1b1efa22a00ef56e089ef20aaeeeda38237ed4cb68ced407379ecdca221ec49cb77ebd29a6debbf6fd7eb693e5beb5d2db6eb387d72eb2abf7bea52f08fe9c11186e9b49d18e98d012ee945017fe90c618ae79942e3e7919837e7484ecae71ca81ee6ede709e6c9add1e6b6c017e682d354e5b9d19ce591dc4ae57b7d34e4f1973be4c69a9de48b24f7e4491768e42de242e39c45fae2b31bb3e2a438f4e28d7487e2699555e1daa23be1b418c1e18cd7c5e1693461e1424fc0e11b01c6e10884fd
  | 8, 13 => 0xffa59132ff4ee851ff42f187ff26a433fea82cddfdcbb131fdae81a5fc481500fbfa4a8afbb07c3ffba4bd59fb97cd91fb8c9ad2fb7f6cb6fb10db2cfad91c3efa8ae9a3fa551912fa15893bf98822def98187cef9305a69f8213c27f7e6f7f4f6ba45b7f6b1a46cf65a6128f5fca222f5e2e823f589f083f50052a3f4d53b27f4ae1d67f412b20ef4063ffcf3f7ad9df3e99500
  | 9, 0 => 0xfbb07c3ff98822decd087d4bbe137c31b2f317faac905a35aa179779a31aba409222e7707b9511f56992b6f7586cdc5d475dbbe83f2081f1343d60ba2eaf1240227957f715d5932113753dcd
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x3c8610c130200000c11000025041200dc26440301
  | 6, 0 => 0x1095201002644020100010d5201000100a201000000e100000000e1000000006100000100a20100000c1100000000a10000000c1100000000a100000000000300000000000000000004000004010100000000030000000000000000000300000000030004840201000001210000300c82010000084100000000000300464402010000000002000000a10000360812010000000003000000e100
  | 6, 1 => 0x2008420000310c8201000000000300000000000000000000000000000000000000000000012100000000000000314402010036081201000000000000610c1202000100e201000001210000010162010046404201000000000000000401030000084100000000000000000c1100000000000000000c110000000061000000000003000008010000304c820200000000000036085201003608120100300c8201
  | 6, 2 => 0x40103000000000000000c11000000000000000004010300414402010000000000000000e10000000000000000080100000000000000300c820100320402010031440201003144020100011152010000000000000000000000414402010000040103003144020100000000000000084100000101220100610c12020000000003000004010300000000000000000000000000a10000320402010060105201
  | 6, 3 => 0x5840201000000000000000000030000000000000000000300000c11000061081201000000e10000010122010000012100000000000000310c8201000284020100000401030060105201000008010000000c11000005840201000000000000610c1202000000a10000000000000060105201000000000000000000000036081201000004010300000061000031440201000000a100000100e2010002840201
  | 6, 4 => 0x300000c11000020084200000000000300038402010000000000000000000300000000030000000003000008010000000c110000000000000000000000000000000300000000000000040103000000000000000c1100000000000000010122010000084100000001210000000c1100000000a1000000000003000004010300010c82010000000000000000000000300c8201000000e1000000000004
  | 6, 5 => 0x611012010000000004000008410000010c8201000000610000010162010046404201000484020100010122010020084200000000000000000000020003840201000004010300000000000000000003000004110000000000030000000000006010520100000c11000000006100000100a201000000000000000c1100000000a1000000000000
  | 7, 0 => 0x121020000010100000000a1010000000002000000e10200000541020000000000000000000400000000000000000000000000000300000000040000000000000000000400000000050000040103000000e101000000000000000000000000000000000000000200000000050000000006000000000600000000060000006100000000610100000000020000101102000008110100000000040000101102
  | 7, 1 => 0x40000000005000001210200000000040000000000000001210000000000010000000002000000000100000c81020000000005000000e1000000000004000000000000000161020000000003000000000200000061000000000000000000000600000000050000000003000000e10000000061010000081101000000610000000000030000012102000000000600000c110000000000000000040101
  | 7, 2 => 0x54101000000000400000000060000016101000000000000000000000000004101000004010100000000000000000003000000000600000000020000000001000000a10200000000030000000002000000000500000c11000000000004006010520100000000000000002100000008410000000000000000000000000000000400000000000000016102000000a100000000e10200000841000000084100
  | 7, 3 => 0x3000000410100000000030000000006000000000000000c11000000000004000001010000000000060000000006000000000500000021010000000005000000e10100000000020000000001000000e1000000000002000010510100000000040000010100000000a1000000006100000000000600000c010100000c41010000000006000000e1000000000000000001210000000000000000000004
  | 7, 4 => 0x811010000000004000000e10000000101000000000003000000000000000000000000000000000000000000000141010000000006000000000400000000050000012100000000000400000000000000000003000000a100000005410100000000040000101102000000210000000c81010000000005000000e10000000c11000000000000000001210000000000050000000000000000000300000c8102
  | 7, 5 => 0x40000012100000000a1010000000000000000210000000c11000000000000000000000600000000030000000000000000e1010000012100000000000400000000030000000005000000a10000000c110000000000040000000005000000e100000000000000000000000000000000000001210100000000050000000004000008410000000000050000006102000000000100000c11000000000001
  | 7, 6 => 0x16102000000a102000008410000000121010000000002000000000100000401010000006100000010510200000000050000016101000000000600000000060000000006000000000500000000010000101102000000000200000000060000000000000000000400000000060000000006000000000000000000050000054102000000000400000000050000014101000000000300001051010000000000
  | 7, 7 => 0x40000000002000000000400000000000000000003000000000100001011010000006101000008110100000c810200000000050000000004000000000600000000010000000000000000000200000000020000000004000000000200000121020000000005000000e101000000210000000101000000000000000000a100000000000200000000040000000000000000000500000000020000105102
  | 7, 8 => 0x1051020000040101000000000400000c010100000000050000000006000000000300000c1100000000000400000000040000012102000000a1010000000004000000a10000000000030000000000000000610000000000030000000004000000000200038402010000101102000000000300000c110000000000040000000002000010510200000121000000000000000000000300000161010000000003
  | 7, 9 => 0x40000004101000000e10000000541010000000000000000000600000000000000000000000010110100000000010000000000000000000200000000000000000005000000000000000000000000000005000000210000000c0101000000000000000000040000000003000000a1000000000000000001610200264402010000000000000000a10200000000030000000000
  | 7, 10 => 0x3000000e100000000e102000000000200000000000000101102000000000000000000050000081101000005410200000c810100000000020000000006000001610100000c01010000010100000000000600000000030000000000000000a10000000811010000000006000000000400000c11000000000006000001210100000000000000000000000001210100000c810200000000000000000001
  | 7, 11 => 0x400000000050000000004000000000200000c8102000000000000000c010100000c110000000000020000000004000000210000000161020000084100000000000200000c8101000000000000000121000000000006000000000300000061020000000005000000000000000c11000000000003000000000300001011010000084100000000000400000c8101000000000600000061000000000000
  | 7, 12 => 0x40000000004000001210200000000020000000002000000000400000000000000000002000000a10000000000040000054102000000e1020000000005000000a10000000000000000000004000000000500000c110000000000000000000000000000000100000c81020000010100000000e10000000c8101000000000300000000040000000001000000000100000000020000000006
  | 7, 13 => 0x1051020000000004000000e10000000000000000000002000004010100000401010000000004000000000600000000000000000003000010110100000000040000000003000000e100000008410000000000060000016102000000000000000000040000014101000000000000000021010000000006000000a1020000000005000001610100000c01010000000003000001210000000121010000012100
  | 7, 14 => 0x4010100000161020000054102000000000000000000000000101101000000210000000c8101000000000400000000040000006102000484020100000841000000000000000000000300000000000000080100004644020100000000000000000001000000000600000000060000000006000000000600000000000000000002000005410200001011010000000005000000000200000061000000000003
  | 7, 15 => 0x10510200000000000000000004000000000000000000000000000006000000e102000000a1000000000004000000000000000c81010000000005000008410000000c8102000000000500000c81020000054101000000a1020000012100000000a102000000e10000000000000000000000000000000100001051020000000006000000000200000000040000000004000000000300000000000000016102
  | 7, 16 => 0xa10200001051010000000006000000000000000000010000000000000000e1000000000004000008410000000c1100000000000000000000040000101102000000000000000000000000000000000000e1020000000000000000a10200000000040000000000000000000500000000030000084100000004010100000c810100000000000000012101000000a10100000000050000000004000000a100
  | 7, 17 => 0x500000000030000000005000008410000000000000000000000000000000300000841000000000004003608120100000101000000000002000000000000000021000000012101000005410200000161020000000000000000000000000000000000000003000000000500001051010000002100000000000000000000010000000002000000e10000000000060000000006000000e1010000000001
  | 7, 18 => 0x40101000000210100000000020000000002000000e10000000c81020000000005000000000000000c8102000000000600000121000000081101000000a100000000a10200000c1100000000210000000000020000000004000001210200000000050000012100000000610100000000060000000003000000a1000000000004000000000400000000030000000000000000000400000000000000000000
  | 7, 19 => 0x4000000000400000c8102000000000500000c1100000000a1000000006102000000000000000000040000000006000000a100000000000600000841000000000003000000a1010000000001000000000300000000040000000002000000e101000000000000000061000000000002000010510200000000040000000004000000a10100000000030000084100000000000200000c01010000140101
  | 7, 20 => 0x10000000001000004010100000000040000105101000000e102000000000600000000030000000005000001410100000021000000000006000000000100000c8102000000000100000161020000000000000000e101000000000000000000060000084100000001010000000000040000000004000000000200000000060000000002000000210100000000040000084100
  | 7, 21 => 0x400001051010000000003000005410200000000020000040101000000000500000c0101000000e1000000000002000008410000000061000000084100000000a10000000c1100000001210200000000040000105102000000000000001051010000000004000010110200000000040000000005000000000000000000000000000000000000000000000000020000000006000010110100000c1100
  | 7, 22 => 0x20000000000000000e1010000012102000005410100000000040000004101000000610100000000060000000000000000000600000000040000012101000000000600000c11000000006100000000000100000841000000000004000000000500000000050000000000000000000600000000000000006101000004010300000000040000081101000001410100000000000000012102
  | 7, 23 => 0xe1010000000000000000000000000000000000084100000000a101000000610200000c81010000012100000000a10200000000060000016101000000000400000c0101000000210000000000030000006101000000000000000811010000000006000000000500000000050000006102000000000000000000000000084100000000000600000000060000000006000001610100000000000000084100
  | 7, 24 => 0x4000000000500000c110000001011020000000004000000e1020000105102000000a100000000610000000000020000012101000010110200001011020000000000000000e1000000000000000000000400000000040000000006000000000500000061000000000003000000a101000000000600000000060000000000000000e100000005410100000000040000000005000000000000000c8102
  | 7, 25 => 0x50000006100000010110200000141010000000004000000e100000000000400000000040000000003000000000200000000000000006102000000e100000000000400000c81020000000004000000000000000000000000000002000000000400000000040000000001000000000200000121010000010100000000000200000000050000000006000000210000000c810100000c81010000000000
  | 7, 26 => 0x121020000000005000000e10200000c810200000811010000101102000000000400000000020000000004000000e10000000101000000000000000000000300000c8102000000610200000000000000012101000000000100000c1100000000e10100000101000000014101000000a100000000000000000061000000000001000000000500000061020000000000000000000000000121000000000006
  | 7, 27 => 0x60000000002000000000000000000030000000000000000000000000000030000000002000000000400000000030000000006000001610100000000060000004101000000000300000061020000040101000001210000000000000000000005000000a10200001011010000000005000000a10200000000020000000003000000000600000000060000000003000000000000000000050000000002
  | 7, 28 => 0x4000010510200000000050000000005000000000100000000060000000000000000e1020000000002000000610000000c110000000000000000010100000000000400000c81010000000002000000a10200000c810100000161010000105102000001610200000841000000000000000000000200000000010000000002000000000500000000040000000002000000e1000000000004
  | 7, 29 => 0x4000000000400000c810200000101000000000004000000000600000000060000000000000001210100000000040000000002000001210000000000030000012101000000e1000000101101000000a102000000000000000000010000000000000000a10000000041010000000004000000000300000000000000006100000001210000000000000000000006000001610100000000020000000000
  | 7, 30 => 0x5000000000000000000040000012100000005410200000841000000000000000000000200000000030000081101000000a102000000610000000541010000000000000000000200000c81010000000003000008410000000000060000012101000000000000000000040000000000000000000400000000000000105101000000000500000000040000000006000000000400000000000000010100
  | 7, 31 => 0x61000000000005000000000200000c1102000000a10200000061010000000000000000000400000000030000105101000001610200000161020000006100000000000400000000010000000004000000000600000c110000000121020000000004000000e100000000e10200000c810200000c11000000000006004144020100000c110000000000040000000000000000210000000000040000000000
  | 7, 32 => 0x3000001610200000000040000000006000000000200000541020000012101000000e100000000000400000000060000000004000000610000000c110000000061020000000002000000a101003144020100000101000000000004000010110200000c11000000012102000000000000000000050000010100000000a100000000610000000000000000000000000010110200000000020000000001
  | 7, 33 => 0x4000008410000000c810200000000010000000000000000000000000000000000000003000000000200001051020000000002000000000500000161020000000005000000000000000000000000000006000000000400000000020000000006000001210000000000030000000001000010110200000061010000000003000000000400000000000000084100000001210000000000030032040201
  | 7, 34 => 0x10100000000000400000c0101000008410000000121000000000002000000000600000121020000000000000000000000000000000000084100000010110100000000050000000005000000000400000c110000000021010000000003000000a1020000000005000000e10200000000050000000004000000000600000141010000000004000000000000000000010000000003000000a10100000c0101
  | 7, 35 => 0x2000000e1000000000004000000000600000000000000081101000000000600000101000000000002000000000600000121020000000005000000000400000c81010000012100000001410100000c010100000000000000010100000008410000000061020000000004000000a1020000000004000000000400000000030000014101000000000000000000050000000003000000e1000000000000
  | 7, 36 => 0x12102000000e1010000000002000000000300000841000000004101000000a10100000000020000000005000000a10100000000020000000003000001210000000c110200000401010000016101000000000500000c8102000000e1020000006100000000e10200001051010000101102000000000500000000000000105101000000000000000000000000000003000000000500000121000000000000
  | 7, 37 => 0x1610100000000020000084100000000e10000000061010000040101000000000000000811010000000004000001210200000000060000040101000000e100000005410200000000060000000000000000000000001051020000000006000000000400000000060000000000000000000600000c1100000000e1010000000005000000000100000000040000000002000010110200000000040000000002
  | 7, 38 => 0x5000000e100000001410100000c1100000000000400000000040000000004000000a10100000000040000004101000000000500000000000000040103000000000500000000020000000004000000a101000000610000000000000000002100000000000500000000020000000005000000000000000000000000016102000000000000001011010000000006000004010100001011010000012101
  | 7, 39 => 0x40000000000000000000300000000020000000004000000000600000c810200000000000000000004000000a1000000002100000000210100000000000000000000000000000500000000000000016102000000000600000000000000000000000000000100001051020000000006000000a10200000c010100000000020000000006000000000000000c8101000000000100000161010000084100
  | 7, 40 => 0x10510200000000020000000004000000000300000121000000054101000000a10000000000020000000002000000000000000c01010000000003000000000000000041010000006102000000000000000000020000040101000000000600000c8102000000000000000000040000101101000000000300000000010000000000000000000200000000040000000004000008410000000121020000010100
  | 7, 41 => 0xe10200000000060000002100000014410100000000020000000000000000000100000c1100000000000500000121020000000000000000000600000000060000000003000000000400000000040000006100000000000000000000020000000005000000000000000c810100000000040002840201000001410100000161010000000000000000e10100000161010000000002
  | 7, 42 => 0x10110200000000000000000001000000000000000000020000004101000000000000000c81010000105101000000000400000000030000084100000001210200000000050000000006000000a10000001011010000000004000000e1010000000000000000000300000101000000000002000000000000000041010000000000000000610000000c110000000000050000105101000000e101
  | 7, 43 => 0x500000811010000016102000000000400000c8101000000a10000000161010000010100000000000400000000000000105102000010110100000121010000000005000000610100000811010000004101000000000600000061000000002100000001210100000000000000000005000000000000000161010000012100000000000500000841000000000006000000000300000541020000002100
  | 7, 44 => 0x4000000000600000000010000000000000000000600000c1100000000000100000c11000000000000000001210000000000050000000006000000a100000000000600000000000000000004000000a1010000084100000000000400000000050000000005000000a1000000000006000000000300000061020000084100000000000500000000010000000002000001410100001051010000000005
  | 7, 45 => 0x21000000012100000000000000000000050000000000000000000300058402010000040101000000000000000000050000006100000004010100000000030000002100000000000200000c81020000000000000000a1020000000002000000e102000000e10200000000000000000006000005410100000000020000000006000000e1000000000005000001210000000101000000000002
  | 7, 46 => 0x5000000a1000000054101000000e102000000000000000121000000000003000000000200000000020000101102000000000600000841000000000003000000000400000000010000000000000000000300000000050000000004000000e100000000610200000000030000000005000000000400000000030000000003000005410100000000040000084100000000000400000000000000000000
  | 7, 47 => 0x600000811010000006100000000000500000121010000101101000000000200000c010100000000000000000004000000000200000c8101000000e102000000e10000000000000000085101000000000600000000000000000004000000a100000001010000000000040000040101000010110200001051020000000004000000000100000000030000000004000000410100000000030000000006
  | 7, 48 => 0x200000021000000000006000000a1020000000005000000000400300c82010000012101000000000000000000030000000000000001210200000000000000000006000000000100000000010000000005000000000500000000040000002101000000000600000c11020000000003000000000400000000050000000003000001210000000000060000000004000000000000001051010000000005
  | 7, 49 => 0x41010000000006000000a102000000000000000000030000000006000000e10000000101000000000004000000000400000c810200000000050000002101000000210000000000040000000000000008010000000101000000006100000005410200000000040000000003000000e10000000121010000016101000000000300000c8101000000a1020000000003000000a1000000000004
  | 7, 50 => 0x3000000000100000000060000000005000000a10000000000000000105101000000e10000000000060000000004000000e1020000000000000000a101000000000400000121000000000006000010110100000000040000000004000000000200000000000000016102000000000100000c8102000000a100000000000100000021000000084100000000000000000c010100000000050000105102
  | 7, 51 => 0x200000841000000000000000000000300000121010000000000000000000200000000020000000006000000000600000021010000000000000000a100000000e10000000c81020000000000000000000100000c11000000000002000000e1010000000001000000000400000000040000084100000000000200000000050000000000000000e1000000000004000000000000000c81010000081101
  | 7, 52 => 0x1210200000c81020000016102000001210200000000040000006100000000000200000000030000000000000000a100000000000400000061020000105101000000e10000000c81010000000006
  | 8, 0 => 0x60000000002000000e102000000a1020000000000000000000200000000010000000005000000000200000c1100000000000000000000000000000001000000000600000000010000000001000000000400001051020000000001000000000000000000020000000000000000000600000c810200000401010000000006000000e100000010510200000000020000006102000000a1010000000004
  | 8, 1 => 0x2000000e1020000000001000008110100000000000000000001000000000000000000000000016102000000000200000000010000000000000000e1000000000001000000000600000000000000000001000000000000000000040000000001000000000600000541010000000000000000000600000000020000000000000005410200000000000000000000000000000000000000010000000002
  | 8, 2 => 0x141010000000006000001410200000000060000000005000000000000000541020000000000000000e101000000000000000000020000000004000000000100000161010000000002000000000000000121010000000002000001210000000c1102000000000500000000040000000000000000000100000061000000000000000000000500000000010000000000000000000200000101000000000000
  | 8, 3 => 0x500000000010000000001000000000100000000020000084100000000000000000c110000000000010000000000000000000400000000040000006100000000000600000000040000000005000000000100001011010000000000000000000100000000000000000000000000000200000000000000016102000000000100000000000000000000000000000100000000000000000002
  | 8, 4 => 0xc1100000000000000000000000000000005000005410100000000010000000004000000000200000121020000000000000000e1020000000002000000000100000000030000000002000000000600000000000000012100000000000000000141010000101101000000000000000000010000012102000000000200000c8101000000000400000061020000000000000000000500000000000000010100
  | 8, 5 => 0x4000000000000000000020000012101000001210000000000020000016101000000000200000000020000000004000000000100000c010100000000000000000002000000000200000000010000010100000000000000000000050000000005000000000100000000000000000000000000000100000000020000000001000000000200000000050000000000000000000200000000020000000000
  | 8, 6 => 0x200000c8102000000000100000000020000000001000000000200000141020000000001000000000000000000050000000000000000000100000000020000000001000000000600000c81020000000000000000000000000000000000000000000000000000000000010000000005000000000600000000000000000005000000000200000021010000000002000000000000000000020000000000
  | 8, 7 => 0x4000000000100000000040000000000000000000100000000000000000000000010510200000000010000101101000000000100000000020000040101000010510100000000020000000000000000000000000000020000000001000000000400000000000000000000000000000000000000010000000004000000e102000000000000000000060000000001000001410100000000040000000000
  | 8, 8 => 0x100000000050000002100000000000600000000010000101101000000e1020000000001000000a1010000000000000000000300000000020000000001000000000500000000010000000005000000000600000000000000006100000000e10100000000000000006102000000000400000c810100000000000000081101000000000400000000020000000000000000000000000121020000000000
  | 8, 9 => 0x6000000e10100000000050000000005000000000400000000020000000001000000000400000000050000000002000000a10000000c81010000000001000000000000000000010000000002000000000000000000040000000002000000000100000000050000000000000000000500000000050000000002000000a102000000000400000000010000000005000010510200000141020000000002
  | 8, 10 => 0x20000000002000000000600000000050000014101000000000000000000020000000006000000e10200000000010000000002000000000200000000020000084100000000000600000000040000002101000000000400000121020000010100000000000500001011020000000003000000000200000000000000084100000000000600000000040000000002000000000200001011020000006102
  | 8, 11 => 0x4000010510200000000060000000002000000000100000000020000000001000008410000000000010000000005000000a102000000210000000000020000000005000000000000000000050000000001000000210200000000050000000002000001610100000141020000000000000000000100000000020000000001000000000200001051010000002102000000000200000121000000000000
  | 8, 12 => 0x10000006101000008110100000000000000000002000000000000000c810100000000060000012102000000000100000000010000000006000000000600000541010000000004000000000100000000020000000002000000000400001011020000000005000000a100000000000000000000010000002101000000000200001051010000000002000010110100000000010000000001000000a102
  | 8, 13 => 0x6000000000300000000020000054102000000a100000000000200000000000000000001000004010100000000040000012101000005410200000000060000012100000000000600000000010000000005000000e100000010510100000000000000000005000000a10100000000000000000002000000210000000000000000000005000000000000000000010000000000
  | 8, 14 => 0xc0101000000000600000000000000000001000000a10100000000050000000000000000000000000c81020000000005000000a1000000000002000000000600000000000000000000000000000200000121020000105102000000000600000161020000000004000000000000000061010000000000000000000200000811010000000002000000000200000000010000016102
  | 8, 15 => 0x20000000002000000000000000000000000000000000000000600000000020000000003000000000500000000060000000002000010110100000161010000000002000000e10000000000040000000001000000000100000061000000000000000000000000000000040000000002000000000400000000010000000005000000000400000000010000002101000000000200000000020000000002
  | 8, 16 => 0x1610100000c11000000000004000000610100000000020000081101000000000200000000050000000000000000000000000000050000000004000000000200000000020000000000000000000000000401010000000000000000610000000c8101000000000300000000020000000000000000210200001051020000000004000000000600000000030000105101000000000000000000010000000000
  | 8, 17 => 0x600000c8101000000000200000000000000002100000000000200001011020000105102000000000500000000000000000000000000000000000000010000000000000000000200000000010000000001000000000200000121000000012101000000000600000000000000054102000000a1010000000005000005410100000000010000000001000000e100000001010000000000020000000004
  | 8, 18 => 0x2000000000100000000000000000000000000a102000000000000000c110000000000050000000001000000000600000c01010000000000000000e10100000121000000000001000001610200000021020000000002000000a1000000000001000000000600000021010000000002000000000200000000010000000001000000000600000141010000000001000001010000000c8102
  | 8, 19 => 0x4010100000061010000000005000008110100000000020000000002000000000600000000010000000000000000000100000c0101000000000100000000020000000002000000000600000000000000000005000000000400000000010000000002000000000000000000060000000006000000000200001051010000000006000000000100000161010000000006000000000300000000020000000000
  | 8, 20 => 0x6000000000200000161020000000001000000e102000008510100000000050000000000000000000000000000020000000001000000000200000061020000000002000005410200000000000000000000000000a10100000000060000000003000000000200000000060000000001000000000000000000050000006102000000000500000c8102000000000500000c110000000000010000000000
  | 8, 21 => 0xc810200000000000000000002000000210200000000000000000002000000000200000000060000000001000001210100000000000000000001000000000600000000000000000001000000000000000000020000040101000000e10000000000020000000000000000000000000000000000000006000000e102000000000200000000010000101102000000000400000000000000000000
  | 8, 22 => 0xc810100000141020000000001000000000200000000030000000000000000000300000000020000084100000000000200000161010000000000000000000200000000060000000002000000e1010000000001000001410200000c0101000000a102000010110100000000000000000006000000000500000000060000000002000000000200000000000000000002000000000200000000000000000001
  | 8, 23 => 0x12102000000000500000000050000000002000000000400000401010000000006000000000000000000020000000000000000e1010000000002000000210000000c810200000061000000000000000000000600001011020000006102000000000000000000020000000002000000a1010000014102000000000200000000020000000000000000000000000000000000000002000000e100
  | 8, 24 => 0x500000000050000000001000000000500000000020000002100000000000000000c11000000084100000000000600000000060000000000000000a10200000000060000000006000001610200000000050000000001000005410100000000020000000005000001210200000000020000000004000000a1000000002102000000000500000000020000000000000000000300000000000000054102
  | 8, 25 => 0x6000000210200000000000000000002000000000200000000000000000000000000000100000c01010000000006000000000200000000010000000000000000000000000541010000000000000001210100000000000000000001000000a10000000000000000000002000000000600000000040000000002000000000000000000010000101102000000000000000000020000002101
  | 8, 26 => 0x61010000006100000000610100000811010000000001000000000200000000020000012101000001610200001011020000000000000000000000000000050000000000000000000000000000000000000005000000000600000000060000000005000000a102000000000500000000010000084100000000e1010000000000000000000200001051010000000006000000000200000000020000014101
  | 8, 27 => 0x500000000000000000004
  | 9, 0 => 0x1000000000000000000000000000000000000000200000000010000000000000000000200000000020000000002000000000100000000020000000001000000000000000000000000000001000000000100000000020000000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 7 s ws hint
  | 1 => checkCutEntry dom_123 roots_123 8 s ws hint
  | 2 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 3 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 4 => checkCutEntry dom_87 roots_87 6 s ws hint
  | 5 => checkCutEntry dom_119 roots_119 7 s ws hint
  | 6 => checkCutEntry dom_95 roots_95 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 40 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_87 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 12 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 0 = true)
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
private theorem z6_288 : ∀ i, 288 ≤ i → i < 298 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 288 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 298 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 (range_split z6_192 z6_208))) (range_split (range_split z6_224 z6_240) (range_split z6_256 (range_split z6_272 z6_288)))))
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
private theorem z7_1760 : ∀ i, 1760 ≤ i → i < 1776 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1760 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1776 : ∀ i, 1776 ≤ i → i < 1792 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1776 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1792 : ∀ i, 1792 ≤ i → i < 1808 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1792 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1808 : ∀ i, 1808 ≤ i → i < 1824 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1808 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1824 : ∀ i, 1824 ≤ i → i < 1840 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1824 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1840 : ∀ i, 1840 ≤ i → i < 1856 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1840 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1856 : ∀ i, 1856 ≤ i → i < 1872 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1856 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1872 : ∀ i, 1872 ≤ i → i < 1888 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1872 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1888 : ∀ i, 1888 ≤ i → i < 1904 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1888 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1904 : ∀ i, 1904 ≤ i → i < 1920 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1904 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1920 : ∀ i, 1920 ≤ i → i < 1936 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1920 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1936 : ∀ i, 1936 ≤ i → i < 1952 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1936 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1952 : ∀ i, 1952 ≤ i → i < 1956 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 1952 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1956 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split (range_split z7_112 z7_128) (range_split z7_144 z7_160)) (range_split (range_split z7_176 z7_192) (range_split z7_208 z7_224)))) (range_split (range_split (range_split z7_240 (range_split z7_256 z7_272)) (range_split (range_split z7_288 z7_304) (range_split z7_320 z7_336))) (range_split (range_split (range_split z7_352 z7_368) (range_split z7_384 z7_400)) (range_split (range_split z7_416 z7_432) (range_split z7_448 z7_464))))) (range_split (range_split (range_split (range_split z7_480 (range_split z7_496 z7_512)) (range_split (range_split z7_528 z7_544) (range_split z7_560 z7_576))) (range_split (range_split (range_split z7_592 z7_608) (range_split z7_624 z7_640)) (range_split (range_split z7_656 z7_672) (range_split z7_688 z7_704)))) (range_split (range_split (range_split (range_split z7_720 z7_736) (range_split z7_752 z7_768)) (range_split (range_split z7_784 z7_800) (range_split z7_816 z7_832))) (range_split (range_split (range_split z7_848 z7_864) (range_split z7_880 z7_896)) (range_split (range_split z7_912 z7_928) (range_split z7_944 z7_960)))))) (range_split (range_split (range_split (range_split (range_split z7_976 (range_split z7_992 z7_1008)) (range_split (range_split z7_1024 z7_1040) (range_split z7_1056 z7_1072))) (range_split (range_split (range_split z7_1088 z7_1104) (range_split z7_1120 z7_1136)) (range_split (range_split z7_1152 z7_1168) (range_split z7_1184 z7_1200)))) (range_split (range_split (range_split (range_split z7_1216 z7_1232) (range_split z7_1248 z7_1264)) (range_split (range_split z7_1280 z7_1296) (range_split z7_1312 z7_1328))) (range_split (range_split (range_split z7_1344 z7_1360) (range_split z7_1376 z7_1392)) (range_split (range_split z7_1408 z7_1424) (range_split z7_1440 z7_1456))))) (range_split (range_split (range_split (range_split z7_1472 (range_split z7_1488 z7_1504)) (range_split (range_split z7_1520 z7_1536) (range_split z7_1552 z7_1568))) (range_split (range_split (range_split z7_1584 z7_1600) (range_split z7_1616 z7_1632)) (range_split (range_split z7_1648 z7_1664) (range_split z7_1680 z7_1696)))) (range_split (range_split (range_split (range_split z7_1712 z7_1728) (range_split z7_1744 z7_1760)) (range_split (range_split z7_1776 z7_1792) (range_split z7_1808 z7_1824))) (range_split (range_split (range_split z7_1840 z7_1856) (range_split z7_1872 z7_1888)) (range_split (range_split z7_1904 z7_1920) (range_split z7_1936 z7_1952)))))))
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
private theorem z8_832 : ∀ i, 832 ≤ i → i < 843 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 11 832 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 843 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)))) (range_split (range_split (range_split z8_208 (range_split z8_224 z8_240)) (range_split z8_256 (range_split z8_272 z8_288))) (range_split (range_split z8_304 (range_split z8_320 z8_336)) (range_split (range_split z8_352 z8_368) (range_split z8_384 z8_400))))) (range_split (range_split (range_split (range_split z8_416 (range_split z8_432 z8_448)) (range_split z8_464 (range_split z8_480 z8_496))) (range_split (range_split z8_512 (range_split z8_528 z8_544)) (range_split (range_split z8_560 z8_576) (range_split z8_592 z8_608)))) (range_split (range_split (range_split z8_624 (range_split z8_640 z8_656)) (range_split (range_split z8_672 z8_688) (range_split z8_704 z8_720))) (range_split (range_split z8_736 (range_split z8_752 z8_768)) (range_split (range_split z8_784 z8_800) (range_split z8_816 z8_832))))))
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
private theorem z9_48 : ∀ i, 48 ≤ i → i < 49 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 49 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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

def target (x : Fin 7 → Bool) : Bool := (340282366920929702311331950002157125632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 1]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [6, 12]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [4, 14]⟩, ⟨.and, [3, 15]⟩, ⟨.or, [13, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_100704__k11_aux

theorem PEqualNP.Outside.V_meta_100704__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920929702311331950002157125632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920929702311331950002157125632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_100704__k11_aux.upper, PEqualNP.Outside.V_meta_100704__k11_aux.lower⟩
