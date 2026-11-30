import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_110622__k11_aux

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
def goal_122 : Nat := 0xcccccccccc000000cc00cc0000000000cccccccccc000000cc00cc0000000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xeeeeeeeeeeaa0000cc00cc0000000000eeeeeeeeeeaa0000cc00cc0000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfafafaaafafa0000f000f00000000000fafafaaafafa0000f000f00000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfcfcfcccfcf00000fc00fc0000000000fcfcfcccfcf00000fc00fc0000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfefefeeefefa0000fc00fc0000000000fefefeeefefa0000fc00fc0000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_122
def pairsG : List (Nat × Nat) := [(10, 42), (26, 58), (26, 90), (34, 42), (34, 98), (40, 42), (50, 58), (50, 114), (56, 58), (66, 98), (74, 90), (74, 106), (82, 90), (82, 114), (88, 90), (96, 98), (104, 106), (112, 114), (120, 122)]
def r1sG : List Nat := [10, 26, 26, 34, 34, 40, 50, 50, 56, 66, 74, 74, 82, 82, 88, 96, 104, 112, 120]
def r2sG : List Nat := [42, 58, 90, 42, 98, 42, 58, 114, 58, 98, 90, 106, 90, 114, 90, 98, 106, 114, 122]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [55088632193578, 81579050936930]
def xsM : List Nat := roots_122.map (· &&& dom_122)
def goalM : Nat := goal_122 &&& dom_122
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x53eefe43
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5050505000000000505050500000000a0a00000a0a00000a0a00000a0a000140014001400140014001400140014020202020202020202020202020202025050505050505050000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0x781f8ce38d5349c1f6fffe00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7abfbceb8d575bfffffffe94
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_122 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_122 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_122 == dom_122) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_122 goalM u ys) : RunD dom_122 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_122 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

namespace S_123
def pairsG : List (Nat × Nat) := [(10, 42), (11, 43), (17, 81), (19, 83), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (33, 97), (34, 42), (34, 98), (35, 43), (35, 99), (40, 42), (41, 43), (41, 105), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (56, 58), (57, 59), (57, 121), (65, 81), (65, 97), (66, 98), (67, 83), (67, 99), (73, 89), (73, 105), (74, 90), (74, 106), (75, 91), (75, 107), (80, 81), (82, 83), (82, 90), (82, 114), (88, 89), (88, 90), (96, 97), (96, 98), (104, 105), (104, 106), (112, 113), (112, 114), (120, 121), (120, 122)]
def r1sG : List Nat := [10, 11, 17, 19, 25, 26, 26, 27, 27, 33, 34, 34, 35, 35, 40, 41, 41, 49, 50, 50, 51, 51, 56, 57, 57, 65, 65, 66, 67, 67, 73, 73, 74, 74, 75, 75, 80, 82, 82, 82, 88, 88, 96, 96, 104, 104, 112, 112, 120, 120]
def r2sG : List Nat := [42, 43, 81, 83, 89, 58, 90, 59, 91, 97, 42, 98, 43, 99, 42, 43, 105, 113, 58, 114, 59, 115, 58, 59, 121, 81, 97, 98, 83, 99, 89, 105, 90, 106, 91, 107, 81, 83, 90, 114, 89, 90, 97, 98, 105, 106, 113, 114, 121, 122]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [55088632193578, 82708643523169, 90276778551898, 132161400285794, 38806412745258]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 5 => 1
  | 6 => 8
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xa74a1301
  | 6, 0 => 0xd717d1f4d297004fcd1a0691c4577be3737978ad569c0c2d41e4e9c020203355
  | 7, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f00000f0f00000f0f00000f0f00003030303030303030303030303030303f0f0f0f0f0f0f0f0000000000000000f0f0f0f000000000f0f0f0f00000000f000f000f000f000f000f000f000f00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ca0a0a0a0a0a0a0a0a0a0a0a0a0a0a0af0f0f0f0f0f00000000000000000000
  | 0, 1 => 0xf0f0f0f0f0f0f0ff0f00000f0f000000000000000000000000f0f00000f0f00000f0f00000f0fc000c000c000c000c000c000c000c00f0f0f0f0f0f00000f0f0f0f0f0f000000000000f0f0f0f000000000f0f0f0f00f000f000f000f000f000f000f000f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0xe47321643215d64321c56472b156a432156732195647218564731656
  | 7, 0, 0 => 0x4732156
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf0fc007f807f3ff10c7c3c214ffffff8000003fc0001fffe00ccc3f070707cc00ef383c3deb00033decece7bfff000000000
  | 0, 1 => 0x1fffffff0fc0000000003c0ffe01fe030003c0000078ffff001fffffc00ffff80007fcccf03e3e3e0c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf0fd54ff807f15510c7030214ffffffcacad73fc8aadfffea3ccd3f075757ceaaef38fcfdeb554f3decece7bffffff2b2b5c
  | 0, 1 => 0xd4d4a3f0fd54ca805703c0aac01fe038893c0353578fffffffffffff00dd548000570ccb03e2a2a0c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 15 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 15 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 15 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 15 then wireAt i else 0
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
  | 6 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xdf0605d77dacd9be60d528e8
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_122 roots_122 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_123 goalM u ys) : RunD dom_123 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_123 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

namespace S_125
def pairsG : List (Nat × Nat) := [(12, 44), (13, 45), (17, 81), (20, 84), (21, 85), (25, 89), (28, 60), (28, 92), (29, 61), (29, 93), (33, 97), (36, 44), (37, 45), (37, 101), (40, 44), (41, 45), (41, 105), (49, 113), (52, 60), (52, 116), (53, 61), (53, 117), (56, 60), (57, 61), (57, 121), (65, 81), (65, 97), (68, 84), (69, 85), (69, 101), (73, 89), (73, 105), (76, 92), (76, 108), (77, 93), (77, 109), (80, 81), (80, 84), (88, 89), (88, 92), (96, 97), (100, 101), (100, 108), (100, 116), (104, 105), (104, 108), (112, 113), (112, 116), (120, 121), (120, 124)]
def r1sG : List Nat := [12, 13, 17, 20, 21, 25, 28, 28, 29, 29, 33, 36, 37, 37, 40, 41, 41, 49, 52, 52, 53, 53, 56, 57, 57, 65, 65, 68, 69, 69, 73, 73, 76, 76, 77, 77, 80, 80, 88, 88, 96, 100, 100, 100, 104, 104, 112, 112, 120, 120]
def r2sG : List Nat := [44, 45, 81, 84, 85, 89, 60, 92, 61, 93, 97, 44, 45, 101, 44, 45, 105, 113, 60, 116, 61, 117, 60, 61, 121, 81, 97, 84, 85, 101, 89, 105, 92, 108, 93, 109, 81, 84, 89, 92, 97, 101, 108, 116, 105, 108, 113, 116, 121, 124]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [132273791915089]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc00000000cccccccc000000033330000333300003333000033330000cc00cc00cc00cc00cc00cc00cc00cc0303030303030303030303030303030308888888888888888888888888888888b3333333333333330000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc0007fff003c0f001fe03fccc33f07070f8c0e0f383c3bdb00033decedcdbfffffe000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffc2a97fff50fc8f55bfe03fccd33f07576f8eaeaf38fcfbdb54d73decedcdbffffff2b26bc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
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
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 7 := by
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

theorem low_125 : Lower dom_125 roots_125 goal_125 7 := S_125.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(10, 42), (12, 44), (14, 46), (20, 84), (22, 86), (26, 58), (26, 90), (28, 60), (28, 92), (30, 62), (30, 94), (34, 42), (34, 98), (36, 44), (38, 46), (38, 102), (40, 42), (40, 44), (50, 58), (50, 114), (52, 60), (52, 116), (54, 62), (54, 118), (56, 58), (56, 60), (66, 98), (68, 84), (70, 86), (70, 102), (74, 90), (74, 106), (76, 92), (76, 108), (78, 94), (78, 110), (80, 84), (82, 86), (82, 90), (82, 114), (88, 90), (88, 92), (96, 98), (100, 102), (100, 108), (100, 116), (104, 106), (104, 108), (112, 114), (112, 116), (120, 122), (120, 124)]
def r1sG : List Nat := [10, 12, 14, 20, 22, 26, 26, 28, 28, 30, 30, 34, 34, 36, 38, 38, 40, 40, 50, 50, 52, 52, 54, 54, 56, 56, 66, 68, 70, 70, 74, 74, 76, 76, 78, 78, 80, 82, 82, 82, 88, 88, 96, 100, 100, 100, 104, 104, 112, 112, 120, 120]
def r2sG : List Nat := [42, 44, 46, 84, 86, 58, 90, 60, 92, 62, 94, 42, 98, 44, 46, 102, 42, 44, 58, 114, 60, 116, 62, 118, 58, 60, 98, 84, 86, 102, 90, 106, 92, 108, 94, 110, 84, 86, 90, 114, 90, 92, 98, 102, 108, 116, 106, 108, 114, 116, 122, 124]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [59503858573866, 132278086947930, 132071626527788, 132174705218604, 85994344032866, 132175007722538, 90289713982042, 42117832530474]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 4 => 1
  | 5 => 9
  | 6 => 71
  | 7 => 38
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x99d3f9f
  | 5, 0 => 0xf9e89306d4521267cfe3f2c4cebed6aaad80d494ace438e97da1ec3f76e0eaaf4b688f2f
  | 6, 0 => 0xde441b76d53f521ed37497c9d2f2f7e6c0e5ddb8bd6a906fbbff7f83b9965a73b6213bcdb07a5041b03bfec1affe837bafdfe764ae5a0ed7adb1ba19abe7c392a83a19d8a419e3219dcc27fb9c613c21950589cf8eac80a88870eb76817553a18091dd527bbf91bd78a8109f77c76deb74da41bc73c787b9721a0e6b704e19616fb17db66d492a826c6c48bf6b08504c672c3e165de930955bc50ec959c88df7556cd20e5370c27752bfc12f5204903b4d54fdfa4900c2cb47d0e34d447971ea392b9518365b98903376c0a4321fc6b12f2285752cc3c19828dd5a3c2863fb7d233de51b20b6c2f510878fbf0be9289f0bd32a630794ed70025151a70114de3f
  | 6, 1 => 0xfdfd1678fb022fcef0da0ac0ef1d8f74ec6af062e521078de0379701
  | 7, 0 => 0xfb022fceef1d8f74dd5a9d66d37497c9ce5d6c26caad8994c9dcc0d1c4b9451abe7047f6afb03a38a95904f9a6db65159f0900429eb586be9ea5623e9629d1cc91edaff88ed5037677c76deb743552236b3ea21163fab46e635d6ed160b05f564d54fdfa4900c2cb45cf79b544996c48407e18383b20f4e134e3af232faee1db2ebb9d352cdfff61183a16db17d70c3014e06d24112cbf77
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a111111111111111111001100110011002aaa80002aaa8000000000000000000055550000555500005555000055550000aa00aa0000000000aa00aa000000000151415141514151415141514151415142222222200000000222222220000000055555555555555550000000000000000
  | 0, 1 => 0xaa00aa0088008800aa00aa0088008801551155100000000155115510000000022002200220022002200220022002200555555550000000055005500000000008888888888888888888888888888888911111111100110011111111110011002aaaaaaa800000002aaaaaaa8000000055005500550055005500550055005500
  | 0, 2 => 0xaaaa0000aaaa0000a0a00000a0a00001555400015554000155540000000000000000000000000002aaaaaaaaaaaaaaa911111111111111111111111111111110a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0b55555555555555555555555400000002aaaaaaa80000000000000000000000055554444555500000000000000000000
  | 0, 3 => 0xa8a8a8a8a8a8a8a800000000000000015401540154015401540154000000000002a802a802a802a802a802a802a802a8000000055555555000000005555555588888888888800008888888888880001554000015540000155400001554000000002aaa80002aaa80002aaa80002aaad5555555555555555555000055550000
  | 0, 4 => 0xaaaa8888aaaa8888aaaa8888aaaa888911100001111000011110000111100002aa22aa22aa22aa22aa22aa22aa22aa200005555000055555555555555555555a8a8a8a800000000a8a8a8a80000000155555555555555555401540154015402a802a802a802a80000000000000000055550000555500004444000044440000
  | 0, 5 => 0xaaaa8888aaaa0000aaaa8888aaaa000155555555555400000000000000000002aaa80002aaa80002aaaaaaaaaaaaaaac4444444444444444444444400000000aaaaaaaa88888888aaaaaaaa8888888955555401555554015555540155555402a8000002a8000002a8000002a80000054545454505050505454545450505050
  | 0, 6 => 0xaaaa0000aaaa0000aa000000aa00000151500001515000015150000151500002aaaaaaaaaaaaaaaaa802a800000000055555555555500005555555555550000aaaa000000000000aaaa00000000000154015401540000015401540154000002aaaaaaaaa802a802aaaaaaaaa802a8000005555000055550000000000000000
  | 0, 7 => 0xaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a151515151515151515151515151515152aaaaaaaaaaaaaaaa82828282828282855554444555544440000000000000000aaaaaa00aaaa0000aaaaaa00aaaa000155555555555555551111111111111112222222222222222000000000000000054005400540054005400540054005400
  | 0, 8 => 0x2aaaaaaaa82828282aaaaaaaa828282855505550555055505550555055505550
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x406080805
  | 5, 0, 0 => 0x48410080806002440716414484060858060010787020142030e04680600107071a014008181c5855001018714014009101c3055
  | 6, 0, 0 => 0x242080e2cfb000820394380180090e2ce800ac004843c1c580600544840e2ceb00082059338018009082039b00c0049a101c580600544880e2ccb00126040716158009101cb8b00c004880e5000560024b080e2c03002a242080e518009102c9800ac00904101c5916
  | 6, 0, 1 => 0x107080e2c0300121040216018009101c5910ac0048410a0580600242080e280300081c59d38018009442038b0ac004a7101d300600242250e340300482440716018004108c38b00c004071664e006002440716002b002a242080e2d8009088838b42c004880e2d0006
  | 6, 0, 2 => 0x2440716018300122059332018484101c08d00e004af101c5806002420f0e2c030012104070c0180090820a1300c00a89101c585600242080e2d73005a244071601800908203ac00c002080e2ce00600ac2080e040309080c38b1a01c00954a438b00c104030e2c0807
  | 6, 0, 3 => 0x242380e2c0300121c59d32018009082039400c004886e1c5806001040c0e2c03001221b07160180090821a8716c004840e50e80600d19880e2c03001211907160180080e2ce000ac00484164ce80600b4a89101c5b00621018716018009101ca1900c00a84101c59c6
  | 6, 0, 4 => 0x2a24208164d8009081c59d00c00484101c5bc6002440716640300122038b0ae58009762038b00c00484101dd396
  | 7, 0, 0 => 0x12a82080e2c0389082038b2801c009101c5800ac00a89082038b612fc2080e2c03890821f071601c484101c59900eac484101c580724242080e2c0389082038b00e5c484101c58100e242080e2ce80712112880e2c03890821e871601c009082038b00c242080e2c6807
  | 7, 0, 1 => 0x24208164c031512104071601c484101c5a600e242080e2c011712104030e2c038908214871601c484442038b00e242080e2c005762242080e2c03c112104071601c484662038b00e25384101c580700104071670030909004071601c484101c58042e24c04101c5807
  | 7, 0, 2 => 0x9081c59d00c004880e2cc80668242080e2c0380121040728018484101dd0b00e242080e2ce007
  | 8, 0, 0 => 0x484101c5806
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 39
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
  | 0, 0 => 0x380f38f0e79e000ecf4000665f03f000000000f03f003fc07f8cc000030300000380ff8f0e7ff0000000ccd800ffffffc000000
  | 0, 1 => 0xcc00cc3030665cc00003cfd8000000cc0000665ffc0003030000000ecf4ccde750000cc0ccde65ffc0003fff800cc30fc30307e7
  | 0, 2 => 0xf03f000f00798f03f003fc00000000003fffffffff130b33218afc7f0c70f1861ffffffffff800ffc0000000000f03f000000000
  | 0, 3 => 0x38effc000000cc30fc303000033cf03cfcf818003fffc0007ff000e000ccde70c030003f007f80fc0ffc03f807ffffffffc07f8
  | 0, 4 => 0xf03fcf7fcdffd000e000cc0670cc3eff7cfdff70fc0fffffffff0380000fcf800fffffff0307e7cc30fc0000000f03f000cc0670
  | 0, 5 => 0xf03f003fcdff8ffff000000000f03f003ffffff000ecf4ccd800ffcecf7fffe75fc3ffc3ff07ffc0300030007e00380f38fcff9e
  | 0, 6 => 0xf03f0030007e0000e000fc07f8fffffff030000ffff003fffff8f000003fc0000cc300030307e0fff0fc3ffffe70fc0ffc000000
  | 0, 7 => 0xf3bff3bfce7fe038effcfcffffffffffcf0e79ef03fcf4000000fc3f003ff07f8ffffffcccde75000ecf40000000000fc00007e7
  | 0, 8 => 0xffc0f3bffff9ecfb0ffbf3e7ff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xaba3f3af2e79e54decf5cdde75f23f558a80558f23f55bfc07f8cd00a83576aa7efb7ffbf7efff54c88a5cdda25ffffffca89558
  | 0, 1 => 0xcd14ec3576ee7ddc8aa7dffaa74414cc1454e65ffc8aa7fffaa754decf5cdde7554dcce5cdde65ffc8aa7fffaa7cd34fc3576fe7
  | 0, 2 => 0xf23f55af807d8f23f55bfc07f80000003576aa7ab2130a32218a545c0c50d1861fffffffffffffffc8aa4a89000f6ffdfca89558
  | 0, 3 => 0xffffffca89558cd34fc3576fe732cb03ca89018003755800055854decf5cdde75e23755bf407f80dc0aa403f807ffffffffc97f8
  | 0, 4 => 0xf6ffdfffddffd501e451cc0670ddfeff7dffff70dc0aa757faa7ffc8aa7fffaa7fffffffffffffcd34fc0000540f23f559ec0778
  | 0, 5 => 0xf6ffdfffddffdffffffca89558f23f55bff6fff54decf5cdde75ffdeef7fffef7ff3ffdbff6fffc0345435407e0ffebfbfffffbf
  | 0, 6 => 0xf23f55bfc07f8f23f55bfc07f8fffffffffffffffffffffffffff208003fc02a0cd34fc3576fe7fffcfe7ffffe70dc0aa4009000
  | 0, 7 => 0xfbbff7bfee7fefffffffffffffffffffefaf7def6ffdfca89558ff3ffdbff6fffffffffdeddf7d54decf4889450cd34fc3576fe7
  | 0, 8 => 0xffebfbfffffbfefb7ffbf7efff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 66 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 66 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 66 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 66 then wireAt i else 0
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
  | 6 => 11
  | 7 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xe399ed5fcf097fc5cbfa0de6c9dcc0d1a44baa918329b9df7829dace6806fd8b66e4770a1f376cbd14e06d24
  | 7, 0 => 0xffa47019ce6306498a8e20287d9312505f44859727880699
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
  | 0 => checkCutEntry dom_122 roots_122 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 71 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 71 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 38 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 38 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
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
def pairsG : List (Nat × Nat) := [(10, 42), (11, 43), (12, 44), (13, 45), (14, 46), (15, 47), (17, 81), (19, 83), (20, 84), (21, 85), (22, 86), (23, 87), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (33, 97), (34, 42), (34, 98), (35, 43), (35, 99), (36, 44), (37, 45), (37, 101), (38, 46), (38, 102), (39, 47), (39, 103), (40, 42), (40, 44), (41, 43), (41, 45), (41, 105), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (52, 60), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 58), (56, 60), (57, 59), (57, 61), (57, 121), (65, 81), (65, 97), (66, 98), (67, 83), (67, 99), (68, 84), (69, 85), (69, 101), (70, 86), (70, 102), (71, 87), (71, 103), (73, 89), (73, 105), (74, 90), (74, 106), (75, 91), (75, 107), (76, 92), (76, 108), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (80, 81), (80, 84), (82, 83), (82, 86), (82, 90), (82, 114), (88, 89), (88, 90), (88, 92), (96, 97), (96, 98), (100, 101), (100, 102), (100, 108), (100, 116), (104, 105), (104, 106), (104, 108), (112, 113), (112, 114), (112, 116), (120, 121), (120, 122), (120, 124)]
def r1sG : List Nat := [10, 11, 12, 13, 14, 15, 17, 19, 20, 21, 22, 23, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 33, 34, 34, 35, 35, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 41, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 57, 65, 65, 66, 67, 67, 68, 69, 69, 70, 70, 71, 71, 73, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 80, 82, 82, 82, 82, 88, 88, 88, 96, 96, 100, 100, 100, 100, 104, 104, 104, 112, 112, 112, 120, 120, 120]
def r2sG : List Nat := [42, 43, 44, 45, 46, 47, 81, 83, 84, 85, 86, 87, 89, 58, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 97, 42, 98, 43, 99, 44, 45, 101, 46, 102, 47, 103, 42, 44, 43, 45, 105, 113, 58, 114, 59, 115, 60, 116, 61, 117, 62, 118, 63, 119, 58, 60, 59, 61, 121, 81, 97, 98, 83, 99, 84, 85, 101, 86, 102, 87, 103, 89, 105, 90, 106, 91, 107, 92, 108, 93, 109, 94, 110, 95, 111, 81, 84, 83, 86, 90, 114, 89, 90, 92, 97, 98, 101, 102, 108, 116, 105, 106, 108, 113, 114, 116, 121, 122, 124]
def mpG : Nat := 0x3fffffffffffffffffffffffffff
def pool6G : List Nat := [90466580255825, 56192438788650, 132075500940380, 45249164618794, 63012847375404, 62901177701932, 87098167209057, 132282079924577, 132282381915226, 43220779815265, 59503858573866, 62798098227756, 132178580154978, 38806412745258, 62910070402090, 90294025529946]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 1
  | 6 => 31
  | 7 => 516
  | 8 => 510
  | 9 => 37
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x6e00652e
  | 6, 0 => 0xf5d78a13e7ac0757e704dad0df4548b4dc5cc4d4c9439cb4c405e489c18e893eb96108cfb6e7e13eb2ec8442b1c027718cdb9e19802fb134789afcba7009635a6f617d3569eb28185f009077594311d454279abb4a722e713701c37133590eed17f6bf5a110d903b0e73cd760e009ba003eb20ac01c6b55201b1e652
  | 7, 0 => 0x233bb58922ee67972277646121af3d442174f91120ae5540200418631fb56d7a1fa1abf61f5c86281df8bd821cbc460c1c71e4881c60ea6b1c0afee41a8af6b419f6988819edad7f195cd32619011df91881bb0a1815c0da179f56e0165ad6cc15e1007b15c9631715622a0e14e9bf2214ba806414a557e01441992f130d36ff1288ee5b115dfbf91129b4bb10c2f505105286ac0e6fa2b50e34febe0e150fb00dba13390c56ccd00bfe21200b66c6c60b37ca880b2989630a35e04f0a15f3e7098f4acd0891d3ec07b3f6a50758499e06eb86ba06cb4f9005a10989045ad59202d6b59702c3a51a01d9bbc601c0a2e7010c7b6f0104198300f7f11000bd3370
  | 7, 1 => 0x3fc23a413fbe81843f66c3a93e956d863e2281c93dbcd7213d6d90453d45f12b3d1eba793c763adf395d73d2390150a3386c32b7386169bc372418d336c2c61036b1bf2b36630e693550415f350338fa34b1ebf2347ab70e33a2557d3315346132bf0662328181fc3226858531db9e1631d099fe30c187482f3605002edfd7012eae8b412ea2529b2cd3970b2cc663a72bc090202bbf38c12b57f9062b41ce8e2ae907422adb17f52aaf75172a6230c02a5c92ff29e4108d29e3487529018c1128f4c9af28e7344628c747de28a985ec279ef90527805611274327e326668a43260419142564635c251ff9a024a7126b246cacb823daaaca23aa1506233cdc41
  | 7, 2 => 0x5efdb0f25e7a70745e21f32a5d0687fb5c6f06355bf9ce315be9bf4c5bc1c96e5b70dd165b2f385c5b1e819159e3868559b96e775973576b596704bc593190ac5886daca56c6a0c756b5173b56b3e7e055eca32755a7f18354ff35225497707f5476faa35428944e5410e65d53fe502253e2c529533f520a529265b7508fbf734e04f6154deb8f024cafc42b4ca055284c83a5fa4be803844bd606374a77870c49dd75b7498c6bec496638ed494dc8ea491384b74884a17c48471d1647f4ffc14675e83446692393464e6ea4463433174598f8e745553f884474265b43a169a24398d6e6434e2aa4428bfec142749ce741dca50e414eaa504128b85840445748
  | 7, 3 => 0x86953e188687d549848f9194847892e483b3d10983631c4282649a208215a080816145a28159c9f08142ead880d5c21180b062337fd73f5e7ebd748f7e01dd267dd0fff87d7f39fa7c5a822b7b4e07a07b35e3317b205a2c7a9c155679f31e1879a807f879269ed0786ac26e783dceec7791050e7756b3d0758df98c756ed07474c34c0c746f70fc743ee0ce73233e1f72bce2ca71f0a601713b168570e52afe708c04e0705a60a2703d20ac6f0d31046e93a4626e57fb536cf2899a6cec92016bf508ef6ba5a53a6b7f01cc6b34f9f16b12ba756a5d6d8d67b0686766e948406548fcf3645d12ab63d7187c630a18df6289c89c626424946236c44d5f24d499
  | 7, 4 => 0xa83e9595a82e5aaba7f529a7a66ecf14a668c145a638dc61a616e4bfa4d55030a44f2b4aa302407da17cfcbda0efc996a0c97d86a0c6f4779f3b1ca49e3c8ef89dede79d9dbfc3e49d8b78239cbc98229ca0039b9c8253ef9c1b8ba89b0e5f319a8db0ae9a5d01ff9a552cae98ed50a5987b95bc983c5c47983266ba974ec9019709c67595738f3a95519d4a937bc7e49248a43491d10b0191abe7fd91945fd99113a2ba90fb7e4b90f0952e90dcb83e8f4736618e999fa78e51afca8e112fb38dc931fe8b1f3aef8aa8e5f58a420c1389fc1541898c180c8973e9a48943d5b088dc4f82880cee8687ef607b87c5dd098799327c875cc5a7875bae168698f625
  | 7, 5 => 0xc6ccbd27c61e73d1c5ce7ccec56630fac55a2346c5464492c537b917c5321e52c3487105c3246cf4c2d18c7bc24e5a2fc1e36010c1d7e97bc17e92afc0c99b53c05b6139c047c27ebfb78c9abf7ad17dbf16cc31bdbe8c31bd166e26bce80808bc346a2ebbc3745abbbb3b4dbb3418a8bace1b3bb8ec665fb8dfe71fb84bc6d0b76678ceb754e947b5a4d64fb55bb435b54488cab500b7beb3dc40a1b3d7dd0cb2789a5bb2115aa0b2050e1db1c24a7fafa095e0ae996afaae322b3fadf88a58ad89a750ad17eb54acb0f4eaac9d4b7eac65e7a8ac5bd2c7ac564c50ac1dc4f6ac05a4c8aba17a17ab8d39dcab5dfb1eab392a54ab2b35feaa1d5a1ca9b0b1b9
  | 7, 6 => 0xe485ba91e3d9d697e2fbba84e2a5312be25b2778e1e899f6e182e072e02fe6a6e02ea024e0277a65e01c9ac7df358e02df281c36de50faa1de096a95dda7b50cdd64e138dca5f28adc198727dbef145fdbb49797dba99926db57c61adae8fa02daa84752da3c2a01da094ce3d9ec8cf9d9e84218d969bdaed8b3a6c1d8444f58d79fc674d6cee20ad633f60ad624b7ebd5fe0f03d508b2f7d43ee6d4d40d082cd39c51fed240b5b8d10d0ce6d0f9b3c2d0d19668d045cd86d02833bad0100f4bcfcce651cf007eb0ce860bb7ce143b7dcd2dcdf1cc669e25cc3a8fe7cb214f4fc945605bc9172d44c8c84686c83e3575c7f433a2c7d6f5bac7adb006c72e71cb
  | 7, 7 => 0xfc792c06fc5978d2fbec77adfb48fb2efb44f4a7faa06856f8aa079bf85763bff7f624edf7f4781ff7ae3510f70633a4f6af56e8f5ef30d3f5dd898ff5c84f53f4cad83af4b52652f494a606f48dc47df47c8197f417d57ff41548bef3f55c56f3667e36f2f00546f2713c5bf2467e6df2366f09f1ee5b8bf180fe26f0f5b7c2f09c7637f00a7f76f008d9a9efd50b66ef8121b8ee9f484bee5d5774ee587d50ee0f2c2aedf84031edb4ffc6edb1d2a7ecb0f16cecad6d1ceca30d89eba6de57eb477ce2eae381f2eab89a10ea4dbb54e9d2a346e8b96856e83f33b2e7f9ecdfe668c321e63a5bb8e619fd63e603d098e5d3c32de5abbc3ae592816be4d7559f
  | 7, 8 => 0xffa8cb86fd9c6aa0fd1521c2fd0886c5
  | 8, 0 => 0x28d33cda28c93b4a28501ec727b71d74279ef9052603f20d25050bbd24582c8423c8f7f1211ed87820e76f1520d53b2f20d44a15209f67772073dbac1f233dd11df557b81d6cc1251d29cf891cf51ab41ac0a6871a69146e19cec221194af0fa191da05119056fde179e9253168f19c115c9f8f41526407d14e4c63814a557e013f2b34813e03d4013d5d67113741cbf13525e1412f6841612afea6012034bf411a74fbc1134d98b10fb98ac10cf47f7100673930dadfa5a0c5d09e50bfe0a830b8bc3500b66c6c60b0609310a944c7d0a7c280e0a1fa6d609c00ece09362f25090539cd072f7f9a039fa6b502c61e3b02211b0c0207384501203cb5011ae94c
  | 8, 1 => 0x48812873485d335648262bfc47b97a1f479eb2bf4747e7a84729fcca467d24f3462e36a1454ab35b451c491b44a1f912431145a4429afbc4428f5504422334834210a9cf41dca50e41bedf3841a5e610416b83fa41579f7d4129e34b40bb7374404bf1993fb6052e3f3c68383ea9d6383e8e344a3e70b6583b6409d33ab90383394fb8b4392c4c5d38b59803379bce513758d8c13665029135d682b2342ef2dd3415ef493380ffa7326090e2316461b03157935130f8a76830ef0df92ecb0af82e8161812e1d54c32de250752dc2dfc42d8ab2772d85324f2c54b4db2c07c3d52b6edaf12b61d0852b1fd4852a23fcd82a134ad929cf964b299e18fb28e43b1e
  | 8, 2 => 0x65141a5562e4a8246256236e623d59bb61c4ca0961aab76f619d587e61437d3a60de9ed75ffebdc45fe8db155fbbd8765ee1b02f5ed814615e7a70745e76f40d5e46c38d5e10b92b5dfdfb1f5df314645dd1ec855d7a22bc5d220a4f5cf92bd15cd9d4965ccd19515c09abb45be9bf4c5b104e755b03cc9f5ab1743c5a659f515a3189ca58d9d41758afec955886daca5843cc1456cab36256bc14ea555817c954faa4b65497707f536d36bc52f4ce4052d9dbb352d7e4e852c743405288adbf528778155259d3f651e8ca4851b693ab4fd860234fd5168d4f8361d94ef8d9b44d654bd94d625a1e4d1f0d0a4bc1e32f4ba432784b7de22048c49ed04884a17c
  | 8, 3 => 0x7e439ce07e29b6107dbe67387caee35a7c35fc257bf5a68f7be224367b71e4607b6994847b560a617b4f81ea7b34b1e67a915ed17a7d51517a4a86af78bbf1df789c2ad678684b4e781bbe887761408c775fe21d76f5200b7656ba3b763302ef75d9148e75ae762f757993917546e97a744b2fc673effae773d65445739aba4d737e3fee72f0848b712eded371246430709f29e0709007b36ffb47d66e9f6f316ddf9bf86ddf391b6d7021b16d58edfc6ce1db266ccba2d86c9dac1a6c7230226bc50eb06ba28d866b6945db6af34b896aad1ab569a020e96990f25068cac95766a00faf6633c4bb661c891c65a9e55465a3f96a6589e6d0657e3cb16548fcf3
  | 8, 4 => 0x9d74f3089d5b548d9d4e86f59d4346a79c702a6a9b2729919a6fb1559a1ae87b99f3538199e605dd99563c299953801d9856c76d975a855b973ed5bb971b78fa96bfd52d95f61702943c37c093ef512a93bd7363936e5d7d92e0a5cc92b76c1d924c0e4492251e769193bfe8913ca0a89016997d8ff294fe8fd5b8278e51afca8d7050208cf9d90f8cf5db518ca08ee28bf9ac1f8b313f378a80765f8a59084f8a31c07589bf6639887fc3178836d17687d44ae6873abcfc873a7812869920c38679d8ee863e8dca85618e7784a4eb0984554d618379858d8335bccb82912c5381825f1680f8674380761e00805cdfa17fdacc907faddb687f4e6f717eb1fcf2
  | 8, 5 => 0xc2054b3fc1c7c6d9c0ded9e4c0b1d38bc01f313fbe9151c1bdadf2e6bceb6dddbca76cc7bc61b383bbec2fc5bb73ec4ebaf6b536bac7e909ba7e2584b91526ddb8a6039ab7f3667ab6e81122b3a73663b36f1e86b359fd8cb3491b5db3294770b2eae545b270e6dfb1e4d48fb1b9b89cb1835a13ae42d19aadeac070adb40031ac857047aba938e9aba72f48ab8d39dcab8343f3ab5143c1aaab0016aa913bfaaa8f5ebaa9fe99aea9167427a87d0737a7b45779a7451c10a6cad64ca69ea38aa6132c8fa5979a20a54897d8a45d8df3a3bc95ada2dc573ea2856c09a22ad984a1f93924a1227608a0cdf1f5a0580e3aa01ea3699fdffdca9e7fde839d99e600
  | 8, 6 => 0xdf333469df3041e7df281c36deea97d0ded08536dd2676c2dcae7700db9cc1d4db34880bdb22e5a3db17a115db1011a3da67937eda3bba91d980a4dad92f797bd909a4cbd8bf007fd76b586dd7575791d744e4e4d72c1efbd64c5e49d5a17579d56e1b5dd54dbb4ed4f48d21d4950c5cd46d5c29d3e96be5d303e22ad2e7ae7fd220727dd1bae1c4d170931fd134612bcfe6e6c3cf7e006acee4c0d7cecdbb2dce88a557cdfdc547cc48fdc4cb9ed109caa8a944ca247a61c9d64155c93813c2c8ca003fc87414b8c8056c20c74fc98cc749d4ecc705df31c665ab70c57e8c6bc4fea445c4c3a943c397ce49c37a77fbc29e68eec25b793ec24a4dcbc22f99e2
  | 8, 7 => 0xff42f187fea82cddfe1aa226fdae81a5fcfd74c7fbd7cab9fbb7c077faea3f8cfa3b72c5fa15893bf9e8ea12f9305a69f8213c27f7705476f6e3b16bf6ba45b7f65a6128f5d284e5f50052a3f4e5aef1f412b20ef2d80fa1f2b86089f29d48ebf2301733f1551f9cf0ca0198f09436cef00a7f76ef463ff4eeddb2bbee43f5cfed4cb68ceb9a0147eb6e52dfe9b0e5b2e98d012ee7ab06f8e7a23e5ee7919837e6c9add1e6b6c017e6666fb2e60659a2e5b3348ae59728e6e548998ee5439b84e4fa4eb6e4ee52bee3e7eb29e3db6be9e39c45fae2699555e1b418c1e11b01c6e02ff8c6dffc3c88dff6d8e6dfdc66f4df7e4a35df632782
  | 9, 0 => 0xfbec77adf98822def7e6f7f4f4ea3e47f1b3c92fdec9a6b6ddcd7784d54d50f2cd3d5fe9cd087d4bc56e85b2c2f82f95b777c4cfb398956eaa83b7faaa179779904481bd85e9baae7be7163e4d8b8bdc4328eb013f2081f13d421e4436c21e23343d60ba31caa44b30be63352efa42272a92cbe419d9378512859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000ffff000000000000ff00ff00ff000000ff00ff00ff000000ffffffffffff00000000000000000000ffffff00ffff0000ff00ff0000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ccccccccccccccccccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffff00ff000000000000000000
  | 0, 1 => 0xff00ff00ff00ff00ff00ff00ff00ff00ffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000cc33cc33cc33cc33cc33cc33cc33cc33ffffffffffffffff0000000000000000ffff0000ffff0000ffff000000000000ff00ff00ff00ff00ff00ff0000000000ffffffff000000000000000000000000
  | 0, 2 => 0xffff0000ffff00000000ffff0000fffffc00fc00fc00fc00fc00fc00fc00fc00eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaff00ff0000ff00ffff00ff0000ff00ffffffffffff00ff00ffffffffff00ff00ffffffffffff0000ffffffff00000000ffffff00ff00ff00ff00ff00ff00ff00ffffff0000000000ffffff0000000000
  | 0, 3 => 0xff00ff00ff000000ff00ff0000000000ffffffff00000000ff00ff0000000000ffff0000ffff00000000000000000000ff00ff00ff00ff00000000000000000000000000ffffffffffffffff00000000ffffffffff000000ffffffff00000000ffffff00ffffff00ff00ff00ff00ff0000ff00ff00ff00ffff00ff00ff00ff00
  | 0, 4 => 0xffff0000ffff0000ff000000ff000000ff00ff00ff00ff0000ff00ff00ff00fff0f0f000f0f0f000f0f0f000f0f0f000cccccccccccccccc3333333333333333ffff00000000ffffffff00000000ffffff00ff0000000000ff00ff0000000000cccc3333cccc3333cccc3333cccc33330000ffffffff00000000ffffffff0000
  | 0, 5 => 0xffffffffffffffffffffffff000000000000ffff0000ffffffff0000ffff000000ff00ffff00ff0000ff00ffff00ff00ff0000ffff0000ffff0000ffff0000ffffffffff0000000000000000ffffffffeeeeeeeeaaaaaaaa000000000000000000ffff0000ffff0000ffff0000ffff00cccccccc33333333cccccccc33333333
  | 0, 6 => 0xff00ff00ff00ff00ff00ff00ff00ffffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f000000000ffffffff00000000ffffffff0000ffff0000ffff0000ffff0000ffffffffff00ffff0000ffffff00ffff00000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
  | 0, 7 => 0x33333333333333333333333333333333333333333333000033333333333300000000000000000000fffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f000000000000000000000ffffffffffffffffffff000000ff0000ffff000000ff0000ffffffffffffffffffffff00ff00ff00ff00cccccccccccccccccccccccc00000000
  | 0, 8 => 0xffffffffffffffff000000000000ffffffccffccccccccccffccffcccccccccccccccccccc00cc00cccccccccc00cc00ffccffccffccffccffccffccffccffcccc00cc00cc00cc00cc00cc00cc00cc000000ffff0000ffff0000000000000000ccccccccccccccccccccccccfffffffff0f0f000f0f0f000f000f000f000f000
  | 0, 9 => 0xffff0000ffff0000ffffffffffffffffaaaaaaaaaaaaaaaaffffffffffffffffff00ff00cc00cc00ff00ff00cc00cc00cccccccccccc0000cccccccccccc0000ffff0000ffff0000ffffffffffff0000ffffffffccccccccffffffffcccccccccccccccc00000000cccccccc00000000eeaaeeaaeeaaeeaa0000000000000000
  | 0, 10 => 0xffff0000ffff000000000000ffff0000ffffff00ffffff00ffffff00ffffff00ff000000ff000000ff000000ff000000ffffffffffffffffffff000000000000ccccffffccccffffccccffffccccffff0000cccc0000cccc0000cccc0000cccc0f0f0f0f0f0f0f0f0f0f0f0f00000000f0f0f0f0f0f0f0f0f000f000f000f000
  | 0, 11 => 0xffffffffffff0000ffffffffffff0000ffffffff00000000ffffff0000000000cccccccccccccccc0000000000000000f0f0f0f0f0f00000f0f0f0f0f0f0000000000000ffffffffffffffffffffffffffffccccffff0000ffffccccffff0000fffffffffffff0f0000000000000000000ffffff00ffffff00ffffff00ffffff
  | 0, 12 => 0xffff0000ffff0000fff00000fff00000ffffffffffffffffff000000ff000000f0f00000ffff0000f0f00000ffff0000030303030f0f0f0f030303030f0f0f0fffff0000ffff0000cccc0000cccc0000eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaffff0000ffff0000ff00000000000000aaaaaaaaaaaaaaaaffffffffaaaaaaaa
  | 0, 13 => 0x11551155115511551155115511551155cccccccccccccccccc00cc00cc00cc00ffffff00ffff0000ffff0000ffff0000000000000000000000ff00ff00ff00ffffffffffffffffffffff0000ffff0000fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf000ff00ff00ffffff00ff00ff00ffffffffff0000ffff0000f0f00000f0f00000
  | 0, 14 => 0xffff000000000000ffff0000aaaaaaaaaaaaaaaaaaffaaffaaffaaffcccccccccccc0000cccccccc00000000ffff0000ffff000000ff000000ff00000000ffff0000ffffffffffffffffffffff00ff00ff00ffffff00ff00ff00ffff0f0f0f0f0f0f00000f0f0f0f0f0f0000030f030f030f030f030f030f030f030f
  | 0, 15 => 0xffff0000ffff0000fcfc0000fcfc0000ffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000ccccccccccffccffccccccccccffccffffffffffffffffffcccc0000cccc0000ffffff00ffff00000000000000000000ff00ffff0000ffffff00ffff0000ffffffff0000ffffffffffff0000ffffffff
  | 1, 0 => 0xaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeeeff00ff00fc00fc00ff00ff00fc00fc000000ffff0000ffff3333ffff3333ffffffff0000ffff0000ffff0000f0f00000ff00ff00ff00f000ff00ff00ff00f000cccc0000cccc0000cccc0000cccc000000003333000033330000333300003333aaaaaaaaaaaaaaaaffaaffaaffaaffaa
  | 1, 1 => 0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffff0000ffff0000cccc000000000000aaaaaaaaaaaaaaaaffffaaaaffffaaaaf0f0f0f0f0f00000f0f0f0f000000000ffff0000ffff0000ffff0000cccc0000f0f0f000f0f00000f0f0f000f0f0000000ff00ffffffffff00ff00ffffffffff00fc00fc00fc00fc00fc00fc00fc00fc
  | 1, 2 => 0xccccccccccccccccccffccffccffccffff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00ffffffff00000000ffccffcc00000000ffff0000ffff0000ffffccccffffccccffffffccffff0000ffffffccffff0000ffff0000ffff0000ffffff00ffffff0000000000000000003333333333333333
  | 1, 3 => 0xffffccccffffcccccccccccccccccccc0f0f0f000f0f0f000f0f0f000f0f0f000f0f0f0f0f0f0f0f0f000f000f000f000000ffff0000ffff0000ff000000ff00aaaaaaaaaaaaaaaaaaaaffffaaaaffff000000000000000000000000fffffffffff0fff0fff0fff0fff0fff0fff0fff0ffff0000ffff0000ffff0000ff000000
  | 1, 4 => 0xffffffffffffffffcc00cc00cc00cc0033333333333333333300330033003300ff00ff00ff00ff00fc00fc00fc00fc0011111111555555551111111155555555ff00ff00cc00cc00ff00ff0000000000ffffffffff000000ffffffffff000000ff00ff00cc000000ff00ff00cc00000000ff00ff00ff00ff00ff00ffffffffff
  | 1, 5 => 0xccffccffccffccffccffccffccffccff00cc00cc00cc00cc00cc00cc00cc00cc00ff00ff00cc00cc00ff00ff00cc00cc0000000000000000ffff0000ffff0000ffffffffffffffffccccccccccccccccffffccccffff0000cccccccc00000000ffffffffffffffffff00ff0000000000ffffccccffffccccffffccccffffcccc
  | 1, 6 => 0xff00fc00ff00fc00ff00fc00ff00fc00ffff0000ffff0000ffff0f0fffff0f0fffff0000ffff0000ffff00ffffff00fff0f0f0f0f0f0f0f0f0fff0fff0fff0fff0f0f0fff0f0f0fff0f0f0fff0f0f0ff00ff00ff00ff00ffffffffffffffffff000033330000ffff000033330000ffffffffffff00000000ffff000000000000
  | 1, 7 => 0x3333333333003300333333333300330000ff0000ffff000000ff0000ffff0000ccccffff0000ffffccccffff0000ffff0000ffff0000ffff0000fffffffffffff0f0f0f0f0f0fffff0f0f0f0f0f0ffffffff0000ffff0000ffff0000ffffffff0000000000000000ffffffff00000000ffff0000ffff0000ffff3333ffff3333
  | 1, 8 => 0xfcfc0000fcfc0000fcfc0000fcfc0000ffffffffffff0000ffff0000ffff0000ffffffffffffffff00000000ffffffff00ff00ff33ff33ff00ff00ff33ff33fffffffffff0f0f0f0000000000000000000330033003300330033003300330033ff00ff00ff00ff00ff00ff00cc00cc0000000000ffffffff00000000ff00ff00
  | 1, 9 => 0xff00ff00ff00ff0000000000000000fffffffff0f0f0f0fffffffff0f0f0f0fcfcfcfc00000000fcfcfcfc00000000aaaaeeeeaaaaeeeeaaaaeeeeaaaaeeeeffccffcc00000000ffccffcc00000000000000ff000000ff000000ff000000ff00000000ffffffff00000000000000000000ffff0000ffff0000f0f00000f0f0
  | 1, 10 => 0xff00ff00ff00ff00ff00ff00ffffffffffff0000ffff0000cc000000cc000000ff000000ff0000000000000000000000ff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00ffffffffcccccccc0000000000000000ffffffff00000000ffffffff00ff00ffffffffffffffffff00ff00ff00ff00ff
  | 1, 11 => 0xffff0000000000000000000000000000ccccccccffffffffccccccccffffffff00000000cccccccc00000000ccccccccffffffff00000000fff0fff000000000aaaaaaaaaaaaffffaaaaaaaaaaaaffffffffffff00000000fcfcfcfc00000000aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbffffffffff00ff00ffffffff00000000
  | 1, 12 => 0xffffffffff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00000000ff00ff00ff000000ff00ff00ff0000ffffffffffffff000000000000000000ccccccccccccffffccccccccccccffffffff0000ffff0000ffcc0000ffcc0000f0f0f0f0f0f0f0f0f0f0f0f0ffffffffcccc0000cccc00000000000000000000
  | 1, 13 => 0x333333330000000033333333ff00ff00ff00cc00ff00ff00ff00cc00ccccccccccccccccffffffffffffffff0000000000000000ccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffccccffff00000000000000000000ffffffffcc00cc00ffffffffcc00cc0033333333333333333333333300000000
  | 1, 14 => 0xff00ff00ff00ff00ff00ff00000000f0f0f0f0f0f0f0f0fcfcfcfcfcfcfcfc0000ffffffffffff0000ffffffffffff0000ffff0000ffff0f0fffff0f0fffff00000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafaf0000000000ff00ff0000000000ff00ff0000ffff0000ffff00ffffff00ffffff
  | 1, 15 => 0x3ff03ff03ff03ff03ff03ff03ff03ffff00ff00ff00ff00ff00ff00f000f000ffffcccc00000000ffffcccc00000000ffffffff00ff00ffffffffff00ff00ff00ff00ff0000000000ff00ff000000000000ffff0000ffff0000cccc0000ccccffffffffffffcccc00000000000000000000ffff0000ffff0000ffff00000000
  | 2, 0 => 0xff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000ff00ff00feaafeaafeaafeaafeaafeaafeaafeaa00000000ffffffff00ff00ffffffffffff03ff03ff03ff03ff03ff03ff03ff030000000000000000ffffffffffff0000f0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfcff00ff00ff33ff33ff00ff00ff33ff33
  | 2, 1 => 0xffffffccffffffccffffffccffffffccfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ffffffffffffffffcccccccc00000000fffcfffcfffcfffcfffcfffcfffcfffcfffffffffffffffff0f0f0f0f0f0f0f0ffffffffffffffff0000ffff0000ffffffffffff00000000ffffffffffffffff000000000000ffff000000000000ffff
  | 2, 2 => 0xffffffffcccccccccccccccccccccccc000f000f000f000f000f000f000f000fffccffccff00ff00ffccffccff00ff00fffff0f0fffff0f0fffff0f0fffff0f0f0f0fffff0f0fffff0f0fffff0f0fffff0fff0fff0fff0fff0fff0fff0fff0ffffccffccffccffcc0000000000000000000000000f0f0f0f000000000f0f0f0f
  | 2, 3 => 0xf0f00000f0f00000f0f00000f0f00000000000000000f0f0f0f0f0f0f0ffcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0ffffffffccccccccffffffff00000000ffccccccffccccccffccccccffccccccffffccccccccccccffffcccccccccccc33333333000000003333333300000000f0f0f0f0f0f0f0f0ffffffffffffffff
  | 2, 4 => 0xfff0f0f0fff0f0f0fff0f0f0fff0f0f0fffffffff0f0f0f0f0f0f0f0f0f0f0f0ffffffffffccffccffffffffffccffccfffffffffff0fff0fffffffffff0fff033330000333300003333000033330000ffff0000ff000000ffff0000ff000000ffffccccffffcccc0000000000000000fff0fff0f0f0f0f0fff0fff0f0f0f0f0
  | 2, 5 => 0xffffffffffffccccffffffffffffcccc03030303030303030303030303030303ff00f000ff00f000ff00f000ff00f000ffff0000cccc0000ffff0000cccc0000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00ff00000000000000ff00000000000000ffffccccffffccccffff0000ffff0000
  | 2, 6 => 0xfffffffffffffffffcfcfcfcfcfcfcfcffffffff00000000cccccccc00000000ffffff00ffffff00000000000000000033333333333333330000000000000000fff0fff000000000fff0fff000000000fffffcfcfffffcfcfffffcfcfffffcfcff00ff00ff00ff00cc00cc00cc00cc00ffffffff00000000f0f0f0f000000000
  | 2, 7 => 0xffffffffffffff00ffffffffffffff00ffccffccffccffccccccccccccccccccffffff00ffffff00ffff0000ffff0000fffff0f000000000fffff0f000000000fff00000fff00000fff00000fff00000ffffffffffffffffffffccccffffccccffccffccffccffccff00ff00ff00ff00fffff0f0fffff0f0f0f0f0f0f0f0f0f0
  | 2, 8 => 0xfff0fff0fff0fff0f0f0f0f0f0f0f0f0ff00ff00f000f000ff00ff00f000f000f0f0f0f0fffffffff0f0f0f0ffffffff33003300330033003300330033003300fffffff0fffffff0fffffff0fffffff0ffccff00ffccff00ffccff00ffccff00fff0fff0fff0fff00000000000000000ffffffffffffffffffccffccffccffcc
  | 2, 9 => 0xffff0000f0f00000ffff0000f0f00000fffffffffffffffffff0fff0fff0fff0ffffffffffffffffffffffffffff0000ffffcc00ffffcc00ffffcc00ffffcc00ff00ff00ff00ff00f000f000f000f000fffffffffffffffffffff0f0fffff0f0ff00ff00ff00ff00ff000000ff000000ffffff00ff00ff00ffffff00ff00ff00
  | 2, 10 => 0xfffffffffffff0f0fffffffffffff0f0ffcc0000ffcc0000ffcc0000ffcc0000fffff0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0fffff0f00000000000000000ff00ff00000000000000000000000000ffffffffcccc0000ffffffffcccc0000fffffffffcfcfcfcfffffffffcfcfcfcfcfcfcfcfcfcfcfc0000000000000000
  | 2, 11 => 0xffffffffffffffffffffffffccccccccff00cc00ff00cc00ff00cc00ff00cc00ffffffffffffffffffffff00ffffff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x40180802005
  | 6, 0, 0 => 0x780c04011002d8120301004101d60f80c04010407583c03010043a1c60d8341e03010058341901808020b60703430030100581c0f0180802176070342c030a82d81a1401808020b60981006020082d8241101808020b60803c06020081581c0d01830020b60502406020082180e060180802056
  | 6, 0, 1 => 0x1c2e0780c040160680c04011682d81c2c01808020b60683c0602008ad81c0f018083a2a60700c04011482d81a0f018a0020b60f09c06020087181c0d01808022660781006020082181c0f1280802056070341e03008918460f01808020b61100c04010007581c0f01884020b6
  | 7, 0, 0 => 0x70341e03008f816e0e1c80c040119071c7a0e0683c780200b8381a0f01808162a70703c4e02008c016e3b070341e0301005c1c0f01808023a05b8381a0601004600b7070347202008c038e0e0780c040119015c1c0d018e0023705b8386c03010046a0b70683c6802008cc16e0e0780c2a021902dc1c3107808023005b8bc140f0180802087
  | 7, 0, 1 => 0x2503c06490082c3ae0e0683c060205921c1c0d0780c040123b8bc1a0f1e00802087070348c032180416e3d070341e2501005c1c0d1100c8a0105b8380401180dc640b71e8381e02008c03ae0e2200c860105875c1c1601808023205b8381e030100416427070341e032080416e0e07900040105875c1c0f008fc603205b8380c0301004640b7
  | 7, 0, 2 => 0x715806020096016e130688806450082dc1c0f01808025705b838ac5501004600b70780c023f1982c3ae0e2a03c060200875c7a0e0683c063800b8381e0329804a40b7070341e020094416e0e0794004011902dc9e3d0780c040119b8f41c0d0480c04017270f41c0f018083ae0e0693406020082dc1c0f01930020b0eb8f4960e0780c04017
  | 7, 0, 3 => 0x7034b802008dc16e4a0683c92011802dc1c440190c023205b97c0e0f01808020570683c0602008cc0ae2f0683c063800821cbc0d0780c040105b8341e030a808660b7070342c030082cbae0e0683cb8011f82dc5e0d0480c04010438381a4421804600b72d8bc1a0f0180802e03010046e3305875c1c5a01808023705b8381a0f0180802597
  | 7, 0, 4 => 0x70341e020099016e0d078047e301982dc1a0601808023305b9281e0324804640b70703c06023180416e0e0680cc4021b82dc1a390180802330e38381e6101808020b7178341e03008fc10e310780c04011982dc9c3d070341e021838381a0f26004600b7300381a0f0180816e3d0703c0401180c9c1c0d22058060105b84c440301004161d7
  | 7, 0, 5 => 0x7034d402008dc16e0f018047e321982dc1c0d01808026905b8340401180dc660b70703c0602008003ae0f019a004011982dc1e2701808023305b9281a4d01924020b70719c1e030100416e4e1e8381e03010c9c1a1601808023305b8381e0326004640b70703ccc03010043ae0f0199404011982dc5e0d01808023704397c0e0601808020b7
  | 7, 0, 6 => 0x70341e03011bc16e0e078f0040105875cbe100780c040105b96c1c0f01808021d707034066e008dc16e0d0794004011982dc260d11008023005b838d603010046e1d7278380602008dc16e03010046e321982dc7a0f0180802330eb838da0f01808020b71e838b40f0180802e0e0680c040136071c1c6b0780c023f0eb93c1c0f018047e0b7
  | 7, 0, 7 => 0x398381e03008fc16e0e2b01806020082dc1c0d3900c040105b8381e03008fc101d70707c06020082c3ae0e0683c04013882dcac5501808023305b8f41c0d0780cc40270703c4a020082c3ae0f0f09c06020082dc262201808023205b8f41c0d0797004017071581e03010040ae0d1c878060200871c1c0d07808027005b838140f01004600b7
  | 7, 0, 8 => 0x703c06020082cf4e0e3c83c06020082dc1c0f018e0020b0eb8381a03228046e0b70683c3c500100416e780780c04013b82dc7a0e0683cd40200b9cc1c03010046e0b70702406020082c3ae0e0683c06023b02dc7a0d07808023019b8380602008dc101d70683c3c030100416e0e0780cea0105875c1a440190c023305b8380602008dce80b7
  | 7, 0, 9 => 0x72101e030100416e0e06a0c06020082dc1c0f01a08028105b8381a0601808020570703c7802008c816e0e06a001e030102dc1c0f3f80c040105b8f41c0d0780cdc0173f03c0602009f416e4e1e8341e03010cdc1c0d0780cf80105b97c0e0f01930020b70683c064c008cc16e4f1e8381e0301005c7a0f01808023219b8381e03011ec021d7
  | 7, 0, 10 => 0x70c41e030100416e0e07a30040105875c1c8b0780c040105b8381a0f1c004600b7090341e030100410e0e1883d14020082dc1c391380c04010e38381a0f018080205709834060200a2416e0e0680c04014402dc7a0e0683c06870138381a0901004600b7070350c030100416e0e0789404011902dc1c0f01808028505b838620601808020b7
  | 7, 0, 11 => 0x700c04011b82c84e0e0789c06020082dc1c0d1c94004010e38381e0332808020b70703c0638008c816e3d070341e0322805c1c0d0300c040105b8381a0f01805205d7070341e8f0185416e0a0780c04011982dc1c0f018047e0b2138681e0301004161d7070240602008c816e0e0780c048e0082dce63d0703c060200b8f41c8d0683c06027
  | 7, 0, 12 => 0x703c06620102c3ae0e06a642c020082dc1c980780c040105b8341e3c01004660b7070341e034b80416e0e4b00c04014a82dc1c0f2e008020b0eb9381c0d018086e0b71e8381e03010043ae0e0693406011f82dc1a940780c040105b9381c0d0780c7e0b71e839260f0180802e0e4903c06020082dc1c0f13940040105b8f41c910780c04017
  | 7, 0, 13 => 0x1e8381e030100484e0e0680c04015002dc1c0d0300c980105b8381e6a01004161d70703c069f4100416e0d0789404011982dc1e02008c0660b0eb838b40f01004600b71e8381a03008fc6ee0e0683c04014f02dc1c0d07808029d05b8381e0301005380b7070341e030126c16e2f0780c040104075c1a0f01808029a0438381a0f0193002057
  | 7, 0, 14 => 0x703cb802008c816e0d07aa4060200821c1c0d07988043005b8395003410046e0b70700c0463008dc16e0d0780c70011982dc1c0f018094e010eb8381a0f018054c0b7070354a030100416e0e0780cdc0105875c1a0901808023305b8381a0f01809480b70703546030100416e0e0780cc6011f82dd440d1100c040105b8381aa101808020b7
  | 7, 0, 15 => 0x703c060200ac416e0e5803c060200875cbe0701808023705b8bc1e0301004640870703406af00ab816e0e0680c04015682dc9e0e5603c060200b8381e0331008640b7070c4aa030100416e0e0680d56011b975c1c0a0780c04010438381e03012a8020b72f81c1e03008fc16e131888806020082dc5e0d0780802300438f41c0d2680c04017
  | 7, 1, 0 => 0x1e9801c0d0780c04e0e0781006020082dc1c0f01914020b0eb838220301004161d70687806020082c38e0e0683cdc011802dc1cb60780c040105b8381e6a01004640b7072d41e030100416e0e0683d68020082dc1c6b0780802300eb8381a34010046e0b7278381e02008c016e0e0683d66020082dc1e02008c0643305bac81c0d1c80c04017
  | 7, 1, 1 => 0x278381e03010043ae0d0f00c04011b82dcb40f01808023305b8381e0301005780b7070341ebb0100416e0e5d03c06020082dc1cb90780c04010eb8341e1e018047e0b71e839500f01a0802e3d0703c060231805c1cb80780c040105b8381a4d01924020b70703c066e008c816e4f270381e030102dc1c0a0780c040105b8381ab701808020b7
  | 7, 1, 2 => 0x7034064300b0816e0e06b0406020082dc7a0e0683c680200b97c0e0f2e008020b70683c060200b0016e0d0797004011982dc9e3d0700c04011bb8381a0f22804600b7070341e0300afc16e0d0480c040105821c7a5f0383c060200b8381e03010057c0b7398381e02008c016e4f1e8381e03008fdc1c0f01af4040105b8381e02008c0101d7
  | 7, 1, 3 => 0x70c41e03008fc16e0e0680c04011b815c1a0f35008023305b8381a030a8086e0b7072a01ec70180416e0e6303c060200875c1c0d0f80c040105b838325501808020b7070341e03008fc0ae0f0180802c519875c1c0d0180802c405b8381a44079a8020b70703c0645008c816e0d0780cc4021982dc1c03008fc6e0b0eb8381e0301005861d7
  | 7, 1, 4 => 0x70342c03008fc16e0e06b2c06430082dc1c4d01808020b0eb838aa0301005940b70683c060200b1592e6b0780c040119875c1c0f0180802c805b8386203010046e0b72783c0602008cc16e0e0681806011f82dc1c0d0480c040105b9381c0f01808161d71e8341e1e0180802e0d1100c040105801c1c0d1c80c023f0e392c1c0f01808020b7
  | 7, 1, 5 => 0x398381e030100484e0e0683ca0011f82dc1c0d0180802d067b83806011f8dc640b71e8381a800780c04e3d0703c06011f875d9c0d07b34040105b8381e02008c0164270700cd002008dc16e0e1380c04011b82dc1c0f01809983205b838ac5512808020b707034023f180dc16e0e0780cd0011f82dc1c0f1380c023f05b8341e0337004660b7
  | 7, 1, 6 => 0x70341e5c010040ae0e2b15406011f82dc1c0f01809ac0105b8341e0322804660b70683c3c033700416e0e0c80c040105b55c1c0d26808023005b9cc1e0301004660b71e8381a0f0185404e4e070341e021802dc1e030100466080eb8381a50010046e0b76a0381ad30180802e0e0780c040169075c7a0e0180802370ebb441a0f01808020b7
  | 7, 1, 7 => 0x903c06020082dbee0d0780dbc016e82dc1c0f01aac021d2eb8f41c0d078047e30706b701e030100416e3d070340c0301005c1c0d0780c04db05b8341eda01808020b70703c06020087484e0e0683c06026c82dc1c4d01808023205bb601a2201808020b71e838620f0180802e1a0683c06020082dc9c0e0780c043205b8381ad701808020b7
  | 7, 1, 8 => 0x7034064c008dc16e3d0700c04011b8c9c1ce20780c040105b9281a03248046e0b7070341ee10100416e4e1e8381a0f018fdc1c0f1a008020b0eb8f41c0f018047e3271e8381a02008c06ee0f1100c040104075c1c0a078f0040105b8f41c0f019a0040170703c069f0082dc0e3d0703c4e0301005c1c0d03170040105b8f41c0d0b00c04017
  | 7, 1, 9 => 0x703472033700438e0e06aa4060200871c1c0d07aac02302eb8381e03010058a1d70702812030100416e0e069a82c020082dc1c0d0780c040172383406011f8dc660b739838d60f0180802e0e0683c06e30082dc1c5a07a3c060105b8f41c0d07940040170701c1e03010040ae4e1e8381a03010ddc1ca807a08023005b8381e0231804600b7
  | 7, 1, 10 => 0x703c06020082dd4ee90688806020082dc1c0d0780c02e805b8381e0355804645d70703c4e033700416e0d7388806020082dc1c0d7300c040105b84c1a22018047e0b707034060200b9416e5f0703c4a020082dc1c0d0b00c920105b8f41c562a80c040170787806020082c3ae5f0383c04011802dc1c0a0780c700105b83c0602008cc16427
  | 7, 1, 11 => 0x6888060200bc416e3d250341e0324805ce60e0780c04010438381e0301005e00b70703c6802008c816e0e0500c04011b82dc1a4d01808023305b9381a0f01808660b70683c064900bbc16e0e06bb806020082ddda0e0683c06ec00b8480e0f01808020b7278381e030100416e0e0683c06027582dc1c0a0780c023f05b8f41c0d2200c86017
  | 7, 1, 12 => 0x703c060200be016e0e0780c2a0205875c1c0d0180802f705b8341e1e01004600b71e8341e03008fc66e0e0683c78380082dc7a0e0683dec0200b8381a0f2e130020b72f83c060200bd416e0f0180802332b82dc1c0f0180802f405b8381a091e008020b70703c060200bcc3ae0e0683c06027902dc7a0e0683c064c00b8381a0f281b8020b7
  | 7, 1, 13 => 0x7034060200bfc16e730703c06020082dc1e1e01808023205b8391a0d0780c040b70703444033100816e0e06bf806020082dcbefd0780c040105bbf01a0301005f60b7070341e3c008fc16e120780c040104075c1c0f0180802fa05b8f41a03010046e337070341e0301005f2e0e0780c04013a02dc1c0f0180802050eb839500f0180802057
  | 7, 1, 14 => 0x70341e25008fc16e0d0780c04018202dd500f01a08023305b8f4260d1100c040170780c0463008cc16e0e06c0c06020082dc1c0f008fc600b0eb8380c0301004161d7810381a0f0180802e0e07c0404011902dc1c3901808021d0e38381b0001808020b70703422030100416e0e068f004011b82dc1c0f01aacc6012eb93c7a0e0780802307
  | 7, 1, 15 => 0x84ae41a0f0180802e070780c04018402dc1c0f01808020b0eb8381a0f0a808600b7070341203008fc16e0d0780d560119975c1c0d12808023705b8360e03010060c0b7279387a0e0780c04e0e01004603705875c7a0e0503c060200b8381b050b00c040b707034446a0100416e0e0682406380082dc1c1601808020b0eb839220f01808020b7
  | 7, 2, 0 => 0x703ca0020082c3ae0e0780c040185109c1c0d07c14060205b8381a0f0100460057
  | 8, 0, 0 => 0x278f41c0f01808020b8000381e0301004164270703c0602008c8fa0b8072a01a0f01a08020b8070341e030118c020b80683c0602008dc660b80703e160334008020b8070341e0301005f60b8070341e1e01808020b8000381a03008fc6e0b7098341e0301004660b8070341e0301005020b8070341e8f01924020b8070341e036f008020b8070341e03010058a0b80683c060221804660b8
  | 8, 0, 1 => 0x2f8381e0301004161d81e8bc1c0d0780c040182f8340e0f01808020b81e8381a0f0180904018001381c0d0780c040b72f839500f01808020b8070340e0f018047e0b80743c1a0f01808020b8070341f0e01808020b8768381a0f01808020b8098341e2201808020b8070341e0301005e60b8069101e0301004660b8070341e0301434020b807036180f01808020b80683c0602008cc165d8
  | 8, 0, 2 => 0x703d1e0301004161d807034720301004161c8070341e03010062c0b8000f41c0d0780c023f7070362a0f01808020b88a0341e0301004660b80703e260301004640b8070341f1201808020b8070341e0301006140b8250381a03010046e0b8070341e030100416058070340e03010046e0b8070341e030100417118250381a0f018047e0b8070341e0301006200b8000381a4d01808020b7
  | 8, 0, 3 => 0x70341e034f808020b8070341ec701808020b81e8381e0301004161d800039500f01a08020b7000381e030118c020b71e839720d0780c0401807034720f018047e0b82f8381a0f01004600b8070341e0301005a00b8510381a0f01808020b8070341e0301006320b88c0381a0f01808020b8000f41c0d0180802377070340602008fc6e0b8070341e038b808020b8070341ed301808020b8
  | 8, 0, 4 => 0x70341e03008fc161d807034445501808020b8848381a0f01808020b8000381a0f01aac025d707035322201808020b8072a01a0f018047e0b81e8381a070780c0401807036360f01808020b8070341e030100416d58278f41c0d0780c04018070341e0301005de0b8090381a0f01808020b82f8381e0301004640b8074681a0f01808020b8072581e0301004640b8070347203010046e0b8
  | 8, 0, 5 => 0x683c0602008ccee0b807036400f01808020b81e8381a0f01004600b8070341e03010063e0b8070341e03010063c0b81e8381a0f01808023f8070341f1d01808020b8000381a0f1a008020b70703d1e0301004640b81e8381aac0780c04018070340602008dc161d8072a01a03010046e0b8070341e0901808020b80017c0e0f01808020b78e0381a0f01808020b81e9281c0d0780c04018
  | 8, 0, 6 => 0x928381a0f01808020b8000341e1e01808020b7070341e0334008020b8250381a0f01924020b8670381a0f018047e0b8070341e2701808020b8070341e0301005340b8920381a0f01808020b8070341e03008fe460b8270f41c0d0780c040b807036440f01808020b81e8381a390780c04018070341e030100416cf81e8381e0301004640b8070c41a0f01808020b8070341e030100417218
  | 8, 0, 7 => 0x70340602008dc640b86a0381a0f01808020b81e8381a0f01808021d8070341e8f01804165d8070341e03008fc660b8070341e0301006100b81e839500d0780c04018074a01a0f01808020b8070364e0f01808020b8670381a03010046e0b8070341f2601808020b8070341e03008fc640b807034a80f01808020b80703c06020082c3adf8178381e0301004161d80703c060241004161d8
  | 8, 0, 8 => 0x7034720f019b8020b8098381a2201808020b80703c065301004640b8070341ea901808020b8958381a0f01808020b80703444030110c020b8000380602008dc161d7950381a0f01808020b8070341f2901808020b807034440301004161c8070340602248046e0b807034880f4780c020b8000381e03008fc161d7070340602008dc660b82f8341e0301004660b80013c7a0e0780c04017
  | 8, 0, 9 => 0x71ac1a0f018047e0b8070344403010046e0b8178381e0301004640b800038620f01808020b70703c060241004640b807036580f01808020b8070341e030100416008070341e6601808020b8070341e22018047e0b8000381a0f0180802057071581a5501808020b8178381a0f01004600b80703406af010046e0b8000381a0f01854040b70683d1e0301004660b8070341e0241004600b8
  | 8, 0, 10 => 0x1e8381a0f0180802328071ac1a03010046e0b8590381a0f01808020b8070341e03010065c0b8000381a1601808020b7250381e0301004161d81e8341e0301004660b8070341e0301005200b8070341e0301004fa0b8070340602008ddf60b8000381a0f008fc600b7000381a0601808020b71eb381c0d0780c040180701c1e0301004161d8070341f2d01808020b8000381a3901808021c7
  | 8, 0, 11 => 0x703c0602008fc161d81e8381a0f0180892018070361603010046e0b8070341e55018047e0b8000381e03008fc640b707035320f018047e0b8070341e0398008020b81e8381a0f0180802338978381a0f01808020b82d8381a0f01808020b8000381a02008c06e0b72f838ac0f01808020b8000381e0334008020b707034320f01808020b8000381e2701808020b7070341f0b018047e0b8
  | 8, 0, 12 => 0x71581a0f12808020b8070341f1301808020b8070340e0f01004600b8398381e0301004161d8074c81a0f01808020b80703c0602008c92a0b8070341e03008fc16088070341e03010046a0b8070341e0301005940b80683c0602008cc16c9807034aa03010046e0b8070341e03014c4020b8000380602008dc640b7070353203010046e0b8070d81a0f01808020b8000f41c0f01808021d7
  | 8, 0, 13 => 0x670381a0f47808020b8070341e03011ec020b807034140f01808020b80701c1e0301004640b8070341e03008fe320b800038ac5501808020b707036660f01808020b81e8381a0f1100c04018250381a0f01004600b86c0381a0f01808020b8070340602008dc16088070e41e0301004161d8070362403010046e0b8070341e0301005840b82f8381a0f0180802058070341e0301004ee0b8
  | 8, 0, 14 => 0x1e8381a0f01809d8018070341e0301005ea0b81e8381a0f8580c04018178341e0301004660b807034060200b406e0b80683c060241004660b8070341e030100417358250381a4d01808020b8072a01e0301004161d8000f41c0d0780802307070341e02008fc600b8070341e030100417348000381a440190c020b72f8381a0601808020b81e838d60d0780c04018250381e0301004640b8
  | 8, 0, 15 => 0x70341f3701808020b8071581a03010046e0b807034720f01004600b8001387a0e0683c06027000381a0f01930020b707035960f01808020b81e8381a0f2a80c04018070352c0f01808020b8000f41c0f0180802327070341e6a01808020b81e8381a990780c040180703c0602008fc640b8768f41c0d0780c04018001281a0f01924020b7071581a0f018047e0b8070341e03014d8020b8
  | 8, 1, 0 => 0x98381a0f018047e0b8072a01a0f01004600b8070340602008dc161c807036720f01808020b8000340602008dc660b7070e41e0301004640b81e8381a0f01808020880703406ab010046e0b8070341e03008fc161c80703c0602008c8a40b8000341e03008fc660b7073f41a0f01808020b8070351e1601808020b80703e700301004161d806c1c1e0301004660b8070341e03558047e0b8
  | 8, 1, 1 => 0x70341ecd01808020b8070341e03008fc6e0b80703c0602008c8161d8074f01a0f01808020b8072a01e0301004640b80004c1a2201808020b707036760f01808020b8098381a03010046e0b88c0f41c0d0780c04018670381e0301004161d81e8381a0f6980c04018748381a0f01808020b8070340602218046e0b8070341e02008c0161d807035ce0f01808020b8074e81a0f01808020b8
  | 8, 1, 2 => 0x70348803010046e0b87e0381a0f01808020b82f8381a0f01930020b81e838ac0d0780c0401807035320f47808020b8070341e039f008020b807034880f018047e0b8070340602008dc165d8250341e0301004660b8070340602008dc16cf80703c060224804161d8074f41a0f01808020b8070341e0301005e20b80703c0602008cc161d80681c1e0301004660b800038140f01808020b7
  | 8, 1, 3 => 0x178381a0f0180802088070341e02008c0640b80703c440301004161d8074501a0f018047e0b80703c0602008c8164281e8381a0f01808021c8070341e4d01808020b8000f41a0f018080233707036800f01808020b80683c0602008fc660b8070341e030100416c98178341e0301004160881e8381a0f01aac040180703c06020082c3ae08848f41c0d0780c040189f8381a0f01808020b8
  | 8, 1, 4 => 0x703c0602008c8660b8070341e030129c020b8070341e0301006880b8000381e02008c0161d7070341e0329808020b80750c1a0f01808020b8071ac1e0301004161d8068e41e0301004660b8070341e0224804600b8074501a03010046e0b807036840f01808020b8070341e02008c0660b81e84c1c0d0780c04018670381e0301004640b8070341e0301004174181e8381a0f0180886018
  | 8, 1, 5 => 0x1e8381a440780c04018070341e0301004d80b80683c0602008cc161d8000381a0901808020b7070341f4601808020b8071681a0f01808020b8540341e0301004660b80703caa0301004161d8070341e030100416df8072641e0301004161d83f0381e0301004640b81e8381a0f01808025d80703c060224804640b80683e8a0301004660b80703e160301004161d81e8381a0f0180802378
  | 8, 1, 6 => 0x71ac1e0301004640b8075281a0f01808020b81e83a280d0780c040183c0341e0301004660b80703c440301004640b8070341f4901808020b8068e41e1e01808020b8075201a0f01808020b8071ac1a0f01004600b8070360e0f01808020b80703c06020082c101d86a0f41c0d0780c0401807035600f01808020b8000381a0f018e0020b7070341f4701808020b8070341e2201004600b8
  | 8, 1, 7 => 0x278381a0f01808020b80683c0602008c8660b80703c069f01004161d80703caa0301004640b8072641e0301004640b8670341e0301004660b8075301a0f01808020b80703e160301004640b8072e41a0f01808020b8070340602008dc6a0b8070341e0301004b00b8070341e03010052a0b8070341e5501004600b8070341e03a5808020b8000381e02008c0640b7070d81a03010046e0b8
  | 8, 1, 8 => 0x3c0602008cc161d700038b40f01808020b70703c0602008c816088070401a0f01808020b80703c060200c28640b80703c06ab01004161d80683c060224804660b8098381a0f01914020b8070341e03008fc17348a68381a0f01808020b80683c0602008ce0c0b80703c06020082c3ad58071581e0301004161d8071ac1a0f01808021d8070341e02008c016088090381e0301004161d8
  | 8, 1, 9 => 0x683c440301004660b8070341e0301004101d8070369e0f01808020b8073181a0f01808020b8070e41e2701808020b82f8381a03010046e0b80683c06de01004660b8098381e0301004161d8070341e0301005120b80683c060200b14660b80703c060221804161d82f8381a0f018047e0b8070369c0f01808020b807035580f01808020b80703c06020082c3a1c8070341e030100416c38
  | 8, 1, 10 => 0x7034720f28008020b8071581e0301004640b8070341eab01004600b8358341e0301004660b8a88381a0f01808020b80703c06020082c3a5d8000bc1a0f0180802087070341e8f018047e0b80683c0602008cdba0b80703c0602008dc161d817838140f01808020b8070341e030100417508070341e3401808020b8000381a0f01988040b7071581a0f01004600b8398381a0f01808020b8
  | 8, 1, 11 => 0x98381a0f01004600b8070348c0f01808020b80013c1c0f01808020b70003c0602008c8660b706a641e0301004660b80703c06ab01004640b8070341e0221804600b80683e160301004660b8071101e0301004161d8070340602008dd5c0b8000381a0f35008020b7a90381a0f01808020b8070341f4501808020b8070341e02008c0161c8070351e03010046e0b8000341e02008c0660b7
  | 8, 1, 12 => 0x70341e0301004175481e97c1c0d0780c04018178381a0f1e008020b8098381e0301004640b8070341e030100416d281e8381a03010046e0b8070341e1601808020b80703c060221804640b8070341e0601808020b8000381a0f019b8020b707034720f01808021c81e8381a0f018047e0b80703c0602008c8161c8070341e03010041753800038d60f01808021d70683caa0301004660b8
  | 8, 1, 13 => 0x381e0301004101d7070341e0301004164280703c0602008c8165d807034880f01004600b80703c0602008dc640b807036ac0f01808020b87e0381a03010046e0b82f8381a0f2e008020b8070341f3801808020b8070341e02008c0165d8071e01a0f01808020b80683c0602008cc16088072a01a0f4780c020b8075541a0f01808020b8070341e02008c06e0b8074501e0301004161d8
  | 8, 1, 14 => 0x70641e0301004161d8070341e03010060c0b8071581e5501808020b8075601a0f01808020b8070341e03008fe880b8178381a0f018e0020b80683c44030100416088ab8381a0f01808020b80703c06ab0118c020b8000381a0f01914020b7178381a0901808020b8071101e0301004640b8070341e0355804165d8070341e0301006460b8001cc1c0f01808020b71e8381a0f4780c04018
  | 8, 1, 15 => 0x70341e0357808020b80683c0602008cc161c8178381a03010046e0b8070340602410046e0b8ad0381a0f01808020b80683c06ab01004660b8074501e0301004640b83f0381a0f01808020b8178381a0f018047e0b807034880f0190c020b8070c41e2201808020b8070341f5901808020b82f8380e0f01808020b82b0341e0301004660b8
  | 9, 0, 0 => 0x70341e0301004165d8070341e03010046e0b8098381a0f01808020b8070341e030110c020b8070341e0301004161c8000341e0301004660b7070341e0355808020b8071581a0f01808020b8070341e030100416088070341e5501808020b8000381e0301004640b707035320f01808020b8070341f0b01808020b8000381a0f01004600b7071ac1a0f01808020b8070341e2201808020b8
  | 9, 0, 1 => 0x70341e0301004161d8072a01a0f01808020b807034720f01808020b8000f41c0d0780c04017070341e03010047e0b8250381a0f01808020b8070340e0f01808020b8000381a03010046e0b7000381a0f018047e0b7178381a0f01808020b8070341e0301208020b81e8381a0f01808020b8070341e8f01808020b82f8381a0f01808020b8074501a0f01808020b807034880f01808020b8
  | 9, 0, 2 => 0x381e0301004161d7070341e0301124020b8070341e0301004660b8070341e0301004640b8670381a0f01808020b8
  | 10, 0, 0 => 0x381a0f01808020b7
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xfc00000000003ffff000000000038e0700000000f8003e001fff000ffffff0000000000000000000003fe07fc000000f8003e000000000007800ff03f801fe007f07f83cf00000f3c3cf1c078781e3de1ecb3000000cccf36f9999e66ce666babffff03fff000000000000000000
  | 0, 1 => 0xe381c0fffc003e000f8007ffc0fffff800000000ffffffffe000000fc01ff0000003ffff00007ffff0071f80fc3c0e30078401c3e1e373ffffffffffffc000000000000003f007fc000000ffffc0000000000e381c0fffc003e000f8000000003fff800000000000000000000000
  | 0, 2 => 0xfc01ff00000000000ffff80000fc000003ffc000000000001ffe03f000000cccf36f9f9fe7efe666bab8e00fc000ffff8003e000000fc0ffffc0fffc003fffffffffffc0fffffffc000000ffffffffe000000ff81c0fffc003e000f8007ffc0fffe0000000000fffffe000000000
  | 0, 3 => 0xe381c00000003e000f8000000003fff800000000f8003e000000000fc01ff00000000000000000000038e0703fff0000000000000000000001fffffffffffffffff8000003ffff00000000ffffffffe000000ff81fffffc003e000f8007ffc0fc71f8fc000ffff8003e001fff03f
  | 0, 4 => 0xfc01ff0000003e00000007ffc0038e0703fff00007ffc1ffe000fc0000000ff000001fe000007f83cf00000f3c3cf1cf8787e1c21e134cfc0000fffffffffff000000000ff8e0000000000f8003e00000000003fe3c0f0c38c1e1ef870f87b2300ffffc00000000003ffffffffc0
  | 0, 5 => 0xfffffffffffffffffffff80000000ff803ffffffffffc0001ffffc01c7fc0fffc0001fff07fffffc0ff81ff00000ffff80001ffffff000fffe000000000000000007fffffc000003333cdb0000000000000001f803ffffc0001ffff8000003ffc00070c3c30e3078781e3c1e134c
  | 0, 6 => 0x1c7e3f0003ffc1fff07ff8003f03f1fffc000fffffffc1fffffffc01c003f00000001fff00000003f0001e003fc0fe007ff81ffdfe0f3c0001ffffffffc000000007fffffc0ff803ffffff00003fffe00003fff81ff0000003fffff8007ffff03fe1ffc03f01ff807fe03e01f0c3
  | 0, 7 => 0xffffc30f0c38fe1e1f8708784d33ffff0c000000f8787e1c21e13400000000000003ffffffffffffffc01e003fc0fe007f801fc0000000000000fffffffffffffffffffffc01f803ffffff000001ffe00003ffffffffffffffe000f8007ffc0fc0000f3c3cf1c078781e3c000000
  | 0, 8 => 0xffffffffffffc0000000000000ff8e00f3c3cf1cff87bfe3de1ecb3000000f0f00001e1e078f78780cf8e07f3ffff1cff87bfe3dfffcbf000000f0f00000000000078780cc0ff803ffffff00000000000000000003cf0f3c701e1e078f7fffffc000003fc0000000000001fe003c
  | 0, 9 => 0xfc01ff0000003ffffffffffffffc000003333cdbfffffffffffffffe38000f0f0003e000f80078780cc0000f0000000078781e3de1ec80fc01ff0000003fffffffffffff03fff8f3c3cf1cfffffffffe1ecb300000000000001e1e078f0000000000003f3fcdb000000000000000
  | 0, 10 => 0xfc01ff0000000000000007ffff03fe07fffff000fffffe001ffffffe001c00000003e00000007ffc003ffffffffffffffffc000000000003fe3cffffffc1e1efffff87b2fc000003c3cf1c000001e3c000033ff87ff00fc07fe01ff80f800000001e003fc0fe0000000001fe003c
  | 0, 11 => 0xffffff0000003fffffffffffff03fff800000000fffffe00000000000003cf0f3c7000000000000000001e00000000007f801fc1fe0f000001fffffffffffffffffffffffff007fc000000ffffc1e3dffffc0ffffffff03f800000000000000007ff8ffffffff07ffffffe000fff
  | 0, 12 => 0xfc01ff0000003ffe000007fffc03fffffffffffff80000001fff0000001ff00000001fe000007ffff03fe1ffc03f01ff8007e00201f0c3fc01ff00000001e1e0000787b200000003f3fcdbe666799b3f9fafbfc01ff0000003e00000000000000000003333cdbfffffffff999aea
  | 0, 13 => 0xffffff0300c906666199301814100000f3c3cf1c000000001e1e033ff81ff0000003ffff00007ffff0000000000000007ffc1ffe000fc0fffffffffffffffff00007ffff0001e003ffcfe007f801fc1ffef3f1c7e3fffffffc1fff07ff8003ffff007fc00000007f800001fe0f00
  | 0, 14 => 0x1ff0000000000000007ffff00000003333cdbe7fff9fff999fea00003c00000001e1e078f0000003f007fc00000007ffc0000000fc003fe00ffffffffffffffffffffff8e0703fffffff8003e001fff03fff87ff0000003e01ff80f807c303fe1ffc00301ff807fe03e0010c0
  | 0, 15 => 0xfc01ff00000001ffe00007ffbe03fff803ffffffffffffffe00003f03fe0000000000000ffff80000000000ffc3cfff078781e3de1eff3ffffffffffffc1e1e0000787b203fe07fc000000000000000000000e3fe00fffffffe000ffff80000fff007ffffffffffffc0001ffffff
  | 1, 0 => 0xcccf36f9f9fe7effe7fbef8e0003ffc000f8003e001ffe03f03fe00fffffffe1e1ffff8784dfff007fc000000ffffc0001fe0f00e381c0ff00003e000f8007ffc0f00000f0000000078780001e1ec8003fe000f0c38c0000f8708000030000003333cdbfe667f9b3fffaff
  | 1, 1 => 0x783cfff3ff01ffe07ff7ffbefff007fc000000078780000000000000000cccf36fffffe66cfffffa801e00000000007f801fc0000000fc01ff0000003ffff0000787b20000000000000007f800001fe0f001c7fffffffffc1fff07ffffffffc01e0f0000ffc07ff81ffc000f80
  | 1, 2 => 0x3cf0f3c701fff07fff87bfcf8fff03fffffff8003fffffff03f038000fffc0000000f80000000fffff800000000ff87bfe3c000000fc01ff0000003ffff078f7ffffcffe07fc000000ffffffe3dffffc0fc01ff0000003fffff8007fffffc000000000000f8787e1c21e134c
  | 1, 3 => 0xfc01fff0f3c701e1e078f787b2cffe07fc03f000f807fe00001f0c3ff87ff00fc07fe000f800007c00c0ff803ffffff00003e00000003f000000cccf36f9999ffffe666bfc000000000000000000001ffffffe3f9c0fffff83ffe0fff07fffcfff007fc000000ffffc0001fff000
  | 1, 4 => 0xffffffffffffc0000000078780cfffff0c3c30e3f8003e0001e100ce381c0fffc000000000007ff80fffffffcccc324181806040666515e38000f0f0003e000f8000000003ffff00000000ffffffffffff000e380000000003e000f800787800071f8fc000fff07ffc1fffffffff
  | 1, 5 => 0x1c7e3ff0f3ffc1fff07fff87bfcc0000f0000f1c078781e3c000c801c7e3c0003c701fff07ff8003200000000000000ffffc0001ffffc0ffffffffffffc1e1e078f787b2cff007fc000000078781e3c000000fffffffffffffe000f8000000003f007ffc3cf1cffffc1e3dfffff3
  | 1, 6 => 0xe001c0fff0003e00000007ffc0fff007fc000000fffffe03fffffc3fc01ff0000003ffff07fffffff0001e003fc0fe007ffc1ffffe0ffc007e00ff03ffc1fe007ffff83cf071f8fc000ffffffffffffffffff03fe00ffffffc0000f87080000fffff800000000ffffc0000000000
  | 1, 7 => 0xffffc00f0c003e1e1f87087840307007fc00000007ffc0001ffffc003fe00ffffffc1e1effff80000fc0ff803ffffff00003ffffffffff007800ffffffc1fe007f07f83cfff007fc000000ffffc0001ffffff0000000000003ffffffff8000003f007fc000000fffffe1c3ffffcc
  | 1, 8 => 0x3c00000001ffe00007ffbe03fffffc000000ffffc0001ffffc0ffffffffffffc000000007fffffc71fffc3c3fff07ffc1ffe1e1fccfffe00ff03f8000000000000000071f80c0000e30078401c2000340e381c0fffc003e000f80078780cc0007ffffffff000000001fff03f
  | 1, 9 => 0x1c7e3f0003ffc000000000000003fff803fc0fe0ffffffffffe0f3c00780000000001ffe07ff0000000000003f3ffdfe66679fbf999afbe380000000003fe1eff8f000000001f800000fff000001ffe0000000001ffffffffc0000000000000000ff803ffffff000001fc000003c
  | 1, 10 => 0xe381c0fffc003e000f8007fffffff007fc000000000000001e1e000e001c000000000000000000000038e0703fff000fffffffffffffff0000000000003e000f8007ffc0fffff8f3c3cf1c000000000000000fffe000000003ffffffff8003f03ffffffffffff07ffc1ffe000fc0
  | 1, 11 => 0xfc000000000000000000000000000007ffffffff078781e3dffffff00003cf0f3c7000000000787b2cffff800000000fff83ffc0000000000000fffffff9999e66ce666bfffff80000000007ff81ffc000000000000cccf36ff9f9fe7ce7e6fbbffff03fff000ffffffffe000000
  | 1, 12 => 0xffffc0fffc003e000f8007ffc0ff8e0703fff000f8003e001fff0001c7e3f00000001fff07ff8003f03fffffffff00000000000000000000003cffffffc1e1e078f787b2fff007fc000000ff8780001fffc80007800ff03f801fe007f07fffffc0000f0000000000000000000000
  | 1, 13 => 0x1c30f0c38c000000000784d338e0703c3c000f8003e001fff03300003cf0f3c73ffffffffffffffc000000000000078781e3de1ecb3000000cccf36f9999e66cffffffff007fc000000000000000000000fffe00f0f0003fffffffff8780cfffff0c3c30e3f8787e1c2000000
  | 1, 14 => 0x1c7e3f0003ffc1fff07ff800000001e003fc0fe007ff81ffdffefbf03ffffffffffc0000ffffffffffc0ff803fffffff807ffffe01f0ff00000000000000000ffff80000fc000003333cdbfe67ff9bf99faeb00003f0003ffc000000000003f000ff803ffffff07ffffffe000fff
  | 1, 15 => 0xffffff000ffffffffffff8007f038e0703fff000f8003e001fe003cfc00000000003ffff078f0000003fff8fc000fffffffffffe000fc01c7e0000000001fff07ff80000000ff803ffffff000001e3c000033fffffff0f3c700000000000000000ff803ffffff00003fffe000000
  | 2, 0 => 0xe381fffffffffe000f8007fffffc000703fff000000000001fff03f000000ffff36f9999e66cfffebfc0007ffffffff07ffc1fffffffffff87c3fffc00fe001f800fffc1fc000000000000fffffffffffffc0007800fff3ff01fe007ff7f83cff8e070ffff0e3f8003e001fff37f
  | 2, 1 => 0xff81ffffffc73ffffff8f7fffffc01e0f3ffcffc07f801fc1fe0f3cffffffffffffc1e1e078f00000038fe7f3fffffcffffbfffdffffbfffffffffffffc1fe007f07f83cf3ffffffffffff00003fffe00003ffffe000000003ffffffffffffffc000003ffffff00000000000003f
  | 2, 2 => 0xfffe3cf0f3c701e1e078f787b2cc7018fc00001f0007c003e0000c0e381c0fffc003fe1eff8f7ffc0fff1e7fffc0fe0ffffc1fc1fffffc03fe00ffffffc1fe0ffffff83cfc71f8fffc0fff07ffc1ffffe0ffce381fcffffc700000000000000000007fc03f01f00000000001f0c3
  | 2, 3 => 0x3860000fc07c0000f80f800000c000000000000f807fe03e01f0c300783cff03f801ffe07f07ffbef3fff8f3c3cf1cffffffffe000000e001fcf0f3c73fe1e078f7fff2cff000f3c3cf1cffffc1e3de1ecb3fffe000000003e1e1f870800000001e003fc0fe0fffffffffffffff
  | 2, 4 => 0xe079c0ff03f83ffe007f07fffcf3fff803fc0fe007f801fc1fe0f3cfffffcffffc73ffffffffffff2ffffff03ffffe0fffffffffffff3ffc01c30000003e1e100000784d03f00700000000ffffc0001fff000fc01fff0f3c700000000000000038fe003fc0fe0fff83ffc1fe0f3c
  | 2, 5 => 0xfffffff0f3c73fffffffffffffcffe1f0c003003f8007e002001040e001c0ff00003e00000007ffc0f3f000f0000000ffffc0001e1ec80fffffffffffffffffffffff83cf3ffffffffffffffffffffffff03fe000000000003e00000000000003f007ffc3cf1cffffc0001ffffc0
  | 2, 6 => 0xffffffffffffc1ffe07ff7ffbefffff800000000078781e3c000000ff81fffffc000000000000000003ffff0c3c30e3000000000000000e3f8000000003ffe0fff00000003f1e7ffffcffcffffc1ffdffffffe381c0fffc0000000000078780cffff80000000007f801fc0000000
  | 2, 7 => 0xfffffffffc003fffffffffffffff8e07f3ffff1c078781e3de1ecb3ff81fffffc003ffff00007ffff03f1e000000000ffffc1fc0000000e001c00000003ffe000007fffc03ffffffffffffffffc1e3dfffff3e381fcffffc73e000f8007ffc0fff1e7fffc0fe007f801fc1fe0f3c
  | 2, 8 => 0xe3f9c0fffff801fe007f07f83cf38e0003fc0000f8003e001fe003c0079ffffffffc1fe007f07ffffff8e07003c3000f8003e0001e100cfff9fffffff83fffffff07ffffff8e07f3fff000ff87be001fffcbfe3f9c0fffff80000000000000003ffffffffffffff87bfe3dfffcbf
  | 2, 9 => 0xfc00000000003ffff00007f83c03fffffffffffffff83ffc1ffff3fffffffffffffffffffffffffff03f007ffc3c000ffffc0001fffff3e381c0fffc000000000007f800f3ffffffffffffffffc1fc1fffffce381c0fffc003e00000007ffc003fe0703fff000fffffe001fff03f
  | 2, 10 => 0xffffffff03f83ffffffffffffff38007f0000000ff8780001fffc80fc7800ff03f83ffff07f07f83cf3f1e7fffc0fe0000000000000000e380000000000000000000000003fff8f0000000fffffffffe1ec80fffe3cfff3ff3fffffffffffbefc01e0f3ffcffc000000000000000
  | 2, 11 => 0x3fffffffffffffffffffffe1ecb3e001c0f0f0003e00000007ffc0cffffffffffffffffffe001ffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc40200000003ffff00002aa80038e8743fff000faaabead5fff03fffffffffffffe1555854ad557f03ff87fffff569fffffead5ffffff92790aff03f815fe057f07f83cf12452f3c3cf1c2f878be3de1ecb3248a45cccf36f9999e66ce666babffffc3fffa9685556152b555000
  | 0, 1 => 0xe3a1d0fffc003eaaafab57ffc0fffff882aaaa96ffffffffeaaa03ffc41ff55555a7ffff00007ffff01552a4fc3c0e32ad2cab17e1e373ffffffffffffe1555854ad557f03f107fd555569ffffc0001ffffc0e3a1d0fffc003eaaafab57ffc0fffff882aaaa9685556152a000000
  | 0, 2 => 0xfc41ff55555a615557ab55557fff0c8643ffc0007aaa9ead5ffe03f6d9e65ecefb7fbf9fefefee6ebef8e803eaaa569faaabead4aaaffffffff0fffea5bfffffffffffc0fffffffffffffffffffffffffffffffe1f0fffc003fffffab57ffc0ffff8082aaa000fffffead4aaa03f
  | 0, 3 => 0xe3a1d0fffc003eaaafab57ffc0fffff882aaaa96ffffffffeaaa03ffc41ff55555a6155500005557f038e8743fff0008000200015550000001df55555a5eaaa7ab57ffffffffffc3fffa96ffffffffffff03fffe1fffffd5a7fffffab57fffffc7178bc000fff7fffdfffeaaafff
  | 0, 4 => 0xfc41ff55555a7ffff00007ffff038e8743fff00080002000155500092610aff015815fe052b07f83cf12452f3c3cf1c552d154e94b4c8cfc40200000003ffff00002aa80038e8002aaa000faaabead4aaa03f4aaabc5a59628be1ed070f87b2300eff7fffffff00003ffff555fff
  | 0, 5 => 0xfffffffffffffffffffffffffffc0ef802aaaa967aaaa152aaaa0001c5ff05556a581555054ad554003807f41555a96faaa8152bfff000fffe20aaaaa5a1555854a8000001b67997b3bedf85456152b111ac01fe02faaa95a41555fab50003ffd24558e969a752f878be3cb4b373
  | 0, 6 => 0x1c5e2f0003ffc1555054a8003f03f17ffd555fffffffc152bffffc01c402f00015a4155500000003f036df4abfe8ff47fff9fffdfeaf3f0001df55555a4000000005557f000ef802aaaa9600003fffe00003fffe1fffffd5a7fffffab57fffffdb61bd403f01fa807ea03e01f0c3
  | 0, 7 => 0xb6eb430f0c38f41e1d0708784d32dbad0c3c30e3d078741c21e134c0000000000001eaaa7ab52aa80fe49e42bfc0fe057f815fc1fe0f3c0000000000001eaaa7ab52aa80fc007800000a9600000152a000000fffffffffffffffffffffffffffd2452f3c3cf1c2f878be3de1ecb3
  | 0, 8 => 0xffffffffffffe1555854ad557f03aed2f3ebef1cffafbfefdebecbf4914b0f0f2850be1e2f8f78780cfaed7f3ffff1cffafbfefdfffcbf410090f0f0000aa0a2a8578780cc0ef802aaaa9600002152a0000004914bcf0f3c70be1e2f8f787b2ce49842bfc056057f814ac1fe0f3c
  | 0, 9 => 0xfc41ff55555a7ffff7ab57fffffc922917333cdbfeeeffbf7bbbaffe3a090faf8003eaaafab57af80fd2452f3c3cf1c2f878be3de1ecb3fc41ff55555a7ffff7ab57fffffffffaf3ebef9efffffffffebecbf491420a0a2850be1e2f8f28280cd962b57f3fcdb844461123515ac0
  | 0, 10 => 0xfc41ff55555a6155500005557f03ff87fffff569fffffead5ffffffe001d05554003eaaa00007ffc003ffffffffffffffffe152bffffc04bbebcfafbe78be1efffff87b2fc045002828a1400000be3c0000336d86f500fc07ea01fa80f807c30e49e42bfc0fe057f815fc1fe0f3c
  | 0, 11 => 0xfffffffffffffffffffffffffffffff882aaaa96ffffffffeaaa03f4914bcf0f3c701414050a505320249e42bfc0fe057f815fc1fe0f3c0001df55555a5eaaa7ab57fffffff557ffd7df7dffffcbe3dfffff3ffffffffffffe1555854ad557f007ff8beaaafff05557fffe000fff
  | 0, 12 => 0xfc41ff55555a7ffff00007ffff03ffffffffffffffffe152bffffc09041df55555a55fe000007fd7f00920b5401700b8000600020150c0fc41ff55555a6bf5f00007d7ff01962b57f3fcdbeee6fbbb7f9fafbfc41ff55555a7ffff00007ffff00922917333cdbfeeeffbf7bbbaff
  | 0, 13 => 0x9a752a0300c904464111201814112452f3c3cf1c2f878be3de1ecb3ffe1fffffd5a7ffff80007ffff00000000000000000000000000000fffffffffffffffff854afffff034de66bffcfe07ffa9ffd5ffef3f1c5e2f0003ffc1555054a8003f03f107fd555569d7fd40001ff5fc0
  | 0, 14 => 0x1df55555a4000000005557f00922917333cdbe666799b3999aea4914bcf0f3c70be1e2f8f787b2cff107fd555569855540001555fc003be00aaaaa59eaaaffffaaa80ff8e8743fff000faaabead5fff03f6d86f500fc07ea01fa80f807c30cb2199400301f80056002a0010c0
  | 0, 15 => 0xfc41ff55555a7ffff00007ffff03fff882aaaa96ffffffffeaaa03f03be00aaaaa580000ffff80000fd2452ffc3cf7d2f878be3de1eff3ffffffffffffebf5f854afd7ff03ff87fffff569855560001555fc0e3be00aaaaa5beaaaffffaaa80fff107fd555569ffffc0001ffffc0
  | 1, 0 => 0x248a45cccf36fbb9beeedee6ebef8e8643ffe000faaabead5ffe03f03be00aaaaa5940a0ffff82800fff107fd555569ffffc0001ffffc0e3a1d0fffc003eaaafab57ffc0fd2002f14145082f8780001e1ec8002aa000a082080000d0708000030922917333cdbfeeeffbf7bbbaff
  | 1, 1 => 0xdb7dbefff3ff1fffe7fff7ffbefff107fd555569afd7c0001f5ffc0248a45cccf36ffbbbe66ceeeebaa49e42bfc0fe057f815fc1fe0f3cfc41ff55555a7ffff00007ffff0249842bfc056057f814ac1fe0f3c1c5fff5557ffc1555054ad557f006170b8000ffc055501528000f80
  | 1, 2 => 0x4914bcf0f3c70be1e2f8f787b2cf8eff43fffa96faaabfffffff03f03a000aaa80000000fab500000fffff882aaaa96ffffffffeaaa03ffc41ff55555a7ffff2a857ffffcfffd7ffffff7dffffffefdfffffffc41ff55555a7ffff7ab57fffffc0000000000005028140c00a000c
  | 1, 3 => 0xfd55fff5f7df6bf5f2f8f7d7ffcdb603d403f009a807ea01401f0c36d86f500fc07ea01fa80f807c30c0ef802aaaa9600003fffe00003f248a45cccf36f9999fefde666bfc000000000000000000000000000f3f9dafffff83ffeafff57fffcfff107fd555569ffffc0001ffffc0
  | 1, 4 => 0xffffffffffffebf5fafcffd7ffcedbad0c3c30e3d078741c21e134ce3a1d0fffc003eaaafab57ffc0fe4986684c4120101804040464504e3a090faf8003eaaafab57af80ffffffc3fffa96ffffffffffff03fe3a090faf8003eaaafab57af80fc7178bc000fff05554152a000fc0
  | 1, 5 => 0x5d5ebff0f3ffcbf5f2fcff87bfcc2050b0000f1c050501428000c801c5e2c0003e781555054a80032000000000000007aaa80000aaa000ffffffffffffebf5fafcffd7ffcff557ffd7df7dafd7cbe3df5fff3fffffffffffffffffffffffffffff557ffd7df7dffffcbe3dfffff3
  | 1, 6 => 0xe321d0fff4003eaaa7ab57ffc0fff107fd555569ffffca015ffffc3fc41ff55555a7ffff00007ffff0249e42bfc0fe057f815fc1fe0f3c927f0aff03fd95fe057faff83cf07178bc000fff7fffdfffeaaafff02aa000a082080000d0708000033fff882aaaa96ffffe152aaaa000
  | 1, 7 => 0xb6eb400f0c20b41e1d07087840307107fd555569055540001555fc04bbe20aaaaa58be1effffa8280fc0ef802aaaa9600003fffe00003f92790aff03f815fe057f07f83cf3f107fd555569ffffc0001ffffc00000000000001eaaa7ab52aa80fff107fd555569ffffd40c1ffffcc
  | 1, 8 => 0xd841be55515a1fffe00007ffbe03ffffffffffffffffe152bffffc0ffffffffffffe1555854ad557f00717dbc141fff05554152a141fc0ffff2affabfda1555854ad503c0051280c0000e3005040102000340e3a1d0fffc003eaaafab57ffc0fc00077d555569000000001555fc0
  | 1, 9 => 0x1c5e2f0003ffc1555054a8003f03fffcabfeaff6ffffffffffeaf3fdb7c20aaa2a51fffe7fff2aa80fc967917b3bedfe6667bfbf999afbebb420aaaa853febeffbf2aa80fc007800000a9600000152a0000000001df55555a4000000005557f000ef802aaaa96000035fea00003c
  | 1, 10 => 0xe3a1d0fffc003eaaafab57ffc0fff107fd555569afd7c0001f5ffc0e001d055540020000000055540038e8743fff000faaabead5fff03f0000000000001eaaa7ab52aa80fffffaf3ebef9e85556152b414c80fffe20aaaaa5bffffffffaaa80ffffffffffffff85556152b555fc0
  | 1, 11 => 0xfc402000000021555000000000012457ffd7df7d2f878be3df5fff300009c5051420000000005053203fff882aaaa96ffffffffeaaa03f248a45cccf36f9999e66ce666babfff882aaaa96ffffffffeaaa03f248a45cccf36fd9b9f67ce6e6bbbffffc3fffa96ffffffffffff03f
  | 1, 12 => 0xfffff0fffea5bfffffffffffc0ff8e8743fff000faaabead5fff03f1c5e2f0003ffc1555054a8003f03ffffffffffff85556152b555fc04914bcf0f3c70be1e2f8f787b2cff107fd555569ffffc0001ffffc092790aff03f815fe057f07f83cf12002f1414508050500001414c80
  | 1, 13 => 0x1430504184000000000504d038e8743fff000faaabead5fff03f4914bcf0f3c71febe7fbf7afb2fc0000000000002a828aa14a0a033248a45cccf36f9999e66ce666babf557ffd7df7d855541429555fc0fffeb0fafaa5bfffffffffaf80fedbad0c3c30e3d078741c21e134c
  | 1, 14 => 0x1c5e2f0003ffc1555054a8003f0249e42bfc0fe07ffa9ffd5feaf3f03bfdfffffffc0000ffffd557ffc0ef802aaaa962802bfffe00a03f000000000000000007ab500000fc922917333cdbee66fb9b799baeb00000f00015a4000000000003f000ef802aaaa9600003fffe00003f
  | 1, 15 => 0x3cde6f000fffe1555854a8007f038e8743fff000faaabead5fff03ffd5420a0a2853ffff2f8f2aa80cffff8beaaafffffffffffeaaafff1c5e200002a581555054a80000000ef802aaaa9600002bf3e000033ffffffffffffe1555854ad557f000ef802aaaa9600003fffe00003f
  | 2, 0 => 0xe3a1dffffd5a7eaaafab57fffffc000741555000000000001555000e7abd5ffff36ffbbbfefdfffebfc00077d555569000000001555fc0e7a3d1fffc00feaabfab5fffc1fc0000000000007aaa9ead4aaa03f937d0affa3fd15fe07fff7f83cff8e874ffff061faaabead5fff37f
  | 2, 1 => 0xfff5ffffffdf7ffffffbf7ffffff6df6fbffcffc57fd15fe9ff4fbcffffffffffffebf5fafcffd7ffcfeff7fbfffffcffffbfffdffffbffffffffffffff5ff5d7faffd7ff3ffffffffffff85557ffff555ffffffe20aaaaa5bffffffffaaa80fc000000000000000000000000000
  | 2, 2 => 0xfffebcfafbe7abf5fafcff87b2cc30189400001f00054002a0000c0ebb5f0fffe853febeffbf7ffc0fff9e7fffd5fe9ffffd5fc1fffffc93ff0affabfd95fe0ffffff83cfe79fcbffc0fff57fd55febfe0ffcebb5fcffffc721414850a55572000003540150090000000000150c0
  | 2, 3 => 0x1860000a80580000a80f800000c00000000000028028a01400a003da79beff53fa1fffe57f07ffbef3fffaf3ebef9efffffffffebecbfe915fcf5f7c73febe2f8f7fff2cff552f3c3cf1cffffcbe3debecb3b6ea000a0820b41e1d070828003249e42bfc0fe07ffa9ffd5feaf3f
  | 2, 4 => 0xf279daff57f83ffea57f07fffcf3fffcabfeaff6d7fd75febfe0f3cfffffcffffe7bffffffffffff2ffffffebfffff6fffffffffffff3fb44143050418741e100000784d03f107c1555000ffffc0001fff000fd55fff5f7df61555050a5557f03cfe42bfeafe0fffabffd5feaf3f
  | 2, 5 => 0xfffffffffffffffffffffffffffc920904003003800060002001040e221d0ff54003eaaa52b07ffc0f3f102f1414508ffffc0001ebec80fffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000003eaaa00002aa8003f557ffd7df7dffffc1429ffffc0
  | 2, 6 => 0xfffffffffffffffffffffffffffffff882aaaa96afd7ebf3ea0a033ffe1fffffd5a6155580005557f02dbad0c3c30e3805060102141340f3f800aaaaa03ffeafff52aa80fffdf7ffffdffdffffdfffdffffffe3a1d0fffc002aa0aaa857d7c0cffff882aaaa96d7fd75feaaa003c
  | 2, 7 => 0xffffffffffffffffffffffffffffaed7f3ffff1caf87abe3df5fcb3ffe1fffffd5a7ffff80007ffff03f9e082a80a80ffffd5fc0aaa03cf041da5555583ffea00007fffc03ffffffffffffffffebf3ffffff3ebb5fcffffc73febeffbf7fff2fff9e7fffd5fe9d7fd55fc1ff5ffc
  | 2, 8 => 0xf3f9dafffff835fe0d7f07fd7cf38e8403fea000faaabead5fea03f9279dfff57fa55fe057f07fd7ff28a85003c3000d028340c01e100cfff9fffffffa7fffffff57ffffffae87f3fff508ffafbead5fffcbff3f9dafffff82154085405557c03fffffffffffffffffffffffffff
  | 2, 9 => 0xfc412a5501583ffff00007fabc03ffffffffffffffffffffffffffffffffffffffffffffffffffffffff507ffd7d569ffffcaa15fffff3e3a1d0fffc0034aa0d2b07fd40f3fffffffffffffffff5febfffffce3a1d0fffc003eaaa80007ffc003ff87c3fff000fffffead5fff03f
  | 2, 10 => 0xffffffffffffffffffffffffffffa007f1555508ffaf80001fffc80fe792aff03f83ffff57f07fabcf3f9e7fffd5fe9855541501555fc0e3a000aaa8002000080000000003fffaf3ebef9efffffffffebecbfffffbefffbffbfffffffffffbeff6df6fbffcffc055501529554f80
  | 2, 11 => 0x3fffffffffffffffffffffffffffe101d0f5f4003eaaa2a857ffc0cffffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 110 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 110 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 347 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 347 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 347 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 347 then wireAt i else 0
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
  | 6 => 3
  | 7 => 347
  | 8 => 421
  | 9 => 22
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xae5895bd1296d8250f1a3905
  | 7, 0 => 0x23a126b0231f235d231151c221811b9d208cfc25201b7f3d2014f6c61ff036351fd811c61e4bb9171dd37b561caf01861cadccc41c58d3871c1b4f211bf5e1041bda5ac61abab8251931313f190d62d618780cfb18485866182bcf83180d010817bf34b4175808f0166030cc152e337514a27132146ac20b137d159a13525e14134569fd12373fbc12344f22120d0f3e11ed677b119b4df50cde70a10c7697f70c5e15e80c51f0e90b20270b0a91bd830a5779500a3ba75e09c7034909c483220975d7d208ff05a5076ca8b50752c67506702c4b064302cb05fab79005d5497305a4cc090508f76c04c274a204bc7839039fdf870285c8da00e3454100ddacaa
  | 7, 1 => 0x574f0173571ac8f056b38935560b054655e5f96d55cf12405442c4755422d80d53f4d42853877f1852ffcd5b529eb81251fa356a51d60f3150bff38b508cb8125020cc434ec40e8a4cdeec904cd089404be2eb4c4acb698b4937278048977e1747bc7a9a446036eb43dd4b3943c02be140bdba3d40b9507d3fa462ac3f61959f3d459d153c1464d73b8dcaae3a15bdcf3927368d3652973f35d2ac593582d567342ef2dd32607e9c30e893b330cc821c30be63353052beca2fce003c2e44bd4a2e30869a2e2d98992d3c4e342d3b36c72c680b9e2c0e6a0c2ba14e5f2acf5be02931c02928727a44283e128926cf67d3265d765725fbf885256d331d23f41423
  | 7, 2 => 0x83bdb7d78395fa12836a57f87ff077797f16c98d7f0d5c5f7e36f1407e0913087caee35a7c8e66227c35fc257c2c008d7b2246947a9af9cf79f6d08478af36c178975718768628ac7567283f74f1ac8e746f14e673a2ad45731dec597318b35072b66a12715faa2e70a9331f6feafa706e295eb96de78ef06c8448876c0ef7276af3971569745b9668c920746889e073679e92206770f1946501af0364e7d4c564e4a61b64cfb05663e67dd563e0daa362d1bbfe62ccf2c46101f15c5f57bf115ef28c9d5ee1b02f5e0501665dfd2e695dfc1d035ddd122b5dd1ec855d8b50955d8215b45d2738d75c19f3645aa9b1995a3f1ea55a25d20559fde2ca5821f3d6
  | 7, 3 => 0xb777c4cfb7599c14b739b4d9b601f5a4b5c72fceb398956eb2df2d80b2b73e45b17be717ae42d19aadc0bf04ada54cd5ac2c6002a9430d46a93de178a84c7657a7466edca6d67604a67bea5ba5b5c75aa5475634a46037bda3c6529da2d4b0bba28f9fb3a28ae4e9a279b444a17419bf9ef5815a9e94a6369ddb5bdd9d94ea5e9d693aad9d1992669ce760869c96a6b49c1267809bab27c59b02a3d699d39a8b993a6305991a769d979656a295b7921b949f996d9254013c91c827d0919a97cf9110daea90faa972901edd428deb1aab8d31ab898cb4192a8c5bedf68b02c9b08afb01f28a6c67b389a8159288d4e9c986e88a98868ac88b85b558cd83e6ada8
  | 7, 4 => 0xeab87239ea5f4cd6e95de944e8bdf12de8439837e804970ae716cb7ce6d02b6de5fdd998e5eb0704e5e8cc9de453c108e18e4544e11b01c6e0f8803fe0c9363adfc005fcdf108b66dd1950dedc9f5b07dc2f9540dc185a64db17a115db126aabd9c529f5d99c0a74d9541a87d8c02ba6d7b762f6d786c149d76134f7d74b9fccd72631afd723b091d5858dc8d4f9c91cd3984e2ad350b9d6d168923ccfb91ec9ce85770acd679067cd3d5fe9cb82671bc87414b8c861f688c57678aac3455f8dc2d78657c1ef4465c18604b2c1816788c1609695c1031900c0ad2d79c03691f8bebb03bdbda6d551bd816734bd67066db966b376b89a4bd5b7ae08a2b7a1f54d
  | 7, 5 => 0xffdf9f6aff68985bfd3b8b21fcef2995fc16a82bfc09642ef7aedcd5f766e720f72cb833f6be1b59f6819ca5f64e45d9f5feb24ef5aa601df53ae9b1f29d48ebf264f621f1710cb0f06e3af4eefdf988ee5ea42fec007132eba62559eb81f638eb7388ebeb5b6847ead661ac
  | 8, 0 => 0x1c4f9d401bfa5e071b7a5e6c1b23c1681afe2ed51aea0a4d18f6971718d249fc17beeb921795e897165c071915ecdf7b143b447a13a0aeff1398ef5013172ba7127e08431212504611f56dd811aa665d113370610fd78a7a0f3fa5900f3ad1d20f0eb80d0ebc67fb0e0815b50dd52f760dcb36fc0c773f860c0d30c80abeb7b10ab35a530a7b81a90a6e173a0a4627ff0a39349c0a332f510a2c1565089092cb0833f08107db97c8074f616d06f85203069910f8068a022605dedabf053879fc04d92638048b09aa0449746d030b9f2e02b2e7c002b1b26b02aad2c5029f3d0302364b0c01dbcf08019e540100ebb03300e34df100ddf2a30028e6e600274461
  | 8, 1 => 0x40fbaa51404f1c0b3ff68f7c3ef803273e95daab3d79f0be3d5b38783d4653de3d421e443cecc7523c82caf53bef7fd43b6203c23b26574a3ac240543a5d6d8d3a4adc8f391d2efe378e462f37839df3375cae6737599ab236b8da2f36703f89360b2631357b370535758c3a353ad8eb351f28e73517af4534f24128340a2dc333fa8a6f321af59831a908832efb36e42ee480802e5ad0f42c76797b2b7606152adb030f2a709c152a4383fa2a2e847a2a03bd0c29c14690298a64c92946da27292cd5a028f77bf62770017727335ae8264ef7d72629e4ba254a64ef24ebbc022406283b2337f35b22cbe4a522a83ace224ab5591f6c42e51f598dcd1dedaf2f
  | 8, 2 => 0x696c7d4d687be4eb686b79bd67c38335679d2e7c670c27f966ef4261668492776673a3f3658d4dec650d0185640b0b2163e0daa363ce40ab632cf89861ea5a3f611f4c9560e283725f0070025ec4e5225e1b5cf35d9313835c99a7b05b642e405abc8ed057a264895709eed657071c3856f6dacc5648323b561f193b55802c59547a381d53af9a6d5169f3c25146eedb4fb656414f47666b4f3dc68f4f23b3f54ddd2f934c976bcf4c197ce34beff0934b8bd0864b68370a4afeb5044982a83a493fdda948729a8747aa86504732c7a14719203d465f8381460f732745c4a49d455186bb4518904744bce07c449bf73f43007ac44273a13c4127055141063c87
  | 8, 3 => 0x8dbb17a38d8d8c8c8d6196138c564a1f8bd5dd3d8b44b64e8af104c38abc432d891d8b73890870db88d6de54887d9a7e878f7c00878bfb77863dcb3485096e75847d64f584515c6283f51b858245fc6c80bf2f298059a252800163fe7fd0a08c7f3218677e66cd0b7e22d36f7d7af2fe7cd1c3137c5139427b0410d47a73dcc57a72d59579eed83c79eac4a4796de2c779413ee277039448769239d87610422375a338447583527675001a6b74b531aa7433b9e77432ac4a74202eff73f2d57473c806ee723112c271d9b716716e180b6ff842d26fe334a96fbcfbd86efb5b9c6def1a866dc9ac696c3fb0cc6c2af9786c21c35c6be59fe46a9e9798698745fb
  | 8, 4 => 0xbda79e73bd29a123bc493651bbe65413bb57e24fbb314856ba84f501ba6412eaba5dd02cba193071b94a71c2b917cd8fb8d96746b87c35b6b7304f88b6b87180b5f3d32ab12b8a76b0ba412eb074c118afe6373aafb0dd90aec60e88ae13f666ade1302bac905a35ac0707d9ac03c689abd1ae2fab80dad7ab74272ca9dcb0daa854886da8249728a787170ba7325707a5131d6fa445f1fca443ceb6a390573ea2bcd0bba250b03a9f7083209f665d639e6b37349e57715f9d88b8ae9d7dd3be9c2db8489af4a6149a24df7598a02c33980b9786971576b3960e6f8095cf9faa95a5e4029575775e93ed392e93bc1949916cbbed90bdf752904481bd8ed83cbc
  | 8, 5 => 0xe90c618ae87f2d23e7b46f4be7484ecae646e807e5b9d19ce4f1973be48b24f7e2b31bb3e1daa23be052c65fdf6958f2de19c3cddd4e61d9dcdb46dbda3e4308d9ce1a0cd8a178c2d8a058a1d85ec19bd702bf77d6069045d5e16ecbd4029aa7d3803890d3261dd9d2ef3c3dd2cc32a8d12c9509d0a58c92d0a04b2ccfa4cb5dcf2bfc21cd8669b3cd75390ecd087d4bccf611f9ccaea0ebcb4cccc0cb0bf4d2cad798a1caada87dc9d63b18c88e04d1c7b2b977c78ef939c6baaf4ac6ac745fc6961c3bc5abd254c57678aac541960cc401c7bcc3c94e1ec35c2706c31a71ffc28895cfc23db30dc1c961a3c1a17268bf932072beaa9bedbe46a967be3cff8d
  | 8, 6 => 0xff4ee851fe02d276fdcbb131fd7c02acfc481500fb8c9ad2fb7f6cb6fa8ae9a3f9cf5244f7e6f7f4f6b1a46cf60d202bf5fca222f589f083f4ea3e47f4d53b27f4a87c20f45aea18f425906ef3481209f2d2750bf1c13b9ff16dda4df110d2ecf0cb414af0c94cbff0787967f02010b5ef56e089ed407379ed235708ec49cb77ec02065ceb937f53eb5d2db6e9ece1f0e955a311
  | 9, 0 => 0xfbb07c3fd292fa8ecbc2a3a1be137c31b2f317faac905a35a31aba40a11191f49222e7707b9511f56aa615616992b6f763e0daa35c4f4d0e5c19f364586cdc5d475dbbe83dd5d1c12eaf1240227957f715d5932113753dcd
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x35180254c03a86ca00600d446095300
  | 7, 0 => 0x80000038408000000000000038062000000000000800d805480000c42024000000000001001a80a100000060588000000000000004310d2000002486900000d815480000ca08240000000000010000000001000d435480000c222a40000000d4102000000308100000210408006a02440000000d4102001b2801000000000000400000142040000000000003280710000000000004000000c2040000000000
  | 7, 1 => 0x80000350408000001c20400000000000022a0510000000210408000002c20400304c0200001b00a90000180254800000000000000350d5200000048a9000018d0588000007024400000000e102000b240100000150488000000000004000580a20000000000000005920080000000000020035095200000280a9000018045480000030244000000816200003108a90000000028408008aa284000000016100
  | 7, 2 => 0x80000018408006a81c40000460952000032a071000001645480000031aa400006210d2000000000000800000000040000024204000000000100004091000019443480800c0212400000000000200328869000000e254800000000000200068d4200000b280100000d44508000000000002000000000100218869000000625480000000000000000000000000000b08100014054800006a1aa4000000000002
  | 7, 3 => 0x800d8154800006c12a4000026041200000000908100180434800000100c400006210d20000000000000000000000400000000040025095200000000000100188404800006ca104000000000001000000000080000350408004a824400006510d20000000000008000000000400001a8204006500e200001a8051000000202880000011a840000000000010031a0b1000000000000800000000020045514200
  | 7, 4 => 0x280a9000000000000400641924000000000000000000000100000000004006a22a40000304c02000000007081000d805480000000000020000000000000aa05100000000000000000000004000000e102000042a90000000350408000b014400004609520000000420810000e02880000001082040000000001001a80b1000000000000000000000000000000001001aa0910000002058800000101c400000180a200
  | 7, 5 => 0x3084a900000000484080084a10400000000000100000000008011825480000000000040000012102000000b08000012028800000000000200000841020001c8a900000d825480000000000020000812200000aa0b10000094254800000322a400001650020000300869000000e0588000000000004000000e102002008090000059400800000000000200650c12000021886900000060588000040900400006540a200
  | 7, 6 => 0x602880000000000020035006200001b02a900000d8254800004c0824000004915200000040310000188434800004a12a400003650820000000000010001604880000ca21a40000000161000021a0510000000048408000000000200000000020000486900000d402880000000000020000000002000000000000000000000000000000000008d42000032a841000018c45480000c682c4000000000001
  | 7, 7 => 0x2c0510000000000000000b02a4000026041200000000000080002048800000302c400000380620000102401000000000000400641924000000000001000006a0810000000000400c221a4000000000001000aa6a1000001643480000c022a400000000000200000000008000000000400c422a400000380a2000000000000800d4254800006a02c400000540a20000004071000009810480000000000020000815200
  | 7, 8 => 0xb0810000e048800006a21a40000000000000012a0510000059200800000302440000008952000022a8a10000000058408000b0144000063115200000000000080109420800000002c2000000084102002304a90000000028408000901440000000000000000005081000d4048800006ca004000000000000000000000100002048800000000c204001540e20000300869000000e0588000080202400000000a102
  | 7, 9 => 0x80000210408000b12a4000062115200000346a10000000000000006a2284000000000000000000000080006434800006a02a4000000000001001a80310000000000004006a814400000000000100000090810000000000400011aa400000000a10200000000008005504880000000000020000000000000000b0810019443480000c012a4000000006102001a86a9000019443480000c682c4000005812200
  | 7, 10 => 0x5840000010144000060095200000000000000000350408000702a4000003806200003188a90000000000004000b1aa40000000000020000c0a900000000000040000000002000000000100000000008000005840800001a82040000000002000000000100195048800008c9a8400004340e20000000000008018045480000000000000060109200
  | 8, 0 => 0x908000000038400000002c200000000e100000000108000000400400000010a20000000000010000000000800000000080000004200000005510000000070800000002840000000000040000000000000000000080000018400000000000400000c8100000006a880000003504000000004200000010110000000000008000003840000001a8204000010d1000000000000000000184000000218200000000a102
  | 8, 1 => 0xb0800000035040000000042000000000002000006088000000000000000002a200000000e10000000070810000000000400000000040000016102000000908100000350400000022a2000000006100000004a880000004504000000000002000000a1000000000000800004044000000000002000000000000000070800000000000400000000040000000000000000108000000058400000000000200000c8100
  | 8, 2 => 0x6a8800000003840000001802000000109100000008288000000000008000010020000000c9100000006a88000000048400000002a20000000d4100000004a0800000003840000000000000000000002000000908000000048400000002c2000000015100000000000080000028400000002420000000000000000003080000000000040000192200000000000200000010800000004840000000142000000000002
  | 8, 3 => 0x100000038400000000000400000000000000000001000000000000000000004000000000100000050800000000000400000000040000016100000004088000000350400000010220000000000020000080080000003504000000000002000001210000000000000000005040000002002000000012102000000b0810000002840000000000000000000000000000b0800000004840000000000040000016100
  | 8, 4 => 0x5080000000384000000000004000000e100000006408000000028408000001c20000000851000000000000000000384080000082200000005510000000030800000001840800001a8200000000610000000000008000004840000001aa200000000000100000000010000005040000000aa20000000c5100000000000100000000000000000000000000d410200000000010000042040000000000020000000000
  | 8, 5 => 0x508000000000000000000000400000c910000000000010000002840000000aa2000000006100000000000000000008400000002c2040000000002000000000000000350400000000420000000000010000007080000000000000000024200000010d100000000000080000000000000021820000000061000000007081000004344080000228200000000210000000000010000025440000001a8200000010d100
  | 8, 6 => 0x508000000038400000021220000000121020000042081000004144000000000002000000a102000004a8800000000000000001002000000000001000000308000000000008000021a200000010910000000000010000001840800001a82000000080100000000908000000000008000002a2000000094100000000908000000000008000001c200000001510000000840800000000000800001a82000000000002
  | 8, 7 => 0x8000000840000000000000000000000000000b08100000200400000002420000000c510000000628800000000000800001a82040000016100000008a88000000000004000021020000000000020000000000000000000000000000002000000a10200000070800000020440000000000000000012100000000b0800000001840800000822000000000002000000b08000000050400000000c2000000000002
  | 8, 8 => 0xb080000000084000000000004000001610000000000010000000000400000000040000000001000008a88000000300400000002420000000000020000000001000000000080000000002000001210200000000008000002840800000000040000012100000000b0810000001840800001a82000000000000000000000080000028400000000000200000d4102000000508000000008400000002c2000000000001
  | 8, 9 => 0x80880000000284080000000004000000610000000000008000043040000001a82040000000002000000108000000154400000000c204000010d10000000000010000000000400000000040000000002000000308000000000008000002c204000000000100000050800000002840000000000000000000002000006a080000000184000000004200000000a1000000001080000003504000000000002000000e102
  | 8, 10 => 0x508000000254400000002c2000000002100000000000000000000008000000420000001141000000000000000000584000000000002000001210200000000008000000000800001a82040000041100000000000000000058400000002c200000000210000000070800000000000800001822000000041100000000000100000000004000002c200000000e100000000000080000000000000000c200000000a100
  | 8, 11 => 0x508000000000004000022a20000000c0100000000308000000028400000002c2000000000002000000908000000008400000002420000000d4102000002088000000000004000001c204000000610000000000000000000000000000142040000000002000006a0800000030440000001a82000000016100000000000080000250400000002c204000000000100000000010000003840800000000040000000002
  | 8, 12 => 0x90810000005840000000000020000000001000000908000000028400000000000200000000020000007081000000384000000000000000000a100000006a080000003504000000000002000000210000000800800000025440000000000000000000002000000108000000350400000002420000000121020000000000800000384000000024200000000e100000000000080000000008000020a2000000085100
  | 8, 13 => 0x1000006a0800000001840800002102000000006102
  | 9, 0 => 0x400000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000004000000000000000000010000000000800000000000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 1 => checkCutEntry dom_125 roots_125 7 s ws hint
  | 2 => checkCutEntry dom_123 roots_123 8 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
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
private theorem z7_512 : ∀ i, 512 ≤ i → i < 516 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 512 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 516 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 z7_240)))) (range_split (range_split (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304)) (range_split (range_split z7_320 z7_336) (range_split z7_352 z7_368))) (range_split (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432)) (range_split (range_split z7_448 z7_464) (range_split z7_480 (range_split z7_496 z7_512))))))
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
private theorem z8_496 : ∀ i, 496 ≤ i → i < 510 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 14 496 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 510 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112))) (range_split (range_split (range_split z8_128 z8_144) (range_split z8_160 z8_176)) (range_split (range_split z8_192 z8_208) (range_split z8_224 z8_240)))) (range_split (range_split (range_split (range_split z8_256 z8_272) (range_split z8_288 z8_304)) (range_split (range_split z8_320 z8_336) (range_split z8_352 z8_368))) (range_split (range_split (range_split z8_384 z8_400) (range_split z8_416 z8_432)) (range_split (range_split z8_448 z8_464) (range_split z8_480 z8_496)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 37 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 5 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 37 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (338947924998689907822097864768375226368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 1]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [7, 0]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [11, 6]⟩, ⟨.or, [13, 10]⟩, ⟨.and, [12, 14]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [15, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_110622__k11_aux

theorem PEqualNP.Outside.V_meta_110622__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (338947924998689907822097864768375226368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (338947924998689907822097864768375226368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_110622__k11_aux.upper, PEqualNP.Outside.V_meta_110622__k11_aux.lower⟩
