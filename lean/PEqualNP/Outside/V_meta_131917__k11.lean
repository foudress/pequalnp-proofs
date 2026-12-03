import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_131917__k11_aux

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

def dom_14 : Nat := 0x5555
def goal_14 : Nat := 0xfc0cfc0cfc0cfc0cfc0cfc0cfc0cfc0cfc0cfc0cfc0cfc0cfc0cfc0cfc0cfc0c
def roots_14 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_35 : Nat := 0xf0000000f
def goal_35 : Nat := 0x8888888844444444888888884444444488888888444444448888888844444444
def roots_35 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 5 0]

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0xfc04fc04fc04fc04fc04fc04fc04fc04fc04fc04fc04fc04fc04fc04fc04fc04
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0x8844cc448844cc448844cc448844cc448844cc448844cc448844cc448844cc44
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0xcfc0c000cfc0c000cfc0c000cfc0c000cfc0c000cfc0c000cfc0c000cfc0c
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0xa8a8a8a804040404a8a8a8a804040404a8a8a8a804040404a8a8a8a804040404
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0x88888888cc44cc4488888888cc44cc4488888888cc44cc4488888888cc44cc44
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_45 : Nat := 0x333300003333
def goal_45 : Nat := 0xa0a0a0a0f000f000a0a0a0a0f000f000a0a0a0a0f000f000a0a0a0a0f000f000
def roots_45 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_46 : Nat := 0x555500005555
def goal_46 : Nat := 0xfc0cfc0c00000000fc0cfc0c00000000fc0cfc0c00000000fc0cfc0c
def roots_46 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xa804fc04a804fc04a804fc04a804fc04a804fc04a804fc04a804fc04a804fc04
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xa8a8a8a8fc04fc04a8a8a8a8fc04fc04a8a8a8a8fc04fc04a8a8a8a8fc04fc04
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0x888888888844cc44888888888844cc44888888888844cc44888888888844cc44
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xa0a0a0a0a000f000a0a0a0a0a000f000a0a0a0a0a000f000a0a0a0a0a000f000
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xcfc0c00000000000cfc0c00000000000cfc0c00000000000cfc0c
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xa8a8a8a8a804fc04a8a8a8a8a804fc04a8a8a8a8a804fc04a8a8a8a8a804fc04
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_14
def pairsG : List (Nat × Nat) := [(0, 2), (6, 2), (4, 12), (6, 14), (8, 10), (8, 12)]
def r1sG : List Nat := [0, 6, 4, 6, 8, 8]
def r2sG : List Nat := [2, 2, 12, 14, 10, 12]
def mpG : Nat := 0x3f
def pool6G : List Nat := [6622940365314]
def xsM : List Nat := roots_14.map (· &&& dom_14)
def goalM : Nat := goal_14 &&& dom_14
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x1d70052f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x154028284444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 15 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3038a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3cb1b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_14 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_14 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_14 goalM u ys) : RunD dom_14 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_14 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_14 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_14 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_14 roots_14 goal_14 4 := by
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

theorem low_14 : Lower dom_14 roots_14 goal_14 4 := S_14.noCircuit

namespace S_35
def pairsG : List (Nat × Nat) := [(0, 2), (3, 2), (34, 2), (3, 35), (33, 35), (34, 35)]
def r1sG : List Nat := [0, 3, 34, 3, 33, 34]
def r2sG : List Nat := [2, 2, 2, 35, 35, 35]
def mpG : Nat := 0x3f
def pool6G : List Nat := [3311470248450]
def xsM : List Nat := roots_35.map (· &&& dom_35)
def goalM : Nat := goal_35 &&& dom_35
def NN : Nat → Nat
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xa04898756062d9d436d64f1e1f74f149
  | 4, 0 => 0xa0489875
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc00000000f00000000300000003c0000000ca0000000a00000000f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x889aa4e166883
  | 4, 0, 0 => 0x1113
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 36 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x93446e68b
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe3803fe07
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_35 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_35 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_35 == dom_35) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_35 goalM u ys) : RunD dom_35 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_35 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_35 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_35 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_35 roots_35 goal_35 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_35 goal_35 := by
    have h0 : isConstB dom_35 goal_35 = false := by decide +kernel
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

end S_35

theorem low_35 : Lower dom_35 roots_35 goal_35 5 := S_35.noCircuit

theorem low_15 : Lower dom_15 roots_15 goal_15 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa, 2, 3)] (by decide +kernel) (by decide +kernel) low_14

namespace S_27
def pairsG : List (Nat × Nat) := [(0, 2), (3, 2), (3, 11), (8, 10), (9, 11), (26, 10), (16, 18), (19, 18), (26, 18), (19, 27), (25, 27), (26, 27)]
def r1sG : List Nat := [0, 3, 3, 8, 9, 26, 16, 19, 26, 19, 25, 26]
def r2sG : List Nat := [2, 2, 11, 10, 11, 10, 18, 18, 18, 27, 27, 27]
def mpG : Nat := 0xfff
def pool6G : List Nat := [20972644205058]
def xsM : List Nat := roots_27.map (· &&& dom_27)
def goalM : Nat := goal_27 &&& dom_27
def NN : Nat → Nat
  | 3 => 1
  | 4 => 10
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x328f69f2
  | 4, 0 => 0xfe59022bc0b3abc7b685cbe29d277db16a5fbd6e3ba3f4173aa712f839a0613537e5d8f92543baa6
  | 5, 0 => 0x9d277db1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0fc0c0000f0f0000f000f005050505f000a00c0c0c0ca0a0a0a
  | 0, 1 => 0x30303038080808f00000000f000fc000c00f0f0a0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2103
  | 4, 0, 0 => 0x540d4541c44b10454104510a45190484104410744160454134
  | 5, 0, 0 => 0x54104
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 28 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1fba0fe0d38969d30ba6696
  | 0, 1 => 0x459286d202c7920ff6
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3ffc0fc0e3c1ebe14fffe14
  | 0, 1 => 0xe14e001c3e3cfd4
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_27 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_27 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_27 goalM u ys) : RunD dom_27 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_27 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 10 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 0 = true)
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
  scr dom_27 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_27 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_27 roots_27 goal_27 6 := by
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

theorem low_27 : Lower dom_27 roots_27 goal_27 6 := S_27.noCircuit

namespace S_30
def pairsG : List (Nat × Nat) := [(0, 2), (6, 2), (4, 12), (6, 14), (8, 10), (8, 12), (26, 10), (28, 12), (30, 14), (16, 18), (22, 18), (26, 18)]
def r1sG : List Nat := [0, 6, 4, 6, 8, 8, 26, 28, 30, 16, 22, 26]
def r2sG : List Nat := [2, 2, 12, 14, 10, 12, 10, 12, 14, 18, 18, 18]
def mpG : Nat := 0xfff
def pool6G : List Nat := [33114701300226]
def xsM : List Nat := roots_30.map (· &&& dom_30)
def goalM : Nat := goal_30 &&& dom_30
def NN : Nat → Nat
  | 4 => 36
  | 5 => 19
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf8eb952decbe9476e0beab3fd67a62ecd3935756c8c87686c84f0f71be5f8719bd212104baed6fffb8ae3f5ead69f779aa0e4f0ba534a522943eba5993f027d777afaa897519cd7f70f35e916c6b62a469d5859a63a7ba1b61c2f0b060c8da234375bc7e414895f53f38351635c53082329236f62d73ec1c2cb8850b24531d1e22c529941cd910f019065d3c01f3f8f8
  | 5, 0 => 0xecbe9476e7827bf7e374b20ee17a4c91c84f0f71bc639874aeb30c78ad69f7798f1068278908f22069d5859a5afd4e8e58637236571d9d083c68d64536e74ff5360efcfa36044e10268f6411
  | 6, 0 => 0xe17a4c91
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x2222222355540002aa82aa850005000aa00aa0154000002222222205050505
  | 0, 1 => 0xaa00ab51515152a002a00550050000808080800015556a282a2850505050
  | 0, 2 => 0xa080a081010101000002a80545400000202020355540156aa22aa244004400
  | 0, 3 => 0x55555050aaaaaa01555511128a8a8a8d4445444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x30dc84405ea434510430d0b43146e41202f41a0ea430dc0433501433101430c0b41840a430d214189074314814188204
  | 4, 0, 1 => 0x320ef430ee1430d074189c8430dd64339a843040f430c2041a03541ba88430ce041208149202f43390f430d13490d014
  | 4, 0, 2 => 0x30f2843202f41b90a430f084
  | 5, 0, 0 => 0x18680a00c341d0c51a02a61a0205018610218682054c37202a030dc84344680a80680a90c34060a61a02f5d98680a98680d940312029a30d015
  | 5, 0, 1 => 0xc80bd0c3404ebc30d015
  | 6, 0, 0 => 0x30d014
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0x2b5fc0dfe1809f09c0d4aa71
  | 0, 1 => 0x60fdce9c09c084003fdce58e
  | 0, 2 => 0x58a50a030dc0231fcfdfa940
  | 0, 3 => 0xfceff0fca7bfdca
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa4e001fc1ac1fc000f5be53
  | 0, 1 => 0xe03fff1fc1ace531ff1fc1ac
  | 0, 2 => 0x1ac1081fce00000e03fff158
  | 0, 3 => 0xfacffcf5b1acfff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 29 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 29 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 29 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 29 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 12
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf1bcf0fbe17a4c91def16efbdc3d7e39dab9fe95aff159d4586372363bc70fa536044e101cd96c190ae0a10a03f3aa1e
  | 5, 0 => 0xc9b6fb73a757d74d4f93a7ba4f658861
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_14 roots_14 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_30 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_14 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_30 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_30 goalM u ys) : RunD dom_30 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_30 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_32 : ∀ i, 32 ≤ i → i < 36 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 36 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 19 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 19 → Z 5 i = true := (range_split z5_0 z5_16)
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

namespace S_39
def pairsG : List (Nat × Nat) := [(0, 2), (3, 2), (6, 2), (34, 2), (3, 35), (5, 37), (7, 39), (33, 35), (33, 37), (34, 35), (36, 37), (38, 39)]
def r1sG : List Nat := [0, 3, 6, 34, 3, 5, 7, 33, 33, 34, 36, 38]
def r2sG : List Nat := [2, 2, 2, 2, 35, 37, 39, 35, 37, 35, 37, 39]
def mpG : Nat := 0xfff
def pool6G : List Nat := [7726763737602]
def xsM : List Nat := roots_39.map (· &&& dom_39)
def goalM : Nat := goal_39 &&& dom_39
def NN : Nat → Nat
  | 4 => 6
  | 5 => 8
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x6ec2c0b3630cbc934504d59a3694e4722ffd691d2d3420b5
  | 5, 0 => 0xa7119739661cc8035e2627a43e9727f53bfcf2ea2b6625b42b3eec7d195b4b5b
  | 6, 0 => 0x76e5fe7b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00000000f0000000f0ee000000ee8800000088ff00000000fc000000f0cc000000ccaa000000aa
  | 0, 1 => 0x3300000033550000005500000000ffee00000000ff000000aa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x60ca461ba469104861743654432104
  | 5, 0, 0 => 0x360c43610c53610750610a43651058361053610a5361045
  | 6, 0, 0 => 0x36104
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 40 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x180c64bfe052f88e6ca5e1f2
  | 0, 1 => 0x5a1e0d077b88ffa
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff0d60fffad0ff0ff0adfff0
  | 0, 1 => 0x52000f00fff0ff0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 6
  | 5 => 8
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe7213d639d8f57d77ea6ce1f76e5fe7b2bf217321fd8dba2
  | 5, 0 => 0xfb634704c4a547d2ba6e77ceb6f5a4a5a25e479892bf07eb76e5fe7b708f5669
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x6100a10000002100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 16 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0xf94
  | 5, 0 => 0x5555
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_35 roots_35 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_39 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_35 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_39 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_39 == dom_39) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_39 goalM u ys) : RunD dom_39 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_39 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 8 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 0 = true)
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
  scr dom_39 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_39 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_39 roots_39 goal_39 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_39 goal_39 := by
    have h0 : isConstB dom_39 goal_39 = false := by decide +kernel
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

end S_39

theorem low_39 : Lower dom_39 roots_39 goal_39 7 := S_39.noCircuit

theorem low_43 : Lower dom_43 roots_43 goal_43 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0000000f00, 3, 11)] (by decide +kernel) (by decide +kernel) low_35

namespace S_45
def pairsG : List (Nat × Nat) := [(4, 12), (5, 13), (5, 37), (8, 12), (9, 13), (44, 12), (33, 37), (36, 37), (41, 45), (44, 45)]
def r1sG : List Nat := [4, 5, 5, 8, 9, 44, 33, 36, 41, 44]
def r2sG : List Nat := [12, 13, 37, 12, 13, 12, 37, 37, 45, 45]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [48568178838540]
def xsM : List Nat := roots_45.map (· &&& dom_45)
def goalM : Nat := goal_45 &&& dom_45
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x90d2d750
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc0000000330000003300c0c00000c0c222200002222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 46 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf8338a9d56
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf133bfffd6
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 4 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 4 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 4 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_45 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_45 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_45 goalM u ys) : RunD dom_45 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_45 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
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
  scr dom_45 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_45 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_45 roots_45 goal_45 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_45 goal_45 := by
    have h0 : isConstB dom_45 goal_45 = false := by decide +kernel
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

end S_45

theorem low_45 : Lower dom_45 roots_45 goal_45 5 := S_45.noCircuit

namespace S_46
def pairsG : List (Nat × Nat) := [(0, 2), (6, 2), (34, 2), (4, 12), (6, 14), (8, 10), (8, 12), (42, 10), (44, 12), (46, 14)]
def r1sG : List Nat := [0, 6, 34, 4, 6, 8, 8, 42, 44, 46]
def r2sG : List Nat := [2, 2, 2, 12, 14, 10, 12, 10, 12, 14]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [50775875256834]
def xsM : List Nat := roots_46.map (· &&& dom_46)
def goalM : Nat := goal_46 &&& dom_46
def NN : Nat → Nat
  | 4 => 5
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd9456f18cebfbb5d7bc1298c4d04ef783677dc1a
  | 5, 0 => 0xc59b7b69
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa8a80000a8a954000001540028280000282d00000005000aaaa0000000141400001414222200002222005500000055
  | 0, 1 => 0x111100001111
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x3628436724361543241432104
  | 5, 0, 0 => 0x36214
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 47 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe7be039700e131aa581f
  | 0, 1 => 0x169
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffff829f5800358adc07
  | 0, 1 => 0x148
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 9 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 9 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 9 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 9 then wireAt i else 0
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
  | 4 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xc59b7b69bcb7b41a528307634f92813633165f41
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_14 roots_14 4 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_14 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_46 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_46 goalM u ys) : RunD dom_46 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_46 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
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
  scr dom_46 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_46 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_46 roots_46 goal_46 6 := by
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

theorem low_46 : Lower dom_46 roots_46 goal_46 6 := S_46.noCircuit

namespace S_31
def pairsG : List (Nat × Nat) := [(0, 2), (3, 2), (6, 2), (3, 11), (4, 12), (5, 13), (6, 14), (7, 15), (8, 10), (8, 12), (9, 11), (9, 13), (26, 10), (28, 12), (30, 14), (16, 18), (19, 18), (22, 18), (26, 18), (19, 27), (21, 29), (23, 31), (25, 27), (25, 29), (26, 27), (28, 29), (30, 31)]
def r1sG : List Nat := [0, 3, 6, 3, 4, 5, 6, 7, 8, 8, 9, 9, 26, 28, 30, 16, 19, 22, 26, 19, 21, 23, 25, 25, 26, 28, 30]
def r2sG : List Nat := [2, 2, 2, 11, 12, 13, 14, 15, 10, 12, 11, 13, 10, 12, 14, 18, 18, 18, 18, 27, 29, 31, 27, 29, 27, 29, 31]
def mpG : Nat := 0x7ffffff
def pool6G : List Nat := [25387937694210]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 4 => 13
  | 5 => 142
  | 6 => 149
  | 7 => 18
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfb7b197cdd393940d53c3910c9fe2586aba7896ca6459ebaa2b3879b6e2d7d8065c6e9d2567b1d0e34b101872e3ce1dd165167d9
  | 5, 0 => 0x6db928d66c9479f06c768ae168925835684073cb6614385e65ba88e363601537633f9436623f7186612db62360debdc65f8f2fe65c8c76f75be8f34959dc1f3c58dbdd6458a222a7518ec82e4eb590ae4c706db84b4dcd36489096434290eeb941f0a53841d7ccde3fbdc28e3e01653f3b2582e138474d123598f60b3485f1d533f86b7931347ec830c22617307f35782fd44b0c2e3e27e62cfc09c52cebc6e82b603b6528990b4a28066cdc253ca26b23c760202085e5b61f578faf1b22618519e0f13417371abf14f3645614d97ee7139e8abb12a81bdc0ef46d2c0e6c83b40e0ae49e0dc07dda0b5d31930b1f2fca093ee4a908d8769f040cdda200391160
  | 5, 1 => 0xe6946fc4e63d2c77e2572bc4db20f663da5c3dc9d9586921d62016ced51ff41ed405d5a4d197a38dd11d5180ce1a48fbcbeb4a79cb471cd0caef5cd6c8450049c6a12ba3c51bba08c3d0a754c1a56f3dc15454a7c122504dbebcd173bd98228dbb5da54eba1b872db62ecef7b49acc09b2780afdb00ac050af50ba62aef7c41cae8e567caae0e9f1a8225fb3a6d1576fa5aca889a2c07501a2b4cda4a2b3879ba0403a889fcc49809a7dc76e99b3e285999fffe499943ee098b3bfd598331904922dcfdc8d6f7bb188c0f0ca8815307987ba017f87159cfc825e80c881b3d79c81a8c4dc80a2d5e27fd3d7517dffb2627d16a05e79ec51b070e043ee70afac9f
  | 5, 2 => 0xfef1fc18feb94e98fead6d16fd88be30fcf3a2defb8c42baf819bd8cf6f65b19f371b78ff333b5c6f2765820f143e325ec681808e7580b59
  | 6, 0 => 0x6011f9b35e2e0e305cc09c6d5a787d5858af9784584d6a3b57f58c9057647bd9573d806450ce08e54ad7f59e4975830c472e25f746fe51094290eeb9428d03543fd137863fa539e53f1826db3e4f75373c94afaa3befb26039a987323654ea323623390133d80d65333f58b33333773132d3405c320ec84b30b117c62e71161b2d72723c2c9fc7a72c4f215329d57b052956f30827b9bfe12657fdb825bdec562515df971fe940211e69702e1e3bac671e2551cb1c27b8bd1b2ce8521949af15151f25271495c9761463a74f1301e526129dfe451288ee2a116b790410f398e21070a54c105d54730e0ae49e0ae759fb0ab6f2dc0974d4bb019d2ee600dfd255
  | 6, 1 => 0xd4876499d36f260fd33acc35d080abebce52c4facd39c9f0bfe4b3a3bce62531ba91efa4b9e3b15eb799c159b2b1ba1eb285bc7db1ed5575b115a250b066581eaf753242af19960bab729a63aa9dcc29a9b34021a99b710ca5b3c2f4a1a684daa15198b39ff48b659f5f58909f2fa3eb9e13164a9d7cd1db9acea3769a9a427999c05aac992a284c97e61f5292b2051091c7c61d906efd648ce78f53874429e7849006c0840e858a81788a917fd3d7517f95d5887f2d989a7cab4ef27c8480f57a66340b78a547bc764585d5761988347308fdf9712a8d656f89a1c16f28fa686ad94e7569478eab65ba88e363f4caac62c36fa261b03f6d618213e06160fd10
  | 6, 2 => 0xfe96cb13fe8b380afd9f3052fcb3e7a7f51082ecf2765820f269d9c2f16c2f4cf1063df3eea19148ee807a78ecfb3426eb85ca54e9a3dbc4e5514195e3d6c47dde17f42ad8534a6bd6d54d44d6950074d4affca1
  | 7, 0 => 0xea902df2e39fa026d5d7a2ceceef2316b41bdfa3aacb8ff0aa9f924fa78f08149dcd98c6974979bd92b4184b7f5dffb962f72036599be9b226fc623b258c480e1e29e5df090d6eb4
  | 8, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaccccccccaaaafffafcfcfcfcff00ff00f0f0f0f0aaaaffaa33333333
  | 0, 1 => 0x55550055f3f3f3f3fc00fc00abababab00ff00ffff0000ffffff0000cc33cc33
  | 0, 2 => 0xfff0fff0ffffff00ff000000fff00000fffcfffc33cc33cc0f0f0f0fcccc3333
  | 0, 3 => 0xffffcccccccc0000ff00fc00ffff00ffffccffcccc00cc00fcf0fcf00000ffff
  | 0, 4 => 0xfff0f0f0ffff00cc030f030ffcfc0000030303030000fcfcff330000ffff000f
  | 0, 5 => 0xcc00cc0000fff0f0c0f0c000fc00fcffff0303ff03ff0303ff03ff0000ff00
  | 0, 6 => 0xffcc0303ffffffcc000000ffffff00003333fc000000aaaabbbbccffccff
  | 0, 7 => 0xf0f3f0f3ffff3333333300000033003333ff33ff000f000f00ff0000ffff0033
  | 0, 8 => 0xfffffcfc000000ffccc0ccc00f0c0f0cfcf00000ff33ff3333003300aabbaabb
  | 0, 9 => 0xffccccccffffffccffffcc00fffffff0ccccc0c0fffff0f0ffccff00fffc0000
  | 0, 10 => 0xcccccc00fcfcf0f0ff00cc00f0fff0ff00000f0f0000ccccff00f000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x120839240618091406088074060830f412347074123410c406083014041808b41408307412084074060830540610101406080804
  | 5, 0, 0 => 0x400c1060ea241820c314e1504183a8332183985125c20d0ea7c11e0e2d449d04183a891a083805380830716a24d9a0e45448308643a84041c59852e501840ea58a860e454a03041c028926341075
  | 5, 0, 1 => 0x126cc9a0ea0830716a144831c1d1aa7065420751a0830730a5420d041d4a860e445a9706103985120c10c46a25383081d53020c1c5a8906183a55480830716a24b830e8d41820c1d12a106083805
  | 5, 0, 2 => 0x120c10662a241300ebd448304180a8304183ae512a810746a24c860e2d4e060e445a9c060830752c5410700a241ad0e0144820c1d62ab06101075065410746a255020c1d44820c1d4a832a381075
  | 5, 0, 3 => 0x6a0c30722a0c30722d141a4041d1a895a18d0753608d0730a54107002d41820c1d42892e1038b506b430730a0c380226141823c1d9a8d6408307508906820ea981820c1d4a020c1c5a962a101075
  | 5, 0, 4 => 0x126c10776a241840ee94e020c1dca892e3430750654c860ea242191a1d449b5a683a9f06783915380838016ae01820c1d448332183a95080838b5380c30722a0c1060edd4184041db28308c81075
  | 5, 0, 5 => 0x1208d0778a0c2020e89448308383ab506083805060838068a2418404314a8d04183a8006083014061839150a5c195081d449d08083a895a1838b5126c1990ea702020e2d448700445a8304180a85
  | 5, 0, 6 => 0x560c10746a241820d0144aa08083a831c083985120df860ea242020ea55a8308083a8308083b45083410730a1839116614e03041c028936341075560c1060eaf81820ef54224041c5a891a083a35
  | 5, 0, 7 => 0x60830130a241848a1d5a835a183a9b2a08d075120c30788a0c10700a141955a183a832a1c011548341060ea0ccc30c1d4b8308903a9c06101075069010700a242020eb144c2041e0a83041d1985
  | 5, 0, 8 => 0x240308083a89041d18b56a0830716a08307682d638348083a8932343075123810716a541060f194483321c02820e0059852a0830716a0c2020ea1420d64083a9b6a08d075
  | 6, 0, 0 => 0x120830716e5848304183a860608307006184841a083076120c1060ebd84c906083076120c11a0e018b832a08307613081820c1d84832a18391600701060e2d448308083806120c20d041d84830c1c88b612098060e2d848304183bc6
  | 6, 0, 1 => 0x360ca820c1d80090638107506101060e61a68906083076120c202341d8003041c0185002420d041d6609060830760024307222d448304183a362c241820e018483041c04163e241860e458483041a587694241820e0184831c083076
  | 6, 0, 2 => 0x2c0c1060e61800308083985133c1820c1d9f0906083076940c1060e61a3890610107636d41820c1d8b0906101076120c1300c1d8f830418f07600241820e8d403506083075060831a0e61800304183b459c241820c1d84820c1c5986
  | 6, 0, 3 => 0x126c1860e458009041c00b5120c1060eed8483080838b6120c31e0e45800348083075120c1060f458483041a28763e241820e018483a00830761208307002d84832a083806007c1823c1d67832a08307600701820c1d4483041c00b6
  | 6, 0, 4 => 0x2e501820c1d8f83041839862c241060e2d8009080838b594241060e2d849306083076120ea020c1d8f8906101076134c1060e2d84820c6838b6000c1060ea141820c1c598612101060e2d848304183d26000ca860e4544832a101076
  | 6, 0, 5 => 0x129c1820c1d849b060838060024b83081d448308901076120c11e0e01801406083075120c7020e01819504183806125c1840c1d84c206083806120ea820c1d8009066430750008307166144831a083076125c1820e01848332083076
  | 6, 0, 6 => 0x940ca820c1d8f89041838b6120c2020e8d848304183c16120c2023c1d81820c1cc2860654106341d93832a08307612541060e2d8483041c03d6120e9820c1d8195080830762e0c1060e6184830c1c898600246820c1d40032a083805
  | 6, 0, 7 => 0x125c1060e2d848304183c660024d82341d4184480830760058a820c1d4009061c0115126c106341d8e09041838b6360c1060e6184830c1c0116126c182341d8b032a083076000ca84041d5f0906083806126c184041da38906083076
  | 6, 0, 8 => 0x541060e2d4e03041838b638241820c1d849b041838b6000c3072261448308083986060830731458f832a083076120831e0e2d8b0906183916000c224041d44820c1c5af6120c31a0e458195041838b6120c1070061849b06b43076
  | 6, 0, 9 => 0x48304183ba6120cc86341d848304183b36124c184041d8483041ab076
  | 7, 0, 0 => 0x120ca820c1d8483041838b6000c1060e614b09060830760024184041d650906083076120c106341d84830808307600241820e01448304183806120c1060e61800906183915000ca820c1d449b06083076120c1063c1d849706083076
  | 7, 0, 1 => 0x241060e2d4f8906083076
  | 8, 0, 0 => 0x906083075
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1f219554bd43387c87ff73f70fef88fe018c983d07c87d52d0af31
  | 0, 1 => 0xe0de0abbcbbfd78238000f98fab07701fff11c3fffff800514d031
  | 0, 2 => 0xfecffe9ffffc03e238007f67000ffefffcbacbf38e6cf85d2f5f31
  | 0, 3 => 0xfffe19d4bd4003e238007fff0fffdeff9d41140039b387a0000fff
  | 0, 4 => 0xfece1e9fffc33864c785f3f70001811e0200003fbea78007fff00b
  | 0, 5 => 0x56019c0003fd311306203b00feffffe03f13fc047dc7ff8000f00
  | 0, 6 => 0x1f9c3023ffff7b80003b8fff0001e63c11c0007c87ddd3fd0ff
  | 0, 7 => 0xc65c1ebffffcc568500001080315f75ffe026002c1dc0007fff031
  | 0, 8 => 0xfffe1fc00003fe9328621cd1f0ae6ce001f53fcc56017800f98cbb
  | 0, 9 => 0xfdee19dfffff3bfff8007fffff4a5ea189fffc3d3f7bf807ff7000
  | 0, 10 => 0x14bd40039fb87a7c47000c77c1fe0003c2c0000677c47000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff019515bf573ffc3ffc7ffffffff0fff1ac1abc3fc3ffc2902a30
  | 0, 1 => 0xf000fac1abc3fc3ffc7f80ca800f000ffe0001fffc00056855c8
  | 0, 2 => 0xff0fff1fffffe3fc00007f80000ffffffea5ea8dca7ca87d6faa30
  | 0, 3 => 0xfffab9f5be0003fc3ffc7ff8007fffffff5a15723fc3ffc0007fff
  | 0, 4 => 0xff0d5e1ffe001c03c003fff80000000000001fffffc00007ff8007
  | 0, 5 => 0xf000e001ffe35835780078007fff0001fe1ffe003c0038007ff8
  | 0, 6 => 0xfffe001ffffffc000007ffff0005461fe00003fc175c56fd5cf
  | 0, 7 => 0xd60d5e1ffea8c1480000000000052f546e01e001c03c0007ff8000
  | 0, 8 => 0xffffffe000001eb42ae414f950fff00001fe1ffe14815187f80ca8
  | 0, 9 => 0xfffab9ffffffffffeae47fffff8adf8181fffabc3fffffc7ff8000
  | 0, 10 => 0x15bf5723fff5787f855c8d6fd5ee000543c002ae7ff86af0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 27 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 27 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 87 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 87 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 87 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 87 then wireAt i else 0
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
  | 5 => 188
  | 6 => 215
  | 7 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x5979af69584d6a3b5750104b574d5b3e550d7fce53f9558e5013b9c54f8e5b594e18b1994d6cc77d49cb16164546adbe4534f8df43add893432f649042e90c8b412de3db3cf96d553983f252385c3617381cfe8036c67d9836102334357081433333773132fc675632f3ca58320ec84b302ceae62fadeba62c9fc7a7290aa01128febe8f27da0fa926fc623b2657fdb825500662241b821623831eed226b0f0520dbc1fc1f16380d1edc60991e5c76221e33f1491d85073f1d0d7b201c2345161bf857a61ae126f5183ccf8d1479b00c1475e0ca11f5059e10c0a3a310b2e77d09b3068008b8b3ea0871e9ba0832ea52078e85cf05b8196303d62bfc00b739ce
  | 5, 1 => 0xaddb3094ab3d2356aa9f924fa85103dba7ae2369a7848147a2a6acaca2082316a1992d749ff28ba39c6880059acea376993f6c979637d9f6955267ba93bc449492e545db92d31be092b4184b92318c789099ead4906efd64906589d78f9a5f5b8db166b08c1936e08bf12d928acfdfff885a3acb86880814866bab5c863a44c2854b7c9e83832738816db3e08070fc6a7c052b8d7a4612747a2aeb8a79772173791ca769759f1eaf75611ce67486c78a73eaa0627368a1d670da04496f689b9f6df9f35f6dc50a586be4cf926b70df376875372267757186676a4d9d6725794c65b0c45f61b6901a60ddaf5d5c9b4d865b85d0415aa0259259c346e2599be9b2
  | 5, 2 => 0xfea14d68fc881907f9c2225cf489cb05f445445df30bcbb3ee389abded0b6e22ea902df2e9b25ec8e8419f7ee7bfa2fae6992cd1e556e9ace526525de46cd8a6e42fbffde3d6c47de1b5747de0e55597dd1cdf7ddc4995cfdb59c1c8db2051afdb17b59bd9a20bdbd9652b0ad90b3447d80d7bc3d554551bd4268c8ad32203add2fb35b0d222281bd20dd439d0dce8c6d0617283ce7266cdcd411603cbc6b609caf4af09cabde411c9061393c5316579c50d4c94c41e0c58c305114ec2f43c5dc1e36d3bc1e1dc01bf5c2537bed7d41bbce044e6bba87392b9b290a2b8d6d1d6b477632db41bdfa3b1873cb2b09f39d9
  | 6, 0 => 0x5606e48855e50f0853b9c92352b9fb64522a38b65193853b4f6aa5084f6731104e94281c4c6898454bb75dea49a52f4247dfadaf47bdfd5c4538f1984517dac844686d6243e318934393205942ec4af14188c1e53f63e2d23f4a3df73c96f5bd377f2b0434868e87341b8bbf3318625632a171892eb518e42e578baa2e0794482d2c60c42cde55712c56ab272c0bd98a2b00d0ed29bbdef9298e8c392815e9842610100d24daf21d2216817521c6893b1f16380d1e50a10f1e2ba0b81cc7a9991b5ea4c91b578f6c1540263813f52d3d11c8e5eb11294ff40c9385de0a03e2b509c6edc50728aace06a83236042f0bce03732ac5004cc024002ac174001d64ce
  | 6, 1 => 0x9d5a4f729d4bf3ff98e3564c97d8addb97bb74b5966897d6963c9a35956c15ff954642499496c8f693cd9f949398e024932c0ffa8f5b40ab8d14c11b8bf7695e8bd61a66896aa0ac894af979887f5fa986b042d18508766b839f2b3c82e681a382dce69480f7dc4880abcf997f5dffb97f162ddf7e5120317d809bfb7d2e058d788001d4776eabe0770f4e3f75294717736c0bfb6f92c96d6f367d346e312aad6df25e8c6be43cfb6b17bd386afb079f6add4a6468100b186782717165d90366656abff262f7203662446dd56029e0ea5f84236f5e82b5be5e32bd845c56672d5c34cd135b4f406c5ab570fb58e6f25c58c267945809953c579c512c564c9356
  | 6, 2 => 0xe73aa1c6e5c07ab4e52543f4e225e5d2e214b9b9e20eb7c4e1d5ed98e0ea08dee05b7550de666465d96ae784d8d3f1efd62d35d8d55cb1a2d4201d1ed1cf2b62cf3ca80cceef2316ce39eca0cbc774f4cba2ea2ccb3a316acaea9644ca5afc2cca3a6bcec9ea7394c9b67325c4ba6a74c459b9f3c174aab4c13b0927c03a25d1bf55ea1abf491addbd699cf7bc0693bebb0e122fbaa62ab4ba8c2afcb7bebbd3b6ae09a1b58372c9b53566ecb331484eb32f8d75ade2fa2fad31bc4dabb91998ab95585aa9e72701a84eabcda7b7f99da784e577a2ce3168a25fa3a0a252f922a0d53b08a096d74ea06ad9ad9fd341cf9f9ebb499f6775559ee863539eb86ca4
  | 6, 3 => 0xffbd0d8efed8b612fc4bc64afb1c23affaa9cdc7f9818a2df93d6d4cf7af5776f609668af4aa769af414f67ff414322bf2c3a399f1e8a254f0f4f725ee9983a6ed2257f0eba9b53beba23326eb523aecea4f2e78e8fd6d48e8d0330c
  | 7, 0 => 0xe269044ac3e14ac6b98e8086b762f0af8fd54a87569c8b90564c935634b0cb8f2c35619121a8620b202fbf561f16380d14e17f6b0d59fc0a0ab33ff309e2bbbd
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x409904004102880122209000080a2004801c400002104059003100304c020068082400c10288000003080848c82006401440006038800820710000000000001882020002840404071002040a200288044000032040424209000180a20000000002d02048000000001320412004808240081200801a20510041081200
  | 1 => 0xc2000021440000608800000e10000082200002044000060080000c8100001922000000840000050803040e200608824008103880202641002044120060804400d11048010201100324c82000100c400c10188008264100204062006810a400c80088000007080904852000501c40041008801826410014480200
  | 2 => 0x6288000080100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0xc509830a1490b224048f1c34603142058a120c0880e182840608080
  | 5, 1 => 0x3e3cf191c708902e74e01362429a3260b810a0c2910a58a850a1ca89
  | 5, 2 => 0x2e9100506992a5488119144142a10e54f202a545150c78d0d3628392
  | 5, 3 => 0x340c8a90e142aa4a1419a1e048a90e3c6a9062931848a078e1c781a7
  | 5, 4 => 0x1c68815344c38a486871e144012d2eb15a920293820e140ab468c50e
  | 5, 5 => 0x6d0ba52ecc08a46689a56414292625ca0f6040aaf5c5c287
  | 6, 0 => 0x6cf02bd6c1dc380af070e20f02b876e9c3970e83907215c376c41a85
  | 6, 1 => 0x2ae9e876a403bf78f08057ed9fbb7e1c3bb7c1c2b82a1dc071ed9d87
  | 6, 2 => 0x7695ab64aedf870e1c2b60ae080720f03900e285400ed5fa578e83bf
  | 6, 3 => 0x821ddbc70dddbb6c1db408239d8777008366ad42bb6ad9fb620d9b05
  | 6, 4 => 0xee1c077705abb78e1e050a39dbb20f1b3b0a41e360edddb60b01e3f
  | 6, 5 => 0x72403870e143856a1deb56ad48077ad438a70543bf2a55e3520e1e3b
  | 6, 6 => 0x1df0576287076a15f107e1df9a0ad5aa54a29e05
  | 7, 0 => 0xe1c810201c39020408102040810
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_30 roots_30 7 s ws hint
  | 1 => checkCutEntry dom_27 roots_27 6 s ws hint
  | 2 => checkCutEntry dom_15 roots_15 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 13 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 13 0 = true)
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
private theorem z5_128 : ∀ i, 128 ≤ i → i < 142 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 128 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 142 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 (range_split z5_112 z5_128))))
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
private theorem z6_144 : ∀ i, 144 ≤ i → i < 149 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 144 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 149 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 18 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 18 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 9 := by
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

theorem low_31 : Lower dom_31 roots_31 goal_31 9 := S_31.noCircuit

namespace S_47
def pairsG : List (Nat × Nat) := [(0, 2), (3, 2), (6, 2), (34, 2), (3, 11), (3, 35), (4, 12), (5, 13), (5, 37), (6, 14), (7, 15), (7, 39), (8, 10), (8, 12), (9, 11), (9, 13), (42, 10), (44, 12), (46, 14), (33, 35), (33, 37), (34, 35), (36, 37), (38, 39), (41, 43), (41, 45), (42, 43), (44, 45), (46, 47)]
def r1sG : List Nat := [0, 3, 6, 34, 3, 3, 4, 5, 5, 6, 7, 7, 8, 8, 9, 9, 42, 44, 46, 33, 33, 34, 36, 38, 41, 41, 42, 44, 46]
def r2sG : List Nat := [2, 2, 2, 2, 11, 35, 12, 13, 37, 14, 15, 39, 10, 12, 11, 13, 10, 12, 14, 35, 37, 35, 37, 39, 43, 45, 43, 45, 47]
def mpG : Nat := 0x1fffffff
def pool6G : List Nat := [50775875256834]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 4 => 4
  | 5 => 90
  | 6 => 85
  | 7 => 15
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf959f1a7d8267f47966417ac5ec752c5
  | 5, 0 => 0xbadf04ffb959e440b65a6055b09f883dae56e995ad675019a81a0eaca76b8ec89c2757e1929daf008aac01c58a40297488d1a29c838b2946815b17007d67b6d87d295bfe7bffd7cb7b32c72f78fd917477388b8e76db1d4076d201c276397b3872d541a37248914670499b236cf7c7b26c29dfd56c2041756a87c5876676a01d638b56365f0703235958a1c158deb352587aba52556d1a4f510f251d4a032e8b48dd25c2476924c045c3c58945722de144b15d9044003fab415af8723da0fd6b37670232371896cc32eccc423026cde92a4617db283ba05b1d3f517d1cb357b21b81e47114301c24114cd5430d5e95f30bd2969806f6f792058bd1e90291f4ec
  | 5, 1 => 0xfed4d303fe35fddbfe2be0faf49badb6f378154bf28ae897f2586c80f0a277ebf027e6d0ef0a9c04ee438d4ceabdb948eabb4136e6447078e43552a9e1be5abcd98186fad8ae7432d1f97404cc771cc3c99bee78c5c1d166c2109cfdc1ec0d1dbeb7e5e1be108a12
  | 6, 0 => 0xc20ac5b3c1d923f7bfbf85dbbda4b1c1b7e37ecfb656a56fb4931f91b2f0e612af85f943ac515e29aa368a0fa8d0f915a6112537a3ae2370a37fac28a0165d289db90ea698fa57c1958f6af294ce8d378ea63d66847ef6827df175d97cf4cfdc7c65767e79284dd6777a736e6ce020e06b6a5fa76b4aab856acb8a7f6975341166e558d16580f8fb600da1ef5cb65ad258329c11532edde4520a4c404ded6c714bd3ce554617139e45e89c563865a6a33654b14c3468e6842d532f8b27a3925b25ef70e42371b0c9209ca4e01f7033c919fcdcbd19e066be14bc681a12a2c9fe125502070f49110e0bde243f097b22780909185606a6168f0514ee4f0352024a
  | 6, 1 => 0xff34a24cf9eea73ef47f6ff5ec21ea69eb07a135e9bee8a2e990715ae56cea3bdde198c0dd60eb97dcbcbfbbdb4c0b13da8bdfaed8bda17ad3df60b8d2ad1fe8d22b5c18cfed79fdcfd813ffcf99e309c90d9a38
  | 7, 0 => 0xd975ad84d37ae575cec1e1d5cb56f506983672418151f4be7f3856a27bde9db26bca2ef03f42ac8c3c6da0a31f8672b607f2e62c058fe46505616d1d
  | 8, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff00000000ff050000ff05fcfc0000fcfcaaaa0000aaaaff000000ff00f0f00000f0f0a8a80000a8a800000000fcfc
  | 0, 1 => 0xffff0000ff00fafa0000fafafafa0000fa00cccc0000ccccfcfc00000000333300003333cccc00003333ffff00000303
  | 0, 2 => 0xffff555500005555aaaa00008888f3f30000f3f3ff030000ff03ffff0000f0f0030300000303000000000f0f
  | 0, 3 => 0xffff0000fcfcfcfc0000f0f0ff330000ff00050500000505aaaa0000a8a8ffff0000aaaaffcc0000ff000f0f00000f0f
  | 0, 4 => 0xffff0000fafafcfc0000fcf00000000000ffffff0000fff0fcfc0000fc00545400005454cccc00000000000000003333
  | 0, 5 => 0x33000000ff555500004444ffff0000ffcccccc0000cc00abab0000abab030300000f0faaaa0000bbbbfffc0000ff00
  | 0, 6 => 0x111100001111eeee0000eeee00000000ccccffff0000eeeefefe0000fefeffff0000ccccfefe0000000003030000ffff
  | 0, 7 => 0xffff0000ffaa333300000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc2244420308141c614440c20404
  | 5, 0, 0 => 0x1d9142114331661754831445d474c508453c709629470c509551c350445474c2111548314b11470ce11150c508401470c511053c714e114718230451cd08c11432c210a5
  | 5, 0, 1 => 0x1d308c11521c315651c3081294314b096590f1c5114716308453cc1185d470c50a250c2844815f1c308151c315e114774210a50c230401470c511c51c31426d4f68c1185
  | 5, 0, 2 => 0x3c7316614350211750cb084454f487144520308445470cc12a53da14211470c232953c52c211521c314150c50965d6814b08459c70c5114314b08153c798c11470842a55
  | 5, 0, 3 => 0x1c3142ad4730462553c7142595a08c12550c52ce114310a61751c350259470c2ad151c309529430844575203142114f14211751e308c114314205754870c445470c23225
  | 5, 0, 4 => 0x1c308cad4f68210a51c2304bd47a0508450c258a5d470c232e51c358a614f1c211151c3081454315e2c453c7142054314e11753c7502116d1c2b0451c309645480c23045
  | 5, 0, 5 => 0xc83844614764c11853c210a5d43c4508453c710a614714212550c5084c15f0cb08451c231695470cc5585
  | 6, 0, 0 => 0x708c12553c708c10a63f21c230460c2d8c117600308429751c308c12061c3d8c11861c330461760c23045f560070c429851c314210a61c308c58a6c870c50846c870c23166d070c230461c3cc23046
  | 6, 0, 1 => 0x1c332111863c70b6304600f1c210a5c870c231564870c530461c308c13760c52c230461c3142d8461c314211760070c258a54870c210a66870c508460ce08c11761c314b08467c70c230460070c53845
  | 6, 0, 2 => 0xe4f1c230460070cc59851c314231660121c3144500314b08451c314211161c308c1106c870c210a63c738230460070de30453c708cb04600330461750320c284451c30842b8600764230450c508c1176
  | 6, 0, 3 => 0x32c230451c30b610a61c3084297600f08c11751c308c11161c378230461c308c11c600f1cc11853c714230466870c210a600f68230451c31423016003142117500308c597548308c11761c31428446
  | 6, 0, 4 => 0xf1c231653d21c230460070c508150070d408450c230429769c70c23046b4f1c23046c8308c11761c338210a63c708c12561c330429860070c509651c3cc50846c870cc11864870c2316690f1c23046
  | 6, 0, 5 => 0x6870cc11867c70c508460070c2111500f1c508451c314e3046
  | 7, 0, 0 => 0x308c11751c308c84460070cc11851c314230461c338230461c30b630461c308c11760070c210a56870c230461c308c10a6c870c2304600f1c230450070c508450070c231654870c23046
  | 8, 0, 0 => 0x70c23045
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 40
  | 8 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff80047c9fc0279ce1ffc318cdb2f83f80063183f100001b640000ff6
  | 0, 1 => 0xffff8046f7b3fdb7bd80014a50e3ee7380042d6bc70694be393ffff009
  | 0, 2 => 0x7ffbf39cc9346301865bdeffc5f8ff800fffc3f30631e002000f033
  | 0, 3 => 0xfff87ff739c3f33ebfe000421300918c06d97fff36ebf4fe010739f03b
  | 0, 4 => 0xfffe7ff739c3f300001feffffffcce738004739c093294a0010000f1c1
  | 0, 5 => 0x2c07fbf39c0833ffffc7d4a5000818c7ed98c63c0cc631fbe7fe7f008
  | 0, 6 => 0x4211820def73ef80001c6dfffcfbefffe7ff7ffc38fbffe0010318fff7
  | 0, 7 => 0x3ffffb74b5a0000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffc04907c1fdb7ffffffffff8cdb0f83fb686b5abf03ff19b60007f6df
  | 0, 1 => 0xffffff87ffbbfc3ffddfe15ad5e3fffc0490294a8702b5551c1ff80920
  | 0, 2 => 0x3fb6f801cc93fff09a61ad6afc0f83fb687ffabf800000000001501f
  | 0, 3 => 0xffffffffffabf83eafefa0001100fffc66d87fe336c3f5ffde0529503f
  | 0, 4 => 0xfff77f87fffffc0000001fffffff0ffffff8001cc93eb501040002a0c0
  | 0, 5 => 0x2800878014483ffffffff5ad5e30ffc66d80005407fff5dbe1ffffff0
  | 0, 6 => 0x110207ff77efc00aac3fffddfbfffffffffff57cffff01240007f6df
  | 0, 7 => 0x3fffffe0a500100
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 29 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 29 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 167
  | 6 => 229
  | 7 => 18
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x5900d0c558130774568395d85575390f54070b674f9963e44ee66cbe4c4802044bfc22cd49b63bc448b7199d465417d645bf42a245bb828f450e92ac4360c3c24050c54d3fcf2ce53c16750c3ba04c273b576e79397b9893390673e138a4343738821eb73774819d36dcd79e36b14d6736044aad35a2d5933504006b34024d1d33b18bfe314c31cc30b2c7b42cbd14d92991ae7d28e5dd7c2832f9f62800360325bcf4cd2210b0c21f8672b61d67f77f1d09f6e11bce423c19a50bc1192a23c117468ce1165fe7731650205a14ef6d5d13ce79ba0f8615460f6bdd990e10540d0cec3d0008e9c98a07f2e62c0633712f058fe46505345356051d966a023a23f0
  | 5, 1 => 0xb062755bab52b9b8aa3fc014a93b3f04a79d4384a639c9f0a5ad1993a103b5d7a0d17ad1a05c4fff9f84c9c29f51626c9e105a449b67e9f39ade7bad994d0ae7989ec6b29725645b941b522a8ea63d668e7eaa248db253fc8c433b9f8c0fe4ea8bb319d68a14baeb8812dea187e9e35187dd27ad85850d468463ee5682bcaec580878d267fac8a517f8c5dc57bde9db27ad5f7c979aaad7779284dd678d75d9776db37c776c70ef674d1507e74bf80bf746efffb744bb615714c0c1c7026a4b66f48c86a6f435b016c6afc2e6a51b0296882faf86813567f67d2b1806595cf7464b0ba1963ca81016200787a5fb5d0f35f9de47a5e1913755d5752135b5a87be
  | 5, 2 => 0xffdba510ffbce903fd0076c5fba9a500fa8087a7f9be67b3f7aee06bf7221c5bf6a1ebc0f581552ff1dc0847f11eb8a4ea35e979e8bd0804e6e24003e2fb5f26e2b9b57bdde198c0ddb8521ad975ad84d2cb01a8d1cfcb09cf6cc942cec1e1d5cdbdb488ccebb1b2ccb19334ca4986c1c6a69a68c4751480c40dafefc20ac5b3bca2d123bab5a457b9af7d0fb6efb193b6da7126b1f865d8b1ef0574
  | 6, 0 => 0x3f42ac8c3eeadb903d6e2c573b576e793b28c1d23adc66a73aad9414388ee98c3752c90a37397a4e36b08dcd3645a9003602a4dc35ad773a348c761633ec86d533bd14233321440532320ccf31b0149c30d6ffe22f9f757d2ece6e812ca0dbd52ba0e59d2ac37c4c29ce8d8626e19bf926cd203e242661d823f7e92423941d5b22bc7a4a228b45be21de4b0821c360111facb8561ec7ac1f1e8492181bd883b61bb76bd818d17288140214ae137fdc2e117b9b0a115886ef114bc4d2112d08c51095e27e0ffda3820f7bb9480e7023560bf0396e09e86dfb09bd602108a447d60641460f0628cfec05427a1e053fdb7b0534535602ef017b02b33bc60248eeed
  | 6, 1 => 0x8946020787659d5886e30040855cdd6b80538a1c7ffebd7f7fa40e6c7f3856a27df55b907cb1d1a97c8fff5c7c1ba1ea7b86ccb67b34c34d7a2ae742794e7baa7620d9db759fbe6d7459c6297436c2fc73f775a6735d5bff71f6c462719924807167d63b6f76ad576eef96c16ecdfdf56e5434c46dfce96c6d13ab906cee0d7a6ccdcd166bf371d96a6fe817680be3aa67cd6ed167243b136716144b64d1e9f4643bcb1263675adf626ee82d6199633c60e5074d5ec168625e850c2e5ba028a85ac8c95f5929e4ca5580c95555659c3d5290905450d3c35450ae33c74ff9332d4c7768a74c17aa6e4b8a6aaa4970cc8e460f770545dc8d8143aa6ef040f974af
  | 6, 2 => 0xd1fce4d0d0d157b6d08351f3d048b0d9cfc0bdb8cf73437fcef53eedcc33711eca851d4cc8a5e75ac6174aa0c5ac41f6c066cd23bfeb6912bf5f40dcbdcaf761b98a0a69b942854cb8b5244fb83c4765b7a9e9b2b6522288b5e2d600b5005bf3b37fd439b317d927b2fcac0fb0b497b9b0ae5d8caed0c2c4aaf6fc74aa98da92aa0e7879a892be35a8640d78a848e060a835d8cba8076183a7cbb452a7a8cba9a6972a93a58c2fe5a426fadaa3a686d7a2328642a145a79a9fa9b1759db35b619d6ccf699bc5e5059b5d598898cbe07998c5d9dc9812195e9774e46f915af28d8f977ff88f6d2d8d8eb098a68db76d598d9cd6c78bf6bb2a8a37eba789bd03a7
  | 6, 3 => 0xfd811e5cfd31b98dfb1f86a4fae0e8cefaa79ad1fa8c0fccf9289e59f90d7141f90255f4f71d06d6f69f542df5a92930f3adac55f365579cf34f8eabf01f3dabec8120f5ec224d2aeaf55d81e8457dafe645f105e4de95fbe412e5d9e36264dde35cd0e7e1e8a0f2e1ccd6d3e19511cfe179e4b7df139509db51547dda270f2ed88bb121d7c2ee4fd628af5ad4683e24d223bf7f
  | 7, 0 => 0xec19ac9ce9475e4de2354b11ddfd62dfdb303c9fd0d157b6bcaa8a54a7be4e76a2db35a467219c70578aea253c08d0233b576e792c66de4114f99a1c14de6d040bf0396e058847cc
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x80202000184040003081800021010301c4000000001804051000488520000000006853248000000002800c91018010a400d02148000000000a44c42000001c20285204800000000021402200000042060032440c14071000000000262988400000000110a07100204062000101c400000384000020881800c4101
  | 1 => 0x18a200003244000062881800c1103001882000010440000408800000610000182200000284000001080000851000100c401012148010a031000180a2004880c400d12148000007081a040e200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x1522144d23c61803414503ce18d30b2892071461440c2040
  | 5, 1 => 0x7c154078619374d14371b69515521934f3185d618a055551
  | 5, 2 => 0x8d351b34821f88131729678b44d32105e75c4a0554746198
  | 5, 3 => 0x2883486c65413c654a2d720125809238d54f5514de54d448
  | 5, 4 => 0x5574812859d49a579c25214326171739100201b0085463a4
  | 5, 5 => 0x6195589554
  | 6, 0 => 0xb2d0a9180b1e2d721108b20650da2ba955e8a48182088468
  | 6, 1 => 0xb115cdaad36845156a5e8bc8a1da0a35721e446b17b28b95
  | 6, 2 => 0x5cdab11863517465d15d11970972cbc084557a85d5b02842
  | 6, 3 => 0xa02a4d0885c22eab0246c5e1beaa08ac2a46aa8868528a5e
  | 6, 4 => 0x3e975da7206c5d72023485d504d4513ec5c85cd3514513ed
  | 6, 5 => 0x469b94a6a0973d744d197286ad145719ca0aa618460680a8
  | 6, 6 => 0xa8a291cdc09120852a36ab2cc97b11b08041cd1091a5c5e8
  | 6, 7 => 0x6b175d1
  | 7, 0 => 0x44d34d5d734d34d34d3515d744d
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_39 roots_39 7 s ws hint
  | 1 => checkCutEntry dom_43 roots_43 6 s ws hint
  | 2 => checkCutEntry dom_45 roots_45 5 s ws hint
  | 3 => checkCutEntry dom_46 roots_46 6 s ws hint
  | 4 => checkCutEntry dom_15 roots_15 5 s ws hint
  | 5 => checkCutEntry dom_14 roots_14 4 s ws hint
  | 6 => checkCutEntry dom_35 roots_35 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_14 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_35 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z5_80 : ∀ i, 80 ≤ i → i < 90 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 80 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 90 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80)))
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
private theorem z6_80 : ∀ i, 80 ≤ i → i < 85 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 80 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 85 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 15 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 0 = true)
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
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 9 := by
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

theorem low_47 : Lower dom_47 roots_47 goal_47 9 := S_47.noCircuit

namespace S_59
def pairsG : List (Nat × Nat) := [(0, 2), (3, 2), (34, 2), (3, 11), (3, 35), (8, 10), (9, 11), (26, 10), (42, 10), (16, 18), (19, 18), (26, 18), (50, 18), (19, 27), (19, 51), (25, 27), (26, 27), (33, 35), (34, 35), (41, 43), (42, 43), (49, 51), (50, 51), (57, 59), (58, 59)]
def r1sG : List Nat := [0, 3, 34, 3, 3, 8, 9, 26, 42, 16, 19, 26, 50, 19, 19, 25, 26, 33, 34, 41, 42, 49, 50, 57, 58]
def r2sG : List Nat := [2, 2, 2, 11, 35, 10, 11, 10, 10, 18, 18, 18, 18, 27, 51, 27, 27, 35, 35, 43, 43, 51, 51, 59, 59]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [64021738947074]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 4 => 1
  | 5 => 20
  | 6 => 8
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x5c163571
  | 5, 0 => 0xf9f6c8a7f508459ff009d10fec490353cf7a8456c9e93b37c62be9b5b94e8442a35c853d8d9da83e7d3bef65797e9de35db4a34c434df46743491dd841b5917139760cc41c30686f1c2b91e004289bb0
  | 6, 0 => 0xcf831c9dcf7e460ebc640ccdbc5f363e82cd38845bafac8c3d5622630d6ebd47
  | 7, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x303030303030303f0f0f0f00000000c0c0c0c0c0c0c0c404040404040404f0f0f0f03030303f0f00000f0f0000f000f000f000f00808080808080808
  | 0, 1 => 0x50500000505f030f030f030f03c0c08080c0c0808f0f0a0a0f0f0a0af0f03030f0f0303f0f08080f0f0808a0a0a0a0a0a0a0a505050505050505
  | 0, 2 => 0xe0e0e0e0e0e0e0e707070707070707b0b0b0b0b0b0b0b
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x188204
  | 5, 0, 0 => 0x330293a8c4149d4c2724ea6104b15308258298254bd4620952a6138a95304ad4a99812814cc0950a6585275328254a984101d4c20a0ea6104a45
  | 5, 0, 1 => 0x328250299612a54c20c0ea6106405
  | 6, 0, 0 => 0x1841281406104a85308254818c2095286019812a54061052753082549d8c20c8a96
  | 7, 0, 0 => 0x6104a95
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 34
  | 7 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x554130ff84412aafb3d551984ff49b2f87fa033313c000641a
  | 0, 1 => 0xa0092eee2f8682f935ebfedaf5ff70f87fa6955c8b5551ba5
  | 0, 2 => 0x7fff77bff37caaae67b
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7f90043fffffe001fa7ff2008787f8033343d1ffe058
  | 0, 1 => 0xd3e6687a3fffcb1fffe58f0ff007fff963ffc0b0001fa7
  | 0, 2 => 0x7fffffc003f4fffe058
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 19 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 19 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 19 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 19 then wireAt i else 0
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
  | 4 => 6
  | 5 => 43
  | 6 => 31
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd5e280deb5d6a9d3b5d1d3444487a4c0420339c2050860a3
  | 5, 0 => 0xffe94be8f555edf0f10ed17ee296860dddc13115d8cbbff0d627d8cfd6230240cc364828cc317199c9f14586c91fe863bb78fa15a57b7dfea576a76f9b7d6c7d8e23c44981147061810f99d27f80640f7c2e939563c3714f63c12f4e625468be5862d8175314be435194a126518fca974d507cb84c9f30014c9a5972480b13b73dc4b5973dbfdf083cf358743cee81e531a80ded2f4c6a262f4793971390a3970f0260ba0d41005004debd0d
  | 6, 0 => 0xff8168a2ff13f26aebb17d13e4fac21bdf9b2bafdd329d31c093b47ebb341e12b5f0be62a967b5099d544d899374a8b29113e5438c1e741e89a9dbc07d6da2187d43f9b47c729c917a230fa478f12a1a771306257407ca1a6ecbae436cb2dc48638b81de4638bc0343cbfcf315a71cec104786800f0260ba0bb58c45
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xc1102061020000240101401020210202101000010610102100000000610040100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x203210
  | 5, 0 => 0x4b96c2962822b1503a87587964876542
  | 5, 1 => 0xc2cc1b8703b
  | 6, 0 => 0x22a5555525aa2aa5a52555aaaa2a552
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_35 roots_35 5 s ws hint
  | 1 => checkCutEntry dom_43 roots_43 6 s ws hint
  | 2 => checkCutEntry dom_27 roots_27 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_35 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z5_16 : ∀ i, 16 ≤ i → i < 20 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 20 → Z 5 i = true := (range_split z5_0 z5_16)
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
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_59 goal_59 := by
    have h0 : isConstB dom_59 goal_59 = false := by decide +kernel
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

end S_59

theorem low_59 : Lower dom_59 roots_59 goal_59 8 := S_59.noCircuit

theorem low_61 : Lower dom_61 roots_61 goal_61 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3333000033330000, 12, 28)] (by decide +kernel) (by decide +kernel) low_45

theorem low_62 : Lower dom_62 roots_62 goal_62 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5555555500000000, 2, 34)] (by decide +kernel) (by decide +kernel) low_30

namespace S_63
def pairsG : List (Nat × Nat) := [(0, 2), (3, 2), (6, 2), (34, 2), (3, 11), (3, 35), (4, 12), (5, 13), (5, 37), (6, 14), (7, 15), (7, 39), (8, 10), (8, 12), (9, 11), (9, 13), (26, 10), (42, 10), (28, 12), (44, 12), (30, 14), (46, 14), (16, 18), (19, 18), (22, 18), (26, 18), (50, 18), (19, 27), (19, 51), (21, 29), (21, 53), (23, 31), (23, 55), (25, 27), (25, 29), (26, 27), (28, 29), (30, 31), (33, 35), (33, 37), (34, 35), (36, 37), (38, 39), (41, 43), (41, 45), (42, 43), (44, 45), (46, 47), (49, 51), (49, 53), (50, 51), (52, 53), (54, 55), (57, 59), (57, 61), (58, 59), (60, 61), (62, 63)]
def r1sG : List Nat := [0, 3, 6, 34, 3, 3, 4, 5, 5, 6, 7, 7, 8, 8, 9, 9, 26, 42, 28, 44, 30, 46, 16, 19, 22, 26, 50, 19, 19, 21, 21, 23, 23, 25, 25, 26, 28, 30, 33, 33, 34, 36, 38, 41, 41, 42, 44, 46, 49, 49, 50, 52, 54, 57, 57, 58, 60, 62]
def r2sG : List Nat := [2, 2, 2, 2, 11, 35, 12, 13, 37, 14, 15, 39, 10, 12, 11, 13, 10, 10, 12, 12, 14, 14, 18, 18, 18, 18, 18, 27, 51, 29, 53, 31, 55, 27, 29, 27, 29, 31, 35, 37, 35, 37, 39, 43, 45, 43, 45, 47, 51, 53, 51, 53, 55, 59, 61, 59, 61, 63]
def mpG : Nat := 0x3ffffffffffffff
def pool6G : List Nat := [68437049213442]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 1
  | 5 => 19
  | 6 => 238
  | 7 => 280
  | 8 => 100
  | 9 => 13
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x89d699d3
  | 5, 0 => 0xfe51bc8bf8f21483f7eadf88e00a532adfe67b1aded3260edd4de4ffc5af32f79ba59acc96aa72b593e39fb082b4ac0c782257935f2419404c2bf8e2348d46da3237b3a71d7bcf0d16d8966c
  | 6, 0 => 0x3344c7063332991332e34922327ae4c032530d613213d6983184d3c6311454c12fe60b892ed7f5742e8ec1fa2e30774c2df140832ceaa3d02b533c94298c2afd296d4a8a28a7976527f1c1e22788d4ea26742b4d250d5e0d23663ed522d9049a2293111522730c9c22517f55223cdded21e4baa620b30561208371671f5aed031f1bb63a1ee411001bbb8f041a5d05ad16b99ca3169c18771691c5441681d50716528e7b15e99406155e4487145067ea12cd79dd109e6abb0fb6a8a50e79a70c0bc78ccd0b9e49980ad342d9098b4b43094c15f0080a3e6d054c2c580399a4e60368fe93035a6e1d02d08e5101fd3cbc01f7e56501b60b0f001b1c230001e57a
  | 6, 1 => 0x710069cc6ef64fa96edff95d6e619e266dc83cce6d5cca0a6d0c4fc36a4fe19869311f1d6929058e66b4b16866757a9f63e5a73062be0f43614ba6a15fc8b8945e2481445d46c92b5d2d325d5c558ce35806500257ce81905638febf5602fb775588cf035384581252de306d52b12f9052a05609512a565f512886a5508ae5644e3b1cba4dccf00f4d8db9464d6fd7004d67bd714d461be34c7fdca94c79d8284a993d914a6c951f49f1bf6949b288a048abebed46fcc72643b517874235736a41b87be73fb90f323f5beca63f2786f23e9a4cb73e12c7723c44b9843b159e6d3a77b6a238a46f0e383ef5c93638913a35673e8834dcdb0434c99d473371cfdc
  | 6, 2 => 0xc0c020cbbf39b040b5525750b548041db508cd54b3faf0b7b306a6c3b1e7e448aefad447aef9eb13aed77a6daa7dcba6aa548871a80254c9a5acd7c4a24fe3bfa210acf6a102d0599fdfdf129eefc3ea9ebc5f909db3a5489d92c3249d884b219c86a0589c1a15d69bd15dfa9976cbc396269c2b94bb9103947c5a3a9338a2f692694dcb8ff6cb368d3ea8b88b3e6bf28aff35298abb84ea8ab797c689f1588c898984eb891e12278819a0e885f4111c84ecdc2184ab01cb833bb76a832e7bcd81d819bb8058cdb97fa6ef4d7e350ecb7ba444217b8a00b17a06a67a79bf63cc784c3d1076a805ae753e909473aa0d1d730619a172fbf0be71ca3953717d609b
  | 6, 3 => 0xfefd666ffee322fffedc844bfac08ceafa71cf93f4dd229ef1e0bd1ded935b9aec48f650ec2615d9ec054611ebeb02a1eb361b82ea175907e73dd243e649884fe6369d48e5f4c2f2e5219532e321dae2e263b4acdf7ecff2d92df57bd6ea1166d5d20fc8d597d25ed445b1e5d37fdc20d244b3f0d19ad00fd029ba84ce9c4a62ce5610eacd8e344dcd61c6f6cce6b625cca77f5ccb99a2bfca98c28ac8606e88c7bf3bc6c21c7daec1f211cac1b7d1a7c18f4373c107be2e
  | 7, 0 => 0x3935d582380acf453722863a35dc57f13582312934de44863403b3df33e91023327951d132681bf42ed7f5742eab881d2e190f1e2d30d8b82ca016f22b7d88e72b0c54332a20277c290c466228641b18285ba57127b49de5270591c125c5372925b0202125651281254c9360246a0b8a23497e702304dae022517f5521a95e26219084c61ec8714f1d748d651ba9074c1a4e167419ea89b319dbde1c194a9f681948027b1929eff618917f9417ec8ed5177bceed161b60761227f09d11b2f34310deced50da2053a0d2f75e70c6465da0c1b94cd0a0eeb5708a8c36d0875c2bc0849753605dba0bf04cd92c70414a87703fa65070370d01e0129179e009978f5
  | 7, 1 => 0x70be61217044bd277023d77b6e8009976debd47b6da936f06ca5bfe46c66891b6c1d04006b3e29a069fc64d769d5be7169cae707687dd016687c2b7f670425a964a6aa8e64770da461db876d61d9161e6188f9805eb0206a5d915def5d2bb71d5c4850ef5c1f581b5b791fcb5a757c2359d8d2e5596ec7da589b9a1a578a7e9756d3c2555522f6105511610f50e477c750a540fe505da39b4ee29ddf4a993d9149f49aab49da573b48f220d5479349764646e00c461a3f50454cfb22441ced8e43f4158c43ec44e64385216842e11d4e41f65a4241d015d24136cd1a40dbcbde408708d23fed531a3e12c7723dbce0d53d51cce33d3c97f43c10696e395018f2
  | 7, 2 => 0xa4fed8aea3b4a789a383d1a0a3731f65a317fe4ba2a0c66fa214873fa0a58af59f846c869e5912e49dcc04319c1ee6b29b3dde339a78a26b9a47073599ee303598df764f9826567b97e6f8069782526197680ef19714869994c22cfc948e882d94872291942d0a49925e15e891f301f691dee97690f1fd328ec5f6a58ead3fb68dd70a958cc44cce8cbfde288c2048b48c0605448be51f988bbc70aa8b47735089a6aaae88d0977b87c2898386489b97856cdd1484e442d8843f1833841cbaf981e71ca881a2966481414c05805299318032d8127d4a419d7d05502b7cbd2ffa7ba6c6d47abd97ab790b409d78ecff3a764a933975300ff7735d3d7c72ab5f4f
  | 7, 3 => 0xe8391ceae698fc90e6801e89e4d830d8e4ae95b3e1d5d790e11dd067e08654abde1706d8da383ba1da36c061da0a530ad6951e9fd68851bbd5be448dd4f3ce44d4d98ad4d37fe0b5d36d52f2d2ca2b1fd1c60fa3d11efea4d10eeb0ed0794eaecdb04a42cd8e344dc861da35c7fe728fc6d9a3e1c6478a4cc3f04a81c255bebbc1a1f633c146f4f7c107be2ec0c020cbbff9e191bf1c6dbfbe994a1cbe76f384bb49c479bad3d682ba28212eb91842b7b8592ccdb792a617b67cbc80b57ac8adb5170810b20e28b8b177d426af470c66af16b136ae7a07f8ab185bc4a9d8de5ca9b4fe63a9b29622a8d0e661a89c5652a8812645a748a056a7021b01a54213c6
  | 7, 4 => 0xffc7aef9ff015d21fde8e296fdb13b06fd68a7d9fcdf1884fc8368a0f9552142f9008fb6f82506b3f6b5bc52f642186cf4c241aef4081177f2f21463ee4da33aed80ab62ed2ee0bfec882d19ec55144bec3a96cbea1a58a2e9e17778e963620f
  | 8, 0 => 0xa156df129e9b8e0a9e86591b9a7f96a9992a250998c6984897e41072967edfc892427637907613238cc74a0e8c0b847c895dd9a188a3b6dc85b3ccb1811277057c22c8557a51c3047162e77e70e422b06e04382c64d6e24c60c081b75db7a25f5b176020555e780a509f8ca34d8457f24c8d80f44a6cd03a49e5240846e757da46cd9c504488eff643cfd0223f0ac68d3eb72f933ce83b323b6b92a33a1aa6c2386dc675382614fb376a4f6934bca48e2d2b64b729ac839628910cf82781934224f1d90e22b3913a2290b61e21f40ce01fe30b431c1160c61ac2a53e1972832318bc18ae17c67da716ed244d141f8fdd10af57190ba05b630afc574908012779
  | 8, 1 => 0xf85e47c0f8350b36f33cc31df24622c7ef2e9b0fef20cbbcece046c1ec854585eb8687bae4386609e3cc9162dd44ebefda5501c4d1c37e0ecef2f817cdef810bcd52d7cdcc2257dbcb41d630cad7f953c88323f1c58557c3c3254894bf75efa6be620e8cb6ff2650b65b2236b35ff266ab7128a0a8fc3611a888922ba77db8c7a708bb6da64e8b36a3bd12ada2258d05
  | 9, 0 => 0xf92dd199f61649e1eab44034d43a869fbde6d522ba47a138b749d50a8f8b65ae77cbd18262a89ff74dcf06ac3e51fe3b3ba45360
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ffff0000fc00fc00fc00fc00aaaaaaaaaaaaaaaa0303030303030303ffffffffffff0303ffffffffff03ff03f0f0f0f0f0f0f0f0a8a8a8a8a8a8a8a8
  | 0, 1 => 0xccccccccccccccccfffffffff3f3f3f3fcfcfcfcfcfcfcfcffffffff00000000ffff0303ffff0303ff03ff03ff03ff03ff00ff00ff00ff00ffffffff03030303
  | 0, 2 => 0xf0e0f0e0f0e0f0efff0fff0fff0fff000ff00ff00ff00fffcfcfcfcfcfc0000fcfca8a8fcfca8a8ababababababababf3f3f3f3f3f3f3f3fcfcfcfcfc00fc00
  | 0, 3 => 0x555500005555ffffababffffababffff0055ffff00555555555555555555ffffaaaaffffaaaa33333333333333330f0f0f0f0f0f0f0f0000554400005544
  | 0, 4 => 0x505050505050505ffffffff00030003fafafafafafafafafac8fac8fac8fac800fc00fc00fc00fc00005454000054545454545454545454fbfbfbfbfbfbfbfb
  | 0, 5 => 0xffffffff00110011ffff00fcffff00fcfff3fff3fff3fff3aaabaaabaaabaaabf0f1f0f1f0f1f0f1ffff0005ffff0005ff33aa22ff33aa22c8c8c8c8c8c8c8c8
  | 0, 6 => 0xff00fa00ff00faaaa8aaa8aaa8aaa8ffff0003ffff0003fcf8fcf8fcf8fcf8ffff0101ffff01010307030703070307ffc8ffc8ffc8ffc8ffccaa88ffccaa88
  | 0, 7 => 0xfe00fe00fe00fe00ffff0033ffff0033fffafffafffafffafffcaaa8fffcaaa8555455545554555400fe00fe00fe00feff01ff01ff01ff010005000500050005
  | 0, 8 => 0xff00fa00ff00fa00ff05ff05ff05ff05ffeeffeeffeeffeeffffaabbffffaabbffff0011ffff0011ff00ff05ff00ff05f0e0f0e0f0e0f0e0ffffffff01010101
  | 0, 9 => 0xffffffaaffffffaaffccffccffccffcc0055005500550055cccccc88cccccc88bbbbbbbbbbbbbbbb0101010101010101f1f1f1f1f1f1f1f1f0f3f0f3f0f3f0f3
  | 0, 10 => 0xfffcfffcfffcfffcfffffafafffffafa0033003300330033aabbaabbaabbaabbfffffffafffffffafefefefefefefefeff33ff33ff33ff331111111111111111
  | 0, 11 => 0xfca8fca8fca8fca8ffaaffaaffaaffaaff11ff11ff11ff110000050500000505332233223322332232323232323232320003000300030003eeeeeeeeeeeeeeee
  | 0, 12 => 0xcdcdcdcdcdcdcdcdfffefffefffefffeccddccddccddccddfffffefefffffefeffffeeeeffffeeeeffffbbbbffffbbbbcc88cc88cc88cc88ffffffeeffffffee
  | 0, 13 => 0x110011001100110000111100001111ccccc8c8ccccc8c80000005500000055f0f5f0f5f0f5f0f5
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6080804
  | 5, 0, 0 => 0x101c0802aa20494021546092604928c16248805101c49100a303862201440720042a83040478551c2038900a0c10d0215440b1204028c16280805101c50100a0c409020144070c04028304042845
  | 5, 0, 1 => 0x20493021544072c240282101c0805
  | 6, 0, 0 => 0x101c6860215860712350126186c3010a11860d0214a9f6187848d024986070c04792618744810a698607143409c618249810a69860714340926186c29a32558609023c298604203811e15860b023c2956181c48f0a5d860712440046
  | 6, 0, 1 => 0x181c5011e4986071a1539561824085087d8607020021564c1c48d0215860b12352856101c48d0271860b12047806101c48d0249860712352056186c4812411861b12348856186c6810a8d8609023c2a261c203890a118607120509a6
  | 6, 0, 2 => 0x18a44810a6986070c442846181c085348d84070c04785618349810a55861e12047926182c6860215840714340856181c30100698616123429f6181c48d0249861d123c2996186c5010a1186071aa02956062048d02158607140479c6
  | 6, 0, 3 => 0x181cb090011860712449046181c4a80a11930712047856101c4811e71840712047926181c6814255860712153846181d68a1a15860714340856186c08f0a8d860b123409c6182c48d0249860712340ac6181c4ab1e15862a12047856
  | 6, 0, 4 => 0x181d8891a15860714442846185848d2615860b0c047856101c5011e1586071204792606204811e158630120429a6182c50d02158609260428465e1c4811e1586074a14215618b86810a8d841b12042846187848d021586071244e046
  | 6, 0, 5 => 0x181c48d6815860702702156181c0920855840b1234085618cc48d02158607023d0956181c6910a558607123c2b26181c5011e1586072c246a16182c4811e71860b12047926181c4811eb1860d0c0429f6181c48142118613023c2956
  | 6, 0, 6 => 0x181c6865015860712342b86181c085088d86071a182a7618c048f0a6586070c040046182c5011e1586070c04e1a6186c08f0add80080e240805181c4816c6984071244284618d448d021586090a68c9f618b808f0a8d861e12047856
  | 6, 0, 7 => 0x1c203891a1586071a180a16181c5010011863512047856181c6810ae9860772340856101c0850855860b12442846102c4811e15863312047856181cb09381186072c249046183498602158606023c29f6181c48d220186071a040236
  | 6, 0, 8 => 0x101c4810011a00712340856184c3011e15860712949046181c6a50a8d8607023c0236186c8810a5586077e0429a618f848f0a65861b12340926181de890a1186070c942846180429a2a7d86072c28284618f048d0215860712340bb6
  | 6, 0, 9 => 0x186c4811e49860f0a64a9f6181c4811eed86070c04e046181c3012411860714942846181c3011e8586071a188856181c08f0ae9860772047856181c4816c1184072c24284604203810a11860b02142156181ce1a3255861b14340856
  | 6, 0, 10 => 0x181c501241186071434885619104811e15861b14047856190c4811e15840712942846182cb090a11861b84047856181c4c10a69a00712047856187448d0215860b12040046106c48d02158607123489c6181c48d224986071a04e236
  | 6, 0, 11 => 0x181c4811e85818812042846182c4a50a1184071204e046101c4812411840712348856186c4910a11841b12047856181df810a118607023ce236181c681245584070c042846181c4a02411861e12049046181e289681586071404e046
  | 6, 0, 12 => 0x181c50d020186075a282846101c6810a55860714042846186c0850855860b1204e046182c4812411860b12348856181c08f24558609220429f6181cb091a49860b0c042846186e3810a6986078c246856101c5010a11860712049046
  | 6, 0, 13 => 0x101cb091a15861b2c242846042038d0215860b1a042956181c080345584071234080618f84811e71860712352926182c5010a11860712364856181c4a00a11861b0c0429a6181cb0a1a15861e12042846181c48d9015863012340856
  | 6, 0, 14 => 0x101c48d4a15840712047806182cb091a15860b12340806181c881385586091a042a2618f848d021586075a242846181c6860249840b12042846181c50d4a15860714047806181c88508558407023c2956
  | 7, 0, 0 => 0x181c6860214d38018f84811e1586079c2409c34e30e89023c2cd7181c4810a6a6b8c0e2488f0a11c6071a042842ae30d89023e60570030386023ce30c0e284811e15c60b123408f0ae303891a9429a7181c4811e00d3801824785327d8607123e58532e30389023c2ca7
  | 7, 0, 1 => 0x181cb091a14238c0e440853455c607123408008e303891a04e1a7181e70922042b8c9c2408f0a7dc61b2c2408534e30389220479c7194cd89023c2b8c0e2408f2415c00c0e04e1a2ac30389a4054057186c686023c2b8c0f444853465c607123c2d032e3279b123c2997
  | 7, 0, 2 => 0x181c681b014ab8c0f3848f3865c607123c2999ae3048d023c29f7181eb891a05b38cac6e3811e15c6071a047802ae303d1023c2d5700303910214ab0c0e2408fa815c00c023c2953ec303811e142157186e7091a042b8c0e047cb0a55c00c0e2468124c30d891e14d197
  | 7, 0, 3 => 0x181c4811e00238c0f744811e15c61b1204785b8e303c513047857003038f3864ab0c0f1448d0215c607023c2d02ae30389023c2db7181e889023ce38c0e240853569c00c0e286810ac0061b1a042956181eb891a04038c0e246810b65c6070c0478534e303d712042847
  | 7, 0, 4 => 0x181cb091b602b8cc06c4811e15c61b023c29a2ae3038d4a3c2957181e8891a042b80101c48d0215861b1204785aae0061b12042846181c48dbe042b8c0e5848d1e01c00c0e2408f24c303891a3c2a77181cb091e14238c0e240d80a11c607bc25a0f0ae303891a942847
  | 7, 0, 5 => 0x181c4c8023c2b8c0f14481c215c607129478508e303891a04e047181c48d0248238c0e246811e85c607132c29a32e0060714047856181eb891a942b8c0f5c4811e01c6071204785b2e0061b2c246856181e309023c2b8c0e343010a11c6091a4c08f0ae303d712047b67
  | 7, 0, 6 => 0x181c4810a693b8c0e343011e01c6070c0478508e30389a40429a7181eb891a04e380181c4910a1180080e2408f0ac3038a1a042847181c4df023c2b8cc46c4811e15c607132408f0ae3038d023ce157181c7853464ab80182c48d0215800c0e2408034c303891e14cd57
  | 7, 0, 7 => 0x181c0cb0a68ab8c0f3848d0201c407123408508e327301204785700303892204e30c0f384810a11c607120479c08e30389023c90470030d8d0c042b0c0f784910215c00c0e25a0f0ac3038d023c2a37181d2810a68ab8c0e34301b015c663362408534e303892204e1a7
  | 7, 0, 8 => 0x181de891a3c2b8c0e24085356dc00c0e1808534c3038d0c947857181e8890270d38c0f5c4811e71c00c12340853ec303bf03607857003038d0200ab0c0e246819615c00c0e042842ac3038a023c28470030d890a68cb00182c4811e1586072c2468f38e30389b014d197
  | 7, 0, 9 => 0x303890200230c37384810a69c66436246810ae303ce12352857181e709023c03880e2408f0a11c6071234085a0e3279b123408571876f09023c2b8c0e284810a11c60b123408508e303ce12047b67198cd891e14cb8c0f486810a55c6070c06c0f0ae303891f842997
  | 7, 0, 10 => 0x186c491023c2b80186c085345586071a1808f38e006071a94295600303811e00ab0c0e269010a11c607123408f6ce006072c246806181c0d80a68ab80181c48d5015800c0e246854ec006072c242846182408f0a68fb8c7c2408f0b55c63e9c2408f0ae3038903947857
  | 7, 0, 11 => 0x303891a050b0c0f3848d0271c60b120478508e303811e153957181e7090a68cb8c0e246810b35c607123ce1a32e303d2023c2957181c4c1b03c2b8c0f144810a69c6072c2690d0ae3038902482847186c48d0214d38c0e252011e15c6072c2409c34e006091a4c0856
  | 7, 0, 12 => 0x30d8f0a64ab0c37444811e15c607b03c2992ae30389039c7857003038d0270ab00181c29a32558607cc246810ae3311b120429a7186e7091e14cb80181c4a50a1186077a2408534e303bdbc2468571990d89023c2b8cc66c08f0a55c61612047853ee303811ea02957
  | 7, 0, 13 => 0x181c4811e72ab80181c4813811800c0e2409208c0060712047a1600303891a442b0cac6c4810a69c607bc2408508e006071a042a36181e2891e14cb8c0f49f8d0215c60712352a80ae006071a180806181c48d4a153b8018744811e15800c0e1808508c30389d0047857
  | 7, 0, 14 => 0x30386023c030c362408fd415c6071a0429a2ae3038968047857186c4811e174b8c0e246810b55c60722047852ae30d891a042847181c48d023c9380181c5010a118607a22478532e006072c2469c6181f309023c2b8c0ec44811e15c607023ce1a2ae303d21a180857
  | 7, 0, 15 => 0x181c48d0200d38c36248810a69c00c120429a3ec303891a042ca7181c4811e16d38c0e2408f0ae1c61bae246810ae0040712042846181e906023c2b80181c08f0a8d8607143408f0ae30d8d023c2957181e93f023c2b80181de891a15861b1204785d6e006071a192856
  | 7, 1, 0 => 0x181c4811e176380182c4810a11800c0e24e1a32c303d7120429a7193cd890214d38c0f784853465c61b2c2468f0ae303891a4428470030d8922042b080e246811e15c00c0e3430138c30396123429a7186c4811e14238c0e2848d0215c60712440d80ae0060712340b66
  | 7, 1, 1 => 0x186e8890214d38cc66c48d0215c65636047852ae303891a070857181c48d02482b8c375c4811e15c6077a246a50ae30389023e5d07
  | 8, 0, 0 => 0x30389b03c2997181e2de120478580000607123409c600006071214d19600303de1234085700303a5023c2957003319b120478570030389023f08570030389023d405700006071a1808560030389023c2a770030389a4047857181e7094a047858000061b120429a60000607123528560030389036029a7
  | 8, 0, 1 => 0x30381b03c295700303892204785700006070214d1560030dce12047857181c4a5023d4058181c4a5023c2a78181e70903607858181c4d24a04785800303ce120429a7181eb891a0478580030389023ce1a7181ef09023c29a8181dede12047858181ebce12047858000061b123c2996181c48d023c2848
  | 8, 0, 2 => 0x303891a042847181e7091a0478580032b1b12047857181cb09023c29a8181e709023c2d58181c4d20360785800006071e14c95600303d11204785700303bd1204785700303ce123c299700303c5120478570030d891a0478570030396120479c7000061b023c2956181c48d0360785800303891a0429a7
  | 8, 0, 3 => 0x181e2890360785800303961234785700303891a06c05700303891a0478070000607124408560000609023c29f60030389023c28470030389023e58570030389220429a7181ef09023c2cd800303d71234085700006071204e1a600303de120429a7181c4a5023c29a8003038d023c2957181de894a047858
  | 8, 0, 4 => 0x181cb09036078580030396120429a7003038d0c04785700303ce120479c70030389023c2cd70030d89023c29a700303891a947857181c481b03c29a800303d1120429a70000607123ce19600303d7120478570030389023c2d07003279b1204785700303de123c2997181c4d21a047858000061b12340856
  | 8, 0, 5 => 0x303811e14d1570000607123408060030389023c2d57000060712042846181ef09023f08580030389032c29a7181e709023c29a800303894a0429a700006071a042956181e2ce1204785800303ce1234085700303891a0479c700303891e14d1970030d9612047857181ef091a0478580000607023ce156
  | 8, 0, 6 => 0x30389a4340857181c481b03c2d0800006072c246856181c48d023c29a8
  | 9, 0, 0 => 0x303891a04785700303811e14ab0c0f384811e15c00c0e2478532c0061b12047856181c481b03c2b80181c4810a698607129408f0ae3039612047857181c4811e14d380181c48d0215800c0e2408f38c303de12047857
  | 10, 0, 0 => 0x60712047856
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 53
  | 8 => 60
  | 9 => 53
  | 10 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc00ffff54000380e038023f000018c631fe20336c86318c60040f001fffffffffffc027fffffe067ff009c6318c784f03f10000001f8800db2
  | 0, 1 => 0xa5294a67ecc38fbfffff7e57effcde739ce7fefc3ffbffffc0042a0008ffc63ffff57c007e3f8fe027ff001f83e0f808ffc003ffffc6046af009
  | 0, 2 => 0x39ce7387a0fc0ebf8fe3fe33fffc407c1f07f7003fff9ce739ffbf0008e7000e7fe5436c86318c7f8c0fdb3def7bdf85f3ff179ce738063f0008
  | 0, 3 => 0x39c0000a8c937ff18ffffd5fdb3ffc1cffff5409379ce738077f324dffc63ffff5736c96b5ad6604cf1c139ce7387b0fc0ec00e500002a320c
  | 0, 4 => 0x2108420190cc027ffffc0046a0009def7bdfe6f33fdb70dc3799bcce360701c07f6003ff800e700002a024ce739ce01cfc09337bdef7f9fcfff7
  | 0, 5 => 0xfffff0011a80127ff073fffd50ffefeffbff8dffff146318c7f8c0cdb3c6318c785f03f17ff013fffd50009fac63f98957060210842199b00e36
  | 0, 6 => 0x7c1b07f7003fd8601807f880cdb2ffc03ffff54000798e639fbbf0ff6ffc00ffff54c0046719c60440f009fc3f0fe6efff8dbf4183f9f95cc32
  | 0, 7 => 0xf83e0f808ff0003ff02ffffd501c1feffbffeeffffdbfc183fff95cdb2e739ce01cfcc9301f07c1fd800ffef83e0f809ffc00404010004400009
  | 0, 8 => 0xf8360f808f70003e4f93e067ff009fdff7fffefffefbff1affffd5cdf3ffc08ffff540107e0f93e023ff009c4310c784f03e13ffffc0046a3009
  | 0, 9 => 0xfffe3fffffff6cbf4fd3f9fbffe3e0701c001500093694a0299fb30c325ad6b5fe333f7cc00000000403001c6318c785f0ff171bc6f1e17c0fc5
  | 0, 10 => 0xff3fcfffefffffbffdefffffdcff602c0b01810007046b1ac7f8c0cdf3ffffbffffffffdbffffffffbfcffefafebf989ffc705084210004c3041
  | 0, 11 => 0xe0380e7eafc36cbe3f8fffabffdb2fa3e8f809ffc1040021000002300958d63598033c6016b5ad6600cc1c000c030001000006f7bdefffb3cfbe
  | 0, 12 => 0xa5294a67fccf8ffffffffffbffffea729ca67fcc39ffffffffffffcffeffef7ffffdf3efbff5affffddfdf3a0280a66acc30cbfffdffffffffbe
  | 0, 13 => 0x802000040004100108000020c1069484299fb10e360001c00000009371cc731e57c0fcd
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffc00ffff000003e0f83ea83ff6d0fffffffe00336c000000000000000fffffffff002483fffffff83ffff0d6b5ad780f2bf03fffffff800cdb0
  | 0, 1 => 0xad6b5ae7fcd78fffffff5f03cafe0fffffffffffffffffffc150000920ffc00ffff000003e0f83ea83ff6d0f83e0faa0ffdb43ffffc150000920
  | 0, 2 => 0x294a5287f0d40fffafebfe83fffd007c1f055f0024bfffffffffc00920fffffffff0336c3fffffff800cdb0d6b5ad780f2bf03fffffff83ffff0
  | 0, 3 => 0xfcc93fffffffffc0cdb0ffc00ffff00003c00000007ff324ffffffffff0336c14a5294600ca1c0294a5287f0d40fc000000003f324f
  | 0, 4 => 0x1f0c403fffffc150000920fffffffe0f3bfc3f5fd7fb83ceef007c1f055f0024bc000000003f324f00000001ffcc93ffffffff83ceff0
  | 0, 5 => 0xfffff0540002483ff07ffffc0092ffebfaffa0ffff43fffffff800cdb0d6b5ad780f2bf03ff003fffc0000ffabeafba0031642b5ad6b98304e30
  | 0, 6 => 0x7c1f055f002483fffffff800cdb0ffc00ffff000003fffffff83ffff0ffc00ffff00000000000007c0000ffd7f5fee0fffbc3f5fd7fbfc0ccb0
  | 0, 7 => 0xf83e0faa0ffdb43ff02bfffc00100fffffffe0ffffc3ffffffffc0cdb000000001ffcc93c1f07c157c0092ff83e0faa0ffdb4000000007c0000f
  | 0, 8 => 0xf83e0faa0f39b43e0f83eaffff6dffffffffffffffffffffffffc0cdb0ffc00ffff000003e0f83ea83ff6dfd6b5ad780f2bf03ffffc150000920
  | 0, 9 => 0xfffffffffffffc3f5fd7fbffffeff00000001f00003eb5ad6b9ff35e30fffffffe033b7c000000000000000d6b5ad780f2bf035ad6b5e03cafc0
  | 0, 10 => 0xffffffffffffffffffffffffceff00280a0100000403fffffff800cdb0fffffffffffffc3fffffffffffffffabeafba0ffdf40000000000c2040
  | 0, 11 => 0xfffffffe0ffffc3fffffff83ffff0f83e0faa0ffdb400000000003100f5294a51803287014a5294600ca1c0000000000000003fffffffff3dfbf
  | 0, 12 => 0xad6b5ae7fcd78ffffffffffffffffad6b5ae7fcd78fffffffffffffffffffffffffcf7effffffffffccedf0ad6b5ae60cd78c3ffffffffffffff
  | 0, 13 => 0x308102b5ad6b9ff04e3000000000000003f5ad6b5e7fcafcf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 58 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 58 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 109 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 109 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 109 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 109 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 10 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 21
  | 6 => 997
  | 7 => 1964
  | 8 => 609
  | 9 => 35
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xccfcd5eec898d7e7c78f86dbc615f1f7be2e8fe8b92931d9b201cd0ba7dade6b9b54ef2b9a2f25a8920d0ff97eeff8786cd94c4b618926e5538458124e46059249aec3762f5473b2274712d710b1a8af07c87c5a
  | 6, 0 => 0xd6ec9100cbf84090c8406340c7fca1a0c7c8ec60c5c902a0c39e7220bf1f5110bb9b4aa0ba05b630b922ac80b78f2cf0b733dba0b5f40c90b4e29e70afc57490aee26ae0aeb2e650ae213d90ad3e33e0aa3b2750a624e4109f9184009178c1008d855470899b6f60890b7e407f1c28d07ca78aa07b28bc4076aee61075d9209070bcdf006e6900106a4af270629371905fcea2e05c3c289057f2a300576c92505613c1d0521c11a04daa53d04bd72ef04a32f7f0498680b0464a6ee03fe10b503b43922036d378f032e490f0308810602eb8a6a021246c701e2395e0187c6af0180f5a60154884f00b7a61c00b2690e00a0b27c0068a47a00293d58001cdb10
  | 6, 1 => 0x1e0698751dba49341d423dc31d331f511d15d06c1d0ba18c1cebf06f1cdfbdbb1ca8ccff1c54f8e81c51d1c41c2196471c04c8e51bea85751bb5997f1b9e9bda1b9888831b84586a1b77c4921b211b1d1a97ec0a1a64f7761a3c49a819c0e90c19a9f4a0195c3283193396201910feb118af80cd17cf673617c67da71790729316e08c6c1678d0541675787a165701d016412c5415cc0a7a15c8eab715a29c41159d7b50155ecb6614bb8afd143c9b25143901e31384cc101376d1eb12598119124104bc11f945ca118ac07110f9c0b110bbc7a40fcf09a80fa910840f576fe90f54ec590f1cea190ea940250e9aa4fe0df6d63f0de8cbad0dc001ce0da8ce08
  | 6, 2 => 0x2bc16cb32bb52fad2bb1f6042ba9dc9c2b6a58a12b449a4c2aded8142a836b2f2a5bed1b29d6cea529814f32294a549d2930112d2922c72c29212b5a290e566528ce70c728910cf82882dc5d2856ebc4284ff25e275b78492731224126ebcebe26af087626ac97f52664fa9226472d58263975c925f932c425d4a3cd25ba605d25b99fca25b02021259ebb5824744ccd2471487d241bcd4b23e7413723c31f2423c27a8d2361a14022e4ba402290b61e228285832250061b21f40ce021e5dc4521cb56d221a84b1b2192acdf212798ed2126f4562114834520e30937207806de1ffcf6b01f0e5d961ebd1c7e1e9aa9331e78fd0e1e70a6b91e58e8d41e57153b
  | 6, 3 => 0x3c151c9b3b3ff5453aff33043a98a80b3a7e649b3a7bea193a32a0c83a185d583a151ed139f2413139b87b0839997e94398ffff739255af538e72d1938d4177138d2852d38a105d8387212d13869b98a38386c23381319e1372d9216371bd0ef36e2633a35ed115435e62d4c357ecf5935074ac83484ff083451758434336fa533f3dbd233d88edc33afdaf833995813339927ba3387c5c43347b36533330e143332faaf330bd1fa32fc7e7c31e978d131ae91a83159209c3133f928312d4cba31088d69307cd31a300e2fa52f16dd022e9b80962e6bb8412e350ca62e2cc28c2da34c562d4c088e2d2371802c8262412c5e54df2c5df4cb2c17c80c2bf12ccd
  | 6, 4 => 0x4cfb89d04c80e9134bb440cf4b6882954b308c814b0c42ab4b045b324af946134a88dd784a6cd03a4a2bb5a049ee0aa948e58c7a48e4b99d48490d194843aa5e4802432547d91029476b24b9474fc30546c73d0e462b2e7245da43c845c96b7b45bf225c458a34b24542974f44e4bfc344e27377447c58154427b8df4418a12f43cfd0224390004642f96a0842c22517426ca36b4240361441fabde641e03b3a41d7788e41d015d241b2237740deb37240269ee0401fce323fdd15683fc18b553f83c2aa3f2137223ee2c4a23ec604323ebe14493e86536b3e1095c03db9e8683d9ab93b3d6902a23d6089e83ccc59643cc096733c473e6b3c394efb3c2d2b82
  | 6, 5 => 0x5b0ac83f5abe502f5aa40cbf5aa29fd45a874c4f5a34fa2459963db2597b3085597644c8596ec7da595c01585839aa92582ae33857330986573264ef571b80d25713625857013d6256458a8055d6650754e6a31254955f8e54846da7547079d5540d99e5540d898a53ea4c3753c2d239533d865d533aded0532475d05317ee9052da028a52c635ad522d06e0522a1f4c5210aad151c6ff9d51074fde50fc801050e44819508cbf0e5088ef99507b8bee505c66ad50464725503c55254ff4b7c24fb2809f4fae505d4f7123154f6981994f2e78884f083bd64ef442cc4edd1cc14ea123724e712c5d4e4fc7064e1d92c44dcf06ac4d8e97e94d5361564d2a2413
  | 6, 6 => 0x6a2b52936a22166e6a110f2369fc64d769904ec9694fe0066943a61968fc4ceb68eeb9bb6873034967f4e96a67efec7d67df283a678acce36737885f672c7d81671fc55a66d60a7b66ad06a56676594265bce8b2655df51465546646651be3c465121df26507161a649c0228647441466440749a63aaf1ac632bfa8563219c04630e4cd362cf3e8962b5999c62984a9461dab5626199c55a60c081b760bfc41260800ac75fe900fc5fbedbaa5f6aa0325f3c4d2a5f19c6fe5f16df6a5ef7ce255ebab2255eb484ae5eb0206a5e9db0a45e85ff285e836d345e1e240a5da3729b5cccf97a5cb1fe155c2909735bf4fbf45bf0e2135bea78f15b829dd35b5b8b7b
  | 6, 7 => 0x7a20303e79f9af9779df6c277998894b78cb70c17897f90677ea519077da16cb77a7d8e0778aed7b7763bd14774261b37720ead276d20d5c76c0602576a88c8d7645935476320f7975e95d2775bf554075b4b5807582c30a757c523f7499a925747a456a7436872572f6e4cf72f3ad0c7254704a7252af04720321e671f08e537159e78b710aa39d70edd17d6ff956066ee241d66eafdfa76dee4efd6ded31a56debd47b6de5d8936daf05fe6dac9db26d8a71ae6d3bb6386d36bf876d046f7d6d0375d16ce805ed6ce6185f6c9730676c5aedb76c599c326c4401d36c3048116bc9dc136b6f987a6b2ac9b66b02950d6acf1db86ac983f36ab6a0986a626b8f
  | 6, 8 => 0x8bc142e98b0013cc8a8e40be8a34f76c89d8b78289a0aceb897c50e5894831d089464f698925bcb288fcfe5588c5b79a8888c9e7887ae36888587884881ae44f87f6591c87f346a287ac960087599daa8694603285ea534985e35e8b85cdc3e484bd950884689b4d844e8ed683cb780a83b1349a837e2b938373aa1f83323dad81bfb1688169c1c0813a7a7280d7add680762ff2803589637fb1b1f77f6c39c97f3dbb337eed42a27ea73b917e7445947e3c279f7df9df4b7d49485a7d48b92f7d1774af7cff5aa67cb542597ca77d377c7dc9d27c72dc7e7c5b96547c504e6d7c2cfebf7ba6c6d47b66f6f87b3832d67a4c26297a4747457a3313d17a321256
  | 6, 9 => 0x99822d4a9955bff3992a2509991bf46e98d8bccc98c6984898b867ad9852c3d297dfe1dd97283f159698851895fbbbcb95b9be8f95997b3a94fbbb0d94e3193a9484de3b947ccf3b93eff52993b0be60936920fd934c359892d5827f92a5671592a2e1c3927996869269d4aa92247bbe9206db7191f5e98a91f35796918e0e6c9147fe5791440b27911ff3b690ebccfb9099fe22905a57f7903ce3dc8fde104f8fc8f4e78f7d3f358f3b74cb8f346e288ed11e808eb82cec8e6413988e13f7218dd70a958d8b81708d2d9c7b8d2b342f8cfbb72b8cdafd7c8ccbebba8cbc2cd98c9fee948c9658308c71d9eb8c5455898c0b847c8bfd53e18be3b8078bcc4db3
  | 6, 10 => 0xaafcbce8aadea1c5aac1ccc7aac0192daa9eb152aa41f7beaa3296a5a9cf09e4a9b57db6a992ce40a974a9e9a93151eda8fc3611a8ee0576a8bcff48a89c4599a87d74f6a868bc09a7bf4394a7a50024a79cce76a7828b06a774ef99a72bfecea6e3d100a6d3f5d9a6c15be9a690b2aca680b783a561f508a5616860a55aee00a4fed8aea4c9e637a43c2b85a3b7a139a2c5e229a28399d5a2258d05a2175c6aa1e4726ba1706007a16bb88ca1698f59a13d2202a07fc8b6a06c3133a037347f9f4667b09f3f73b09e6efa3d9d80f9859d70b2ea9d13f6189cd69c319c9eeb5c9be6a8ab9be2edab9b5fd6df9ac32da19aa772c19a2cc2f19a2800529a2379f8
  | 6, 11 => 0xb89386a5b888a3f9b876ec42b7cef3b3b7b5eb18b67cbc80b5e4c215b5bc6b94b5b251dfb57273e1b5437567b507b3fdb4dfee79b496a211b461afb7b4479838b402718db373e073b36d65c3b35ad90ab35a6bf8b32dfea1b2edce22b219bac1b217227bb20eca72b1ebc14db1e65b71b1ccfbf0b186164cb16f7ffdb160e5e2b10af0b0b0bd032ab0a7326db078bdb7b03e1758af804671af7b9c44aed6e15aaed3f9c6ae62d9dcae552213ae3adea3ade37c66adda46ddadb731a7ad901aa0ad82de2cad50e3d7ad4f5689ad094674acf22073ace13bd3acdc3372acb1290eac7a4da8ac4aea36ac43073aac251fbdab894d78ab8603b4ab4ae430ab4a012d
  | 6, 12 => 0xcd475e69cd30c81accacf0aecca6c8e3cc8818c2cc15bffacc0061bfcb38a11acad7f953cace06e5ca982977ca116a77c9fefcd0c89df094c83d6807c83b95c5c7ec199bc7086b8ac6a7b63bc681614ac6456ce1c5e980e8c58fea01c55e4262c554165dc454fa31c418ffb0c3d48295c39fe22dc35e1693c345d1f0c33637b6c3155995c2e99638c2d17764c2ab5f2dc2a4122ac2953df6c251946ac2425ad4c13cf3edc122b07dbff9e191bfb60e33bf53a269bf312d4bbf2e45b7bf2942c9beb6f92bbe76f384be52eb30be44e1f2be4073e1bd31a824bd1b5d5bbc0c6241bb95fc94bb41cdfbbb1b5607ba86f9e0ba04a7adb9d759f6b93dae46b91842b7
  | 6, 13 => 0xe07d699bdfec7292dfda47cddf7a748cdf612a4adf3a239edef7209dded30812deb01a64deae9de5de495b95de2d1ff7de12dc87de0e9bb4ddf13e5eddd544c5ddd4f4a7dda22558dd580b4fdd1e109edc5f1f46dbfda162dbb3c449db3955c3daf27568dad7d7dfda5501c4da383ba1da2ead01d9c3990fd908e37ed8d152c2d8c42e3bd89dcf8cd8960c51d83bcf6bd8327f90d7f582bfd7cdaa5ed6c7e06dd6c73bd6d5ac87b8d5a7a1aed4dba2eed49c6c25d487d268d481d82bd419448ed40a00fbd3903bd0d3315ec6d2d513f7d26d36f0d20ba17bd184a8dcd1424602d11892ced01062d5cffd4d2dcf352890cf1c2127cf1bb415ce8cec50cdb019ef
  | 6, 14 => 0xf37be45cf33cc31df26e4afff2358e22f1e785ebf1b05e43f1832d3bf140691af0bb46a9f09f7a84f05d63b8efb1f59def96ea10ef20cbbcef129b21ef0e608dee7edb5bee5702fbee3860b9ee2e7f0dede4b761edd94984ed80ab62eccf6fc7ec882d19ec854585ec7714eaebeb83dbebd8d8baebbe954aeba9a644eb9cda82eb7d9de5eb5eb2faeb3a4ea6e9ab169ce983cbcee92e4e4fe8e50e86e8e1e762e8a35ed1e88390a2e86e38cbe7d03111e7af8801e789c051e781b1b2e6e625cce6c3878de6b49c41e650feaae646612be5870cdde4df6a5fe45b5997e3b57873e33296eee2fee1fbe22d90eee1aac905e161984be14ba09be122e244e08654ab
  | 6, 15 => 0xffc3104dfeae66dcfe091c7bfde8ac83fd8db721fd278a16fd272c28fd206b72fd0ce8b8fcf81006fc2ad533fc221906fc02cecffbe7d232facd09bdfa3361f4fa0e42d2f9d1e410f9b2867bf930fbcef881426bf82506b3f802efaff797dbbdf68c7318f6825feff653654df5c6e660f5c17eccf566f8f4f524d58ef4fa7f87f4eafe88f4929adff42e800cf409828ef4090f1c
  | 7, 0 => 0x7493bb1074686bf06cc483f0694c2350674bcee063f51ca0632a5a50630c5f6062c153d0620bd3c05f7aa9205f4b00505da15a005c4941a05bba8cc05b2eac505af336805a102cd059bca5b056a8d15055450540544cdf60532d2370529ce7f0524aa2c050cdc22050caf6c05053e5704fbc89704e4e8ea049fe583047e8d15044067d1042b32e2040fa35003d45cdf039a82b7038c1671034dc99d0342f9cf033649f60331cac6031cd70d0306016602d338cd02c4fbd302b579b3028e48480288edb002347cdb0229321f018e690b016d7b8201271ba701189fc600be1df100aed0e900a53ed900977e750068b586005018a9002470700019f37c001528ba
  | 7, 1 => 0x113c00b6113afeb71117f30010fafe6d10c55d6b109959ad108dfb0010873aff1044956e101dbaed0fcf05c80f94167e0f7d0cdf0ee8082b0ed9dbc70ed4fd100e8ac5720e4d53920e3d32890e2d6bf20de050250dd6cf3b0dd55dce0daeef0b0d55eedc0d31c24d0d3101500d11308e0d0bf7290d0b4b9c0ce919930ccfc4db0caf282a0c76b2fc0c3025590c2ff16d0c2c30ec0c1f09b30bf2f5b70bcfd24f0bb355150b575f4c0b37ae2f0b36b2d90b236e970ab1a88f0a75aa570a3a77c00a3782cf0a3643350a128a0009d0162a0971ca1b09646595094cec42093090f10875bff5086df8bb085a866f0858d1ca07e5086e07c8d1c207b8934507a1618d
  | 7, 2 => 0x1a905e121a28899f1a24482419e4b47719de993119cf2ef519c7928f19c783321990580c1954cdfe194d452619324a8918e3923218b26e22189eabce1892709817f4d7db17e17fa417bf419b1769b9701747ce40172c0c581702826616c4ecbb16c38f30166c05e01601e6a615e3d4b915c01824159dc5ad159b56a6158c99481589e7e91571fd2815653d6815290c8715236ee614d1b9a314b726ea149a4ea114572b63144107ab1425a526141f8fdd14061e1d13fda56313cc75ff138eec7e1383ce79134ffb8f1332ca0112f321fd12ee61b212e220cf12b894e51288b04612805c6a124835421218d9d311c9fc5911a63a901182c6e91158bc8d1149c092
  | 7, 3 => 0x218bfd29218a64562185dc3721770d2e21701c68212bd5322125b1672118d8ca2112506521059b6020ffcf5a20e3556c20e11eae20dc7ec9209b887420814bc4202d58241fec7aff1fa9b9161f2f304f1f2e7fac1f020d2d1f00e0241ed2190f1ecad99b1ec6fb471eac55731e8e7a991e8801441e593da61df5c4f81de4ce581dd645d51daf8ff81dac9b8d1d64beba1d490ecc1d1ff9bc1d0839f91ceeaed11ca711891c9476741c92106b1c6ef0421c6686f61c58fee71c166f5f1c02e4e51c023d801bfffbfd1bfbe1051bf4b44a1bdb1f341bd66afd1bd07d241bb8628c1b9aea6f1b8f4bc21b5aa7ce1b401b731b01564c1aca7bc81ac83fb51a939d13
  | 7, 4 => 0x2c08fd222c05dd8b2c002f4b2be357312bdf030a2b8b31f12b5b2b9e2b32a9b92b2189222ae3339f2ad101ba2a8dfbe929fbfd3129b42da029b3c323296764912935e74628f2496d28ef1db128ca225b28c7a7d928708577286f8452285ebc0028411497283dfef127fb2f3f27c003a927b5d8e2275f672e2726dd47271e4bdc2718a76927183cec26fa869a26aa3a3026a803892672048826144d3625ea529125d65cfd25cc306725b4bc8e25b376bf2579079a2567d9b325613c15251583082512c07024d5ba0324cb8b5524b6ec1e246ebc5623f07cd123efb98523d67e5123b3751223aa13392399309c231e048e230ffeb82308cf9f22460764220099e7
  | 7, 5 => 0x34ea9d8534d143a234b0ddda34aeaf243497d1de346473883455dc9e344da3cb33f8bf9833f8b6f933c8045833c4485d33b2c29e33945ad2338eb685338b14573377b93a335b2d8833307d833330131b3316c1f932d4864e32c69f3432c206873260b7ac3235067f31bdaf9d319b7248315a23fc31283f4b3119d491311656bb30ed24d930d2159f30cc38d7302f8f99302014d83018f5cb2ff39f242fd90f922f828b1b2f7aeeb72f0d858f2ee6a1a12ee11b4d2ed106232e30f0f22e2cb24b2dd025012dcfba842dcf806a2dcd64312dbaf0122d81375d2d7eac952d0e39ee2d0b08af2cfda1512ceb381e2ce1c72b2cd48a3e2cbfb75d2c4e51f92c2419fa
  | 7, 6 => 0x3b819cd43b6671ed3b0d5a363b0521633aeff1ee3add98ba3ac456db3aa5bf973a99cd023a7a6f103a76391a3a6e42b23a4fc2b63a4a02173a1fbb533a1a85c33a046aa139e790b3399d2fed3997c5e1394ce6cf38f9f1d038f9c94538d6a69d38c12eb938ab9cc13899b8e1388eec62386957cf3865c14c3830cd08382d8f7738168c5937f723b837f131a537bd2922379f7642377c6fc1376a4f69374100aa372c58ee36fc3faa36f162d536f0ecf736e92a0236cc8fb136b24fbe36adfd3e36792130366be99f3651a62f36472236363d5264362564153622fc1e35d968a535cb995235b6e279359155a7359077123583222d3551a029350e8d4335007360
  | 7, 7 => 0x43a70ae5439e382e437752154366279843360ffd4320af4b431d689a42f1942f42e4851042e2f830429bb670426d447a4266f78e424d90154222f01b4206f1384203720541deef1b41ad912341a79db341a5d8d8418491fc417ae7e741588a444125c04a40babcb240ba3bb340811af0402eded93ff9db8b3fd81e2b3faa646c3f8bd5363f5618033f120aec3f0915563efbbcfe3ecfc2983e9204e53e63aa123e51fe3b3e43cda03e2f99d43e2424c43e1439d73e098a5f3dde00c23dccbcab3dc1948c3db3bd423d71fd593d4d45463d4cc01d3d09c8e93cfa499c3ce8b24c3c83af333c7eb0e93c5fea2a3bd23dc43bc972183bc2caa43bbb8b303ba45360
  | 7, 8 => 0x4c9952994c74d9df4c42aaa44c1fa4234c1b4cc34bfbeabe4be15cf54bd7c0734b9779ef4b36c4a04b2460544b18b73a4ae809a44a88e6304a55b5c64a4d8f334a4cd7ba4a477bf64a0a94454a07ce474a00c80849fdcc6249c16cfa497fc68c497e8ab74902fcff48f9d24b48f0de5148efca7f48bff033489f703e47ef23c547a7bf1847902252477294e6476085c9473e5be0473a6d924730b72146f3f1d646b17d454639be654633bd47462698db462496f04618925d45d63c9845c9888445b8eed1458fb92d458f4eb04561370c4512459e44ff399a44efaef644c9180e44b139ef44b0b53e448b58424488eff64442bbc543ff470e43f8662a43bbce69
  | 7, 9 => 0x5431b23f542a9fec540cc15553c44b2053a4276353756e9b5368b9a95360be5f535e365d534612f9533d603a53272c7c5311d9f7530dd69552f219fd52eb007352ccee6252c4b58f5271f78f52712585525ccee8522a1f4c520b52db5200f47051fe64fb51d54e5151cea8ce51a724df513f899f50d592b550c5ab7250b549fa50a4ce5f509f8ca350762cce505919fb5047ce895008758d4fd1be924fc4320d4fb750c94fa77cfe4f5a6fd74f47ef4c4f17b6734ecd1a174ecbc8874eabf50f4eaa869d4e8393474e5aaf8b4e0048744de834b94dcf06ac4dc0d6114da171e74d96a5834d49c51c4d2946794d09a7604ce69ba94ccf2af44cba213e4cb4ce19
  | 7, 10 => 0x5c8704475c7c04cf5c57add25bf026f65bdc9b3d5bbb23a85bb3a9b85b9966485b78f32f5b7034a45b60eb4b5b56eed25b4c7f215b3983f85ae5a6b55aca5d735a9cf1fb5a7c05d159e1eeea59d88ff459cb039259a27e0b5996f09f594545ac592a4abf58f0391a58e5547658e19ce458cb110658c2ef5958a852f3588c1fad585ccce358039e4a57ace7465798237a576b7134573ab3ac572f7d5b57106ce8570a8d8356f51c3656bec10956bdef5856b7760356590b95562c12685617558855fd98a955eaa36555a19f61558686aa558258035573516e555672e15543a77055073dee54d7b0a454c5a58354b9eeba548e179a5488564c5485ce805442b9e7
  | 7, 11 => 0x65295aaf650c780064d9641d64c5cdee646b19e264354b91642cd5306397fc72636c11e06354dce7632bfa85632afeaa63087f9662ddcc1362bc2e5c62b94e0c62a89ff7629a6f5c621549f2620d34bc61c7627361b265a161936f606184e8be616dfee361431a3c611905e9610981d060ce7e4960b6159e609ba710608cafc7601d50b9600403e25fe36ae45fe245c45fdec53c5f83829a5f704a405f66e6445f52dda25f389a325f16df6a5f13a1b05ef7a2cd5ef7581a5ed8b7e25ed778485ebdbb665e7bfcba5e714b3d5e68a6715e3e47cc5e278f0e5e1f89135e0321875db7a25f5d97f1e35d891cb05d317bad5d251b845d2418025d23ad855c876ec4
  | 7, 12 => 0x6c6767be6c3e96666c18ceb66ba0ff156b9ca6a46b97dde56b833ffb6b77d9276b58ac7e6b43aaa66b408f3a6b3017626aefe1a56ae8dddb6ada9cdf6ad97ffd6ac987926ac5e7666a8d10a46a614d376a5914646a53430e6a38ec4f6a19fa6c6a161b4269f45ddb69c4a3f969c1909169bdef5a69bc6b2669904ec969548d24693b83b46918e24068ee331968e7b9c468badc8d68a75330689eda76689adc6a68930505687616366874de26686bedfe686021f6684bb6fd682b29e767d44f0c67d1992867b3a25c679e3ab8676ae4a9673d759c672c09646722ad00668dd8d9667cc29c66759eef6658320f65f0a6b065dd7ad365af7ad465a7c8e5657bce9e
  | 7, 13 => 0x73e5a4f873c1a1c173b7125c73b1119373a34240739d6ef27391f669736cfd007348088d732cb9517308071d72a7aeda72800926727f37757271ef43726857e9724243a371fcf25a71d3a02871bf1fae7162bd45716212377152b6dd7147cec771448e3c712f594d7107bc0970fd72ea70a131107098f8c17086eda07079b34b7067e71f70596b3e70499e697036c48e6fa5b0b16f658ee36f61d71a6f5bcdad6f43ea976ee55b736edf70506eb95fb36e9f61156e8c9f706e7696f56e5ea0bc6e42516e6e3b3ad06e24c2ab6dda75b46dc9097c6d8dd8eb6d8847ba6d2896db6d129f076d0d50876d07b0436cd1684b6cc270276ca223276c7982e66c6b0705
  | 7, 14 => 0x7c4a3e2d7c3f68397c22c8557c14ddb87bca6adf7bb9dc7c7b8f7e127b8acdea7b31925d7b28e4477b2108ee7b103aa87ad09ae07ac3e1087aba2e2f7a9eb29b7a0727ea79f15f8f79c469a479a9a8c7799ec2117976ef16796641d979485f677928d933791676ee79106fb7790cff897891b1e478769d467870a0407862d6897860e6397854aa2577cbd18277c666a777bf39a17791cd2276e73c7776e3013076abcfae76a6eed276732db17669dadc760fa0f075ec322d75a6ff4a759d8b23759208f275825b8b75715c62753323d6751d7b857513970d74ce8d3774c0feae748985367480d2477460b488745aa5e57439919c74388b897425f87574252e82
  | 7, 15 => 0x8587e50a8577d8858573fcd585734ab28551395b8515b8cd842d361b842797a5841b456684135e9583eaedc78366508483324e8f8301bbc582c8057182b6236a828ac9e382715a148270b57d8263a16781e87e9381c5781281be090681975c23818c116e8170c2f18130b34b8121403f811d3afb8119fa0280fac72880df133980d3660f806943d1803e5d8e80093cfb7fc2be357fa9ffa17f8b37257f89bf0c7f7cb5047f6e95ad7f6c93bd7f3ae6827f18940b7ee5c4647ec9c7b37e8b9be07e5eb0787e5562b37e2c38957e151cff7e130d227dcada5e7d84ed327d80ec7b7d6b576e7d674d9d7d48cfc67d20967e7ce249aa7ce0be447ca027e27c9f7e7c
  | 7, 16 => 0x8eb7eef38e0d0afe8dd098838d9225708d7869e68d51789f8d3aedf48cf0a16a8cc74a0e8cbb13f68cb5433f8c9b55918c839dfd8c59870f8c3afb688c37c8d08bd60d088bc0d5c28ba622f48ba1dbf28b51c3df8b33bd8c8b1cd1a88ae4b3b38acf7ec48ac1d3288ab8457e8aa2abe88a8d43198a7a9db88a58178c8a34c1dc8a2dd9ba8a1bbb0c8a1656d289f3be1789f2d53c89bec86f8904226888f6710c88b6d63c889d1fc48867c7f288358fe58833f5518802cfa287de4c1d8792deb7876b4f48876544dd8759260287436f188737715886cd349d86c8bc5286c6425a86bb989c865fd91e86453eb9861a5c81860c2be6860993d585db90af85bb09a4
  | 7, 17 => 0x96d0132196b479c9967edfc8967c8c2e965c9589960d6e4695f0bde495ce48c6959ee858959764f29596bd8d958934579553881e95455bba9522500394ef27db94d1b7d49486a72a945e180d945522149437e563942f6b3b9428f1e69400e2b093c6de70939c8143938b73e29353153f9350940a93384e8a933339f89323bdfe9297b0df9274a5289246ee2f9242763792332bdb91f8b16591bf6adb91bbe2f591809d5d915ed3409148a6d3913d9a5c91248d7d911fadd990eb9e8f90970273908fd5549061903f903631729022d1e7901bee028ff0a8ab8fdac9c18fb7764c8f98755c8f8b65ae8f7ecdcd8f7d35138f533e868f2f8aec8ed225db8ec451bd
  | 7, 18 => 0x9e7b41be9e6a3a109e4ff7719e0d81059df4f9a79d90ff929d8e14769d3f16bb9d3e8f329d3502939d2f0f239d27af2b9cf414049ce2885c9cd5fbe69ca8e6789ca61f269c869c639c6d66999c5e759b9c5e1d7b9c4bfecd9c48f42b9c3be8709c39b3159c0f39109c0945a09bab3d6d9b6f9ad19b52b2589b2422a99b1ee4639ad4f25a9ac14ff19ab180269a997c5c9a96a7f69a82b41b9a67f3379a31aaa69a30ee4099ed80b299b37ab199b00cd09973b2d999487aa8992c9f8b992a2509990a014c98f04ae198ea6f1298bce30c98a20661989a6e7d987023bc9811ba8397c2e25797ba4e499773f442974a5a399735be7097082ca196fe905796fc4e56
  | 7, 19 => 0xa71f6b9ca7132ca2a7070867a6df1480a6bbb42ea6768364a66aaf8fa654376aa64f88dba63d7b49a6375980a621bb44a5f87e3ba5ef21d7a5cc6a95a5a9241da5883978a4f612fca4c5f972a4b7b929a46581c7a4626ff5a3f6d802a3b71eeaa39c9fa5a3907d3ea35426d4a32d150fa3268cfaa3159b13a3037c65a2fbe49ea2e7f739a2a447dfa27497a3a241eaf0a2066a62a1c22db6a19bf849a1706007a15def42a150f9f4a1492d27a11a44a0a10922f3a0f73e1fa0e4074da0a7274ca098813da093d74aa06bbb55a05bf805a03a73baa02b3071a028cb9ca01eb4169fd7f9b39f451bc29f2debc79f1dec7a9f0c24059ef32a5d9ee785049ed42a8b
  | 7, 20 => 0xb1918fb0b14fad6ab128a3d7b0610fbeb0443e12b03a9b5baff0b358afedb434afb77c2bafacb969af6e6e3daf6de679af6a54ceaf3327ccaf17a23aaeb1faadae65dd0aae43e66cae1444a0add6e934adccffe2ada685f3ad6c4619ad1aed5fad13837cad09eef0acfe01f6accd4990ac8c31a1ac69065bac4e1c59ac203c81abea86aeabbf154fabb62089ab78be69ab7128a0aaadf602aaab3435aaaad6c8aa820f7faa6baa8baa63b232aa09001ba9f73c35a9ce7a41a9925c3da9744f92a8a71a1aa888922ba84a90f6a84315e6a82101fba7f63e43a7f0afa5a7ca9047a7ca4bdba7c8dcf2a7c13258a78b764fa78974f5a76b4f4da765a7c2a76199bc
  | 7, 21 => 0xba38a6b4b9cec865b9b21282b99bfd76b978f1bfb95bf854b95247afb91232bfb9108e20b8fa157bb8a2641cb8847b2bb86dbf0ab833b1a0b82e8fc8b827d0a8b7fafb32b7eac49db7d57de9b7c5a3efb79e0a6cb79ae05fb7978207b749d50ab73ba46fb737b8cab72f4b60b7211efcb7067d66b6ff2650b6c4937ab657f013b5ba3afcb5b461f1b5af7852b58b985db58b1f69b5784485b574c2ceb57154edb5574ab1b5500b3db4abb72fb4849ff7b443860bb4267005b403b48eb3d48ae2b3c24a54b3842a74b34d471eb2e9c169b29c8a16b292ea5eb28f99edb274a0a9b255aec6b238fd55b21b0712b2069b61b1d2b0c0b1ce7d6cb1c54d15b1b90588
  | 7, 22 => 0xc10c93d2c1089cd1c0a94172c04f129ac0324461c015f1d7c00e3379bffd43a3bfbb18e8bfb26798bf934136bf6dea7dbf52f044bf5270e8bf3bf8c3bf2e45b7bf253ca2bf253beebef5b719becb0aa5bec1af2dbe7869a5be766b2cbe4929dbbe45354bbe14a030be0af635bde7efb4bde6d522bdd8a487bda5ba88bd619392bd5d4066bd5c6ceabd343a18bd197d31bd012136bcf03cf9bcd904bbbccc5efabc242858bbf4c111bbecc5edbbbca07bbbaadf54bba3605bbb97f212bb7c85dabb793359bb6bf353bb5f66ffbb475f2cbb3c1dc0bb094541bb067030bad52f3fbac6d6c8bac31091baa0b4a6ba5f4a6cba506113ba47a138ba421041ba39709d
  | 7, 23 => 0xc8e2cba9c8bf4a13c8bad4eec89f3d84c89d7b8fc8833829c85246a6c84d79bec820a3eac80f6476c7eb7b10c7e4a5b2c7b9162ac7a25d6cc79f559dc78d36efc7804efec77de6b2c7213e39c71fc81ac7183362c6cf4479c69ee660c69e7be3c69e276dc68314e4c61b1e54c618b608c5f2e1ccc5e5c34fc5c197f6c5967d60c550c7b4c53b428bc524134fc51c6308c4f3c18dc4f17c22c4cf2a05c4b4eafbc48f4f70c4834623c47a8a93c44c184fc41dae32c406c3f6c3f35f6ec3d0ebdcc38d3d11c38bd864c36d5f1bc360deafc35cbd48c35a0575c33be1ccc2e38681c2cd95ebc29fa425c298c9dac23b429cc1fec366c1e7bfecc1c9cbeec134d053
  | 7, 24 => 0xd12e70bad125fadad10ff778d0f46623d0cf33b9d0b2fbe9d0a4ecf5d0899c43d085cbc5d0818bb2d07fa50ed07b5dd5d06fa9abd02c02fdd017d114d008a737d00843b7cff10b82cf7f2372cf6ae6fbceef46beceeaf2eeceea398ccee27a34ced1b316ce9bbdfbce4ad0efce3f5d84ce37cc96cdfbffc3cdc6324ccd951f5bcd52d7cdcd43454dcd1ff732cd0311d9cce6e03ecccc53d8ccc9fc7bccbf29a0cc69d464cc5e9a47cc5d6fbdcbaa415bcb90c1a5cb86f89ccb7a0fdfcb69ce5ecb5012d4cb349801cb127958cb0747f2cb025607ca8d6740ca802be9ca30e3fcca1bd535c9f8ee7ac9e8e892c9ce4e2dc98e47ffc98e1198c94bd0d6c90b667a
  | 7, 25 => 0xda47cc42da1531e8da130d50d9e0ee8ed9c9b650d9c9159dd98f9349d982c8fbd976c5d1d95b6233d9296c6ad92947ced9137c0cd8f58235d8ed43cdd8d69c0bd8ce6b2ed8c624d8d8a821bdd88c22dad869e4eed7f0ecd4d7ee481dd7dd7872d7ad4458d79f9109d74112a8d719f753d7120514d6fb8cefd6e4d0ced6ca8d5ed6b9f68bd6827ea1d61beed1d59df724d580484cd5220327d51fedbcd4f0f799d4eb7512d497e127d44455f0d43a869fd42c5604d3ff0dd7d3dc1b95d3d3e2c2d3bd86edd3bd1c70d394c8cad37217a4d36c2b26d338bdb8d2b65212d2a6e32cd28c47b6d260a3bed257e8b9d2576f66d222218ed206ce76d1cce4d6d1bac628
  | 7, 26 => 0xe1e47322e1c7a21ce1842f02e1560784e1410c7ae12a643fe0fabc22e0f2834fe0b0c46fe0a57a9ee08ef68ee0620ad5e05ed1b0e04d6edde03bd2b0dff6760ddfe6b977dfd4f29fdfd4239adfbe06bbdfb4a78bdf99d6a4df94e819df85e8c6df78f11cdf739c23df43e0fbdf185981deeb28edded551a2dea4ce9ede9849e3de8ede08de4f76e1ddea6151ddb45ffadda5577bdd8e4a38dd8b140bdd580b4fdd29ad5edd2587bbdd105be0dcf61870dcc9e4eedcc2d6ebdcb8eee9dc963620dc8e32f7dc8942f4dc0d1f54dc0b8b92dbea5838dbc217ebdba270bddb77c0b8db73afb5db6fd9b3db69f165db14ea86dae88338dae15608dab5fe11da4e3c2a
  | 7, 27 => 0xe9cb449be9aaf229e9840b59e97deab7e964c3aee9566778e9060583e8f65727e8e9640be8e13f4fe8de9d66e8455ff1e7f44a52e79d5b38e78ddb80e74840b9e71705cde6ffbb90e6d3c175e6cd002be6c8900fe6adf3a5e6aaed47e69b64dce67a02c0e66c2523e669c3c7e65d1808e656f034e60e7e17e5f760c2e59d96b3e5728106e54ed277e5465ba0e542f83be53126b1e529b284e4c3d474e4a9c7bfe4a76d69e4a7316be4930f01e47bfed4e4386609e3c6f487e3c5b34de3bbcb05e3aef72ce3a11f2ee38f2d78e3735aeee3487461e33d926de3247725e30df211e2b96760e2a3a791e291fc44e287a60ee2785dd5e2502dc2e23a18e3e20f9826
  | 7, 28 => 0xf127d176f0e61da6f0d31038f0cccd2af0c49457f0be3d76f0857a5ff05e0487f0592944f04317b2f04110b8f0296f4df00e8a32efdf8af1efc2481eefa703a7ef9d0c9eef95be8def8454b0ef4e4fe0ef37a9a1ef335fc1ef2e9b0fef12d323eed61d02eeb4623aeea663e9eea09446ee792fa3ee459ecdee36c9a5ee343295ee28865dee1f224fedf34286edf00c4cedecc577ede9afbbedd9858fed7dc820ed65bc25ed5c182ced28f80eed105b43ecf958ccecec3956ec9c872aec83f7cfec6e369febb6ea70ebaed3bfeb58a678eb44b594eb3e7bc5ead56621eac4ee49eab44034ea91f2f7ea6f7dd9ea4bf717ea3d9d77e9edeb4be9da823ee9d791d3
  | 7, 29 => 0xfac0c83efaa5118ffa45a830fa2bdd19fa11d0d1f9b38880f9963cc4f9611aa0f93e7faef92dd199f91fa0fef8dbc959f8677c43f85eeccef85e47c0f84a8b11f8456696f7f33085f77181e4f7712f20f7568747f7457cf2f6f0fbb0f6a9cb55f6a2abe6f67ab570f65791b6f63f1f25f624a610f61649e1f608b43cf5ed84a4f5e55e02f5dbf51af5c1194ff5a26864f57f61e3f539b650f5373f08f50f864ff4a4bab5f490429ef44a4d22f42bd9dcf42435d0f41bbb30f3d596a5f3a8a818f396896af3733036f341bfb9f325ddd4f2eeed3ff2dcdf74f2c18720f28c0b75f26c23d5f21bf636f2010226f1f56646f183bd6ff17526c4f1411580f1350785
  | 7, 30 => 0xfffe1ab8fff71a6fffd9bec6ff9e13e2ff99db15ff703f49ff6fc038ff6b8c42ff58e3f3ff57afedff3d1588ff200e0cff123350ff118bebff0402b5fe6faf54fe6d87d1fe69f639fe43a90ffe2bb94ffe236c5afdf0164bfdcff072fdaefc54fda7dea2fd88ea39fd6ada13fd5c4e75fd52bc6afd05efccfcfad091fcef1659fcecae0dfcc3aa8ffcbd4b15fc6732fcfc510e04fc02cecffc010040fbd43f20fbc1bc8dfba57992fb88fb78fb2bdc30
  | 8, 0 => 0x17c028151742223f172371541703b38d169f5cd9155b070714ffc7cb14f312d414c25be7144456111439cce4140ddc3213b478a212fd05a512a036a6128177ed126f593f11f546a611c9fc59116093e1111d5c611106cdc710dfc44d10bcd6ce106602d20f970d4b0f1c517e0ecd7e060eccb7400e9e27910e62c7b30de1f81f0db6ae630d2c2e290cf6d6570cd4669f0cd29d6b0cc27f900bedd9ed0b8bbf6b0ae213d90a8231890a4a180909d69a710970372308692cc3085dcf4707a389060790ca2a076954520700687906533b1405af3368058c8cb804be9b5d04b79f440499b2c10451cc9a0426a54102183851020fff7e01c0cf2f00f26ece002f4827
  | 8, 1 => 0x3265f79931c32ec331b30d7c315f0dca307f0a6530452eee2f1583e82ee5f83b2ea7d59d2d7c3bfb2d6782ad2c33b3742b5379482b180f542ad82ba32aa950482a9b23e4292e66d928f2496d28ca102527ed790927a4a97827928aca26c74c0625e008592547379b24c639ab24ba3ed6249d63ef24923197248349f2241a19e723d4986c23318113220a9a9b22057900214704ca212bd53220bd10b4207806de204508b51f96edc61f505e561f28e87e1ebffca51eb180c41d42c60e1d0c61251c7f660e1c0b1db81c02e4e51b9b06e31b5f5bff1ae554351ae156291a44266019e4b47719ce3c5219b7803119b15e681983ef5b196926bf18ed5c0817c2485d
  | 8, 2 => 0x4d1b6c194cae6cf64c50a0f34bba97004b43cfa04a258bc54a0c99e049dfd619497c382f48a30f48482cc71147e5621747aec13b4749554c4716cec6470ecdb2467e6c0145d1eda1455fb1d0449d41de43cb072843a4cbbe4307780a42a809fe42694ba641cd32dd417604ab414c63494140373440fe68b240f62fdf3ff1a89f3fd89f2f3f643da43f521ef63eca17bc3e0800243da3a9703da141243d9f9c853d41059b3d084ce73cc117773c79d3023c5cd0913c394efb3bcc4b8e3a4949613a182c553913ae5c380b1a5e3797b31a375c328c36aa15773661bf2536209e153578c84e352b3a5933c0c90033ac49493387c5c43284d74d327c9e7a326fbc01
  | 8, 3 => 0x684ad96a679e3ab867416bb967360e8c6722ad006716b47367108e52664b1a33664a2e4d6608c413655e0be164ede01564bb1a68644d15206438425e6414f72b63ff7f4763d8096f636f1d96630363cc62a89ff7620d6f8d61b0ce8d619f6a456163b4a3608a602b5fecffb25f938c875ed2ab605c6c86d75c0a89655b8a9b545a910ab55a24f22f5a0f56b158bcfd2356cff38d56a65876562852a05619d07f5516b86d5514da2a54bb116253ebb6ee53d943355360be5f533db7de533d435d532b31af52eda10b52c6dafb52b23514526f455b52652dd55164663951529dc450c1bb7d5046c4424fc5f4ae4f85907a4f4e6d214f1c75a54ef1c5a04d2e4be9
  | 8, 4 => 0x861a5c8185db4289857f377785203f7884fccbd184d2c17584689b4d84135e9584013fe78374ea79836cb1a683490ab082fc9636824f20f6824ebd768128f3f3801c3ae37fbb0c1d7f2d59fd7e67abc27db0481d7c1b05047bd48b577a98c0657a7938dc79ff8fe979e8d72b793e990278e4f5a27875cd7f773a3b4c76abcfae764d3db576374ac775a337077596bf2d759045d874e1c74f743822d9742c1b0373ca1d9172f58c2c7278be2071e3fb216f36b6b86f1f7e7a6ee55b736dbfad186d6ed5cb6cd46e566c96dad26bf88c416bd02c766bbf6b7e6b3d020a6aeac5db6a866f276a20792e6a0e5a8069904ec969821e2e6952e2d9690b0d39685bd80f
  | 8, 5 => 0x9bca85189bb803d99b4c7f429b2fddca9a8d182a9a7af97c99f9d8c399d4553f9946354f991cda3d98e639c898e1de9b98c8770b98a391c7989ed467984600d197de4ccf97a2ad889790a9e0966e67f0964fc4fc95a70165959f9dc5959764f2956af0e495546bd09542aab194ffe11f94ea21509492ddb29479d44292bd460992a9353792a884949244de83923c7675915ed340913e368f911bcb6190dec3a28ffad9b98faa1b9f8f9730f68f0950aa8ed4acb68e349d828e3118c78dbf9f568d4f66ca8cac4f718c5ba5cf8b1d15ca8ac1d32889e60ac88911bc2488f2ca4188c8f860886268908861fe1387abe572868acfaf8646d6de86229554861b4d85
  | 8, 6 => 0xb6b375dab5f481dbb5e0fc76b535655eb434c19ab3c7f7b0b373e073b275c1e6b25ec8e9b19e29acb1838f47b158ad0fb15805aab14a7c74b141b29ab0b62913b0b06ff8aff87daeaf359018af1d0a4eaf0a244eae08364cadf473f8adb8d1c0ad1f9a1cac584a90aba7945fab8e1314ab478d89aac987b3aabb0592aa793710aa70fe3da99d0106a9536d8da906a98fa8fdcabba8f48ae1a87a7848a7de7870a7420870a70cc526a690c6e1a61c3eeda5ef21d7a5dd0329a57263d1a54e664ba4e7f955a46729c1a392fab3a38fee89a32c9765a304b735a2878a77a2729855a05bcc13a039bc459f574e1a9ee8568d9e34edaf9dc6e8679d3b975e9bea8a5f
  | 8, 7 => 0xd0ab1f49cff609b7cf54f589cf352890cee4c42bcedaf033ce904c00ce63f497ce16f6e3cd869532cd10f587cca5cfb7cbd6d1cbcb78c448cb694c08cad8ea57ca5896e9ca37f440ca317aebca1e5d15c98e47ffc82a4e78c7fd48dcc7abb727c6dc9e7ac66c1ee5c634e73dc613a061c5ca4838c5af49adc52d073fc5164b1ec3827a75c2d474bfc242cba7c2157f87c11b76cfc083ac48c060a091c026c9e4c02126d4c016ba9bbfd6d0e9bfa320febf9c689bbf942fc8bf51c55bbebd2cbbbe769f18be2c3e52bd541193bcc844cbbab4727aba322c81ba2b822db9c192a0b940c30cb8db3bf4b8793e82b806c79fb7f96484b7794bf6b6e02c80b6c414e4
  | 8, 8 => 0xec663512ec4ae460eb7d2b56eb6b0ca8eb406b8feaac3b0bea5d0618ea36d74ae9e3dfc4e9b88a37e9877a69e892c0b4e88d9bf5e76e1fb8e7311744e72b167be6a45857e62388c3e5f93c5de576f742e50d18f3e4ee680be3e1ec07e2d5d295e2760958e25f6f8ae2182b15e1f09bdde0b0bd65e042b81ddf1b03fddf0b1436de2570bcddce86eeddb2f137dd93ff54dd039da3db7c6105db2c04c2dab6ff36da067d68da025fd3d75bfcc7d7593a2fd753c3f4d6fd65ddd676da41d6363344d544585fd5053b33d4c65289d48d31c6d428db12d3ba0645d35f5289d358ca24d308e0d5d2c7c583d277431ed2517d30d175aa0ed11892ced111535ad0bc3a17
  | 8, 9 => 0xff1a6c23ff123350febb539efe96364ffdf4a2a0fda7dea2fd95bff4fc4e4806fbe33d83fbadfa39fabd7400fa359d84f8efc2edf7af6be0f63e7977f5380deef4da989ff46969daf44d6af7f42e45c1f26d989ff1dd36eef1dccc71f198da04f05ab396eeca28f2ee9b0dd6ee18b783edacebaced03ec8bec9f0221ec907bd6ec85e6b5
  | 9, 0 => 0xfe971ab2f9554771f8c4e5c0ee12c54de5f2c308c708d5a6c68acfd0c43bc065c0a94172c02871debc1d1430b40748eeb160e5e2b158ad0fb03b1c5fa4234630a0e187959437159c8ff96af68302b3d669904ec95d017f5155d974724e31041e46d9577144efaef6448b58423ef2c9303d084ce7358f846f242a74e0196926bf1957081117a485a0167ebc1d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x3284281c6040000806038c0400409a842980800d45008530100000a21824060046416214c04000002c62901000000000a10400000208144000061481018c08000000003082000001000a2030010a0b2026020036416214c040042a0207180800d90180a3020012a6080c6040000085008810000008003101801802140e301001b0428046029935016215004008a88003181b6194214024018ca800b10a8040050016214c040000024429023648505881402003120b10a6021935016215004008c82c209800000005841200
  | 1 => 0x10a648046040006416214c04000000003081800d540485301000004a08240000000d50288000000000000020000010485200000000b10a4020040406038c04000000c0110100000154802000010a4081c6040021481038c04000010a03102001802140e30200000000042080031540214c08000010a209000000205885302000320b10a6040065085008c08006282c429810018532406301000004a8824000026416214c08000000000002800000180a200001b04280c6020040406028c040000210209020014135085301
  | 2 => 0x1c0b20260200214d5204c08008090a071808009905885301001026a10a6040035140214c0800000040510200000050852020010a80992602000000202880c000000c05102000d92040630200192a010a6020021544204c04000000000003000d4058853020010a0b1026020021406038c04006482c429808018530406302000000b10a4040000041008800000008220100000850080e302001b20b10a6040040416214c04000029060901800990180e301000000010a208000000a00881000000a8011018008105885302
  | 3 => 0x100c4060000000104400000002a0310180180214063010030a4080c6020065085008c0400000a8051018000000806204002020501c602000000a008808008c82c42981000d821406302003024281c6040000000000008004298a40981001403148530200000030144060020416214c04004a804031810000021040203000000b1824060021402038c04000301407181000060280e301000040501c602000008401880c00002004290200180524c53020032a8098a602000014530480c00ac10a80980800001040e200
  | 4 => 0x3284281c6020026441038c08000020242902000c950485302001aaa010a60200404d4214c040042a9260981000c52140230200004030146040031406028c08006a82c429808000000000001002320b1826020035016214c0400000040310000119058c5301003006a90a60200000c102880c00a082c429810000025406203000004880c40800000c101880c000010a20101800954040630100000488084080000041018800006c88205181000d8214023020000000000006000008501880c00c01aa4298100000058c1202
  | 5 => 0x10a6a90260200204d5214c0400c29920318100095008063010000000000000000008400880c00001a82090000099510c130100192a010a6040030416214c08000002042902000c905885302000000008020a0000085008808000000001080000000080a200000000000c20a000004021480c00ac90a809808000000006107003024281c6020032402018c080000000000048008532402301000344281c602000011501880c0000280429018000003802202000000500c40800614c1018c04000010a609018000205885301
  | 6 => 0x4030146020035485018c08006c12a209810000040049204001b2428046020026544304c080000000050838000010406203001b2a090a6020026406038c08006ca8242981000001000a2000000c0b2026020035402018c0800caa0242980800991040e3010000042804406000000000840c000000000003800c950485301001b22081460200504d4214c0800001aa031018000021481204002820b10a6020000000000020000100c0718100000000041040010a0100c6020000081214810000008205101800d850485302
  | 7 => 0x609084060050016214c08006c82c40981000d9214023020018a010146040000055008800000d10a0718100000210412030012a6280c604000009410480c00409aa4298100188354413020030a6090a60400104d4214c04004280c07181000c500806302003004280c6040036095104c040000000010838000010484203001aaa010a6040035416214c08000010203101800c10180a302003288090a6020002816404c04000000001082800d85048530100000a2102400000000010441c00ac10a60981000020280e302
  | 8 => 0xa2102402000000030440c0000192429010000021441202000006a10a4020000000018400000002c409008000021481202000000001420000001452048040000280429008000032402202000006a90a4020000002038804000012a031008000000041103000000010220800000850388080000202629008000052501201000004a882402000000002840c0000280429010000001802204002026a90a6020021402018c0800c41aa2098080085404063010030a6090a6020021544204c08004282c409810000020480200
  | 9 => 0x101c404000004101880800000820510080000214c9201000000301c40200000850088040000182429008000035485202000006080c40200000c102880800000140710100000214c120100000a090a402000010121480400001a8429010000000806201000004081c4020000015018808000000020882000004040620100000030144020000002028804000012a209010000031402202000008081440200000850388040000288609008000032406202000000001c2040000101038804000010a031008000000040103
  | 10 => 0xb0824020000041018810000012a03101000003540620100000a6a0240200000001004000000102031010000032485201000004288240200000c50188040000182031010000000085100000004280c404000000a038804000010a80900800000080620200000429824040000015018804000010a649010000000049104000006a8824040000006038808000018205100800003544120100000628144020000016404804000018a429010000000081100000000010a2060000101324804000000c05101000000080a202
  | 11 => 0x4081c40400000c12148080000288609010000051081202000006281440400000c5214804000008207101000005150120100000428044000000000024410000010220900000003540620200000a098a404000000000840800000820510200000000c51000000062804402000001630480400001aa409008000000081103000006480c40200001493148040000192011008000050485202000006280c4040000081018804000002c40901000001040e201000004290240200000410288080000000420818000000080100
  | 12 => 0x8220200000004044040000000208810000000006101000004080c4080000000014410000000060880000005148120200000628824040000081018800000002c2090100000524c120300000a298240200000851048100000022031020000000006102000004080440000000c5204808000012a01100000003548120200000a4982404000014530480800000000508100000524c5202000002080c402000000001040c000000064880000003244120200000a098a4020000016314804000018242901800000000e100
  | 13 => 0xe101000000018a202000000020440800000000108080000000851010000000014202000000020440400000006088100000000851020000000182202000000032440800000006488080000000c5102
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0xa008041209038200207038040c01028040803010040200
  | 6, 0 => 0x1409c4c251208c44211007c3c1d0e06c34190c05c2c1500050001309044200f07034180b
  | 6, 1 => 0x1d8e8721b0b8e026370d0d46c310b8d46833190c4600c150bc5c2c158b4542c130ac5429
  | 6, 2 => 0x279389a4c2585c94490011c9015239188a061911086421f0fc82401a0007e3e0909c7a3c
  | 6, 3 => 0x2f90c245e2e81838471b0e0165019030b85b0296886122c960ae5623954a85329144a041
  | 6, 4 => 0xb9bc4c053707cda5336148d6483510cd268339589e4d331943e373218cb46202984bc60
  | 6, 5 => 0x3f0e0fa6c209f0707b1f094f43b1d984f2663c1d8ee753b094ea2c188ac5474399c8e270
  | 6, 6 => 0x439fd0c7d351d10a474220cd0820a97102183c92102800090cdc3b1f8e4761a251bc347f
  | 6, 7 => 0x49961245b2d034c06048830d6774823cdc17471c8bc8d4602ca4510922c7c4945225107a
  | 6, 8 => 0x348c53e65090453c9d419d4003b02a303e8736271369a1a25d32270e2612e960ba55285e
  | 6, 9 => 0x3f2a14e9153244005c52a91483b0a8ec0a1a51868d8a2499d542a02c8f8f47c3c9713e3a
  | 6, 10 => 0x29a29084b092c8aa3558ac15ea028ab87c7a0e84d0c172e20508515684018ac41aad54a9
  | 6, 11 => 0x5faf936bd4d2f096bb0e92c3861452a174b90b96170b74785c1c4652ad846b51dad166a6
  | 6, 12 => 0x64324ca7964000d2c80327d8ec662ae87ac44fb0c4cc232994b4393630580a558014a015
  | 6, 13 => 0x190ac185139340002b249959e0c67014a6cd4314922cc5f8f54e572413c9a4365b280066
  | 6, 14 => 0x6d02ce4d96c2e508763fa3c007d118dcded70d2c0bc616b3542e7c2b04da8d36920592d1
  | 6, 15 => 0x316cb43102a3dba383d12c382c48acdb8471d838ca136991c227f0babc54ba13b6d104a
  | 6, 16 => 0x35055c653290e534ca0aaec9e00268fdc44370971101a32b08dc31700c0cadf6f195183b
  | 6, 17 => 0xe0801c24121d5d0051fa486e94581d5ce7215b988c1a72b7c5614159c9843206390f06f
  | 6, 18 => 0x3d11d3e12099bd74ea520e818b0328a8aedb0033402a63e8ec168153ba4943a62878ca7d
  | 6, 19 => 0x46239ac4439290be8c279942e6e25a182e7d1d91d403e3d12d12e62e3ac8e901d8381c84
  | 6, 20 => 0x15324ea2b492116411590140c8c47321de1277bb9da6a2507920474d038d468540602aec
  | 6, 21 => 0x6228869f32b94885f1d815e2bf7019cfa3b409f190650e870ea00780f84027131d43826
  | 6, 22 => 0x1185db425238b49a0e02bd9eaeb16bd01ca0308f9087a2527de69753018b824792294c38
  | 6, 23 => 0x3d348002528815f06d4e9fd18725c9b54ca87b92d146509045347829ae076af6d0f8ca72
  | 6, 24 => 0x30b257e6a630f860fa0e8704cf90702c6e342a87c6884778e4448f238d57e8333848ac5a
  | 6, 25 => 0x1f194384a1d95d921a700681c92769e516a63a145069f67bf04e461c89992fb1d8741a75
  | 6, 26 => 0x1dad0ff003b0051e577fa3dfca01f0b5fc431d8e4fefd1da7db43b391182e72328498a4a
  | 6, 27 => 0x419ad920c1db4c6d057cbfe0833180383449818dc2a7c5bc099ab705c09f22580ad2020b
  | 6, 28 => 0x70238728e1b814701c0d124387c35a8564740aa18289254038e46f2e37c00fc310c02475
  | 6, 29 => 0x7f2d1781283c18802f0ba688017358c018835c3e8283b2e095142a423e54e660b85c546f
  | 6, 30 => 0x280cd783047b9926b13b8896ea481069700d25c0568004381486481c9a47ce205a29c708
  | 6, 31 => 0x5a248008ea7
  | 7, 0 => 0x8ec72363d1ec6830728cac230518bc5a2a3d8a44e25118843c310e868de190b854246e59
  | 7, 1 => 0x96ca2592b9510d011b94ca0011e93c9a4b2491c8872315daee43205da023d1f0bc79771a
  | 7, 2 => 0x1c2c6488c9a14667328b8de372c729f87ab28f498fd310a94473103f4c25f2658cb8331a
  | 7, 3 => 0x9f4f6213a9e09261351290e767e1ccea74913f4e657389bcda29359249c95201ecb0e51e
  | 7, 4 => 0x84c6a5746a0abe3cb2a1bea7c7ea2d068917749ca874225a0e2f411e8012940934fe1513
  | 7, 5 => 0x8ac6a988328cccfc3990d2c874a3f52683371bd223cce378028f11a2c8a7415595157711
  | 7, 6 => 0x4054e233fa34aea95317d062f191bc6d773593c62275241d46a072a7c5e6b30a722a9b40
  | 7, 7 => 0x21cae4d119f8e4a33b981fa1d10129fa7556994722e6f8bc56795558336787ea890e268e
  | 7, 8 => 0x1b92e8c43a8c545e80ada39654ead45e895958c687b563f492b23798468a35898d5cfc43
  | 7, 9 => 0x970e6bf2d1cd6e368321cba935893c56131aaf2eebb311eceeb91121c9a8cb19110e550d
  | 7, 10 => 0x874459c3d9c4eeb9541c8e64550393962362ac536c346abc2e543989d81770e58d4a1e43
  | 7, 11 => 0xb357432cea2d28960539595627e252c872199a1fa424bb206294727d10ce4b1a8c46c762
  | 7, 12 => 0x5885577137110ea13ba88de134f32c7abf3402d8e2ab1adcea6b4a84d861494a4c84870e
  | 7, 13 => 0x962469a431bd8d295c0ad2ad4375dbb6a039b3d3687151bd410769a02ed9cb1b459e5552
  | 7, 14 => 0x28db097689dac907539fc4a630ab5d4a4456b0cf28e398ac55634818a50ff5017cd84880
  | 7, 15 => 0x3c014fd3b8d8e4972cb7585063b8558d61508d20e1347a6d0e2f3f9e4399cceb4438fd6d
  | 7, 16 => 0x8dc6d776daec4896838b9965971b8574314d84d8e3152b442ab557a1469763db449ade7e
  | 7, 17 => 0x8addd9b76900be712228a0eb9618bdd487482890ee96bae0dee63d1ebe9655d89c5ee43d
  | 7, 18 => 0xa151191451ede67cbb9ade225118da0c6f3eb7db0fd3aa6c3a4c24b742919528510d627e
  | 7, 19 => 0xa94a42b5d1cde82b72abd9c5e945dac6f24b8c322752c4a12c2a253f4ac731885439173c
  | 7, 20 => 0x93598fd099c2b07b4096dec86179346af92c5dd023d099758ef6438d1fa136b8d38a5843
  | 7, 21 => 0xa0c39632935c38fcbb218566b4217c40fd299fc867451905351d2b944b2c74d8ad0072fa
  | 7, 22 => 0xbeca63b27891fe277c3f2ec7a24a046e3d26b2856624b3f5e963680ad9630518f4e9652b
  | 7, 23 => 0x88a0d2946ae9f99a723f2c4fc838820efe15a54ed9039b3482f125a85f6652e8fdf87b7c
  | 7, 24 => 0x594b00037a7516828a219fac6375dd6a635428d3c7a7f1e946a14f8d14682628a46e3082
  | 7, 25 => 0x999af0317b14ce2b7328c69622f880e7012b21d646eb2074c6950eb4856833a3f154e530
  | 7, 26 => 0x8b8619b7b1c2c64f2695856c309b057561313f22aa31eb0252e515ad0e67472b10f6cd2b
  | 7, 27 => 0xce025f3b8aa0c014e3f1ca4f432185e6225a249a7605c1460a309ac55c6e188c1fa133a
  | 7, 28 => 0xc4c2493f9e1f8fd1758aee2317a31fa6f1ead8e651155945ea3611ed0486653f0e4d6fa
  | 7, 29 => 0x25ac49782c28df088389d0e771a1eaef073f9e57ed00e25c682b1a5936626559210e4530
  | 7, 30 => 0x9fcaacf3a218619c39985465750b3c262111a045663503f4463d6798d19767e21ccea141
  | 7, 31 => 0xa7b388711965546f1528d016586a9c769d50aecf2c243668e6451a1bc6c72831cdbefa25
  | 7, 32 => 0xbc3a614e90d76c6b20ad8c70b2a54b07333a79fa170e984922b518533a553f8949e1b63
  | 7, 33 => 0xa9e22b553bc9459d579c4527711c3d7675462aac687305dd74fd58abd044aceb652ac374
  | 7, 34 => 0xa4db2695da9de19a15a362671221cceea97a990f5912c32d1214373edfec72f5dd419b52
  | 7, 35 => 0x97c856310a51c8871b0ac3a6526954a99d0e89df629321c8ee376eafa4682bb0ac510717
  | 7, 36 => 0x96463144b1ba2e955ab1cc6d07e25c9a623d1c8f4877285856975202d70734bc3c2a3d1e
  | 7, 37 => 0xa51f8accd92c4f16b18fc26f71166a0d630c4a4e254510012e36391bc26f7748cc5e2f21
  | 7, 38 => 0xc658db1279b632f4431cd36fced92856a92c9d4beab139fd366f2b41de106b10acea1317
  | 7, 39 => 0x25cea543993cacdf261cc38ad19624fe8839ba51072b29a5d1658da054616bb5d8e29a7e
  | 7, 40 => 0x12dbec637ba1cadd1c58aef1c83bc0f6ff3d92d0ea072893363e0e0aabe3931b7cd47ab1
  | 7, 41 => 0x1ec7a571eaa2ec762f8752e3754ac8f6681512e1e2b4d850f62abb93ce24d1ba990cfd40
  | 7, 42 => 0xa8c299a7e28ac0e47ea785c734d8f4f71e7e0a8e66acd7d538315059602aeb112dae7541
  | 7, 43 => 0x9d4fc7b2b1e9f928518c2c5163725c323d8a4a46163279320e754a9db3a2512bd640de37
  | 7, 44 => 0xbd4d88749c655b0f31ac22a611f28894fc4358cd47311bd425287ec8c617717a55e66364
  | 7, 45 => 0x944cec11e9dc784a3dc912ebb288d20e7837a68f64d60c046107123f56958183948ae48e
  | 7, 46 => 0x21d0107690ae3283311cc244f6c912c496fa8683b01889845c2a7e25e2e412d8712e2a7e
  | 7, 47 => 0x89499291d392c677533f2ec723d58d587731000f4861512c8a6150930e562518f4f2d918
  | 7, 48 => 0xa0854fc7e589fa37958ac3b29931ca74e521b24f66733589fa41553f2c47a379ad9a1d11
  | 7, 49 => 0xaa8ded3967106165459e5387311a820e8d55a089564b1915142b41c11f9770d16cfe4d51
  | 7, 50 => 0x8dcc2427e12d232f3028ce02b35a942aa07888d76953828ac6a1101ecc66ab2b3cc92341
  | 7, 51 => 0xae90ebb479e8f4ab17994c3051a178e6bb3b1bc682eb28d146e93ca74b26ab141d8e3109
  | 7, 52 => 0x25cba2eb1b1d762a15974b4fcbb4a2c6656ca0c4e3d175dda62f3b25e622a2f258e52928
  | 7, 53 => 0xc12e749160c26ba8b1ed205eb18c4a976376cd76907e25db4fd3c76c899c8aa94917750
  | 7, 54 => 0x1cc3e3b528e1f84b1a99aee8f0a975d2362598c4680cd66d18f16b90d422b7a17c26b911
  | 7, 55 => 0xa2d0a6180ba4c8ff51961f8fd635dc3d62399fa2a163d99d6294b188c761e158e2c4fc3d
  | 7, 56 => 0xcacda5694a1c9ab75aa833663649b572a2cf67576350e28d8562390c90e376d0a90c871a
  | 7, 57 => 0x9c5562f402cd2a6b0a9c22e591aa88bebb40b1d2f3395624e2957b3f0f4febb5933aff60
  | 7, 58 => 0x86510d6cdcd4e9631b3f49f0f2d37d1abab0a54aae9618d9f877349c5d2184341e327e18
  | 7, 59 => 0x1ec6a2f44ab469292b21c3a4d12aeb34fd13852ca8744a0d8c7272889ca27461ecd59c78
  | 7, 60 => 0xa54b2763db1d28771841b3a591a5912eb9208d4630c911ee6e2f1b392c506b19bd9280ce
  | 7, 61 => 0x93da275518a4c51815a18f6571e
  | 8, 0 => 0x1ce9aa99dd0ea34da75da0f4d90d2e933da3d120f42391ce833f9ece0e6899d96e733b9c
  | 8, 1 => 0xcfc433b6c5dd10739dce0f73ba6b90f4fcb1c86419d2dd06973b905de42d9895daec2b90
  | 8, 2 => 0x3f69163ab418e62fa8d1e935483d369f21aa91e2431a9cf6263c1541ea348ce41dcb4683
  | 8, 3 => 0xd16a74fa0d469b4789ce6af592d0c6a0e5a9d4a0d767ed1d534589d16834ba2d469b47ac
  | 8, 4 => 0xd22ef559f1eac4a3aad062647aad4a53399ed468b219e3967c4a3d396af499c1ce8073a8
  | 8, 5 => 0xcf48f39a441eab3a39cfc8f5639a1e735190ce6274025d0ea35483cf0e6e5a0d4690879c
  | 8, 6 => 0xb91c84ba728ea1079c5de8507abd2334739041e7aa9a54a69d76399190f48bbcfaef39a2
  | 8, 7 => 0x128f4fd9d58eaf20bb5d8e721aab92ef21a1c4a0f4e83c8694e4bbd467d07a4d268507a6
  | 8, 8 => 0x5de97527ed467749a641e8f5990d5a502abbd069a4683d020f42835daef3a72d6096159d
  | 8, 9 => 0x17c8d77a8b920ce51ac4e94739cd36971389d1ead7643d42c74dacd02ef57a8b91f872b1
  | 8, 10 => 0x1eaed63a58f550e5725de74a2bbc4ea34b1058e4177ac1ee7b21a4d4ea349aa1ce7ee5a3
  | 8, 11 => 0xd4ea19d9ea268338bb8f68e86bbd00e6d9a8b66833e39d2c43484317e857694b96734839
  | 8, 12 => 0xae27207e5de934990d26433fa48bc8e21a021e9339a1d2c8f3d54d269f459fd120f219c
  | 8, 13 => 0xd5ea90790d2693499cd120f4f23cf6b33e8391e7235a11ce8f219fce2534f9cd420f3990
  | 8, 14 => 0x396a743ac8d69d07a3ce6833e3dd10e73cbbd150f2039d4aed7615c869d07a3d16a12825
  | 8, 15 => 0xd1e9356721ce2749a2b96a63c83d448f4ba3d11fb51aa850e757a7d3677454341d1351a4
  | 8, 16 => 0xd5ea321a4d40e473ac5de9b54bb87eaf51aad0c3d06833f2ef59a921eaf45a8851ca2eb1
  | 8, 17 => 0xb968177a5b91c977aa5de9759a55dd11299c87ea977a891aed77a841eb354b1ceaed779c
  | 8, 18 => 0xaaef43903f69343a4c86910639ce6973d9d8bdcb4390ce6433e941ce72e51ad36a19a83
  | 8, 19 => 0x190
  | 9, 0 => 0x4a2512883390e4e4724a1c872723925176725d9c928944a25106bb3920d28725d9c8e472
  | 9, 1 => 0x250e494
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_62 roots_62 8 s ws hint
  | 1 => checkCutEntry dom_31 roots_31 9 s ws hint
  | 2 => checkCutEntry dom_47 roots_47 9 s ws hint
  | 3 => checkCutEntry dom_59 roots_59 8 s ws hint
  | 4 => checkCutEntry dom_39 roots_39 7 s ws hint
  | 5 => checkCutEntry dom_35 roots_35 5 s ws hint
  | 6 => checkCutEntry dom_61 roots_61 6 s ws hint
  | 7 => checkCutEntry dom_46 roots_46 6 s ws hint
  | 8 => checkCutEntry dom_43 roots_43 6 s ws hint
  | 9 => checkCutEntry dom_45 roots_45 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_35 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z5_16 : ∀ i, 16 ≤ i → i < 19 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 19 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_224 : ∀ i, 224 ≤ i → i < 238 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 224 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 238 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split (range_split z6_112 z6_128) (range_split z6_144 z6_160)) (range_split (range_split z6_176 z6_192) (range_split z6_208 z6_224))))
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
private theorem z7_272 : ∀ i, 272 ≤ i → i < 280 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 8 272 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 280 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)) (range_split (range_split z7_208 z7_224) (range_split z7_240 (range_split z7_256 z7_272)))))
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
private theorem z8_96 : ∀ i, 96 ≤ i → i < 100 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 4 96 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 100 → Z 8 i = true := (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 13 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 13 0 = true)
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
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 11 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_63 goal_63 := by
    have h0 : isConstB dom_63 goal_63 = false := by decide +kernel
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

end S_63

theorem low_63 : Lower dom_63 roots_63 goal_63 11 := S_63.noCircuit

def target (x : Fin 6 → Bool) : Bool := (12153149036786154500 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [5, 3]⟩, ⟨.not, [7]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [2, 0]⟩, ⟨.not, [11]⟩, ⟨.or, [8, 12]⟩, ⟨.or, [2, 1]⟩, ⟨.and, [10, 14]⟩, ⟨.and, [13, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_131917__k11_aux

theorem PEqualNP.Outside.V_meta_131917__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12153149036786154500 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12153149036786154500 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_131917__k11_aux.upper, PEqualNP.Outside.V_meta_131917__k11_aux.lower⟩
