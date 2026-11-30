import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_100951__k11_aux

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

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffcccccf0f0c000ff00000000000000fffcccccf0f0c000ff00000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffcccccf0f0c000ff00800080008000fffcccccf0f0c000ff00800080008000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_126
def pairsG : List (Nat × Nat) := [(14, 78), (20, 84), (22, 86), (24, 56), (26, 58), (28, 60), (28, 92), (30, 62), (30, 94), (34, 98), (38, 102), (40, 56), (42, 58), (42, 106), (44, 60), (46, 62), (46, 110), (48, 56), (50, 58), (50, 114), (52, 60), (52, 116), (54, 62), (54, 118), (66, 98), (68, 84), (70, 78), (70, 86), (70, 102), (74, 78), (74, 106), (76, 78), (76, 92), (80, 84), (82, 86), (82, 114), (88, 92), (88, 120), (90, 94), (90, 122), (96, 98), (100, 102), (100, 116), (104, 106), (104, 120), (108, 110), (108, 124), (112, 114), (112, 116), (112, 120)]
def r1sG : List Nat := [14, 20, 22, 24, 26, 28, 28, 30, 30, 34, 38, 40, 42, 42, 44, 46, 46, 48, 50, 50, 52, 52, 54, 54, 66, 68, 70, 70, 70, 74, 74, 76, 76, 80, 82, 82, 88, 88, 90, 90, 96, 100, 100, 104, 104, 108, 108, 112, 112, 112]
def r2sG : List Nat := [78, 84, 86, 56, 58, 60, 92, 62, 94, 98, 102, 56, 58, 106, 60, 62, 110, 56, 58, 114, 60, 116, 62, 118, 98, 84, 78, 86, 102, 78, 106, 78, 92, 84, 86, 114, 92, 120, 94, 122, 98, 102, 116, 106, 120, 110, 124, 114, 116, 120]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [50707564745784]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x2aaaaaaa800000002aaaaaaa8000000055550000555500005555000055550000aa00aa00aa00aa00aa00aa00aa00aa0141414141414141414141414141414142222222222222222222222222222222255555555555555550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc0003fff80380fe00fe01fe1e3c78007e7e466019ef1c5e700331f736de57ffffff000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffea147fffae3d4ff0afed9fe9e3c7915fe7e56657bef1c5e72af33f736de57ffffffa92747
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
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
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 7 := by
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

theorem low_126 : Lower dom_126 roots_126 goal_126 7 := S_126.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(7, 15), (11, 15), (13, 15), (14, 15), (14, 78), (20, 84), (21, 85), (22, 86), (23, 31), (23, 87), (24, 56), (25, 57), (26, 58), (27, 31), (27, 59), (28, 60), (28, 92), (29, 31), (29, 61), (29, 93), (30, 31), (30, 62), (30, 94), (34, 98), (35, 99), (38, 102), (39, 47), (39, 103), (40, 56), (41, 57), (42, 58), (42, 106), (43, 47), (43, 59), (43, 107), (44, 60), (45, 47), (45, 61), (46, 47), (46, 62), (46, 110), (48, 56), (49, 57), (50, 58), (50, 114), (51, 59), (51, 115), (52, 60), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (66, 98), (67, 99), (68, 84), (69, 85), (70, 78), (70, 86), (70, 102), (71, 79), (71, 87), (71, 103), (74, 78), (74, 106), (75, 79), (75, 107), (76, 78), (76, 92), (77, 79), (77, 93), (80, 84), (81, 85), (82, 86), (82, 114), (83, 87), (83, 115), (88, 92), (88, 120), (89, 93), (89, 121), (90, 94), (90, 122), (91, 95), (91, 123), (96, 98), (97, 99), (100, 102), (100, 116), (101, 103), (101, 117), (104, 106), (104, 120), (105, 107), (105, 121), (108, 110), (108, 124), (109, 111), (109, 125), (112, 114), (112, 116), (112, 120), (113, 115), (113, 117), (113, 121)]
def r1sG : List Nat := [7, 11, 13, 14, 14, 20, 21, 22, 23, 23, 24, 25, 26, 27, 27, 28, 28, 29, 29, 29, 30, 30, 30, 34, 35, 38, 39, 39, 40, 41, 42, 42, 43, 43, 43, 44, 45, 45, 46, 46, 46, 48, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 66, 67, 68, 69, 70, 70, 70, 71, 71, 71, 74, 74, 75, 75, 76, 76, 77, 77, 80, 81, 82, 82, 83, 83, 88, 88, 89, 89, 90, 90, 91, 91, 96, 97, 100, 100, 101, 101, 104, 104, 105, 105, 108, 108, 109, 109, 112, 112, 112, 113, 113, 113]
def r2sG : List Nat := [15, 15, 15, 15, 78, 84, 85, 86, 31, 87, 56, 57, 58, 31, 59, 60, 92, 31, 61, 93, 31, 62, 94, 98, 99, 102, 47, 103, 56, 57, 58, 106, 47, 59, 107, 60, 47, 61, 47, 62, 110, 56, 57, 58, 114, 59, 115, 60, 116, 61, 117, 62, 118, 63, 119, 98, 99, 84, 85, 78, 86, 102, 79, 87, 103, 78, 106, 79, 107, 78, 92, 79, 93, 84, 85, 86, 114, 87, 115, 92, 120, 93, 121, 94, 122, 95, 123, 98, 99, 102, 116, 103, 117, 106, 120, 107, 121, 110, 124, 111, 125, 114, 116, 120, 115, 117, 121]
def mpG : Nat := 0x7ffffffffffffffffffffffffff
def pool6G : List Nat := [120238807077944, 120239511721038, 78195098342478, 97981811352148, 57296061402936, 120083478172770, 55157166772024, 100292289771618, 50707581588792, 120238331869268, 99085623430996, 120083767507028, 120238096988258, 78263817822798, 120083718486100, 100293682673679, 29924233470520, 120238807340600, 78164837677140, 120084892891151, 43272286000226]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 17
  | 6 => 241
  | 7 => 993
  | 8 => 717
  | 9 => 40
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xa77b1aa393293ab5825cef3680187f787f9b88bd7f69c3e375eaaef17458a3356f6f8fa155a74f3e53345c8b48df7996439a8f2527b32b2b24646b6705a0a8c803b988e0
  | 6, 0 => 0x23200de6227dd52f21bc9e6920f4ae9f20acc3ff1fed9b801fdfbe921fc38fb41e4349791d84e1f81c0e6c1f1ba1e3591ae4934d19dbbd3519b6677a194644c418aa20c1184ee5ed1826aeb817f6bf5a17d1e8d617a4ec29175dd6de16c44f9915996ad714d380b113810d09133958aa12b62a7c1063ffc61052256b0fce64420efe77a70dd5866d0d02f5cb0cfb0c270c3e09770afd6ddb0ab296ec09f6570c09c2a46d09adeeda095ef3850948053508e67ca20863b3ff07dc9dab0715c12b06e4dad006d80b2b0549c06c05164261050ec96f04ee6d6704e9cd9004e98572043f70d203fd8a5d03eb20ac03cb6e3c03bf91b401f3513101321abb00e7bef5
  | 6, 1 => 0x5080e0da503e77604f4bdbdb4f30967e4e261a884e0507784cfe34a34c68bc324a722e714a4026af4a219f00493dc7a448878b324878206e47b983ef4713d679470c69ff47022a47441ee5034346252742b483ee41a5d81440f7fddb409ae5e33fca015a3f5c39243e4d4adc3e467cd23d18ce7a3cbc73f73c5fb3673c0e5eb43c08f4103b6168e43ac814093a36f18c399e4cee398e59123701c371360f2ad5354e2073342a54a233782c8a3310a8c5321128183123806230d6b87e309e94cc2db2f07e2d6a87432cdff24c2ca8ed402c0753bf2bfff2522964e0a22896356628479fdf2841108f259e45c2259bcdca259638ff252a219f2490ac85242868b7
  | 6, 2 => 0x92c7fbc0911d42cc90eb8a8f90afb8a6907e80cf8f9fde3c8f59985e8f289e548f122ead8e606cdb8cf978fa8cdb9e198b72df238a3b499b885258a482e3f6ce82c74c2c81688fdc810af901803118397fab7d917da649837cde0fc87bcd63687a85ee087a82e5ef798c326978c10bcb77e0581a72507ff071712b9b710bea87707c0f73701126487009635a6f0828046c7f18436c33b0bf6a9b3ad26a823c776931a24368fe8341686ad0dc675c510d6695fd5f65c52a706537a2ea625ad8f061f71ba2616b166d60cce5f6601bba915fcc97555ed6650c5e6753d35e0cd01e5cd618f95b259a9f59bfba9c594311d458b976ee56bd98f556654e8f546cde84
  | 6, 3 => 0xf4744f9eefaf3afbed6113afea48a910e3e5d85ddfa743e8de17a98bda2ec780d9293b06d6eb0808cec286a2cc56b154cb5cde1ac9439cb4c74da921c0ffd72bbd058076ba78e074b96108cfb7ede1d0b4807731b3d276a7b36cc8c7b1c02771b02fc9d0adf4fb33aa548321a970daf8a959a536a7f6a02ca77b1aa3a706107da5657956a43fddfaa2cc2117a2672ec09ee26c309ddb6f969d45752e9d1cb8519c8d54679b8d484a9b5074659b0e2394993439e69547ed5b941383c093e8a667930080e7
  | 7, 0 => 0x97f32020975d7d209700b8f09380fd40929abb7091f22d80909518d0908571508ec05ad08b86191089a90f10891d3ec0863fbfc080ed280077c0398072f7f9a072b8fbc06eb86ba06eb5efe06e6a5af06d02214069ee0590693111506702c4b0630f1ee061fa5300585680905809f5705674f4a0538722e05154b01050ec96f0508f76c04e3e22c04cf7e7604c8ed3704c274a204b3b9c50484cc9b04597f0c0453a71604423e6403ab2eb5037b8987036d905c03652a720313303702f837d302d6b59702bc342702af43b60285c8da021f21580218019b01f2ab5901c8edaf01c0a2e700e3454100df4cef00ca600300c659e600bd3370005fcfe300124782
  | 7, 1 => 0x137d159a13608136134c178f12e1a7ed12a19c301250a6cc124f981e12373fbc1234443f122445001217d218120d0f3e11bc74d311b81b06118dea88110fb50c1105c6a51101aadf10ffcc9c10fe772e10a46f9e1063ffc6105286ac1019c3b410048b0e0fd4a5750facef040f69f3ba0f68d49d0f3ec5f50ee0f71e0eda3acc0e9ae28d0e6fa2b50e393a150e34febe0e18e35e0e150fb00df55ab60d69f8b30d65691d0d1898a10cefce3c0ccb350e0ca67d530c7135af0c51f0e90c3f7a660c3a54940c27589d0c0222b40bee46010bda75390b2abbb60b1cf3e20afa06d00a8a9ccb0a6e173a0a6cb8d80a61ec200a448bfe0a3f68350a35e04f09886791
  | 7, 2 => 0x1e7eb14c1e54eed61e4bb9171e0e51b91d3c2d0e1cfaceec1cf51ab41c76082a1c71e4881c1b4f211c0c404f1bf9dfd31bf5e1041bd7173a1bcad3701bbca6341baa94c31ba3207c1b81a0291b6db82a1b61e0a31b37b0251b265ac11ae869901ae187861abab8251aa030a61a8af6b41a20c47019f6988819edad7f19c4bac919a3723619864850195e111b19352012191b9f8b19011df918c2ec081874ded0182d10ee1815c0da180bc52117f3691517e67a6017bf34b4178e88c9173fb09716e0664516d9da461666cf1b166030cc165ad6cc160187df15d145f615c9631715bcb092153e33c314a557e0149d5878146ac20b13b0aa6913a9910b1385109f
  | 7, 3 => 0x296f7d68293f643628fb3b4428a985ec28727a44285c4dd92829122c28124cda27e6dd3527b71d74279bda77278b7ca5275e425426c41248268b5817267a268c26668a43265d76572650a4c82616ccf42608a2b82604191425de164a25b8ea7e254d36b0252a219f252081eb24e08d7224b2ba81249ed5922457c9732449b05c241e76af23f4142323e6a35b23daaaca231151c22304fb0d22ee679722e832252290d0282277646122508b892192358f21833ea1211720f5210621ad20d44a1520bf63c920b904b8208cecac2086e9f0205b4efb20525893202fec442022f7f52014f6c6200418631f48da541ef403fe1ee78b031edc11f81ebb6f221e8a09ba
  | 7, 4 => 0x328181fc32607e9c3204fa4d31fa49f931ddb2e431d5f72f31d426d331d1db6931b1172130f8a76830ea050630c187483096061d30773b9f305d900f30298b25301b0d46300dcf042fce003c2fc206492fa77c282fa1bc442f547a8d2f45eb3b2f3605002f2ce4cc2f24dae12f08b7312ea2529b2e5e87332e2d98992e2bc1752e1b1a982e17c79a2dd1e7c02dc2dfc42d3c4e342d0d35552d054bb12cc663a72c76e7bc2c25ca3b2c0bc31d2be875e42bc41b672bb3d4342ba205482ba14e5f2b92157d2b8c9e672b6264c42b57f9062b45ab802b41ce8e2b2ee6b12ae907422abcd6762a9d14172a7f57d22a6e6cd02a5c92ff2a4e6ff529ea602029e34875
  | 7, 5 => 0x4062af3140438986403b100f3fa462ac3f0ca2f23ecf1afe3e4b1ee13e43a00d3e06d4c33df1af803dab0aa53da1925e3d459d153d306db33d2edc593d18ce7a3cca105d3cabcc2d3c766e513c763adf3c7613233c338dad3c3132a73c1464d73c08f4103bdd40a63bcbb1963b8770e43b56b80b3b523aaf3a6dfa2b3a6769953a14a5ed39c157c739c0a704399419c3395d73d239260b2a38b4604b386169bc37ccf3823798d13937754f5e36c2c61036ae2358367e9fd2364a85543610934135e429ae35c8ed59352a871634b1ebf2349c32e3347febe2347ab70e3403f10633a2557d3397d08533754981335a973e3352c396332c4b1d32c06a0632c021e8
  | 7, 6 => 0x4ba9c4c84ba183034b4f885c4b0f9b704af7ca634af6c6034a9105ab4a77870c4982a83a497a9c3e496638ed495d7fa148eba98648e27d6448d1af4748a074f0485aadf0484b38dc48471d16481ce81547cdac8a47bfe513479ddf184793b53d4776b23b470c69ff4634331745f9c48845eb763a45e23fe945a8854c459b6cdd4598f8e745553f8844ea75fb44e90a15449aec0f44902830448f6a41446036eb4424224d43f0fb0443dcf02d43beafb74361a93f434e2aa442aed54d428bfec14286ca78427d6d00424d1e5141e1cfe041dca50e41d04df241642d714128b858410163bd40f7fddb40f555e240b572d740b0f8cf4088dc53407c8821406732c9
  | 7, 7 => 0x5a25d2055a18f8a059c7dc1a59af49fa59a76ea1589098175843081a5801c42a57bd6903577cac4656bd98f556b5173b56a319c956650c9955d15a345578dbed556ef3b3556012295542dcad54ff0d665490727554357bce53e2c52953ba0d8353b74a9a53877f18536a91e2533f520a52e892b352351872522f72ed51bceae6516ff4c8516870d550eb3dd05033f45150163bdf4ff417044fd735c54f7e7cf44f794c924f7385d94f475a144f3dc68f4eeebebe4ebea1d94e6f646e4e04f6154deb8f024dd8066a4dd64c174daf738d4d3320ad4cfe34a34cafc42b4c9b77ea4c999c884c7868a14c68bc324c350c634c22658c4c0a31dc4be2eb4c4bcddd2b
  | 7, 8 => 0x65d8a34865a3f96a6566451d6524d4b464e7d4c5645d12ab640b0b216401096263e67dd563902cd5638adff96368653463340903630f399962f9466b62e9a1cf62d1bbfe626014076236c44d62369c91622700646200f11861c4ca096145a553613ae8b16105ed1760da198d60b4ef9f607c51dc604d690f603d677f5fec8ce45fd12aa25f57bf115f4037585efa1cd85ef28c9d5ecd89fe5ea479365e21f32a5e0501665dfd2e695ded0e415d637a325d448e255d3e28165d2a089a5cbb1baa5c69f2f15c5e68305c5e381e5c13339a5c09abb45beec3b25be1c1aa5bc1c96e5b5bdba75b2f385c5af9d14a5ae63bb05acaf7bb5aa9b1995a7d058d5a659f51
  | 7, 9 => 0x763e52c0761b003276163cae7603029975d37858759330d2751a0d7c7516bf66744b2fc67404f1e473d834ca7318b35072562a0c71f0a601719afeef713c407e70f0696570e66c6970dab2b370abd6ca709007b3708c04e0708b2064706e7105705a60a2703d20ac6f61bd9c6f0d31046ee49ddb6ece9a516e295eb96d9f73646cf2dada6cf2899a6c9e0db56c895a616c3955c36c30ddd46bb9b00a6b828e3b6b2975c86b12ba756af397156aef6af06a7750716a5d6d8d6a3f64176931a24368cf74db68825ff86849dfc2683442a4679e9220679d2e7c6782860067607f7d674db090674794956713386466f2a25166dbb40166d4b9cc66ae447a66028f3c
  | 7, 10 => 0x8645f255861c2e0f85966c7e8530b54b852758b68494356b848f9194847892e4840328a083bdb7d783b1fbbd834dc40283134f6283085bea82bdd06b82af60f18269d18282649a2081fd568a81ab1ba08168d1ec8167310080b0623380761e007fefb15a7f7740317f6653577f0d5c5f7e6a77537e3cba347e1641fe7e09bf007e0913087df9ddbe7d6c15fc7d573e807d2177ed7d0d2faf7d0a8db37d033f977cfc958b7cea26557cd8d37e7bfd909a7bf5e21c7b92d5907b6994847b4e07a07b35cfc17b2cdee67b0f8c157a7d515179f6d08479a21aeb78ea442b78d1f4b478c3b67878a679a97897571878273e6277cca6d9774daf85768628ac76658cb3
  | 7, 11 => 0x983f724e97be88cd97bb0c79979656a29787e5309757991a965f42d896416d52963ad88e95dcf3a895cf48e895738f3a94e3145094cd206b94b35c5a93c53f1392cbdb9a91f1b59091eef7d39113a2ba90f27a0090e9361a90e37b6190dcb83e90d4b8d69041c92b8fd751e68f7be49c8f5dd3288f156fc48f0439188ec594d28ec322f78e51afca8df3f5888deb1aab8da333cb8da15e9c8d4c72af8d44168d8d30e9e78d1c1ad58c8f94688c5bedf68c4661908c3df0498c19c0bc8a45159489ba2550898c180c897912928972a06889602e078951777288f3d1a288eb1ddf88dc4f8288d88a2d8874acec884a06e78737080086e9adc28698f625868e9052
  | 7, 12 => 0xac9d4b7eac65e7a8ab392a54ab15b541aabb13fba9beef19a959a536a93f929ca8d1e28da7df69cca7a52599a7a34756a70ff54ba6a8f0bfa6971700a60bcf3aa6076445a5ecd2b1a5df2d46a53e5d47a5131d6fa5079c5ca4d55030a4bc5e18a49e2640a462f6eea40fe6ada38b0130a3120dc9a2d4b0bba23cb56ba2332987a20951b7a1c4a359a13bc272a08012299fac8b849fabd1cf9f8d96e79f55cc2d9f25729f9ee672889dede79d9de7e4dc9dbfc3e49d950c5d9d94ea5e9d39eba59cf576d99ca4ddc49c797e4c9c542b6c9c05d7fc9b8d484a9b7673659b7335b09b6ae1f69b0e5f319b0d9c679a9a9c9d9a552cae99410154993a630598d14287
  | 7, 13 => 0xc55a2346c53766f3c53154c8c506b13dc47e605ac47e3942c4198dc8c3246cf4c31dbbbfc2d8d9ffc2ac82fec19019f2c11c134cc0e47d7ec042572fbfee87bcbfba1f23bf6e1062bf4c849dbdbd99c6bda6d551bd816734bd6fdd6cbd0e6ebebb4add57bace1b3bbabbfff4ba4f1eabb9509c4ab9355c5ab9344ae2b8c36772b89a4bd5b82f4b4cb7ae08a2b7a1f54db777c4cfb5f12616b5c72fceb5a4d64fb4ac0da2b41304f0b3cdb8f7b3c3bd06b2d23b4ab2b65ccfb25789bbb21132e4b17be717b0f0de3ab0a26912b06b73f1aff5525cafc067caafaa1dc6afa095e0af2ac814aefcb991aec2a81daea20834ae322b3fadc0bf04adbefb81ad3a037d
  | 7, 14 => 0xe4d3fea7e44924d3e3fe676ce3d9d697e2a5312be1ed1569e08e32fbe059d6cadfdd4bbcdeea97d0de635fcdde1a2cf5dd7de9dadd191330dd0386cadc3e8f5edc185a64dbb82133db33a2eadb2135bedaf1cd85da5b08afd9ec8cf9d98405e5d82b1f97d69cd7bbd66d17e9d654ba97d64c5e49d5c22955d59440b6d5669d3bd56132d8d43ee6d4d3984e2ad2f06e18d2c617f7d2bf91f9d17678aed14c61b5d130158dd0e5cc5ed01cb6e7cf007eb0ce143b7dcdd1fc9ccdb5eb8acda85886cd679067cd3d5fe9ccf54431ccb0237dcc56b154c9f7080bc9b8d592c963e4c0c8e4c00ac81a5adfc813aa97c7d6cdfec6c25750c5baed76c56fb8e0c56630fa
  | 7, 15 => 0xfc5978d2fb3c0fc5f9a1a99ef8e42331f8d54773f84907b6f72cb833f6e9a8adf5e3b212f55246cef4a87c20f3b2c976f3643e79f2d47587f2c921e4f0f93e04f0af8180efd58197efaf3afbedbdd211ed6113afed4b5bdbed4a3ecaecfd6279eca7257eec7bd2e2eb59dbd0ea86bbdde95de944e84f7ceae73c13c8e668c321e4d7559f
  | 8, 0 => 0xc773f860c5d09e50c51f0e90c0d30c80bfe0a830b0609310af4c63f0ab35a530a944c7d0a7c280e0a7b81a90a79ceff0a6e173a0a39349c0a332f510a1fa6d609de22d109d68ccf09b19a350958a75709362f25090539cd08f35af2089092cb0833f08107db97c807c4f17b078c2302074f616d074f5184072f7f9a072b442106eb5efe069910f8068a02260630f1ee05dedabf0542e9eb05133d1404e2615e04d9263804c063540455b2390449746d03b7b653039fa6b50335e21d030b9f2e02c61e3b02aad2c5029f3d03025d084f02364b0c022591170207384501dbcf080149a9e5012c952501203cb5011ae94c00ddf2a300cfb35b0028e6e600274461
  | 8, 1 => 0x1afe2ed51ac0a6871a8a871e1a69146e1a0a904719d9378519cec22119adf713194af0fa19056fde18f6971718d249fc179e92531795e89716bebe4f168f19c115ecdf7b15c9f8f41526407d14a557e0149d58781472a59a14577e26143b447a13e03d4013d5d67113b9b29913b0aa6913a62290139e092c137c4e3813741cbf136e7e0313172ba712afea60127e0843120d0f3e1203cd3d12034bf411f56dd811f2fca411aa665d11a74fbc118dea881134d98b1133706110fb98ac10cf47f7100673930fd78a7a0fccaf800fc3b1df0f3fa5900f3ad1d20f0eb80d0ebf39420ebc67fb0e0815b50dadfa5a0d3268a60d1f0d050ca67d530c96cc030c8c6ab9
  | 8, 2 => 0x2b6edaf12b61d0852b1fd4852adb030f2a92cbe42a7f57d22a4383fa2a23fcd82a134ad929ea602029cf964b29c1469029bd37e2299e18fb294880552946da27292cd5a028e43b1e28d33cda28c93b4a27b71d742795f4ba27700177263c19f42629e4ba2617efd52603f20d25b8ea7e252c39f925050bbd24582c842406283b23c8f7f123771c99227957f7224ab55921fceae3216a7a5e211ed87820fe59dd20e98c7920e76f1520d44a152073dbac20413c611f6c42e51f598dcd1f233dd11f1de2f31dedaf2f1da0ad9c1d6cc1251d29cf891d12c60c1cf51ab41cca14431cb620801c4f9d401c429a3b1bfa5e071bcad3701b7a5e6c1b5837d81b37b025
  | 8, 3 => 0x3dd5d1c13d4653de3d421e443d4090303cecc7523ceb48163caadeff3c82caf53c5548163c1a0eb13bef7fd43b7a38d33ac240543ab903833a5d6d8d39def1f939c157c739b9f00639b588833958a0f338e1339038b59803386f3fd637db8c59378e462f3758d8c136b8da2f36703f89360b263135d682b2351f28e7351a71ab34fa3e953415ef49340a2dc33396ca93333debc03320e7c332f7a62632ebe777326090e2321af59831e4c1ee31caa44b31b11721316461b03157935130f8a76830ef0df92ecb0af82eaf12402e8161812e5e87332e5ad0f42e4d59812de250752dc2dfc42d9c2f0a2d85324f2cfa0dc62c6412602c54b4db2c07c3d52b760615
  | 8, 4 => 0x4d8b8bdc4d654bd94d1f0d0a4d0926484c976bcf4c3413564c197ce34beff0934b8bd0864b68370a4b4f885c4a46c8134a3e12424982a83a4979bcf2493fdda94881287348729a87485d335648262bfc4824f9f147aa8650479eb2bf479b573f475dbbe84747e7a84732c7a14729fcca4719203d467d24f346710d20465f8381462e36a144fac76444a1f9124424224d43ef3faf43baff4443193243431145a443007ac442a966054273a13c426ce242423aaae84210a9cf41f729fd41dca50e41ce8a6741bedf3841a5e610416b83fa41082a1640fbaa51404f1c0b404bf199403b100f3f6bf1183f3c68383f2081f13ee651823ea9d6383e8e344a3e70b658
  | 8, 5 => 0x6256236e623d59bb61ea5a3f61da8d7c61c4ca0961aab76f616e6cfb615fcb716123ef4760de9ed7606bdc575ffebdc45f0070025ed814615ec4e5225e7a48b85e76f40d5e46c38d5e10b92b5dfdfb1f5df314645d2578a05cd9d4965ccd19515c99a7b05c83f2055c5e68305c4f4d0e5c13339a5c09abb45b642e405b03cc9f5abc8ed05ab1743c5a659f5158d9d41758afec9557071c3856f6dacc56e8bb2356cab36256bc14ea55ca6f1f55b5695755b0691a54faa4b654b439e8547a381d53a138d552f4ce4052d9dbb35288adbf528778155259d3f651e8ca4851b693ab4ff417044fd860234fd5168d4f47666b4f3dc68f4f23b3f54ef8d9b44ea4dd98
  | 8, 6 => 0x7506df3b74c2d76b744b2fc67433b9e77432ac4a735d925172f0848b72973ea3723112c2722f1a60712eded37124643070c409cc709f29e0709007b3706ee5426ffb47d66fe72bac6fe334a96efb5b9c6ece9a516ecdba586e9f6f316ddf9bf86ddf391b6db13d6a6ca5b7746c6fb5386bdfc9916bd100ab6bc50eb06aef6af06aad1ab56aa615616a43e06669a020e96990f250698745fb696c7d4d6905f1de689a8b93686b79bd67fd978d67c38335679d2e7c670c27f966a00faf668492776633c4bb65a9e55465a3f96a658d4dec6589e6d0657e3cb1653f8376650d0185648b31c7640b0b2163edca6b63e72fb763e0daa36379968f632cf89862e4a824
  | 8, 7 => 0x88f3d1a288d9bf08887fc317879cb8be8679d8ee85e9baae85a5fba685618e7785096e758494356b848e733984833e2e83f51b858379858d834f78638319792382bdd06b8269d1828245fc6c81fd568a81cb3c7181825f1680f8674380bf2f29808328c380761e00805cdfa1800163fe7f3218677f07cb617eb1fcf27e66cd0b7e439ce07e29b6107ddf8e827cd1c3137c5139427c29ac4f7bf5a68f7be7163e7be06ce07b71e4607b6994847b4f81ea7a915ed17a7d51517a72d5957a4f05177a4a86af796de2c778684b4e781bbe887761408c775fe21d7703944876f5200b769239d8768099a476808453763302ef75a33844757c98e9757993917546e97a
  | 8, 8 => 0xa729c84aa69ea38aa6132c8fa5e1048ba5b90342a5979a20a595d4a4a53e5d47a5131d6fa4bc5e18a3bc95ada1798e48a11191f4a0cdf1f59fe86e8d9fdffdca9fabd1cf9ed6f20d9ea809f79e3da5289d88b8ae9d74f3089b2729919af4a6149ac5a49b99f3538199a889eb9980045f99563c299953801d98a02c33988a940b980b9786971b78fa96207c3895beaa369575775e95244d06942285489403e07a93ef512a936e5d7d92e0a5cc92b76c1d925f47ca924c0e4492251e769176e311913f15cc90f3b9b090bdf75290bb5efa904481bd8f0439188e51afca8d7d2b808cf9d90f8cf5db518ca426748bf9ac1f8bf8ef468addefd2896c9c9e896c6154
  | 8, 9 => 0xc31a71ffc2f82f95c28895cfc23db30dc1c961a3c1a17268c1905420c0b1d38bc05ae385be3cff8dbd919daabceb6dddbca76cc7bc99bf6dbc493651bbec2fc5bb73ec4eb94a71c2b9344ae2b917cd8fb91526ddb8d96746b7f3667ab77b7096b777c4cfb54ee1f2b5416367b428e0a8b4005fd8b38bd90ab36f1e86b3491b5db3294770b30751c1b2eae545b2840b19b21132e4b1b9b89cb0def860af18598aada8e087ad3efc7bac905a35ac4113c9ac040c56ac03c689aba938e9aba72f48ab8343f3ab623f55ab24231eaa913bfaaa8f5ebaa9dcb0daa9a9ef92a9167427a8b166afa87d0737a854886da7d86a90a7d6ccb2a7b45779a7a52599a7a34756
  | 8, 10 => 0xee5c5056ed6113afe9b49d18e92179cde90c618ae6c9add1e605e7c2e5439b84e4ee52bee48b24f7e3e7eb29e3db6be9e39c45fae2699555e1e9a166e1b418c1e19a597ce02ff8c6dff6d8e6df995cf2df752a01deea97d0ded08536de635fcdde1a2cf5ddcd7784dd4e61d9db9cc1d4db8df0b5dac79d07d980a4dad8a058a1d866e599d85ec19bd6d774dfd64c5e49d5785759d54d50f2d4950c5cd4029aa7d3c19d67d3261dd9d2ef6187d292fa8ed0a04b2ccfe6bf07cf7e006acf2bfc21cf1e1ca8cd75390ecd3d5fe9cd2c68a3cb10881bcb0bf4d2cacc134fcaada87dc963e4c0c949d226c7d6cdfec749d4ecc665ab70c6160ec4c4c3a943c401c7bc
  | 8, 11 => 0xfbb07c3ff649ea54f5e3b212f4ea3e47f4a87c20f498f3c6f2721ab8f16dda4df0f93e04f0af7675efced22eef83ac5cef463ff4
  | 9, 0 => 0xfbb07c3ff4ea3e47ddcd7784dac79d07d54d50f2d292fa8ecd3d5fe9c2f82f95b777c4cfac905a35a11191f49222e770904481bd85e9baae7be7163e7b9511f56aa6156163e0daa35e7a48b85c4f4d0e586cdc5d4d8b8bdc475dbbe83f2081f13dd5d1c13d421e4431caa44b2eaf12402a92cbe4227957f71b37b02519d9378515d5932113753dcd120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00ff00ff00ff00ff00ff00ff0f0f0f0f0f0f0f0f7f7f7f7f7f7f7f7fcccccccccccccccc00000000000000000f0f0f0f0f0f0f0fffffffffffffffffffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000ff00ff00ff00ff00ff00ff00ff00ff00cccccccccccccccc8080808080808080
  | 0, 1 => 0xccccccccccccccccccccccccccccccccf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0ffffffff000000000000000000000000ff00ff00cc00cc00ff00ff0088008800f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0cccccccc000000008888888800000000ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f08080808080808080
  | 0, 2 => 0xcc00cc00cc00cc00cc00cc00cc00cc000000ffff0000ffff0000ffff0000fffff0f0f0f0f0f0f0f00000000000000000ff00ff00cc00cc00ff00ff00cc00cc00cccccccc00000000cccccccc00000000ffffffff00000000ffff000000000000ffff0000ffff00000000000000000000ffff0000ffff0000ffff000000000000
  | 0, 3 => 0xfcfcfcfcfcfcfcfc0000000000000000ff000000ff000000ff000000ff000000f0f0f000f0f0f000a0a0a000a0a0a000f0f0f0f0f0f0f0f08000800080008000fff00000fff00000ffa00000ffa00000f000f000f000f000a000a000a000a00000000000ffffffff00000000ffffffffffccffcc00000000ffccffcc00000000
  | 0, 4 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffccccffffcccc0000000000000000ffff8888ffff88888888888888888888ffff000000000000ffff000000000000ffffffffffff00000000000000000000f0f0f000f0f0f000f0f0f000f0f0f000cccccccccccccccc8888888888888888c0c0c0c0c0c0c0c08080808080808080
  | 0, 5 => 0xff00ff00ff00ff00ff00aa00ff00aa00ffffffffccccccccffffffffcccccccccc33cc33cc33cc33cc33cc33cc33cc333f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3ffff00000fff00000fff00000fff00000f000f000f000f000f000f000f000f000ffffffffffffffffaaaaaaaaaaaaaaaaffcccccc00000000ffcccccc00000000
  | 0, 6 => 0x55555555555555555555555555555555aaaaaa00aaaaaa00aaaaaa00aaaaaa00fffffffff0f0f0f0fffffffff0f0f0f0ffff0000f0f00000ffff0000f0f00000f0f0f0f000000000f0f0f0f000000000ccccccccc0c0c0c0ccccccccc0c0c0c00000000000000000ffffffffffffffff33333333333333337777777777777777
  | 0, 7 => 0xffffffffffffffff8800880088008800c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8ececececececececa0a0a0a0a0a0a0a0ccccccccc0c0c0c0c0c0c0c0c0c0c0c033333333cccccccc33333333ccccccccffffff00ffffff00ffffff00ffffff00333333333333333377ff77ff77ff77ff
  | 0, 8 => 0xffffffff00000000ffffaaaa000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fccccccccccccccccc0c0c0c0c0c0c0c0ff00f000ff00f000ff00f000ff00f000f0f00000f0f00000f0f00000f0f00000aa00aa00aa00aa00aa00aa00aa00aa00ff00cc00ff00cc00ff00cc00ff00cc0033333333333333333333333333333333
  | 0, 9 => 0x3333333333333333ffffffffffffffffffffffffffffffff8888888888888888ffffff00ffffff00aaaaaa00aaaaaa000ff00ff00ff00ff00ff00ff00ff00ff0cccccccccc00cc00cccccccccc00cc0000ff00ffffffffff00ff00fffffffffff0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
  | 0, 10 => 0xf0f0f0f0f0f0f0f0a0f0a0f0a0f0a0f00f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5ff0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0ffffaaaaffffaaaa00000000000000000f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3fff00ff0000ff00ffff00ff0000ff00fff0f0f0f0f0f0f0f0a000a000a000a000ffff0000ffff0000ffaa0000ffaa0000
  | 0, 11 => 0xffffffffff00ff00ffffffffff00ff00ff00ff0000000000ff00ff0000000000f0f0f0f0f0f0f0f0a080a080a080a08088888888888888888888888888888888ffffffffccccccccffffffff88888888ccccccccc8c8c8c88888888888888888fffffffff0f0f0f00000000000000000ffffffffffffffffa0a0a0a0a0a0a0a0
  | 0, 12 => 0xff00ff00ff00ff00ff00aa00aa00aa00a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5f0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f50f0fffff0f0fffff0f0fffff0f0fffffaaaaaaaaaaaaaaaa0000000000000000cccccccccccccccc8888880088888800ff00ff00ff00ff00aa00aa00aa00aa00ffff0000ffff0000aaaa0000aaaa0000
  | 0, 13 => 0xcccccccccccccccc8c8c8c8c8c8c8c8cffff0000ffff00000000ffff0000ffffccccccccc0c0c0c08888888880808080eeeeeeeeeeeeeeee0000000000000000cccccccccccccccc8800880088008800a000a000a000a000a000a000a000a000aa55aa55aa55aa55aa55aa55aa55aa553333cccc3333cccc3333cccc3333cccc
  | 0, 14 => 0xff00ff00f000f000ff00ff00f000f000ffffcccc00000000ffffcccc0000000080808080808080808080808080808080fcfcccccfcfccccc0000000000000000f0f0f0f0f0f0f0f0a0a08080a0a08080ffccffcc00000000ff00ff0000000000fcfcfcfcfcfcfcfca8a8a8a8a8a8a8a8f0f0c0c0f0f0c0c0f0f08080f0f08080
  | 0, 15 => 0xaa88aa88aa88aa88aa88aa88aa88aa88ffffcccc00000000ffff888800000000fff0fff0fff0fff0fff0fff0fff0fff000ff00ff00ff00ffff00ff00ff00ff00ccccccccccccccccc000c000c000c000f0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0f0f0f0f0f0f0f0f0f0a0a0a0a0a0a0fffffffffffffffff0f0f0f0f0f0f0f0
  | 1, 0 => 0xff00ff00ff00ff000000000000000000ffffffffffffffffffffffff00000000aaaaaaaa55555555aaaaaaaa55555555cccccccccccccccc8000800080008000aa00a000aa00a000aa00a000aa00a00000000000ffffffffffffffff00000000f0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e000ff0fff00ff0fff00ff0fff00ff0fff
  | 1, 1 => 0xff00ff00ff00ff00ff00ff00aa00aa000000ffffffff00000000ffffffff0000ffffccccffffccccffff8888ffff8888cccc0000cccc00008888000088880000ffffffffffffffffffff0000ffff0000f0f0e0e0f0f0e0e0a0a0a0a0a0a0a0a0ffff0000ffff0000ff000000ff000000cccccccccccccccccc00cc00cc00cc00
  | 1, 2 => 0xfffff000fffff000fffff000fffffaaaaaaaaaaaaaaaa8888888888888888f0f0f0a0f0f0f0a0a0a0a0a0a0a0a0a0ff00cc00cc00cc00ff00cc00cc00cc0088888888880088008888888888008800ccccccccc000c000ccccccccc000c000fefefefefefefefeaaaaaaaaaaaaaaaa00000000000000007777777777777777
  | 1, 3 => 0xf0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a03c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c33333333333333332222222222222222f0f0f0f0f0f0f0f0a0a0a000a0a0a0000303030303030303fffffffffffffffff0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffffaaaaaaaaaaaaaaaa5555555555555555
  | 1, 4 => 0x8888888888888888808080808080808033ff33ff33ff33ff33ff33ff33ff33fffcfcfcfcf0f0f0f00000000000000000ffffffffffffffff8080808080808080fcfcfcfcfcfcfcfcecececececececec3333333333ff33ff3333333333ff33ffff00f000ff00f000ff00a000ff00a000f0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0
  | 1, 5 => 0xaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a00f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0cccccccccccccccc3333333333333333fafafafafafafafaaaaaaaaaaaaaaaaac3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3f0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0cccccccccc00cc00cc00cc00cc00cc00f0f0f0f0f0f0f0f0a0a0a0a080808080
  | 1, 6 => 0xffccffccffccffccff88ff88ff88ff88cc00cc00cc00cc008800880088008800ff00ff00f000f000ff00ff00a000a000ffffffff00000000ff00ff000000000000ffff0000ffff0000ffff0000ffff00ffffffffffff0000ffffffffffff0000ff00ff00ff00ff0000ff00ff00ff00ffff00ff00c000c000ff00ff00c000c000
  | 1, 7 => 0xcccccccccccccccccccccc00cccccc00ffaaffaaffaaffaaffaaffaaffaaffaaffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000ffffffffffffffffaa00aa00aa00aa00fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffffffffffffffffff00ff00ff00ff00ffff0000ffff0000ffff0000aaaa0000
  | 1, 8 => 0xafafafafafafafafafafafafafafafafff00ff00ff00ff008800880088008800ffffcc00ffffcc00ffffcc00ffffcc00fcfcfcfcfcfcfcfcf8f8f8f8f8f8f8f80f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0aff00ff00aa00aa00aa00aa00aa00aa0088888888888888888800880088008800aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0
  | 1, 9 => 0x44444444444444444444444444444444aaaaaaaaaa00aa00aaaaaaaaaa00aa00fffffafafffffafaaaaaaaaaaaaaaaaaaaaaaaaa00000000aaaaaaaa00000000333333333333333333ff33ff33ff33ff00000000000000005555555555555555afaaafaaafaaafaaafaaafaaafaaafaae0e0e0e0e0e0e0e0a0a0a0a0a0a0a0a0
  | 1, 10 => 0xcccccccccccccccccccccccc88888888bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbfcfcccccfcfcccccccccccccccccccccaaaaaaaaafafafafaaaaaaaaafafafaf5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5fa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaffffffff00000000ffffffff0000ffffcccccccccccccccccc88cc88cc88cc88
  | 1, 11 => 0xfff00000fff00000ff000000ff0000008888aaaa8888aaaa8888aaaa8888aaaaaaffaaffaaffaaffaaffaaffaaffaaff77777777777777777777777777777777ffffffff00330033ffffffff00330033f0f0f0f0f0f0f000f0f0f0f0f0f0f000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeefffafffafffafffaaaaaaaaaaaaaaaaa
  | 1, 12 => 0xffffaaaaaaaaaaaaffffaaaaaaaaaaaaeeeeaaaaeeeeaaaaaaaaaaaaaaaaaaaaffffffffffffffffffaaffaaffaaffaa00000000ffccffcc00000000ffccffccffffffffaa00aa00aa00aa00aa00aa00ffccffccffccffccffccffccffccffcc5550555055505550555055505550555000000000000000005f5f5f5f5f5f5f5f
  | 1, 13 => 0xffaaffaaffaaffaaaaaaaaaaaaaaaaaaffffffffffffffffffffffffaaaaaaaaffffeeeeffffeeeeaaaaaaaaaaaaaaaaffccffccccccccccffccffccccccccccffffffaaffffffaaaaaaaaaaaaaaaaaafff0fff0f0f0f0f0fff0fff0f0f0f0f0ffff888888888888ffff888888888888ffaaffaaffaaffaa0000000000000000
  | 1, 14 => 0xf0f0f0f0f0f0f0f0f0f0f0f000000000f0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f0ffffffffaaaaaaaaaaaaaaaaaaaaaaaa22222222222222222222222222222222ffffaaaaffffaaaaaaaaaaaaaaaaaaaafff0fff0fff0fff0aaa0aaa0aaa0aaa088ff88ff88ff88ff88ff88ff88ff88ff
  | 1, 15 => 0xffffffffffffffffccccccccccccccccaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeecccccccccccccccccccc8888cccc8888ccccffffccccffffccccffffccccffff0000cccc0000cccc0000cccc0000ccccaaaaaaaa88888888aaaaaaaa88888888f0f0f0f0f0f0f0f0f000f000f000f000fafaaaaafafaaaaaaaaaaaaaaaaaaaaa
  | 2, 0 => 0xcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cffffaaaaffffaaaaffffaaaaffffaaaaaaaa0000aaaa0000aaaa0000aaaa0000aa00aa0088008800aa00aa0088008800ffffffffffffffffffff000000000000ff00ff0fff00ff0fff00ff0fff00ff0fffffffcc00000000ffffffcc00000000
  | 2, 1 => 0x8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f00000000ffffffffffffffffffffffffaaffaaffaaffaaffaaaaaaaaaaaaaaaaffffccccffffccccffff0000ffff0000bbbbaaaabbbbaaaabbbbaaaabbbbaaaaaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0fffffffffffff0f0000000000000000000ffffff00ffffff00ffffff00ffffff
  | 2, 2 => 0x333300003333fffffffffffffffffffff0f0fffff0f0fffff0f0fffff0f0ff00ff00ff00ff00ff00cc00ff00cc008c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8cffffffff00000000ffffff0000000000ffffffffffffffffaa88aa88aa88aa88ffff0000fafa0000ffff0000fafa00000000000000000000fffffffff0f0f0f0
  | 2, 3 => 0xaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0af0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c088008800880088008800880088008800f0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f0ffffccccffffccccffffccccffffcccccccc0000cccc0000cccc0000cccc0000fffff0f0f0f0f0f0fffff0f0f0f0f0f0
  | 2, 4 => 0x55554444555544445555444455554444ffff0000ffff0000ff00000000000000f0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f005050505050505050505050505050505ffffffffffffffffc0c0c0c0c0c0c0c0aaaa8888aaaa8888aaaa8888aaaa8888afafaaaaafafaaaaafafaaaaafafaaaa
  | 2, 5 => 0xaaaaaaaaaaaaaaaaffff0000ffff0000fff00000fff00000ffffffffaaaaaaaaffffffffaaaaaaaaffffffffffffffffff000000ff000000aa00aa00aa00aa00aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00aa00aa00aa00ff00ff00ff00ff00ff000000ff000000ffffccccffffcccccccccccccccccccc
  | 2, 6 => 0xfffffffffafafafa0000000000000000333333333333333330303030303030300000000000000000aa00aa00aa00aa00af00af00af00af00af00af00af00af0055005500550055005500550055005500aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0ccccccccccccccccccc0ccc0ccc0ccc0aaaaaaaaaaaaaaaaffffffffffffffff
  | 2, 7 => 0xfffffffffafafafaaaaaaaaaaaaaaaaaf0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0aaffaaaaaaffaaaaaaffaaaaaaffaaaaccccccccccccccccccccccccc0c0c0c050505050505050505050505050505050ffffffffffffffff5555555555555555000000000000000000ff00ff00ff00ff0000000000000000fcfcfcfcfcfcfcfc
  | 2, 8 => 0x550055005500555555555555555555ffffffff00000000aaaaaaaa00000000eeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaa555555555555555555005500550055005555555555005500555555555500550000000000ffffffff0000fffffffffffffff0ff00fff0ff00fff0ff00fff0ff0000005555000055550000555500005555
  | 2, 9 => 0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c00ff00f000ff00f000ff00f000ff00f000005555000055555555555555555555babababababababababababababababa03030303030303030303030303030303ff00fa00ff00fa00ff00fa00ff00fa00cccc888888888888cccc888888888888bb33bb33bb33bb33bb33bb33bb33bb33
  | 2, 10 => 0xfefefefefefefefe000000000000000088cc88cc88cc88cc88cc88cc88cc88cc0000000000000000a0a0a0a0a0a0a0a000ff00ff0fff0fff00ff00ff0fff0fff00000000ffffffff00000000ffff0000ccccccccccccccccc8c8c8c8c8c8c8c8fffffcfc00000000fffffcfc00000000ffffffffcc00cc00ffffffffcc00cc00
  | 2, 11 => 0x5f005f005f005f005f005f005f005f00ffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000eeeeaaaaaaaaaaaaeeeeaaaaaaaaaaaaffffffffffffffffaaffaaffaaffaaffaaaaaaaaaaaaaaaaaaffaaffaaffaaffbbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaaffff0000ffff0f0fffff0000ffff0f0f
  | 2, 12 => 0xffffcccc00000000ffff000000000000ff88ff88ff88ff888888888888888888f0a0f0a0f0a0f0a0a0a0a0a0a0a0a0a0fcfcccccfcfcccccfcfcccccfcfcccccccccccccccffccffccccccccccffccffa0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0cccccccccccccccccccccccc00000000eeaaeeaaeeaaeeaaaaaaaaaaaaaaaaaa
  | 2, 13 => 0xffccff00ffccff00ff00ff00ff00ff00ffff0000ffff0000ffff0000f0f00000ff00ff00ff00f000ff00ff00ff00f000ffffcc00ffffcc00ffff0000ffff00000000333300003333000033330000333388888888808080808888888880808080f0f0a0a0f0f0a0a0a0a0a0a0a0a0a0a0ffccffccff00ff00ffccffccff00ff00
  | 2, 14 => 0xaaaaafafaaaaafafaaaaafafaaaaafaffffc0000fffc0000fffc0000fffc000000000000ffffcccc00000000ffffccccff00ff00fc00fc00ff00ff00fc00fc00ff00f000f000f000ff00f000f000f000cccccccccccccccc4444444444444444fcfcf0f0f0f0f0f0fcfcf0f0f0f0f0f0fffffffff0f00000fffffffff0f00000
  | 2, 15 => 0xff33ff33ff33ff33ff33ff33ff33ff3333003300330033003300330033003300ffffffffaaaaaaaaffffaaaaaaaaaaaaffffffffffffffffaaaaaa00aaaaaa00ffff0000aaaa0000ffff0000aaaa000000000000000000004444444444444444a0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffffff0000ffff0000ffff0000cccc0000
  | 3, 0 => 0xee00ee00ee00ee00aa00aa00aa00aa00fff0ff00fff0ff00ff00ff00ff00ff00ffaaffaaaaaaaaaaaaaaaaaaaaaaaaaa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8affffffffffffffff4444444444444444ffccccccffccccccffccccccffcccccc00000000000000003333333333333333ffeeffee00000000ffeeffee00000000
  | 3, 1 => 0xfafafafafafafafa0000000000000000f0f0f0f0f0f0f0f0f0f0f000f0f0f000ff00ff00ff00ff005500550055005500ffffffffffffffffaaaaa0a0aaaaa0a055555555555555554444444444444444afafafafaaaaaaaaafafafafaaaaaaaaffff3333ffff3333ffff3333ffff333333330000333300003333000033330000
  | 3, 2 => 0xffff0000ffff0000ff000000ff00000000000000000000000000fffffffffffff000fffff000fffff000fffff000bbbbbbbbaaaaaaaabbbbbbbbaaaaaaaaccccccccccccccccccffccffccffccffff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00bbffbbffbbffbbffbbffbbffbbffbbff
  | 3, 3 => 0xaf0faf0faf0faf0faf0faf0faf0faf0f8888888888888888aaaaaaaaaaaaaaaa00000f0f00000f0f00000f0f00000f0ff0f0f0f0a0a0a0a0a0a0a0a0a0a0a0a0aaaaaaffaaaaaaffaaaaaaffaaaaaaff111111111111111155555555555555550f0f0f000f0f0f000f0f0f000f0f0f000f0f0f0f0f0f0f0f0f000f000f000f00
  | 3, 4 => 0xff00ee00ff00ee00ff00ee00ff00ee00f0f0f0f0f0f0f0f0c000c000c000c000ffffffff33333333ffffffff3333333333333333000000003333333300000000ffffffffffffffffbbbbbbbbbbbbbbbbfff0f0f0f0f0f0f0fff0f0f0f0f0f0f0fffffffff0f00000ffffffff0000000055ff55ff55ff55ff55ff55ff55ff55ff
  | 3, 5 => 0xffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000fff0f0f0fff0f0f0fff0f0f0fff0f0f0fffffffffffffffff000f000f000f000ff00aa00aa00aa00ff00aa00aa00aa00faf0faf0faf0faf0aa00aa00aa00aa00ffffaaaaffffaaaaffffaaaaaaaaaaaafcfcfcfcfcfcfcfccccccccccccccccc
  | 3, 6 => 0xffffccccffffccccaaaa8888aaaa8888f0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ffff0000ffff0000ffff00ffffff00ffaaafaaafaaafaaafaaafaaafaaafaaaf00ff00ff00ff00ffffffffffffffffffffffffffffff0000ffff0000ffff0000ffffffccffffffcc0000000000000000fafafafafafafafafafafafafafafafa
  | 3, 7 => 0xfff00000f0f00000fff00000f0f00000ffffffffff00ff00aaaaaaaaaa00aa00ccccccccccccccccffffffffffffffffffffffffccccccccaaaaaaaa88888888f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b03333ffff3333ffff3333ffff3333ffff
  | 3, 8 => 0xaaaaaaaaffffffffaaaaaaaaffffffff00000000aaaaaaaa00000000aaaaaaaa0f0f0f0f0f0f0f0f000000000000000000003333ffffffff00003333ffffffff88aa88aa88aa88aa88aa88aa88aa88aaff00c000ff00c000ff00c000ff00c000ffffffffffffffff000000000f0f0f0f4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c
  | 3, 9 => 0xffffff00ffffff00ff00ff00ff00ff00ffffffffc0c0c0c0ffffffffc0c0c0c044cc44cc44cc44cc44cc44cc44cc44cc00ff00ff00f000f000ff00ff00f000f0fffffffff0f0f0f0ffffffffa0a0a0a000330033003300330033003300330033ff00ff00ff00ff00ff00ff00cc00cc00aaaaffffaaaaffffaaaaaaaaaaaaaaaa
  | 3, 10 => 0xffffffff0000000000000000fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0ffffffffffffffffaaaaaaaaa0a0a0a044004400440044004400440044004400ffffffffffffffffafafafafafafafafffffaa00aa00aa00ffffaa00aa00aa00cccccccccfcfcfcfcccccccccfcfcfcf000000000000000055ff55ff55ff55ff
  | 3, 11 => 0xeaeaeaeaeaeaeaeaaaaaaaaaaaaaaaaaffccffccffccffccff00ff00ff00ff00ffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff0000000000000000ffffffffffffffffeeeeeeeeeeeeeeeeafafafafafafafafaaaaaaaaaaaaaaaa000000ff000000ff000000ff000000ffffffffffffffffff00000000ffffffff
  | 3, 12 => 0x5555555555550000555555555555ff00ff33ff00ff33ff00ff33ff00ff33aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbb00330033ffffffff00330033ffffffffccccccccccccccccccccc0c0ccccc0c0ff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00f0f0f0f000000000a0a0a0a000000000
  | 3, 13 => 0xfffffffffcfcfcfc0000000000000000ffffffffffffffff5500550055005500333333333f3f3f3f333333333f3f3f3ffffff0f0fffff0f0ffffa0a0ffffa0a0ffccccccffccccccccccccccccccccccffffffffffffffffa8a8a8a8a8a8a8a8ffffffff00000000fff0fff000000000ffffaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 3, 14 => 0xaa00aaaaaa00aaaaaa00aaaaaa00aaaa54545454545454545454545454545454ffffffffffffaaaaaaaaaaaaaaaaaaaabfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbffffcfffcfffcfffc0000000000000000ffffffffffffff00000000000000000055555555444444445555555544444444ffaaaaaaaaaaaaaaffaaaaaaaaaaaaaa
  | 3, 15 => 0x550055005500550055005500550055ffffa0a0ffffa0a0a0a0a0a0a0a0a0a0ffffffffffffffff0303030303030303ffffffffffffffffffffaaaaaaaaaaaa0000ffffffffffff0000ffffffffffffaa008800aa008800aa008800aa008800abababababababababababababababab0000ffff0000ffff00ffffff00ffffff
  | 4, 0 => 0xffffffffffffffffff00000000000000aaaa0000aaaa0000aaaaaaaaaaaaaaaaffffffffffffffff3333333333333333333333333333333300000000000000004040404040404040404040404040404000aa00aa00aa00aa00aa00aa00aa00aa0000000000000000550055005500550000ff00ff00ff00ff55ff55ff55ff55ff
  | 4, 1 => 0xffaaaaaaffaaaaaaffaaaaaaffaaaaaacccc000000000000cccc000000000000eecceecceecceecceecceecceecceeccccccccccffffffffccccccccffffffffaaaaffffaaaaffffaaaaffffaaaafffffafafafaaaaaaaaafafafafaaaaaaaaaffffaa00ffffaa00ffffaa00ffffaa00000000000000ffff000000000000ffff
  | 4, 2 => 0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0eeeeeeee00000000eeeeeeee0000000000ff00ff0000000000ff00ff0000000000000000cccccccc00000000ccccccccf0f0f0f0f0f0f0f0f0f00000f0f00000ccccc0c0ccccc0c0ccccc0c0ccccc0c0f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0ffffffffaaaaaaaa0000000000000000
  | 4, 3 => 0xaaaa0000aaaa0000aaaa0000aaaaffffffffffffffffcccccccc00000000eeeecccceeeecccceeeecccceeeeccccfffcfffcfffcfffcfffcfffcfffcfffc0000ffff000000000000ffff00000000ffff0000ffff0000cccc0000cccc0000eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaafcccfcccfcccfcccfcccfcccfcccfccc
  | 4, 4 => 0xffffffff88888888ffffffff88888888ffccffccffccffcc0000000000000000ffffffccffffffccffffffccffffffccfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0cc00cc0000000000cc00cc000000000000000000000000000000ffff0000ffffffffffffeeeeeeeeffffffffeeeeeeee0000000000000000cccccccccccccccc
  | 4, 5 => 0xf0f0f0f000000000f0f0f0f00000000ffffffff0f0f0f0fffffffff0f0f0f0f000f000f000f000f000f000f000f000f55555555555555550000000000000000faaafaaafaaafaaafaaafaaafaaafaaaf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8ff0fff0fff0fff0fff0fff0fff0fff0f00000000555555550000000055555555
  | 4, 6 => 0xffffffffffffffffffffaaaaffffaaaaffffffffffff0000ffffffff00000000ffffccccccccccccffffcccccccccccceaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeafcfc0000fcfc0000fcfc0000fcfc00000000000000000000ffffffff00000000ffffffffff000000ffffffffff000000ffffffffcccccccccccccccccccccccc
  | 4, 7 => 0xececececececececececececececececffaa0000ffaa0000ffaa0000ffaa0000ff00ff00ff00ff00ff00ff0000000000ffffffffccccccccffffffff00000000ffffffff00000000ffffffffffffffffffffffaaffffffaaffffffaaffffffaaff000000ff000000000000000000000000000000333333330000000033333333
  | 4, 8 => 0xffff0000ff000000ffff0000ff000000cccccccccccccccccccc0000cccc0000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc00f000f000f000f000f000f000f000f00ffeeffeeffeeffeeffeeffeeffeeffeecc000000cc000000cc000000cc00000000000000000000000f0f0f0f0f0f0f0ffcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0
  | 4, 9 => 0xcc88cc88cc88cc88cc88cc88cc88cc88ffff8888ffff8888ffff8888ffff8888f000f000f000f0000000000000000000eeee0000eeee0000eeee0000eeee0000ffffffffffccffccffffffffffccffccffff0000ffff0000f0f00000f0f00000ffffffffaa00aa00ffffffffaa00aa00fff0fff0fff0fff0ff00ff00ff00ff00
  | 4, 10 => 0xffffffffff00ff000000000000000000ccffccffccffccffccffccffccffccffffffffffffffffffff00ff0000000000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00ff00000000000000ff00000000000000fefefefefefefefefefefefefefefefeffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0
  | 4, 11 => 0xff00ff00ff00ff00cc00cc00cc00cc00fffff0f0ffff0000fffff0f0ffff0000ff88ff88ff88ff88ff88ff88ff88ff88ee00ee00ee00ee00ee00ee00ee00ee00ffffffffffffccccffffffffffffccccffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffffffffffffaaaaffffffffffffaaaaffff0000cccc0000ffff0000cccc0000
  | 4, 12 => 0xfff0fff000000000fff0fff000000000ffffffffaaaaaaaaffffffff00000000f0f0f0f0f0f00000f0f0f0f0f0f00000ffffffffff00ff00ffffffff00000000fffffcfcfffffcfcfffffcfcfffffcfcffffaaaa00000000ffffaaaa00000000ffff0f0fffff0f0fffff0f0fffff0f0ff0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0
  | 4, 13 => 0xfffffffff000f000fffffffff000f000ffffaaaaffff0000ffffaaaaffff0000fafaf0f0fafaf0f0fafaf0f0fafaf0f0fffffffffffffffffcfcfcfcfcfcfcfcfffffffffafafafafffffffffafafafacccccc00cccccc00cccccc00cccccc00ff00ff00aa00aa00ff00ff00aa00aa00ffffffffffffffffcccc0000cccc0000
  | 4, 14 => 0xffffffffffffffffaaaaaaaa00000000ffffffffffffffffcc00cc00cc00cc00ffccff00ffccff00ffccff00ffccff00ffaaffaaffaaffaaff00ff00ff00ff00ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00ffccffccffccffccccccccccccccccccffffc0c0ffffc0c0ffffc0c0ffffc0c0
  | 4, 15 => 0xf0f0f0f0000000000000000000000000c000c000c000c000c000c000c000c000fffffffffffffffffffff0f0fffff0f055550000555500005555000055550000ffffff00ff00ff00ffffff00ff00ff00ffaaffaaff00ff00ffaaffaaff00ff00ffff0000000000000000000000000000ffffffff0000ffffffffffff0000ffff
  | 5, 0 => 0xcccccccc000000000000000000000000c0c0c0c0c0c0c0c000000000000000000fff0fff0fff0fff0fff0fff0fff0fff00000000f0f0f0f000000000f0f0f0f0ffffffffffffffff0000ffff0000ffffffffffffffffffffffffffffffff0000c0c0c0c000000000c0c0c0c000000000fafafafafafafafaf0f0f0f0f0f0f0f0
  | 5, 1 => 0xffffffffcccccccc0000000000000000fc00fc00fc00fc00fc00fc00fc00fc00ff00ff00ff000000ff00ff00ff000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x900103c0e08d4030782208409500c020042007d4030780f07409500c020041c01540306c0f06809500801000190554020601703809500c0100016055402050130380950480103c0e0454100040f0380d50080c02c0a0254030080801c05500c020040601540400c02004005
  | 5, 0, 1 => 0x300801000155
  | 6, 0, 0 => 0x81402c130dc09600c020040f01809600c1e0880f0d80960d4020043308409600c020040b0000960d0010cc3209c0960c4030040f03816600c020040e0c009600c020bc0b0840960b8020041303809600c0202c2d09c09600c02004270b01f600c2b0a80f0a40960082802c1709c09600c020040f03826600c020040b094056
  | 6, 0, 1 => 0xc020040b0842660080f0380706409611c020040b0840960c4030080108446600c020044503809600c4410c0f10809600c021040b084096008010384006409600c020040b0fc05600c020043e0f41f600c020040f0f015600c020043b09c15600801038210640960080102c270e809600c390780b08409600c020040b0e0096
  | 6, 0, 2 => 0xc020040b08454600c020044e02005600c020042714c0560085202c0f09c09600c100040f03809600c0202c3001c09600c0103c5105809600c500040f03809613c030080102c4e600c1e02c0f13409600c1b0040f03809600c0203c271300960c4030040b08416600c4410c0f09c0960080b12c2712809600c0200449120056
  | 6, 0, 3 => 0x81802c170dc09617c021780b08409600c020040810009600c020040f17409600c020042102009600c0203c5801c15600c020045c02005600c020044510815616c020040b02809600c020040b16859600c02004581001560080b0840706409600c0203c5701c0960080103c5606409600c02004550840960ac2a03c27064096
  | 6, 0, 4 => 0xc0102c271a00960c4030080102c30600c020043e0dc1f600c0219c0b03c09600c020040f19809600c020046508409600c4403c2719009600c020040e08463600c020040b18809600c1e0880f0dc09600c100040b08409600c0203c0801c09600c5002c0f18409600c020044509c15600c500040b08409600c2f02c0f180096
  | 6, 0, 5 => 0xc020040e0840960c4030080103c08600c1e0882710009600c020047008409600c020040f07409600c020046f11809600c0102c0f09c6e60080103c5106409600c020040b1b409600c020040f0386c600c0202c6b01c0960c4020500b04c27600c2b0a80f1a809600c2b0040f03809600c0202c0f1a409600c0200449170056
  | 6, 0, 6 => 0x85e02c4b09c09600c2b0a80f108096008770cc0f09c59600c020f82701c1f61d8020040f0380960085e02c4b10809600c0203c0e01c0960081402c1312009600c020047505405600c020043e09c746008180040f03809600c020040f1cc09600c020040e1000960087202c1709c09600c020042208409600c020043e1c4096
  | 6, 0, 7 => 0x1d8020040b08409600c02004490a40560c4020600b05c2760081802c171fc0961f8020040b08409600c021f42a08409600c020040f15809600c2b0a80f09c09600c021f00b03c27600c020047b09c156008011e80f09c0960c4030080102c6b600c020047903c09600c020047808415600c020040b00015600c0112427058056
  | 6, 0, 8 => 0xc1e0880f1200960081402c1317009600c8902c8809c87600c4410c27100096218020040f0380d600c020042700015600c021100f0380960080102c0f2140960081802c1712009600c020040b21009600c4410c0f20c096208020040b03c27600c02004810840960c4030080103c0e600c4303c272000960c4030782203c276
  | 6, 0, 9 => 0x8010844606409600c0223c0b0840960040b03c2723809600c8d0040b23009600c020043011809600c021100b08409600c020048803809600c020040002415600c020040f14409600c8b0040f0381160040f0381606409600c020043e1d41f600c020043e1201f6008011242706405600c020040f22809600c02004450dc156
  | 6, 0, 10 => 0xc1e0880f17009601003008011142760081402c130a409600c0103c0805809600c020040f2540960081802c171700960089402c1309c0960085e02c4b24c0960085e02c9209c09600c0103c5805815600c020043e2441f600c021142701c1560500b04c2705809600c020040b2400560400102c0f0a40d600c020040b020056
  | 6, 0, 11 => 0xc020049f08409600c020040b1bc0960080102c3006409600c020384001c09600c020042727809600c020382101c09600c020040e27409600c020040f27009626c03008010f82760081805c2711809600c012680f09c0962640102c0f09c09600c020040b03c98600c2a03c2725c09600c020046b11809600c0200449258056
  | 6, 0, 12 => 0xc020040f2a009600c020044529c15600c1e0880f0a40960080103c0806409600c010f8270581f60081802c2729809600c020040f120a5600c02004511ac09600c0103c0e05809600c020040f29015600c020040f0381f60080103c5806415600c02004a30800960085e02c2728809600c022840f03809600c02004a0084096
  | 6, 0, 13 => 0x2c8240040f03809600c0202c0f09cb160782203c27064096008b002c1309c09600c4410c0f2bc09600c02004ae03c27600c020040b09cad600c02004452b015600c02004ab09c0960c4030080f03807600c02004aa08409600c0102c210580960085e02ca909c096000030080100015500c020043e0a41f60c40300801038216
  | 6, 0, 14 => 0xc020043e09c1f600c020040f03809600c020043e1081f600c022e40f03887600cb80040b08409600c020040f038236008b402c0f184096008012d00b08409600c022dc0b2d809600c022d40f03809600c020040f160156008012d00f03809600c0b03c272cc09600c020040f15c0960900102c0f0a423600c021dc0b084096
  | 6, 0, 15 => 0xc02004ba080096
  | 7, 0, 0 => 0x3008b903c27118877000030080102c88304097000030080b03cc001c097000030080102cbf09c097000030080102c0f0940970005f0085e02c0f12009700003008be0040b084097000030080b1084001c097000032f40b03c272f009700003008011e027100157000030080102c21024157000030080102c0f108597000030080102c0f2ec877000860400102c0f09c0d7000030080102c4529c097000030080102c5c054057
  | 7, 0, 1 => 0x30080102c2732c097000021780b04c1709c097000030080103cca118097000030080102c0f324097000030087803c2701c157000030080102c0f320097000020600102c27100097000030080103c27158097000030040b03cc7058097000030080102c0f318097000033141e02c0f09c0970003100c020040f12427700003008013100b084097000030080103c2730c097000030080102c0f30809700003008be02c0f184097
  | 7, 0, 2 => 0x30040b03cd2058097000030048903c27118097000030080103c42118097000d10080102c0f09c097000030080102cd00a4097000020040b03ccf064097000020040b03cce064097000030087d0a827100097000030080102c0f09c597000030080b09c2101c097000030080102c0f33409700035008010cc0f170097000b200c020040f038097000030400102c0f120097000030080103ccc0380970000000c020040b000096
  | 7, 0, 3 => 0xdb0080102c0f09c09700003008013680f09c097000030080102c0f144097000020040b3645c064097000030080102c0f360097000030080103c3e09c1f7000030080102cd70a40970003100c020040b358407000760080102c27100097000030080102cd509c097000030080102c0f350097000032e40b03c27058877000020600b03c2701c09700035008010cc3209c097000030080103cd3118097000030080b09c4001c097
  | 7, 0, 4 => 0x30080102c0f38c097000030080102c0f1081f700003008e202c17170097000030080102c0f0a4237000030080102c0f384097000030080102c0f380097000030084102c0f170097000030080102c0f0fc097000030040b03cca0580970003100c020040b03c37700003004df02c0f09c097000030040b03cde058097000030080b03cdd108097000030040f0a40e058097000030042710046058097000020040b03cdc064097
  | 7, 0, 5 => 0x3100ce70080102c0f70003100c020042203c277000030080102c0f398097000030085e02c4b09c0970003100c020040f09c0e70000303c271180705809700003008e502c0f1840970000400c020047803c2770003100c020040f170467000020040f1201902415700003008e50040b084097000760080b03c2701c097000030040b03c42058097000020040b03c27390097000030080103c27118097000030080102c0f138057
  | 7, 0, 6 => 0x30080103c49120097000310080102c0f1201970003100c2b0040b03c277000030080b17007024057000030080102c0f3b42670000000c4410c0f09c09600003008ec02c1709c09700035008010cc0f09c597000030080102c0f3ac09700003008ea0040f120097000030080102c9602405700003008012e80f038097000030080102c0f170267000030081402c0f108097000033a4020040b03c097000030080102c0f0a4e87
  | 7, 0, 7 => 0x860080102c0f0dc0d700003008010a440118097000030080102c0f3c4097000030080102ccc084097000030080b03cf001c09700003008010a42111809700003008b902c0f3bc87700003004ba0f8270580970002e0080102c1317009700003008012a80f09c097000030084402c0f0dc097000030040b03c2705809700003008b902c0f0a487700003008012e83e09c1f7000030080102c0f09c1f7000ee00c020040f038097
  | 7, 0, 8 => 0x30080102c0f3f8097000030080102cfd09c097000020040b03c6a064097000020040f0dc46064097000030040b3f0273ec097000030080103cfa118097000030048902c0f0a409700003004f903c27058097000030080102c0f3e009700003008013dc0f120097000030081402c0f09c097000030080102c0f08409700003008f603c273d4097000030080102c0f3d0097000030080102cd63cc097000020040b03cf2064097
  | 7, 0, 9 => 0x30080141c27418097000030080103c4e020097000030080103c2714c097000034140103d04118097000030040b0a440058097000030e41e03c27118097000030081402c0f40c0970003100c020040b03cc07000020040b17040064097000034080102c0f09c117000030040b0a421058097000030090102c0f09c097001000080102c0f09c097000030080102cff2580570003100c020040b108407000030080f0a44601c097
  | 7, 0, 10 => 0x30080b03d0d01c097000030080103c0e120097000034300102c0f09c1170003100c0202c0f10807700003008012e83e0a4097000030080102c0f0a4097000030080103c42144097000030080b03c27200097000030080102c0f42c097000020040b03c96064097000030080103d0a118097000030080102c0f09d09700003008011540f170097000030e40b03c274200970005f0085e02c4b09c0970003100c020040f038097
  | 7, 0, 11 => 0x30080102c0f000097000030081402c0f3e8097000030080102c880dc097000020600102c0f1fc0970011000c020040b03c2770000302c0f0a4070580970003100c020040b09c407000030080103d0f1180970010e218020040b03c2770000102c0f0dc160640970000202c0f1700706409700003008010880f120097000350043303c27058097000030084103c27118097000030080102c0f3bc097000030040b03cfa058097
  | 7, 0, 12 => 0x34580110c0f170097000030080b03c7f01c097000030080103c27144097000030091502c0f09c097000030040b03d0a058097000030087702c0f108097000030080102c0f450097000030080103c271182670003100c021f42a03c277001130080102c0f09c097000030080102c0f44809700003008013e40f0a409700c020780b05c27024058000ee00c020040b084097000034440102c0f09c097000030ac0102c0f120097
  | 7, 0, 13 => 0x30080103d1f11809700003008014780f09c09700003008e202c174740970003100c0103c27118167000030051c03c2746c097000020040b03cc70640970002e0080104c271180970005f0085e02c0f170097000311d8020040b03c277000033880b05c27058097000034680102d19108097000031040b03c27058097000034600110c0f09c097000030080103c5c0200970011700c020040b03c2770003100c0202c0f09c077
  | 7, 0, 14 => 0x30052602c0f09c0970012500c020052403c277000030080103c3d118097000030080102c9209c097000030400102c0f170097000860080102c271000d7000030040b03c27058267000030087702c0f09c097000030080103c4848c0970000000c020044509c15600035008010cc0f0a4097000030080102d2209c057000030080102d21100097000030084402c27100097000030080103d20118097000030082f02c0f0a4097
  | 7, 0, 15 => 0x30080102c48084097000030080102cbb1ac0970003100c020040b03d2b70002e0040b04c27058097000030080103d2a118097000030080102cff108057000030092902c0f10809700003008011e00f120157000030e41e02c0f0a4097000034680102d1909c097000030080102d2809c057000020480102c0f0dc097000030080102c4b24c0970003100c020040b170057000030080103c36118097000030080102c0f49c097
  | 7, 1, 0 => 0xb20900102c0f108097000030080102c0f0f41f70013000c020040b03d2f7000012240b03c27064097000030080102c751000970002e0081402c1309c097000030080111427118097000034b80102c0f09c097000030084102c0f0a40970012d0080b03ccc01c097000030080102c48100097000030080103c61118097000030052c02c0f09c117000760080102c0f484097000030080102c0f160097000860080b03c2701c0d7
  | 7, 1, 1 => 0x30080102d33100097000030080102c454c8097000030080102cdd100097000030080102cff09c057000030080102d3109c097000470080102c0f0a40970003100c020040f0a44670000203c2711807064097000034580110c0f2bc097000030080102c210c0097000030040b03c3d058097000020040b03cd3064097000030d00102c0f0dc097000020600102c0f12009700003008e202c170a409700003008e202c27298097
  | 7, 1, 2 => 0x760080102c0f120097000030080103d2f118097000030080102c4b0dc097000030080103cac038097000030080102c274d809700035008770cc0f09c0970003100c020040b03d357000030082b0a80f09c0970000322c0102c2710011700003008be02c42100097000030080b03c7501c097000030080102c0f0a42670000102c2710016064097000030080b03c4801c097000030040b03d2a058097000030080102c0f4d0097
  | 7, 1, 3 => 0xb03c2701c16064097000030080102d3c09c097000030080102d3b100097000030080b03d3301c097000030080103d3a118097000030080103c491700970002e0080102c130a4097000310080102c0f170197000030080b03cdd01c097000b20900102c0f09c097000030040b11427058097000030080b03c274e4877000030045503c2705809700003008014e00b03c277000030080102c0f09d377000030040b03c61058097
  | 7, 1, 4 => 0x30080b03d3b01c097000030040b03d2f058097000020040b03c27508097000030080b2202701c097000035041e02c0f09c097000030040b03d0450009700002004f903c270640970008600c020040f0380970005f0085e03c27118097000030080103d19038097000030080102c0f4fc09700003008014f80f09c097000030080102c0f4f4097000030080103c480341570003100c0102c0f0a4167000030080102c290c0097
  | 7, 1, 5 => 0x30080102c450a4097000030080102c0f33c09700003008011540f0a40970012d0080102c0f5180970005f1780b03c27058097000030080102c4909c057000030080102c0f0a4547000022e4b402c0f09c877000020040b0a440064097000030040b03d3a058097000030080103d45118097000030400103c27118097000030080102c0f5100970003100c020040b03c7f7000030080102c0f50c097000030080103c0e118097
  | 7, 1, 6 => 0x3008010880f170097000030080b03c27538097000030080102c0f534097000012d08902c0f09c09700002004b402c0f108097000030080102d4c10009700003008011e00f2b015700003008010f82752c0970000000c020040e084096000030094a02c0f09c097000030040b03c0e058097000030080102c0f524097000030080102c320dc097000030080102c0f520097000020040b03cfa064097000030080102c0f51c097
  | 7, 1, 7 => 0x314b4020040b03ccc7000021040b03c27064097000030080103c48024157000030080102c27288097000020040b03d0a064097000030080103c60038097000030d00102c271000970003100c021100b03c277000030080102d5209c097000020480b03c2701c097001510080102c0f09c097001050040b03d04064097001500080102c1309c097000030040b03d45058097000030080103c2753c0970000000c020040e100096
  | 7, 1, 8 => 0x30080102d59100097000030080b03cac01c097000035600102c0f09c097000030080102c4e17005700002004b402c0f09c0970008600c020040b084097000030080102d19084097000023880b05c27064097000030080103c750241570000000c0203c0e01c096000030080102c0f09d577000030080b03d5601c0970003100c020040b4bc4070003100c020040b03d557000030080b03c27550097000020040b03c2754c097
  | 7, 1, 9 => 0x2004b43e40f09c0970015e0040b03c275740970003100c020040b03c757000030080102d5c03c097000031400102c0f0a40970003100c0202c0f4bc077000020040b03c27064267000030080b0dc4001c0970003100c020040b03c487000030080102c0f56c097000030080102c21118097000030080102c4e100097000030080102c0f0dc597000030080102c0f568097000030080102c4e084097000310080103c27118197
  | 7, 1, 10 => 0x32e00102c0f09c097000030040f12427058097000310040b03c27058197000030080135840118097000030080102c0f5880970003100c020040b03d337000030080b03c4e01c09700003008013640f0380970003100c020040b03cdd7000000085e02c4b09c096000030080b12c2701c097000030080102d61170097000030080102c0f580097000030080102c0f57c097000030400102c0f0a4097000030080102cbb100097
  | 7, 1, 11 => 0x3100c020040b03d3b70000259c0102c0f09c097000030080102c5c100097000030080102c0f598097000020040b03c36064097000030080102c0f59409700003008015903e09c0970003100c020040b220277000030080103c37118097000030080b03cbb01c097000030080102d6309c097000030080102c32300097000030080102c0f32863700003008011e00f1701570003100c022f80b03c427000030080103c29038637
  | 7, 1, 12 => 0x30096d02c0f09c097000030040b35840058097000035b00102c0f09c0970000339c020040f118097000860080102c0f1200d70000000c020040f158096000030040b464275ac097000030080102c60084097000030080102c325a809700003008240040f0380970000000c2b0a80f09c096000030080102c0f5a4097000030080102c212d809700003008011940f0a4097000030096802c1709c097000030084402c0f120097
  | 7, 1, 13 => 0x30080102c0f5c8097000030080102c0f300597000760080102c0f17009700003008015c40f09c097000020040f12046064097000030080102c0f358097001700900102c0f09c097000020041402c1309c097000030080102cd009c097000030096f02c0f09c097000020045503c27064097000030040b03c370580970002e00c020040f038097000030080102c0f0dc1f7000030087d0a80f170097000035b80102c0f09c097
  | 7, 1, 14 => 0x30080102c0f5dc097000030080102cd908409700003414020040f03809700003008b902c0f108877000035d80102c0f09c097000020040b03c275d4097000030097402c0f09c097000030097302c0f09c09700031008120040b03c277000030080102ca909c0970000339c0102c0f058097000030042203c27058097000030040f09c0e058097000030040f17046058097000030080f31c4601c097000030080b0c82701c097
  | 7, 1, 15 => 0x3100c020040b0dc4070017d008120040b03c097000030080b03c2701c597000030080102c0f5f0097000034157b0040b03c097000030080102c0f5e80970003100c020040b03cac7000030080102c88120097000030080102c0f5e4097000030080102c29100637000000c4030080103c0e6000035e00102c0f09c0970000300801108401180970000322c0102c0f1201170000102c0f12016064097000030080103c0e084097
  | 7, 2, 0 => 0x3008010880f0a4097000030080102c0f328097000030040b10840058097000030080103c29038097000030080109c40118097000030080112427024057000020040b03d45064097000030080102c27604057000030080b03c2901c637000100040b03c27064097000030080109c21118097000030080b03caf01c097000026000102c0f09c097000030097f02c275f8097000020040b03c0e06409700003008b902c0f09c877
  | 7, 2, 1 => 0x30080102c0f60c097000030047803c270581570003100c020040b03cbb7000030ac0102c0f0a4097000030080102d3210009700003008b90040f03809700003008012e83e10809700003008b93e40f09c8770003100c0202c0f0dc07700002004b402c0f4a8097000030080102c0f1c40970003100c020040b03c4e7000030040b03cc0058097000020600103c27118097000030098202c1709c0970002e00c020040b084097
  | 7, 2, 2 => 0x30080b03d3201c097000030098602c0f09c09700003004893e40f09c09700003008013e40f108097000030080102c0f614097000030080102c0f0a46c7000030040b09c40058097000030080102c271001f7000030080102c0f09c7470005f0085e02c0f338097001250c4030080103c487000030040b09c21058097000021780b03c4b09c097000030080103d841180970000302c0f1080705809700003008010f827054057
  | 7, 2, 3 => 0x300801170460240570000302c0f09c07058097000030080103d8a118097000030080b03c2701c1f7000034680102d190dc097000030081402c2710009700003008012e83e09c09700003008013fc4909c057000036240102c27620097000030080102c21028097000030080102c0f61c097000030080102cf4100097000030080102d1d10009700003414020040b084097000180040b03c27058097000030087702c0f0dc097
  | 7, 2, 4 => 0x30080103c480258f700003008011e00f0a4157000030080103c0e024117000030080b03c2101c09700003008016380f09c09700003008013e40f09c0970003100c020040b0c8277000760040b03c2705809700003468020040f038097000030080b03cf401c097000030080b03d1d01c097000030080102c0f0f0097000030080102c3b09c097000030080102c0f634097000030080102c0f630097000030080102c0f62c097
  | 7, 2, 5 => 0x30082f02c0f09c097000020040b03c276580d7000030084402c0f170097000020040b35840064097000036541e02c0f09c097000030080102c0f650097000020600102c1709c097000030080102cef100097000030e41e02c0f108097000030080102d9309c097000030080102cff0dc057000030080102c29100097000030080b03cfe01c097000036480b03c27644097000030080102c0f6400970000000c020040f144096
  | 7, 2, 6 => 0x30087702c0f300097000020040f17046064097000030041e0880f09c0970003100c020040b03caf7000030e41e02c0f09c0970003100c0202c27100077000760080102c0f0a4097000030080102c0f668097000030080103c27664097000030080103c27660097000030080b03cef01c097000030040b03c2765c09700003008e202c17108097000030080b03c2901c097000b20900102c0f0dc09700003008b902c0f184097
  | 7, 2, 7 => 0x30080102c0f4e8ca70003100c020040b03d9e7000030080102c210241170003100c0102c0f108167000030080102c0f068097000030080103c7f11809700003468020040b0840970002e0080102c1310809700003008e202c1709c097000030080102c0f43c09700003008b70040b084097000030044303c27674097000b239c240040b03c097000020042203c27064097000030080102c0f670097000030080102c0f66c097
  | 7, 2, 8 => 0x30080103da609c097000030080b03da001c097000020040b108400640970002e0080102c1309c097001a50080102c27690097000030080102c58100097000030080102c0f68c097000030080102c8817009700003008012040f0a409700003009a20040f09c0970003100c020040b03d32700003008012e8270b0097001a10080102c0f09c097000030080102da010009700003008b902c0f4a8877000030080103d9f118097
  | 7, 2, 9 => 0x20047803c270641570003100c020040b03c217000030080103d21118097000030080102c45108097000100040b03c270240d70003100c020040b03cf470011a1d80102d1909c09700003008011540f108097000036a4020040b03c097000030080103cac1200970003100c020040b03d1d700003008016a03e09c097000020040b03cc006409700003009a702c0f09c0970003100c0102c0f09c167000034680b4642701c097
  | 7, 2, 10 => 0x3008011540f09c097001af00dae0040b03c277000030080102c0f184097000036b40110c0f09c097000030080b3744001c097000030080103c0e064097000b20900102c27100097000020040b09c4006409700003008016b00f09c1570012d0080103ccc11809700003008016ac0b03c09700002004b402c0f0dc097000030080103c0e058097000030080102c0f6a8097000030080b1204001c09700003008012e83e0f4097
  | 7, 2, 11 => 0x1b20900102c0f09c097000860080102c0f3d00d7000030080102cd6170097000030080103c3e0380970003100c020040b03cef70003100c020040b03c297000b20900b03c2701c097000860040b03c270580d7000030080102c0f09db1700003008013e40f4a8097000030080103c27160157000ee0080102c0f518097000031100b03c27058097000030080103c13038097000030080102c4509c09700003008016c048100097
  | 7, 2, 12 => 0x30040b03c75058097000030080122027118097000030080102ccf100097000030080102c0f6dc097000030080103c2702009700003008016d80f09c097000030040b03c48058097000030400102c0f108097000036d40102c0f09c097000030d00102c3209c097000030080102c0f1201f7000030080102c0f6d0097000030084102c0f09c267000030080b03d3d01c097001b300c022e40b03c27700003009b003c4801c097
  | 7, 2, 13 => 0x3008011780f038097000030400102c0f09c09700003008016ec0f09c09700003008016e80f09c097000860080102c0f0a40d7000032f80b03c42058097000030080b03cce01c097000031400102c0f09c09700003008011940f328097000030080102db9100097000030040b03d33058097000034680102c276e0097000030040b03cdd058097000030084402c0f0a4097000030080102c0f080097000020040b17019024057
  | 7, 2, 14 => 0x20480103c27118097000030080102c0f70009700003008411540f09c0970003100d1a0040b4642770003100c020040b03da07000036fc0102c0f09c097000030d00102c0f09c597000030081402c1309c097000030080102c13084097000030080b03cdc01c097000030080102c0f6f8097001bd00c020040b170097000030080103c580241570003100c021dc0b03c277000030080102c0f514097000030080102c0f6f0097
  | 7, 2, 15 => 0x3008011e00f038097000030080103c48025c570003100c0202c0f12007700003008b902c0f0dc877000030080b03d5b01c097000030080103cac118097000030080102cf21000970000102c0f0a41606409700003008011540f09c267000030080102c32170097000020040b03c27710097000022d00b03c2701c097000030080b03dc301c09700003009c202c0f09c09700003008011940f09c097000030080102c0f09dc17
  | 7, 3, 0 => 0x30080103c0e024637000030080102da809c0570000400c020040f1200970003100c02005b003c48700003008010780f0380970000000c0103c0e058096000030040b03dc8058097000030087d0040f038097000030080102c0f2441f7000030080112c271180970003100c0202c0f374077000020040b03dc7718097000312c8240040b03c277000030080102c6a10009700003008010dc40118097000034680102d19484097
  | 7, 3, 1 => 0x34580103c27190097000021100b03c2706409700003008012e83e0dc097000030080b03c2773009700003008010880f108097000030080102cd6100097001cb00c020040f038097000030080103c420380970003100c0102c0f4bc167000030080b1704001c097000030080b05c27728097000030080102c0f17059700003009c902c0f09c097000030085e02c0f184097000030080102c96100097000030080103c0e328097
  | 7, 3, 2 => 0x3100c020040b03cdc7000030080102dd109c097000030080102cc71000970000339c020040b03c09700003008010880f09c097000030080102c0f7400970000373c1e02c0f09c097000030080103c27038097001ce0080102c1309c097000030080102c0f734097000030040b03cbb058097000030080b03cd601c0970003100c020040b03cce70000302c0f0dc07058097000030ac0102c0f108097000030040b03c4e058097
  | 7, 3, 3 => 0x30780b03c27764097000020040b03c27761d7700031008012d00b03c27700003008017580f12009700003008010a40e084097000030080102c0f7540970000000c0102c21058096000030087d0040b084097000030080102c0f750097000b20900102c0f120097000020040b03c48064097000030ac0102c0f09c097000030080103dd311809700003748020040b03c09700003008010c82711809700003008011e00b084097
  | 7, 3, 4 => 0x3008e202c170dc0970009b00c020040b03c277000031100b10c0f09c097000030d07702c0f09c097000030080b03cca01c097000030080103caf118097000030080f0a40e01c09700003008271004601c097000020040b03d3b064097000030080103c6a024157000030080102cd3100097000030080103c27118597000030048902c27100097000030e41e02c0f0dc097000030080102c0f768097000030080103cc9118097
  | 7, 3, 5 => 0x3100c0102c0f0dc16700003008010a80f0380970002e0080102c130dc09700003008ba0f82701c097000030080b03c2701c097000030040b03c2905863700003009de02c1709c097000030080b03c27775dc70003100c020040b170407000030e4020040f038097000760080102c0f108097000030080176c0f038097000030080127c0f0a409700003008010f8270241f7000030080103c4909c057000030080b03c4201c097
  | 7, 3, 6 => 0x30040b03c270581f7000034680102d1917009700003008010880f0d8097000030080103c17038097000020040b0dc4006409700035008010cc27100097000030087702c0f170097000030080103c21118097000030080103c0e024877001e200c027840b03c277000030080103c2930c097000030080103c0e7800970003100c020040b03cd67000030080102c0f77c097000760080102c0f09c09700002004b402c0f120097
  | 7, 3, 7 => 0x27a40102c0f09c097000023881802c1709c097000030080102c0f7a0097000030087d0a80f428097000030080103cd3024157000030080102c0f79c09700003009e602c0f09c097000030080102c0f794097000030084102c27100097000030080103c61038097000020040b03c27790097000030080102ddb084097000030080102de309c097000020040b03c4e0640970005f00c020040f038097000030080102c450dc097
  | 7, 3, 8 => 0x3100c02004ba0f82770003100c020040b03c277000030080103c0e080097000240040b03c270242370000000c020040f160156000030040b03cef058097000030080102deb09c097000030040b03c29058097000030080102c0f0a41f7000030080102c0f7a8097000030080102c0f4340970003100c020040b03c427000030080103c0e01c0970003100c020040b03cca70003100c020040f0a40e70003100c0200427100467
  | 7, 3, 9 => 0x30048902c0f120097000030080102c0f09df27000030080b03d2a01c097000030080112040118097000030080102c0f7c409700003009f00040b03c097000030080b03c3d01c09700003008b902c0f120877000030080102c0f09def7000860080102c0f1080d7000030080102c0f7b80970003100c0b03c2701c1670002e0080b04c2701c097000030080102c36100097000030080102c277b4097000037b0020040f038097
  | 7, 3, 10 => 0x20040b03d3206409700003008012e83e1d4097000030080b03d2f01c097000030080102c0f7d409700003008012e83e120097000030080102c0f7d00970003100c390780b03c2770000102c0f108160640970003100c0202c0f0a4077000030080103d34118097000030080102c21024057000030080b1142701c097000860080102c0f09c0d7000030040b03da0058097000030080b03c6101c097000030080102c0f09df37
  | 7, 3, 11 => 0x30ac0102c0f0dc097000030084102c0f7e8097000030080102c0f7e4097000310b8020040b04c277000030040b03c277e0097000030080103c0e0dc097000020040b03cf4064097000020040b03d1d0640970000302c0f374070580970000102c0f09c16064097000030080102c0f4cc097000030080102c0f374097000030080102c0f0c0097000030040b03df7058097000030080b03d3a01c097000030080102c0f7d8097
  | 7, 3, 12 => 0x30080102c0f7f80970000000c020043e09c1f6000030080102c0f2440970000000c020040f038096000030080102c0f09dfd7000030080102c0f720097000037f0020040b03c097000030ac0b0a80f09c097000030080102c0f5300970003100c020040b03c617000030040b3645c0580970003100c020040b03d2a7000b20900102c0f0a40970003100c020040b03c3d7000b20040b03c277ec09700003008013e48809c097
  | 7, 3, 13 => 0x202c0f12007064097000030080181c0b03c277000030080102c0f2900970000339c0202c0f01c0970003100c020040b03e067000030080102c27816047000030080102c0f80c097000030080102c0f2ec097000030080b03cdd808097000030080b03c3701c097000030080102c0f804097000030080109c0e084097000030080102c0f8000970003100c020040b03d3a70003100c020040b03d2f7000030080b03c427fc097
  | 7, 3, 14 => 0x240040b03c27820097
  | 8, 0, 0 => 0x30080102c0f09d6b02600000c020040b09c5c1000980002e00c020040b03c3702600000c022f80102c0f170098000030080102c0f8382702600000c020040b8340f108098000030080102e0c03c2702600000c0102c0f82c27058098000030080102c0f1700905600000c020060a02c0f09c098000030080102c0f09dd80260000080102c0f05c27064098000030080103c270dc4602600000e090080102c0f09c09800003008240040b03c3702600000c0202c0f09c4601c098
  | 8, 0, 1 => 0xc020040f10846025c0000c0102c0f09c37058098000030080b03c2717007026000000030080102c0f09c597000030080102e1303c2702600000c020045e02c0f09c0980000322c020040b03c4202600000d160080102c0f0a4098000030080102c0f8482702600000c02005b003c271180980000339c020900102c0f02600000c02004ba02c3e09c098000030080102e1103c2702600017c020040b03c27064098000030080102c0f09c0984200000c0283c0102c0f09c098
  | 8, 0, 2 => 0x3008018600b03c2702600000c020040b85c0f09c098000030080102e1603c2702600000c020047802c0f108098000030080102c0f09e1502600000c02004b402c0f09c09800003414020040b03c3702600000c020040b03c27850098000030097f0040b09c4002600000c020040b3e40f09c0980000000c020040b03c2918dc0000c020040b8340f09c098000030080102c0f35827026000000030080102c0f2bc0970000000c0202c2710007025c000c4030080102c0f120098
  | 8, 0, 3 => 0x3100c020040b03c2741200000c028700102c0f09c0980000000c020040f09c46025c0000c020040b03c4b09c098000020040b03c270640901600000c0102c0f09c1686c09800c020045e02c0f09c090564004b4020040b03c2706409800003468020040b4642702600000c020040b03e1a09c09800003005b002c0f09c1602600000c8b0080102c0f09c098000000c4030080102c0f0ddc0000c020040b03c37100098000030080102e1903c270260000080102c0f09c07064098
  | 8, 0, 4 => 0x23880102c0f09c19026000884030080102c0f09c098000030080102c0f09c2c02600000c020040b03c290dc098000030080102c0f88027026000000030080102c0f4c8097000030040b03c2705a1f02600000c020047802c0f09c098000030080102c0f09db80260000d4020040b0cc0f09c098000030080102c0f8782702600000c020040b8740f09c09800003008010780b03c42026000000030040b03c420580970005f00c020040b03cce02600000c021f40102c0f108098
  | 8, 0, 5 => 0x30080103c2909c0e02600000c022f80103c2711809800003008240040b09c4002600000c022e40102c0f0dc0980000000c0102c0f09c16025c0000c020040f09c4602415800003894020040b03c2702600000c020040b09e05100098000030087d0040b03c2702600000c0202cd903c2701c09800003008018900b03c27026000000030080102c0f09c1f7001bd00c020040b03c2702600000c020040b03e2309c0980005f008011780b03c2702600000c020040b03c27888098
  | 8, 0, 6 => 0x3100c020040b03c2711a00000c020040b03c270262680002e00c020040b09c40026000000030081402c0f09c0970000000c020040b03c21025c0000c020040b03c420240d8000030080102c2a03c6a0260000080102c3303c2706409800031218030080102c0f09e0002c8020900102c0f09c098000030080102c0f09cca026000000030080102c0f3d009700003008016c00b03c290260002c8030080102c0f1700980000000c020040b03d1d025c000c4030080102c0f464278
  | 8, 0, 7 => 0x3468020040b03c3702600000c025a00102c0f09c098000030080102c0f09c093a2000458020040b03c27064098000030080110c0f0f82702600000c020040b03c270240d8000030051c02c0f09c1602600000c020040b03c278a009800003008013d80b03c270260000b8030080b03c2701c098000030080102cff03c9602600000cbe0040b03c27058098000030080102c0f09c0908e00000c020040b03c3209c0980022700c020040b03c5c02600000c020900b03c2701c098
  | 8, 0, 8 => 0x30080102c0f09e2f0260008b8030080103c2711809800003008012e80b03c5c02600000c022e40b03c27024878000030080102c0f09e2d02600000c020040b10c0f108098000000c4030080102c27101c0000c020040b03c370262c800003008018ac0b03c270260000c4030080102c0f09c5c800003008018a80b03c2702600000c020040b03c370241180000000c020040b03cef025c0000d050080102c271000980000300a290040b03c27026000000030080102c0f0a4097
  | 8, 0, 9 => 0x30080102c0f09ddd02600000c020040b03c48118098000030080102c4303c2702600000c020040b0a42710009800003008be0040b03c29026000218030080102c0f1200980023100c020040b03c2702600000c020040b03d19120098000030080102c0f0a40905600000c020040b03c27690098000000c4030080b03c2701dc0000c020040b8c00f09c098000030087d0040b03d0a02600000c020040b03dc709c098000034140202c0f09c0702600000c02005e102c0f09c098
  | 8, 0, 10 => 0x2005b002c0f09c1902600000c022e40b03c2701c098000030080102d2803c2702600000c020063302c0f09c0980000000d1a0040b46427025c00000030080102c0f6800970003100c020040b3640f09e00000d950080102c0f09c098000030080b03c2909c0702600000c020040b03d2209c0980003100e320080102c0f09e000000030087702c0f09c097000030e4020040b03c4202600000c022e40102c27100098000b200c020040f09c4602600000c020040f09ccc118098
  | 8, 0, 11 => 0x30080102c0f09c098e60006bc3100c020040b03c278000030080102c0f09e3802600000e370080102c0f09c098000030e4020040b03c27026000000030080102c48100097000030080102ddb03c270260008d8030080102c0f09c098000b200c0102c0f09c16026000000030080102c0f160097000038d4020040b03c2702600000c0102c0f09ccc058098000030080102e3403c2702600000d920040b03c27058098000030080102c2a03c4202600000d160040b10c0f09c098
  | 8, 0, 12 => 0x23c00c020040b03c270260000c42e00c020040b03c278000030080102c2a03c2702600000c020040b09c400241180000000c0202c0f12007025c0000c02004ba03c27118098000030080102c0f0dccf0260008ec030080102c0f09c0980000000c020040b3fc27015c0000c020047802c4509c09800003468020040b09c4002600000c023940102c0f0a4098000030080102c0f1080921e0000c403008240040b03c27800003009820040b03c2702600000e3a0080102c0f09c098
  | 8, 0, 13 => 0x30080102cd903c4802600000c012e80b03c27058098001300c4030080102c0f09e00000c02004ba02c0f09c1f8000b200c020040b03c29026000468760080102c0f09c0980000000c02005b003c48025c0000c020040b03c29330098000030080b03c2701c0904600000c020040b03c370580980000300a3e0040b03c2702600000c020040b03c270248780000000c0202c0f37407025c0000d1a0080b03c2701c09800003008018f40b03c27026000000b20900102c0f09c097
  | 8, 0, 14 => 0xc020040b03ccf025c0000c020040b03c420240580000000c020040b03cce025c0000c020040b03c27184098000030080102c0f0f8370260000c4030080103c271180980012d00c020040b03c4202600000c020040b03c4201c098000030080102c0f9082702600000c020040b03c27904098000030080102c0f04c370260000080102c0f09c190241580003100c020040b4900f09e00000c020064002c0f09c0980003100d050080102c0f09e00000c020040b8fc0f120098
  | 8, 0, 15 => 0x12d00c020040b03c2702600000c020040b03e4609c098000030080102c0f09c0702600000c02004ba02c0f0a4098000030080102c0f914270260000d4030080102c0f3000980000000c020040b03cdc025c0000c021f4010a80f09c0980002e00c020040b03c4802600000c020040b03c279100980003100c020040b03c2909e00000c020040b03c271900980000300a430040b03c2702600000c020040b03c27024268000030080102c0f1242702600000c020900102c0f120098
  | 8, 1, 0 => 0x30080102c0f4645c02600000c020040b9280f09c0980002e00c020040b04c270260000d4030080102c271000980024900c020040b03c4202600000c020050703c27118098000030040b03c271201602600000c020040b09c406200980000000c020040f12009055c0000c029200102c0f09c0980000300a470040b03c2702600000c020040b03c27024058000ee00c020040b03c290260000c403008b90040b03c278000030080102c0f09c097720000c4030040b03c27058098
  | 8, 1, 1 => 0x3009ad0040b03c2702600000c020040b03c27038098000030080102c27100160260000003100c020040b03c487000030080102c0f1204002600000e4e0080102c0f170098000030080102c0f1385c02600000c024080102c0f09c098000030080102c0f09c0993600000d050080102c0f12009800003008011780b03c3702600000c020040b9300f09c0980008600c020040b03c5c02600092c030080102c0f09c098000030080102c3303c4202600000002004b402c0f09c097
  | 8, 1, 2 => 0x30080b03c2701c160260000080102c0f09ccc064098001e200c020040b03c270260000c4030080102c0f09c11800003458020040b03c4202600000c8b0080102c0f0dc098000030080102c27100190260000c4030080102c0f0a4098000030080102c3303c2702600000c020040b03c27820098000030080102cff03c270160000c403468020040b03c278000030080103c271190602600000d0c0080102c0f09c098000030080102c0f93c2702600000c020040b03d4509c098
  | 8, 1, 3 => 0x3458020040b03c2702600000c020065202c0f09c098000030080b03c1309c0702600000c02004430a80f09c098000030040b03c270591b02600000c022e40102c0f12009800003008019440b03c2702600000c020047802c0f0dc098000030080103c274104602600000c020040b0f8271000980000000c020040b17040025c0000c021780b0a80f09c0980000300a500040b03c27026000000030080103c37118097000030080102c0f0a44802600000c020040b04c27100098
  | 8, 1, 4 => 0x3414020040b03d04026000218030080103c27118098000030080b9580f09c0702600000c020040f4642711809800003008b90040b2202702600017c030085e02c0f09c098000030040b3f00f09c1602600000c020065502c0f09c0980000000c020040b03cd6025c00950030080102c0f09c098000030085e02c0f05c2702600000c0202c0f0f82701c0980000000c0102c0f0dc16025c0000c021f40102c0f0dc0980025300c020040b03c2702600000c020040b03c2748c098
  | 8, 1, 5 => 0x30040b03c271181602600000c020044402c0f09c0980000000c022e40b03c2721dc0000c021780b03c2701c0980008600c0102c0f09c1602600000c020040b35827100098000030087d02c2a03c2702600000c02005b002c0f1080980000300a580040b03c2702600000c020040b03c27026578000030080102cd903c5c02600000c7d0ac0102c0f09c098000030080102c0f1200904600000c020045e02c2710009800003468020040b03c4802600000c0202c0f09c07808098
  | 8, 1, 6 => 0x3008011e00b09c400260000c4030080102c0f09c1680000322c0202c0f09c070260006cc030080102c0f09c098000030080102c0f09d4b0260000b8030080102c0f170098000030080102c0f09e1b02600000c0202c0f09c078540980000339c020040b03c2702600000c020040b03c270341580000000c020040b03cca025c0000c02005b002c0f09c0980000000c020040f0a40e025c00000030080109c40118097000030080103c271704602600000c240040b03c27024118
  | 8, 1, 7 => 0x30087802c0f09c0702600000c020041e02c271000980004f00c020040b03c27026000218030080102c0f0a40980000000c0102c2710016025c0000c021f40102c27100098000030080102c0f4642902600000c020040b9700f09c098000030080103c3e09c0905600096c030080102c0f09c0980000300a5a0040b03c48026000438030080102c0f09c098000020040b03c271201902600000c0273c0102c0f09c0980025900c020040b03c27026000000030080102c0f108097
  | 8, 1, 8 => 0x20040b03c270640975e00000c020040b03e5f09c0980000000c0b03c2701c16025c0000c020040b09c42100098000030087d02c0f09c0702600000cbd0080102c0f09c09800003008be0040b03c420260000c4030080102c0f0f827800003978020040b03c2702600000003008012e83e09c0970000300a5d0040b03c2702600000c020040b03c291180980000000c020040b03c27025c0000d050080102c0f170098000030080102c271000918e0000c4030080102c0f04c278
  | 8, 1, 9 => 0x398c020040b03c2702600000c022f80102c0f09c098000030080102c0f5140901600000c0102c0f09c16644098000030080102c271000903600000c020040f09c46025c58000030080b03c271080702600000e620080102c0f09c0980003500c020040b03c4802600000e610080103c27118098000030080102e6003c2702600000c390080102c0f0dc0980000000c02004f903c27025c0000c0202c0f09c07024638000030080102c0f09dd902600000c02004d903c27118098
  | 8, 1, 10 => 0x300a670040b03c27026000998030080102c0f09c098000030080102e6503c2702600000c020040b03c370248780000000c0202c0f0a407025c0000c020040b03c480640980003100c020045e02c0f09e0000b8030080103c271180980026400c020040b03c2702600000c020040b03c270246c8000030080102c0f0a46002600000c020056402c0f09c098000030080102c2a03c3702600000c020040b03c48058098000030e4020042203c27026000000030080102c29100097
  | 8, 1, 11 => 0x3008019a40b03c2702600000c020040b09c5c0240580000000c023880b05c27025c0000d050080103c2711809800003008011e00f09c0905600000c020040b03c3e1d4098000030080102c0f9a02702600000c020040b03c3e120098000030080102c4309c40026000000030080102c0f42809700003008100040b03c2702600000c240040b03c270580980000000d050040b03d04025c0000c020040b09c406900980000000c390780b03c27025c0000c020040b03c13120098
  | 8, 1, 12 => 0x30e4020040b09c400260000080102c0f09c46064098000030080102c0f09dfb0260000c403008011e00b03c278000860080102c0f09c1902600000c0202c0f09ddd01c0980026b00c020040b03c270260000080102c0f46427064098000030080102c0f9a82702600000c020040b03c5c024118000b200c020040b03c420260000b8030081402c0f09c09800003008e50040b03c270260008b8030080102c0f09c098000030080103c271004602600000c020040b03c27026048
  | 8, 1, 13 => 0x3008019b00b03c2702600000c390080b03c2701c0980000000c020040b03c3d025c000c4030080102c0f09c638000030080102c0f0dc0901600000c020045e02c0f12009800003008180040b03c270260002c8030080102c0f09c098000030080102c0f09dff02600000c026480102c0f09c098000000c4030040b03c27059c000c4030087d0040b03c278001bd0c4030080102c0f09e0000002e0080102c1309c097000030080102c0f0dc0702600000c020900102c0f0a4098
  | 8, 1, 14 => 0xc020040b11427025c0000003008011540f09c097000030080b0a80f09c07026000000030080102c0f184097000030080102c0f09c1501600000c020040b09c40024878000030040b03c27058fb02600000c0102c0f0a42705809800003008012e80b03c42026000000020040b09c40064097000031d8020040b03c27026000000030080102c0f4a80970003100c020040b03c2710a00089c030080102c0f09c098000030080102cff09c4002600000c020040b0a827100098
  | 8, 1, 15 => 0xc0102c0f12016025c0000c021f40102c0f1200980003100c02005e102c0f09e000000030080102c0f4bc0970005f00c020040b09c4002600000c02004ba02c0f09c09800003008011e00b03c4802600000c0202c0f09c07024878000030080102c0f09cf50260000003100c020040b03c297000030080102c3303c3702600000c020066d02c0f09c098000030080102c1709c4002600000cb90040b03c27058098000030080102c0f0a42102600000d050080102c0f0a4098
  | 8, 2, 0 => 0x30080102c0f04c5c02600022c020480102c0f09c098000030080102c27100f30260009bc030080102c0f09c0980003100c020040b03c27026000000030080102c0f5140970000000c100040b03c27025c0000e6e0080102c0f09c098000030080102c271000702600000c0102c0f09c1602411800003008b90040b03c2902600000d1a0040b03c270580980003500c020040b0c8270260000c4030080102c0f1080980000000c020040b03d3a025c0000c020041e02c0f120098
  | 8, 2, 1 => 0x3100c020040b0a80f09e0009c8030080102c0f09c098000030080102c0f0a40904600000c020040b03c274cc098000030080102c0f3742702600000d1a0080102c0f0a409800003008010a80f09c090560000d4030080102c0f09c5980003100c390080102c0f09e00000c020040b9c40f09c09800003008e20040b09c4002600000c0202c0f09c07024058000039c0020040b03c270260000b8020040b03c27064098000030080b03c2701c09772000008240040b03c1309c098
  | 8, 2, 2 => 0xc020040b35840025c0000c020040b03cc7118098000030080102c0f09d0602600000c029d00102c0f09c098001a500c020040b03c27026000218030080102c0f09c0d80003100c020040b03c2721e00000c0202c3303c2701c0980017000c020040b03c2702600000c029cc0102c0f09c098000030080102c0f09d3b02600000c02005b002c0f0dc098000030080102c0f09c0975e000218020040b03c270240d8001050080102c0f09c1902600000c020040b41c0f09c098
  | 8, 2, 3 => 0x30080102c0f108460260000c4030080102c0f09c078000030040b03c270581902600000c020040b3fc0f120098000030080102c0f09e7702600000c020040b03e7609c098000030080102c2a03c480260000000339c020040b03c0970000000c020042203c27025c00000030080103c27038097000030080102cfc03c2702600000c390080102c0f1200980000000c020040b03c37025c0000c029d40102c0f09c09800003008012e80b03c3d0260000d4030040b03c27058098
  | 8, 2, 4 => 0x3008011dc0b03c2702600000c020040b03c27138098000030080102c0f05c4802600000c010780b03c27024118000030080102c0f09c099e600000c0102c0f0f827058098000030087d0040b03c5c0260009e0030040b03c27058098000030080102c0f1200921e0000c4030080102c0f09c0580003100c020040b03c274be00000c020040b03cbb10809800003008be0040b03c3702600000c0102c0f04c27058098000000080102c0f12019025c00000030ac0102c0f09c097
  | 8, 2, 5 => 0x39ec020040b03c2702600000c020040b03c3e0a40980000322c020040f09c4602600000c029e80102c0f09c0980000000c0202c0f10807025c007883100c020040b03c278000030080102c0f04c29026000000030080102c0f3000970005f00c020040b03c4802600000c020040b03c272ec098000030080102c0f09c4602600000c020040b03c2905809800003938020040b03c2702600000c0202c0f09c3701c098000030080102c0f09d390260000080102c0f09c19024118
  | 8, 2, 6 => 0x30080102c0f09d9102600000c020040b09c40024158000001d8020040b03c27025c002c8030080102c0f0dc098000032f40202c0f09c0702600000c020040b03e7e09c098000039f4020040b03c2702600000c020040b03cdd01c0980000000c0202c0f09c07025c0000c020040b03c27180098000030080102c0f09e7c02600000c020040b03c4801c0980003100c020040b03d2f0260000d4030087702c0f09c098000030045e02c0f09c16026000008b9004b402c0f09c098
  | 8, 2, 7 => 0x3008012e80b03c3702600000c020900102c0f09c098000030080102c0fa042702600000c020040b03c278140980003100c020040b03c270de00000c0102c0f09c16024638000030080102c0f3c80904600000c010780b03c270580980000300801a000b03c2702600000c022f80b03c2701c09800003008240040b03c4202600000c011e00b03c27058098000038c8020040b03c2702600000c020045e02c0f0a4098000030080102c0f09c099fe00000c020040b03c27420098
  | 8, 2, 8 => 0x2e00c020040b03cfa0260000c4030080102c0f0dc098000000c4030080102c0f09dc0000c020040b03c29108098000030080102c0f0a4ca02600000c020040b03cf409c098000030080102c0f0a40918e0004c0030080102c0f09c0980000000c0102c0f0a416025c0000c021f40102c0f0a4098000000c4030080102c0f109c0000c0102c0f09e83058098000020040b03c1309c1902600000c020047802c0f0a40980028200c020040b03c2702600000c0102c0f09c42058098
  | 8, 2, 9 => 0x3468020040b03c4202600000c020040b03c27026868000030080102c0f17009016000000860080102c0f09c0d7000030080102c0f09e8502600000c022e40102c0f09c098000030080102c0f09c0907e0000c403008be0040b03c278000020045e02c0f04c2702600000c020040b03cef09c098000030080102c0f0dd3302600000c020040b03c2909c098000030080102c0f09e8402600000c022e40102c0f108098000b200c0202c0f09c0702600000c0202c0f09ccc01c098
  | 8, 2, 10 => 0x30080102ddb03c2902600000c022e40102c0f09c878000030040b03c270580921e00000c020040b03c270262c80000000c022f80b03c42025c000000102c0f09c16064097000021f40102c0f09c19026000000030080102c0f4cc0970000000c020040b03cdd025c0000d1a0080102c0f09c098000030080102c0f09c09a1e000008011e00b03c270640980000000c020040b03c75025c00000030080102c0f12009700003008ba02c0f09c0702600000c0202c0f09c073d4098
  | 8, 2, 11 => 0x12d00d050080102c0f0260000000000c020040f038096000030080102c0f3bc0921e00000c020040b03c29024878000030080b03cdd09c0702600000d5e0080102c0f09c098000030080102c2a03c290260000c4b200c020040b03c2780005f00c0102c0f09c1602600000c020040f09c46910098000030080102c0f09c09a2a0000c4030080b03c2701c0980000300801a240b03c2702600000c0102c0f05c27058098000030e4020040b03c2902600000c020068802c0f09c098
  | 8, 2, 12 => 0xc020040b03c3e09c098000030080102c0f0f842026000000030080102c0f2ec097000030080102c0f09c16026000000030080b03c3701c097000030080102c0f0a40702600000c020040b03c379f009800003008b90040b03d2a0260000003100c020040b03d2f7000030080102c0f0a46102600000c020043303c27118098000030080102c0f108160260000c403008012e80b03c278
  | 9, 0, 0 => 0x4b4030080102c0f09c09800c020040b03c2701c09800c020040b03c2702487800c020040b0a80f09c09800c390080102c0f09c09800c020040b10c0f09c098000030080102c0f0a409700c020040b03c270240d800c020040b03c2710809800c020040b03c27024638000030040b03c2705809700c021f40102c0f09c09800c020047802c0f09c098000030080103c2711809700c8b0080102c0f09c09800c020045e02c0f09c098
  | 9, 0, 1 => 0x30080b03c2701c09700c020040b03c27118098000030080102c0f0dc09700c020040b03c271200980c4030080102c0f09c09800c02004ba02c0f09c0982c8030080102c0f09c09800c020040b03c2733009800c022f80102c0f09c098000030080102c0f09c097000030080102c0f10809700c02005b002c0f09c09800c020040b03c270dc09800d160080102c0f09c09800c020040b0cc0f09c09800c020040b03c27024058
  | 9, 0, 2 => 0xc020040b03c3e09c09800c020040b03c2705809800d1a0080102c0f09c098000030080102c0f12009700c022e40102c0f09c09800c020040b03c2909c0980003100c020040b03c27700c020900102c0f09c098
  | 10, 0, 0 => 0x30080102c0f09c097
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xfc03f00fc03fffffc001f0007c3f8787fff878067fffffcffff3f800003c3c0ffcc00000000000007e1e1fffe1e01fffffffffffffffffff00000000ffffffff000001f8001fff80001fff80001ffff800ff03fc0ff000000fff83ffe0f0000078781ff9e000000c000301
  | 0, 1 => 0xf0f03ff3f0f38f9fe0e73607878000787f99800c030380d17ffffc00000000000000000000001fe078001e000001fff000600203c3c0003c3fcff03f01cff07fa000000000000181801c34000003ffffffffffffc000000000000001e1e0001e1fe6000000c000301
  | 0, 2 => 0xf0003c0000038f80e0e03407ffe0007fffe0007fffe00007c0f0f0000f0ff0000000000000001fe078001e000001fff070701a0000000000000f0f38f9f000001ffffe00000001fff80000000003f0003fff0000000000000000007e0007ffe00007ffe0000000000
  | 0, 3 => 0x3c3cf0f3ffff0000000000000000001fe00000000000001fff0000f000000f000330018000701a201e1e0001e1fe0000000000000000000ff000000cc000000fffe8007800000780000000c00038001000003fffffffc00000003fffff81fe0000000007879ffff800000
  | 0, 4 => 0xe3332cccb338accc86e5a1cd68ff8001fff87fe600000000000003f0003fff0ce0b0300386803181fe000000000007ffe0000000000ffffffffc0000000000000000000780000078001fe07e001fe0ff000003c3c0ffcf030038680318180000000001f86000000c000301
  | 0, 5 => 0x3fc0ff03fc0000006e40fff80dfffffe1e07fe7ffffffffc1ce6ff00ffc030f0303c3e3e038383d7fffffffffe0787fe3ff18ffc6600000ff000000ff000000ffffc007800000780000007e001fe0073fffffffffffff3321b968735a380000000000007879c7cf800000
  | 0, 6 => 0x1cccd3334cc75333791a5e32971c6601999660019990dc8039ad1bffffc000f0ff3fffffffffc1fefe000000000007ffe00007f83e003c3c00000000ff03f01c00000000000000007e1e1e71f3fc00e640000000000003ffffffffffffffffff8787e0061f9ff8f2ff9cfc
  | 0, 7 => 0xfffffffffffff00000e0000c00400000000007e1e0070039c00e640c0c3030cce2b3301b868731a38181878799ffde600300c0e034500000000003f0f003801ce00733fffffe1e07fe61e18e0c1c1ce6ffff03fffff003ffffff83fffff7ffff8787e0067ffff8ffff9ffd
  | 0, 8 => 0xfffff00000000fffc6e5a000001f8787fff8780601f81fc601f00800003c3c0ffcfc00e0073801cc81e007f81e0000001f8007ffc1c0000000000000ff000000ff07c006601980660000000dc8039a01800003fc00f000000e3e03ffe0d7ffff8787e006078638300f8c64
  | 0, 9 => 0xfffff0f0fc00cfffffffffffffffffffffffffff81801c34018c0ffff03fffff0033321b900735a3001fe7f801ffe7f8007fe007fe300000f0003c00f0f38f9fe0e035f807ffffffffffff8003ffffffc0f0f0000f0ff3c00e0073801cc81818000181c46600300c0e0345
  | 0, 10 => 0x3c3c0003c3fcff00601c1c07cbf8787fff8780667ff3fcfc7f2e80000000000fc3fc0e0073fc1fcff9997fff99c500000000000000fc3c3fffc3c030ffc7fe31ff8cc07f8001f807fe0007ffc0000f840f0f0000f0ff000018000700027e0007ffe0000666400007fff40
  | 0, 11 => 0xfffffff03fc00fffffffffff83c07f80000000000007ffc00000000f0f0000f0ff3000180607018280000606019c16060070d006303ffffff0f03ff3ffffffff00c60600001818067e581801c34018c0fffffc000f0ff000000000000007ffffffffffffe600300c0e0345
  | 0, 12 => 0x3fc0ff03fc0000006e401cd00c3e1e2666e1f139868c372385d140f0f0000f0ff3fcdfc6f7fcbfefffffffffffff807fffff807c1fe3332cccb338a0000000000000000001e1e07fe781801c00018c080ff03fc0ff0000001b900734037e0007ffe0000666400000e6b40
  | 0, 13 => 0xf0f03ff3c0f00f9b00e607f8001fff800000007fffe00007c0000000000fc30300386800180f19997e7d9ffd8000000000000000000f0f03ff300000e0000c00406000000600000000c0003800107cc3730dcc1d4ccd1b914734537e00007861ff98787c7cf8f8c7b
  | 0, 14 => 0x3fc00003c0000003ffe0ff0039f800000000001ffff1f3e0000000000000000e0300000060001808000078781ff98000000000000003c3c0003c3fccc0000181c068207f80000000000007ffc00000000f0f3c3cfffff3301b868731a380000000001f87f80000c7f83e1
  | 0, 15 => 0x3300ccc33382c0c06e5a1cd60ff800000000001fff81c340000000fff3fc0ffff3fc0ffff3ffffffe01f807e01ff8001fff07ffc1e00000f0f03ff300038000e0003007879fff87807fe07e03801f0080f0f0000f0ff3fc018060701a2fffffffffffffff81f80e7f83fd
  | 1, 0 => 0x3fc0ff03fc0000000000000001ffffffffffffffffffffe0000038ccc8ccd331d73321b96b8ca5c0000078781ff98000000000000003000cc030000000060001cd00800001fffffffffffffffe0000000f0f0000f0ff3f00f8073f01eefe1ff807e1ffffffe07ff8003e3
  | 1, 1 => 0x3fc0ff03fc000003ffe01cd00c07ffffff800000007ffffffff83f0003fff0ffcffff0386bffff1800007878000060600000006300ffffffffffffffffc0000ffffc006060000607f19800c030380d17f0003fff0000000000003ffe000000078781ff98001c7c070701a
  | 1, 2 => 0xfffff00ffffff00ffffff00003fc66659996671581801c34018c0c0f0c0000f0e2330018060701a28000078001e000001c7c070701a00000c0003000c0c00e1a00c0040000000000001e1e71f3fc000638fcfbf3efffff3321b968735a380000000000001f9ff8f2ff9cfc
  | 1, 3 => 0x3c3c0003c3fcff03f01c1c068a07879e1e7f81e1fe0ff063fc19bffffc3c3f0030302181007042201e1e0001e1fe660030000e0344fc3c30f0c0000fffffffffffffe0078600007807fe001fc7fe0f8bf0000000ffffffff000000000ff1999666599c5199bc8d2f194b8
  | 1, 4 => 0xc0c03382c0000018000603ffffe1fff87fffff8e0fe3e3f940f0f0000f0ff000000000000007ffffffffffffe000000c00030103c3cf0f3fffffcf3ef9ffce7bfffffe1fff87fe1e18e0c03e3f940f003fc0f000000018003ffe0201e1e0001e1fe6601f80c7f835d
  | 1, 5 => 0xe3030cccb0388ccc860181cd68bf8787fff87807fe07e039fe0ff400003c3c0ffcc3c31c1807c63271f9f6665f9ff6664372d0e6b47fc3c30f0c03f0f00f807ce01f3207878000787f9fe00c031fe0f9400003c000f000000e3e038380d01e1e0001e1fe6600300c000301
  | 1, 6 => 0x3fc0fff3fff3c0c3fffafffe3e00001e000780000001c000180080ff00000f0000000fff80700027ffff800000000001fff0000000fffc000fffc00ffffffe00007fdffffffff80001ffffffffffff800ff03fc0ff003fff0007c001f081fe0000000000001fff0700018
  | 1, 7 => 0xf0f03ff3f0f38f80e0e735c7fe5ff97ff159997fff5fffd7ff00fffff00ffffff0007fffff0fe000007e00007ffe00000003e0fffffffffffff00006e401cd00c07879e1e7ffffffe7ff3fffcfffffffffffffffc000fff83ffe0f7e0007ffe00007ffe00000e6b40
  | 1, 8 => 0xff3f3ffff3f8bccfc6ffb1cfe8e07f81fe07f80000001c0001800bf0003fff0f003fffe3e03ffffd01e1e7879ffffffe1ff0f7fe3fffc3c3fffc3c0300c80e4200d00407f81980660000000dc8039a018000030300ce08000038000300171999000181c46664372d0e0345
  | 1, 9 => 0x30300c7130338185e02131c6665980660019990dcb439a01bffcfbffffcffb3321b968735a3f1999000000006664372d000000fffff0f0fc00cfffc707f1f1fca0000000000000666f234bc652e38cfcbff2cfe2b3321bfe873fa381818000181fc6600300c0e0345
  | 1, 10 => 0xf0f03ff3f0f38f9f00c607fffff9f9fe71d9f98fcf43fbd9c00003c3c0ffcfc3ce3e7f839cdf19997fff9fc5e664372d0e7f47fcfcffffcfc7733ff9fe7e3f97406664000667159800dcb4380d1fffffc00000003fffffffc0000f8000078781ff9e061c7cd70731b
  | 1, 11 => 0xff00000000000000fff80006665818667158180dcb4018c1ffccff33fccffffff1b97c735f3fffff9f9fe63e9f9ff8f2ff9cfcfffff000c000cffffffff0000c00787800078001fe07e039fe0ff38cccbf3ecffeff3efbf7ff3deff1fff7fe5ffff6664372d0e6b47
  | 1, 12 => 0xff332cccb338afffc6e5a1cd68fc6665f9f667159990dcb439ad1ffffffffffffff332fffebfffaf800007ff9fff9800000007fff9ffffffcc03300000006e401cd00c07f81ffe7ffe7e1e7fffffffe7c03330cc0331d0cc0e46938ca5c000000000000019ffcff3f1fcba
  | 1, 13 => 0xe3ff2ffcbff8accc86e5a1cd68fffffffffffffffffffffe39ad1ffcccbfffcffef3321b968735a381fe078781ff9f879fffff0739bffff2ffffff8accc86e5a1cd68e07ff8000787f9fe07fff9fe0ff7f00030300ce0bfff0386803181f1ff97fe5ffc500000000000000
  | 1, 14 => 0x3c3c0003c3fcff03f01c000001ff87e01ff87ffffffe03ffe0ff4000f000000ff3fc000070001f0fffffe66599c56664372d0e6b47e33320c0b00080c0860401c1089fe665fffe67159990dcb439ad1c0fff3fc0ffff33001b960735a3fe01fe07e19fffffe070f8063e3
  | 1, 15 => 0xffffffffffffff0f38f9fe0e737c666599f667f7f9f0dcbe39af1c00003c3c0ffcfc3c0386b839c181ffff879fffff879fffff0739f0000000003ff300038f9f000037c6665818067059990dcb4018c0c0f0f0000f0ff0000fc003fc00e71999666599c56664372d0e6b47
  | 2, 0 => 0xfc3c3fffc3ff3f0ff8fffe0ff3600001e1e0780601e01f0601c00bfcccbfffcce2bfff1b96bffff3f000066640000666400000e6b4003300c000300000006e4000c005ffffffffffffffff800000000000ff0ffc0ff00c000fff8fffe0f7ffe0000000007fffffff800000
  | 2, 1 => 0xfc3c3fffc3f83c0fc0ffb00fe0600001fffffffffffffffffffffffccff33fccfff3321b968735a3fe0007ffe1ff9fffe00007fffe0ff332cfcf338acfcc6e5a1fdece06661980667119800dcb039ad1ffffffffff0ff000000000000007ffff807fffffffffffff8003ff
  | 2, 2 => 0x3fff0003c00cffffffffffffffff879ffff87f9ffffe039fffff40ff03fc0ff000000e3e03ffe0d0000078781fc1e07807cd807303fffff00000000ffffffe0000001fffffffffffff8180dcb439ac1ff000333200003fff00003ff5f000000000000007fffffffff83fd
  | 2, 3 => 0xe3302cccb300200c86e421cd00c07878000007e1fe07e039fe0fe4000030000c000000038000300101fff8001ffffff81ffffff83ff03c3c0003c3fc0003f01c00003bf8001fff87fe7ffff1f3fffffec00003c3c00003c3c00003839c07fe1e0001e1fe7ffff80e7f83fd
  | 2, 4 => 0x1c00033340c7133378185e32971f8001fff80000000000000000000f0f0000f0ff3fffffffffffff80000000000007f81f80e7f83fd1c0c133340c01003401a1002801fffffffffffffe0070039c00e67800033320ce0b33203868735a1ff9997fff99c5667e372d0e7f47
  | 2, 5 => 0xccc86e5a1cd68ff8001fff80001fe000001ffff83fffff332cce2bfffffffc735a3fffffffffffff800000007ffc0003300cc033000ccc86e5a1cd68fc6665999667140000dc8039a0180ff03fc0ff00000000003ffe007e0007ffe1ff9f879c7cff0739b
  | 2, 6 => 0xfffffcccbf3fe00000000000001ffffe1e1f80181e00e0003e019000000000000000001b90073403019e07f819e00000037f00e7c0600cc03300cc00000391a0e32831c6665999667159800c030380d1400003c3c0ffcfc00e3e73839cdf1999666599c57fffffffffffff
  | 2, 7 => 0xfffffcccbf3feccc86e5a1cd68e0786000078711fe07e031fe0ff7fcccb33fcce2bfff1b968735f38000078781ff9f879c7cff0039900c0c0000c07433039004e30171ffffffffffffe666f234bc652e00000000000003fff0007c001f080000000000007ff9ffcffff3ff
  | 2, 8 => 0x1c00d00340075333791a5e32971ffffe000000019990dcb40000038cccbf3ecffef3321b968735a38e666999a663a8001c8d07194181cccd3300cc00333791a5e3283000001fffffffe0007fffffffffc0ff03fc0ff003fc0fff83fffff006668000663a8001c8d2800018
  | 2, 9 => 0xfc000fffc3c0300fc0f8300f805f807801f807f9fff80038000f8403334000331d4ccde46978ca5c71f9f6665f9c767e43f2d0feb67fc3c30f0c0000000c006000180007e01fe07e0000007fc81fff078000030300ce0bc3c0386803181fffffe787f80607863f300fec66
  | 2, 10 => 0xe3f3efcfbffff000000000000000000181e067e7e1e01c3e018e0c000000000000330018060701a2fe01ffffe1ffffffe000f807fe300000ffffffff00000000ffffc000001e1e07fe7e1871c3dc18e6fff0f000000003fffffe7c000007fffff8001e007ffffffff0701a
  | 2, 11 => 0xfc0ff00fc0000039fe0e3f835f8001fffffffffff80001fffffc00003fff0000000000003ffff071999666599c57e7c372d0e6b47ffffffffffffffffc6e5f1cd7cfc666599966715fff8dcbe39af9ffffff3f3fce3b3321b968735a3fe0007ffe1e01fffe00007fffe2
  | 2, 12 => 0xfc00000000000fffc000000000007f81ff87ff0581801c34018c0c0f0c0000f0e2330018060701a28000078781ff9fff9c7cffff3fb00000f0fc3ffff0f38f9fe0e7f606078000607f9fe00c038380f9400003c3c0ffcfc3ce3e7c00000719997e659fc56664372d0e6b47
  | 2, 13 => 0x3fc0fff3fc000003ffe0fff83df8001fff80001fff80001fe0f800ff03fc0f0000000fff83ffe0e7e0007ffe1e007ffe00007fffe003fff0003c00c00007060000008000000000070181801c34000c040c0c0000c0e2330018060701a281fe07f81fe007879fffffffc1e
  | 2, 14 => 0xe33f3cccb3f8bccc86ffb1cd68e00001ffe00001ffe00001ffff8000003fff0ffcc00000003ffffd81fe07801fe000001fff07ff01e03c000003c0000003f000ff003800001e1e07fe66067030bc042600f0f0000f0ff3ffcfc073fc1fefffff800000007fffffffff83e0
  | 2, 15 => 0xfffffff0ffc0c0f0fffe0fff8fc07f801e0780000000e0c03e3013fffff332cce2bfff1b968735a3fffffffffffffe66437200e6b46fc000ccc80000fffc00001cd68000000000000006067030bc04263fc0fc03fc0ffffff1807c701f2fe0007ffe00007ffe0000707380
  | 3, 0 => 0x3300fc033c0000006e401cd00c07f81fe07f8000007ffc1fff07b8ffcb332cce2b3321b968735a3f0181666419c16064072d006b03fffffffffffff30338185e0213000001ffe07fe7e1e71f3ffffe6c00000000000003c31c1807c63271ff9000000007e7dffff800000
  | 3, 1 => 0xe3f3ecccbf3fe0000000000000007878000787f9fe07e001fe0ff00ff03fc0ff000000e46838ca0c7ffffffffffffe664300c0e6b451cccd3334cc7530338185e02131fe7e79996671599f8dff639ad1ffffffffff0033fff1c183ffff27e00007860000078600000f8c60
  | 3, 2 => 0x3fff0003ffff0003ffe000003c000000000000000000001ffffffff003ffff0003ffffc003ffffe7ffffe66599c567e63f3d0e6b4700000f0f03ff3ffff8f9fe0e7f607ffffe07fffe0007fffffff07c0ff00000ff000000fff800000f7ffffe7fff9fffffe3f3f8fefe7
  | 3, 3 => 0xff3c3ffff3c0300fc6fe31cf80c00001818067059990dcb439ad1c00f0c0000f00c00003f8c0000101e1e000181c46600300c0e0345e333fcccb33ffccc86e5f1cd68e3999a06098008666f234bc652e3f0f03fff0f00003f03f8003e017e1e1fffe1e01800007f0007c02
  | 3, 4 => 0x3300ff033c000003efc0fff83c07878000787f800070001c00063ffffc3c3f0033fffffffc7c6327ffff8000000007863830000000fffffffffffffcfcc7e7a1fdece07878000787f9fe07e039fe0ff7ffffc00000003fffffffc000007e67f99fe67ffffffc8dff197f9
  | 3, 5 => 0xfc000fffc0000fffffffffffffe0000000000001fff80001ffff800f0f3fc0f0ff3fc0fc073ffffefffffffffffff8001f8007f801c03300cc03300000006e401cd00c07e799807e7f80000dc8039a01bfcccbfffcce2bfff1b968735a381e1e7879fffff879c7cff0739b
  | 3, 6 => 0xfc000fffc3ff3ccc80e1a1cd68607878000787f9fe1fe0f9fe3ff7f0003fff00003fff0007fffff0ff999e67f99c5e67e372d8e6b47fc03f00fc03ffffffffffffffffffffffff80001fff80001ffff83fff03ffffffcc000000000000071f9f6665f9ff7fe5ff2f7febff
  | 3, 7 => 0xff000000ff07c1ffffffe07f8019990dcb439a01800003c3c0ffcffffffffffffffffffff8781ff9e664372d00630303030000303f8ff03e01cff07fa07800000787e1fe07e039fe0ff40f0f0000f0e333c01c0607c1b2fffff8787ffff8787ffff8f8c7f
  | 3, 8 => 0xe3332ffffffffccc86e5afffffe00001999667140000000039ad1ff0f0ffff0f00c000000000000001fffffffffff800038307fffffe0032c0c8338accc80e1a00c68600001fe00000000070001fff063ffffffffffffc0000000003e010000078781e399879c7c3f0709a
  | 3, 9 => 0xfffc0fffffc000003ffe0fff83dffffe000007e1ffffffffc00e6400000c3c03fcfc3ce067f809ccfe01f800001fe7ffe000f8003e1fffff0003c3fcffffffff1c068bf807e001800181e1800000001800ff03fc0ff000000fff838380d71fffe665ffffe664372d0e6b47
  | 3, 10 => 0xffffffff0000000000000007878000787f9ffe7ff3ffe0ff7fffffffffffff3321b968701a280000180006000001c0c0701018fffffffffffffccfc6ffb1cfe8ffe60198066001fff8dc8039a01800003fff0ffcfc3ce3e7f83fcd80000000000007fffc8dff197f9
  | 3, 11 => 0xe3332cccb33faccc86e5a1cd68e07f81ffe7ffe60007ffc1fff07bffffffffffffffff0007c001f0fe01f807e01ff80000000000000ffffffffffffffcfbefdffcf7bffe7e7fffe7f179990dcb439ad1c000fc00000ffc0000007c00000fffffffffffff800000007fffff
  | 3, 12 => 0xccd3334cc75000391a5e3297007ffffe07f8180007ffc1fff07b8cccb332cce2b3f31f9e87f7b3fe01fffffffff878600007fffff00000f0f03ff3f0f3801ce0e73207f81fe07f801fffffffffffffc0000000000000000fff83ffe0f01e1e000000006600300c000000
  | 3, 13 => 0xffffff0f3ffff00000000000001ffffffffffffe00072341c65063ffffffffff03c3c31c1807fe337fe1e7fffe1fe7ffe300c7fffe500000fff03ff3f0f38f9fe0e737fffffffffffff9980dc34398d1fffffc00000003fc0ffff0000007f999666599c56664372d0e6b47
  | 3, 14 => 0x3332cc03338a00006e5a1cd00e01818606198ea6667230bc642e3ffffffffcce2b3321b968735a3fffffffffffc7e7fe3ffd8fff6703ffcfff3ffff00000000000001ffffffffff8000000000000000073334c0c031c4ccde46978084c71999666599c56664372d0e6b47
  | 3, 15 => 0x1c00d0034007533340005000141fe061fffe07119800c030380d17ffffffffffffc00300180006007fffffffffffffffe372d0e6b4703fffffffffff0003fffffffffe000019800600000001c0039a00bfcfcf3f3cce2b3331b9e8737a381fff8001ffffffffffff8003ff
  | 4, 0 => 0xfffffffffffff00000000000001c0001999000019990dcb439ad1fffffffffffffc3c31c1807c6327ffff8787e00600000000000000000000000007030038004e00131c00640190071599900034000d040000000000000000e46838ca0c7e01f807e01ffffffc8dff197f9
  | 4, 1 => 0xe3332ffcb338accc86e5afffe8e0000000000001e1e000000000000cc03f3ccffcfc3cfbf7ff3dcf800007ffffffff879c7cfffffffe3fffcccbffffcccbffff1cd6bfc7e7d99966715ff97fcbc39ad1ffcc03fffcc003fff1b903ffff3000000001ffff8000000000001f
  | 4, 2 => 0x3030000303f8fc03e01cfc07bbc666400000001f9f7dfbe000003f00fc00000003fff0007c000000000078781ff98000000070739b03c3c0003c3fcff000000ff07c000001e1e007e1e1e70039c1ce640f0f0000c0e23fc0fc070701a2fffffe66599c500000000000000
  | 4, 3 => 0x33320003338a00006e5a00000ffffffffffffffe1e71f3e00000380003f3e0ffcff3ee3e7ff3ded81ffe7ff9fffffff9ffffffffff03fff000000000003ffff000001f8001fff80001e1e00001c1ce038cccb332cce2bf3efbf7c735a381e007879fff9f879ffcffff39f
  | 4, 4 => 0xfffffc0c03382ffffffff00c60607f81ffe7ffe600000000000003fff03ffffffcffffffffffffff81e1e7879ffffff81f80e7f83fd000000000000000038f8000000000000000000000007fffe00007fffffff3ecffeffffffffff3def80000000000007879c7cff0739b
  | 4, 5 => 0xfc3c30000000000fc0fe3000001ffffffff87807fffffffe01f00bf000c03f0000c03f0000c000000e666999a663a80000000000000e3f32cccbf38acccbfe5affd6be078798187e7fdff87fc3dff8ffffff0ffffff00c03ffff8fffe0f00000199a663a800000007194b8
  | 4, 6 => 0xffffffffffffffffc6e5affffcfffffffff80001fffffffe000003f0003c3c0ffcffffe3e7f839cdf1999666599fd7e65f72f7e6bdf00000f0f00000fff00000ffe7c00000000000001fffffffe000003ffffffc000003ffffffffffe007fffff8781ff9f879c7cff0739b
  | 4, 7 => 0x3030f0f33ffbfcf3ef9ffce7bfc0001ff90000199900001fffd000ff03fc0ff000000fff80000007fffff8781ff9ffffffff800000fffff00000000fffffffffffffffffe5ffffff15fffffff5fffffc00003fc0000000000000000000000000787e006000000000f8c64
  | 4, 8 => 0xfc000ff000000fffc0000fff80000001e1e07fe7e1e00001c1ce0000003c000ffc3c00e3e73839cd801e07f801e00000007f0007c02e3ff2fffbfffbfcfbffffffffbe00001e000000000000001c1c000000000000000003f03f8c03e0101e1e7879e1fe7ff9f80e7ff3fd
  | 4, 9 => 0xf0c03f82c0c38f9ae0e637f8001fff86705fff81c35ffff8c0f000000f00000000000000000700007e7c00007e7c00007e7bc0ffffffff3fff3ffffffffffff3ff8001fff80001fe000001fe0f83fffff300cc003fffffffc7340301ffe7f81fffe0001fff07ffc1e
  | 4, 10 => 0xfffffff03fc0000000000000001f807fe1f87fffffff1f3fc1cfefffffffffffffc000fff80000007ffffffffffffffffffffff83fdffffffffffffffffffffffff83c0000000000000000000000000038fcfbf3efffffffefff7fffdff81fe07f81fff87801fffe7fff9f
  | 4, 11 => 0x3fc0ff03fc0000038f80e0e035ff879fff80001ffffe039ffff800ff03ff0ffe0b030fffebfff8f819807e019e000001f7e07e781effffffffc3ff3fffffffffffff607fe1fe07ff119807fff1fffd7fffffffffcce2bffffffffffff3fe000787800007ffe0000707380
  | 4, 12 => 0x3ffc00000000ff03fffc000001fffff99966715fffffffe0000000f0f000000003fc0fc073fc1f07ffffff81fe007fffffff800000ffc3cffffffffffffff9ffffffffe66400000001fff8dcb4000003f0f0ffff0f00ffff03f8fffff101818000181c47f80300c7f83e5
  | 4, 13 => 0xfffff0003c000ffffffffff0039fe665fff80001fff8dcb5ffff838f0f3332f0ff3ff2fc073ff5feffffffffffffffff9ffcffff3fffffffcccbf3feffffffffffd7fe00001e1e07801e1e71f01c1ce680ff03300cc000000fff80734037fffffffffffff8780000707380
  | 4, 14 => 0xfffffffffffffccc86e5a000001ffffffffffffe00071f01c1c0680ff03ffcff003c3cfff83fffcf71ff97fe5ffc50001fff07ffc1effffffffffffff0f3ffffffff3fffffffffff801fffffffffffff80ff03ffcfffcfc3ce3e7f839cdfe0007ffe01f87fffc00e7ffff9
  | 4, 15 => 0x3c3c0000000000000000000000000000000000000070001c00063fffffffffffffffffc073ffffe8e000199a0000199a00007194a0fffc0ff03fc00ffffffe0fff83dc7fe5fe07f8019997fff5fff07bf00000000000000000000000007ffff8001ffffffffffff80001f
  | 5, 0 => 0x7e000000000000003f0ffffff0fffffff03ffc03ff1800000001e1fe000000007f83fdfffffffffffff0003ffff00003ffffffffffffffffffffffffff800000000000003c00e00700000071f9f6665f9ff7f81f80e7f83fd
  | 5, 1 => 0x1fffffe1e07fe6000000000000000f003c00ff000000ffe03ff80f01fe07f8000000001fff07ffc00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6c03f00fc036faaa000170005c168787554050062bfabbc69370009555fc3c5ffce8288245e001485a1e1d5501401aafefff5b6fd0ffffffaaa02a43ffffffff49b801fd551fffd0259fffaa9c1ffff824ff03fc0ff241557fffa3ffe8f92aabf878bff9f051558fd2239f
  | 0, 1 => 0x25557f0f17ff3f0f3af9fe4e73e97878aabfaff9dc05c4397c8fffffffeaa80a90eaa88245c0000049fe07d00be482aaffff476fd1f4bc3c555fd7fcff03f21cff47fe4aaaf41405487c1c55e3e010003ffffffffffffeaa88245e4817825e1e2aafebfe7501510e5b23ff
  | 0, 2 => 0x1540f0017c905053af88e4e23e02aae0002fda60005563e00007d2f0f1557f5ff2a80800524817849fe07d00be482aaffff476fd1f25557a0a02a43f0f3af9f40a001fffff55405487fffebbee937003faaa3fffa04b2aa800002481707f5547fff40967ffeaa706ddee0
  | 0, 3 => 0x6fd7ff5ffffffaaa209179205e125501fe050000aabaa9c1fff4012f0a1557f56f3b80b8822f91ffa5e1e2aafebfe7501510e5b23ffdaaa8ff5e812cff5d54e0ffffc007800aa07a9208805c4117c847c00001557f56f000000002d91ffdbfebd5501521faffffffa4dc00
  | 0, 4 => 0xe3332cccb338accc8ee5a3cd69ffffffffffffff5544122f240bc3feeebfffecebbab82b86adb1f7ff554555000007ffeaa7024dc00ffffffffeab6faaa209179205c097850aabfab79fe07e411fe8ffc9555fc3c5ffcf838abc7e931cf80a0a2828abf87001510e52239f
  | 0, 5 => 0x93fc0ff03fc90555fffe8fffa3fffffff5e2ffe7ffffffffdbfe7d255a3c035f271694ebe23938bfff5f5d7d7540787fe2ef18ddc60daaa8ff5e812cff5d54e0ffffc007800aa07a920aa07e411fe847ffffffffffffffbbabbd7efb5ffdbfebd5501521faffffffa4dc00
  | 0, 6 => 0x1cccd3334cc75333711a5c32961c6641999663119991dc9079ad3fffffffffffffffffffffffffffff5547fff40967ffeaa707fffe04bc3c00000240ff03f21c4900004aaafe1e2ffe7e1e75f3fc9ce7c00000000000015577dba1b7e87ed554078740060f8ea8702d9c60
  | 0, 7 => 0xfffffffffffffeae2af1fb6c7fe02828a0a2afe1e0074439c88e7d8c4cb132cce2b3303b868f31a7b3abbfa7dbffdf651758fde23df25557f0f17ff3f0a3ab1fe4473fb5550b4a2ab601e18a0c15abe7ffffa3fffff6f3ffffffa3fffffed554078740060f8ea8702d9c60
  | 0, 8 => 0xfffffaaa02a43ffffffff49b801687875540500601f81bc60170009555fc3c5ffcfc28eac7f911cfc9f407f81ea482aaffb747ffd1f4a828555e812cff015000ff47c106601980661008891dc9079a43e4ff03fc0ff241557fffa3ffe8fed55407874006078628300d8c60
  | 0, 9 => 0xdaaa80f0e800c5f5df6e87ffadffffffffffffffd5c55e3f6d8ffffffa3fffff6f3bbabbd22fb5ffec1fe552e15b6552e06fa005ee025557f0a17ed3f0f3af9fe4e23ed807eabffafff5540002f6c8ffd2f0f1557f5ff3e80e8873d91ffa1818222589c46600710c1e234f
  | 0, 10 => 0x4bc3c555fd7fcee02e21cbe47ff687875540500623fa3bc68370012f0f1557f5ff3fc0fc873fd1ffffddd7fffd9d7555004094902e0b43c3aaa0280305fc5de309b80127f8154b85258aabfffd0937b812f0f1557f5ff3b80b8872f91ffff5547fff40967ffeaa707fffe0
  | 0, 11 => 0xfffffffa3fed3fffffffffffa3f27f8154005000aabfffd09370012f0f1557f5ff3b80b8872f91ff90889606099c16060570d12630fffffffaf17ff3ffffffffedff3e4aaafe1e2ffe7c1c55e3f498e7fffffffffffffeaa88245e481787fffffffffffff751758fdf23ff
  | 0, 12 => 0x93fc0ff03fc90555fffe8fffa3eae1e2ccd637139869c77278dd3d2f0f1557f5ff3fc5fcaf3fdbffdabebd550bf69807f57ff805c1fe3332cccb338a888008121004804aaafe1e2ffe7c1c55e3f498e7e4ff03fc0ff241112bbd22fb48fff5547fff4096777422205f6be0
  | 0, 13 => 0x25557f0f17ff3e0f2af9fa4e73ffd551fffd025955414411240bbc9555fc3c5ffcf838abc7e931cff3bbbfe7dbffdd451048bc802d025557f0f17ff3e0e2af1fa4c73e06000880621008801c41078843e3cc3730dcc39599a3b934f34d7edfff8787ff6f87877dbf8d8c7f
  | 0, 14 => 0x93fc0ff03fc90555fffe8fffa3ffffff55405487fffffffe9370000404101044e030002886091187b7ebffaffffffd551048bc902f04bc3c555fd7fcee02e21cbe47ff6ffaf55405487ebfffffe937001bf5ffd7ffffffbb8bbc7efb1ffa5e1e2aafebfe7f81f90e7fa3ff
  | 0, 15 => 0xa3312ccc33382c4c8ee5a3cd61ffffff55405487fffffffe9370036fff3fd7ffff3fd7ffff3fffffb601f807e01b7fffefb7fb6ffef25557f0f17ff3f0a3ab1fe4473e9787800000481fe07e4389200012f0f1557f5ff3fc0fc873fd1fffffffffffffffffd1fd8fffa3ff
  | 1, 0 => 0x93fc0ff03fc9000020900920021fffffffffffffffffffffb77bc38ccca665398db3323b96a2a45812aabf878bff9f051558fd2239f83200cc0310804448e6483cd21e00000aabfab78aabbedd1b77bc12f0f1557f5ff3f80f8873f91ffb60bf807e15b7d550048b8002e0
  | 1, 1 => 0x93fc0ff03fc90555fffe8fffa3e02aaeaabd56de0005563f6c8f83ffffffffffffffffffffffffff920007878009070700200526380fffffffffffffffff5df7ffffe097878aabfaff9dc05c4397c8ffffaaa3fffa04b3fff55383ffff012aabf878bff9f879d7cff2739f
  | 1, 2 => 0x2555700a17ed300a2ab1f00003fc66659996671591815c34698d3d2f0e1557f5ef3b80b8862f91ffc9fe07d00be482aaffff476fd1f21112c0813282c0c0ae1a24c21e4aaafe142fda7e1e75f3fc9c47fbfdfff7ffffffbbabbd7efb5ff80000000000000a8ea870249c00
  | 1, 3 => 0x4bc3c555fd7fcff03f21cff47fedd2d74b5d501e1fe0bb063741836aaa03c3a0030382101006843025e1e2aafebfe7701710e5f23ff902800a000000555df6e86dfa1e952d6aabd525ffe02b207fe8f83faaa2aa855243fff5538126e0ff1999666599c54cca8c59289640
  | 1, 4 => 0x21112c0c13382c080aa1a24461ffd57e1ffd06df5f58a0ee363b81bf5ffd7fffffeaa88245e481787fffffffffffff551558fdb23ff6fd7ff5fffffffef3ef9ffee7ffb55501ebd02581e18a0c0363b824fa03fc0f5241557fdba3ffe8fa5e1e2aafebfe7f81f90e7fa3ff
  | 1, 5 => 0xe3230cccb1388ccc8e6583cd69f6878755405006ab43f616da843c9555fc3c5ffce96b965de2474875f9f6eeffbff7765772f5f6bff916945a5157f0f00fa27ce45f3e97878aabfaff9fe07e439fe8ffc9555fc285fb4fc3cebe7f9388fa5e1e2aafebfe7701710e5f23ff
  | 1, 6 => 0xb7fd7fff3fff3f5ffffffffff3e02a81e002f92080855e1149847e4ff03fc0ff241557fffa3ffe8ffffffd5501521ffffffffa4dc006d56800fd7dbcaaa2ab080005ffffffffffd56dfffffffffffff824ff03fc0ff240000824024800849fe07d00be482aaffff476fd1f
  | 1, 7 => 0x25557f0f17ff3f0f3af9fe4e73fe7fe5ff97ff35bbbffff5fffd7ffaafffffa0dbffff553dfffff036014007e0096555000000002e0fffffffffffffeeeaef5fbed7fedfaffebffffffffe7ff3fffcfffffffffffffffffffffffffffffff5547fff40967ffeaa707fffe0
  | 1, 8 => 0xf73f3eeeb3b8bccfceffb3cfe9f27f81fe07f92080855e116d847ffffa3fffff6f3ffffffa3fffffb7ebffafffffffff1ff8fffe3ffb43c3aaa0280300e80d4300900127f81dc0671008895de9079a43c8444b0304ce0b0302b86893187f1999666599c56664772d1e6b4f
  | 1, 9 => 0x444530304c7130330185c02121c6665990665059991dcb479a43fffefbffffdffbbbabb97afb5fff1999444011016664772d044800daaa80f0e800c0f0c50601b18c00000000000000222a2140825003ccfcbbb2cee2b3373bfe8f3fa7a1a1a2a2dabfc7601710e5e23df
  | 1, 10 => 0x25557f0f17ff3f0f3af9fe4e73ff77759f9f671d9f99fcf47fbdbdbf5ffd7ffffffebcebe7fdb9fff1999666599c56664772d1e6b4fbcfcfbbb4ec7733ff1de7c3b96086264889667159801d434788d3fffffeaa80a90ffffffffd26e0792aabf878bff9f879d7cff2739f
  | 1, 11 => 0xdaaa8ff5e812cff5d54e0ffffc0422258182670581815c34498c3fbccff33fccfbfbba3b97cf35f7ef7769f9f663e9f9fa8f2ed9cf0fffffaaac2a4fffffffff49b8c097878aabfaff9fe07e439fe8fff9dddff3edffeff3efbf7ff3deffdfff7fefffff776577af5f6bff
  | 1, 12 => 0xffbbaeeeb338afffdfefa7dfe9fce665f9f66755d9d1dcb579af3fffffffffffffffffffffffffff800002aa9ead8000000005b239ffffffeea33ac3eeeaef5f3cd21f6ffafffe7ffe7ebfffffffffe7c63330cc5331d0cc5c46930ca58000000000000008ae8a7020dc00
  | 1, 13 => 0xf3ff2ffcbff9acccaef5abed6bfffffffffffffffffffffffffffffffffffffffffbbabbd7efb5ffdbfebfd78bff9fafffffff6ff9fffffaffffffbeeeeaef5abed7ffb7ff9febffff9febffff9fffffffeeebab84ce0bfff7fbe9b7f87f9ff97fe5ffcd44410489490250
  | 1, 14 => 0x4bc3c555fd7fcff03f21cdb05e0df87eabffafffff47e43ffe8ffd200f001700db2a8000050001707fffff7759de5f77577af9e6b4fc22200c0a00080c084040181081ff775ffff675dddd1dcb57dafbf6fff3fd7ffff3b92bbd72fb5ffb689fe07e99f7f570570f9263ef
  | 1, 15 => 0xffffffffffffffaf3af9ff6e7ffce66f99f667d7d9d1dcbe79af3c9555fc3c5ffcfc3cebe7f939cf92aabf878bff9f879d7cff2739f0155700017ed30002ab1f00003fc6665918267059991dcb459ac3d2f0f1557f5ff3fc0fc873fd1fff5d9d6eefd9d77764772d5f6bef
  | 2, 0 => 0xb57d7faf17ff3f0ffafffe4ff3e482874140500601e01b06014003feeebfffecebbfff7fbebffff7f111066650084666422201e6b4083300c80130804448ee482cd21fffffffffffffffffebbefb77bc24ff0ffc0ff24d557fffafffe8ffffffd5501521ffffffffa4dc00
  | 2, 1 => 0xb53d3eae13b83c0fcaffb24fe1e00000aabfab78aabbedd1ffffffbccff33fccfbfbba3b97cf35f7fffffffffffffffffaefbfffff0fbbbacfcfb38ecfccfe7a3fdedf86661989667119891dcb079ad3fffffffffffffeaa88245e4817836abf807ebfffd551558f8002ff
  | 2, 2 => 0x555df6e86dfa1fffd79ffffaff9ffffedf9fffffe4ff03fc0ff241557fffa3ffe8f928a9f0709dc1e07857cd92730ffffffaaa02a43ffffffff49b801fffffffffffffddd5debf7daffffaaa3fffa04b3fff55383ffff000000000000002aaefb7436fd0f
  | 2, 3 => 0xa3302cc83308244c8ee4a3cd21e97878aabfaff9fe07e439fe8ffc044030004c2010102b82093087a5ebfaaafffffff81fd8fffa3ff01414000156d00002a21c00003fffffffffffffffffffffffffffc90003c3c00483c3c41203939c07ff5e7fffebfe7ffffb7e7fffff
  | 2, 4 => 0x1cccd3334cc75333711a5c32961fd551fffd0259fffaa9c1b77b812f0f1557f5ff3fd7fdbf3fffff80000000000002a80f90436a10f140c122200801003401a1002801ffffffffffffff547563fec8fff8cccb332cce2b3323b968f35a7fb9d9777599c5667e777d1e7f4f
  | 2, 5 => 0x4448e6482cd21ffd551fffd0259fffaa9c1ffff83fffffbbacef2ffffffffdf7fa7fffffffffffffffffaefbfffff083300cc0330804448ee483cd21fc6665999667159991dcb479ad3e4ff03fc0ff241557d7783ffe887fffffffffffffd79d7cffb73ff
  | 2, 6 => 0xfffffffffffffaaa209179205e1b55501e1d00181e00a000360180000000000000111239920b3487c99e077019c40222e77f41e7d0f10cc03300cc10111711a0c32821c6665999667159901d434788d3c9555fc3c5ffcfc3cebe7f939cff1999666599c56eeeff7d3eff4f
  | 2, 7 => 0xfffffffffffffeeeaef5fbed7fe97870aabfaf79fe07e431fe8fffbcceb33fccebbbba3b968f35f792aabf878bff9f879d7cff2739f08c0c1114c47433031004c30161fffffffffffff776e336fa65bc00000000000000000000000000000000000000002aa8fb4436f10f
  | 2, 8 => 0xc00d00340065333510a5412941fffff55405487ddd5debe1120039dddff3edffefb3abbd7ef35ef8e666999a663a999b88d2e194b01cccd3320cc51333711a5c3282000000aabfab78000144116c8fff6ffa3fd7ff6f3fd7fffa3fffff802228000262880010082800010
  | 2, 9 => 0xb43c3aaa0280300fc0de300b800d807801f806d955400028000b800111400013144445c469504a0875d9d66e7d9c767e47f2d1feb6f902800a000000000c006000180127f01fe07e920aabffdd1fff47c9444b8384ce0bc3c6ba6993987eddd46787d84627a67f341fed6f
  | 2, 10 => 0xeff7ffdffffffaaa209179205e04a22f81e267c7c1c15c3e498e3c000000000000110038820b1087b601f807e01b7d550000b8002e000000555fd5bc00000000b647e04aaafe1e2ffe7e1c75e3fc98e7fffffeaa80a90ffffffffd26e007fffffd50bf69fffffffff6fd1f
  | 2, 11 => 0x90fc0bb00ec10115f1de0c3b821fd551ffffab79fffaa9c1fffffc00001557a04b000000002d91f073999767599c57e7cf76d3e7b4ffffffffffffffeeeaef5fbed7ffc6665999667159991dcb479ad3feeeeb3f3ece3b3b23b968fb5b7ff5547fff40967ffeaa707fffe0
  | 2, 12 => 0xfffffaaa02a43ffff5df749b80167fa5ff87ff2581855e356d8c7d0f0c1552f5e63300b8862f91afb7ebffafffffffff9ffcffff3ff25557f0fd7ffff0f3af9fe4e7fe9607888be27d9dc01c438788fbc9555fc3c5ffcfc3cebe7f0294871bb97e65bfcd666577ad5e6b5f
  | 2, 13 => 0xb7fc0fff3fdb0f5ffffe8ffff3ffd551fffd0259fffaa9c1ffff824ff03fc0ff241557fffa3ffe8fffff47ffffede7fffaef07ffff0000000000000000000000000000422258182670581815c34498c3d2e0e1557e4eb3b8038862f91f7dbfebffd1ff69fafffffffffd1f
  | 2, 14 => 0xe3373cccb3b8bccc8ef5b3cd69ffd551fffd0259fffaa9c1ffff8000001557f56f000000002d91ffc9fe07f81fe482aaffff47ffd1f93e80ff03d490555ff6e8fffa3e4aaafe1e2ffe76166132f804a41bf0f3d7ff5ff3ffcfda73ff9fffffffffff55b7ffffffffffffe0
  | 2, 15 => 0xdbfe8ff0ffc9c5f5fffe8fffaff255001e0500000a18a0c0363003fffffbbacef2ffffffffdf7fa7ffffffffffffff77577afdf6bfffeaa8eeea0108fffd54e07dfe80000000000000020220100804001bc0fd13fc4fbfba83887cf11f7ff5547fff40967ffeaa707fffe0
  | 3, 0 => 0x83740fc037c90444aef48bcd23fb7fd1febffb79febfffd1ffffffcffcbbb2cee2b332bbd68f35a7d0989646099c16064572d126b0ffffffffffffffbab30997d225e16ffafffe7ffe7ebfffffffffe7c000000000000014314180246007bffbd5501521feffffffa4dc00
  | 3, 1 => 0xebf3edddff7feaa8208169205e097878aabfaff9fe07e439fe8ffe4ff03fc0ff240445c66834ca087fffffffffffff77577afdf6bff1cccd3334cc7532330185c22161ee7e7ddd6771799f9dff679fd3ffaaa3fffa04b3fff55383ffff06d55407874006078628300d8c60
  | 3, 2 => 0x155700017ed30002ab1f00003e00000000000000000000048843fffaa3ffff56f3ffffdba3ffffffdddd676599c567e67f3d1eef4f25557f0f17ff3f0f3af9fe4e73f27faffe07fda6aabffffffff47c055000005f240000aac200000fffddfe7ffd9f7f7f67f3f9fefef
  | 3, 3 => 0xb73c3eea3388344fcefeb3cfa1e42225818267058991dcb459ac3c0050c0000a00c0000240c0000025e1e222589e47701710e1e234fe3337cccb33cbccc8ee5f3cd69e3111006090008262a2140865082d0f02aa80a00003f0378002e005a1e1d5501401807e06f1805c00
  | 3, 4 => 0x93fc0ff03fc90555fffe8fffa3e97878aabfaff9f4074439ec8fffffffebebaa93ffffffffd6ee306d5540500000007862830048c00fffffffffffffefeeff7fbfdfffb7d79febfaff9febfedf9ffffffffffffffaadbfffffffff6ef703e67f99fe67bfdddb88dbe196f0
  | 3, 5 => 0xfeaa8fffe812cfffdf6e8ffffde0000000000000aabaa9c0dbf4036faf3fd7f5ff3fd7fdbf3ffffffffffffffffffffd1fd8fffa3ff93b80ee033080555dfee87dfa1f97e79babfeff9dc95dcb97daffffeeebfffecebbfff7fbebffff7b7ebffafffffffd79d7cffb73ff
  | 3, 6 => 0xfffffffffffffeeeaef5fbed7fe97878aabfaff9fe1fe4f9febffffaaa3fffa04b3fff55383ffff073999e67599c5e674772d9e6b4f6c03f00fc036ffffdf6ff6dffdfffffffffd56dffffebbefffff83ffffffffffffeaa88245e4817875f9f6eeffbff7fe5ff2f7febff
  | 3, 7 => 0xdaaa8ff5e812cff5d54e0ffffc1fffffff47fda7ddd5debf7da47c9555fc3c5ffcfd7ffffffb7fcfffffffd78bff9f77577afd66b9f4bc3c555fd7fcff03f21cff47fe97878aabfaff9fe07e439fe8ffd2e0e1153e4e333c03c860fd1b7edfff8787ff6f87877dbf8d8c7f
  | 3, 8 => 0xe3332dddff7beccc8ee5abed7fe000008896231000000000688d3ed0f0eaa80a00c0280240c00000000002aafeade000000005b23ff61132c0c9338ac8c0ae1a24c69f27d01fe07a920aabfedd1fff47fffffffffffffeaa88245e48178122a3d8583639987986c3e05090
  | 3, 9 => 0xfffe8fffffdbcffffffe8ffffffffffff5e2ffe7ffffffffdbfe7c9115cc3c13dcec2cc065f009483601f807e01b7d550000b8002e0ffffffffffffffffffffffffffe9005000180018140000000001824ff03fc0ff241557fffa3ffe8ff1bbbe665bfede66577af9e6b5f
  | 3, 10 => 0x555fd5bc000000009205e0dfaffebffffffffe7ff3fffcffffffffffffffffbbabbd7efb5ff8022018002608080980c0601010fffffffffffffeefeefffbeffffff751dd466101fffbfdd0fbf43c9555fc3c5ffcfc3cebe7f939cf8000000000000088a8850209400
  | 3, 11 => 0xe3736dcdb77faeccaee5ebcd7bf6ffafffe7ffe7ebfffffffffe7fffffffffffffeaa88245e481783601f807e01b7d550000b8002e0ffffffffffffffefbefdffef7ffee7e7ddd6771799d1deb679ad3c0005c0000090c0000005c000007ffffffffffffd551048bdb23ff
  | 3, 12 => 0x4451114cc750002010582016127f81fe07f920aabfffd1fff47f8cccb332cce2b3733f9e8f77a7a40142aafeade050000005b23ff25557f0f17ff3f0f3af9fe4e73f27f81fe07f920aabfffd1fff47c00000000000015577dba1b7e87a5e1e000001207701710e040000
  | 3, 13 => 0xfffffffffffffaaa209179205e1fffffffffffff776e336fa65bc36aaa03c3a00303c3141806c6307ff5e7fffebfe7ffffb7e7fffffb7fd7fff3fff3f0f3af9ff6e73ffffffffffffffddc5de3f7d8fffffffeaa80a90ffffffffd26e007fddd777599c57774772d1e6b4f
  | 3, 14 => 0x83312cc0332824448ee5a3cd21e1989a626998ea6666230b8642c3ffffffffeefbfbbabbd7efb5f7ffdfdf7f7ddc7e7fe7ffd9fff6ffffffffffffffaaa209179205e1fffffffffffff5544122f240bc073334c8c131c4ccdc469704a4879dd9776599c56eeeff7d3eff4f
  | 3, 15 => 0xc00d0034006522200005000141ff571ffff2759dd41c4317c8fbfffffffffffffeaab825de487787ffffffffffffffffffffffffff01557555fffff0002ab1fb647ff06601980661008891dc9079a43fccecb3b2cce2b3333b9e8f37a780aab8000bf698001558f80001f
  | 4, 0 => 0xfffffffffffffffff5df7dbbde1c4441999402119991cc9079ad3fffffffffffffebeb965de6c7786d5540787400605000000090060004041010447030030004c00120c0064019006151100002400090000000000000004454428104a003601f807e01b7ddda885ba096e0
  | 4, 1 => 0xf3bb2ffcbb38addddfefafffe9e4800141400001e1e209008140029dd5ff3cdffcfd3efbf7ff3dcf92aabfafffffff879d7cffb73ffe3777cccb7fdbcccaef5f3cd6bfd7e7d99966795ff97fcbcfbad3ffeea3fffec6b3fff7fba3ffff7800000000aa480000000000001f
  | 4, 2 => 0x43434545b57f8fc03e21cfc47bfceeef51405487f9f7dfbe916001b00fc0280090eaa80005c00000000002828aad80000000052239f4bc3c555fd7fcff035014ff47e04a829e1e2afe1e1e74d39c9ce7d2f0f1112c4f23fc0fc871f51a7ffffff7759de5d551048b880240
  | 4, 3 => 0x1112000132820000aa1a00001fffffffffffffff5e75f3fa54bc39dddff3edffeff3efbf7ff3deffffffffffffffffffffffffffff0155700002a430002ab1f000001fd551fffd0259f5e20901edcf839dddfb3acef2ff3efbf7df3da793eabfaf9fff9faf9ffcffff39f
  | 4, 4 => 0xfffffeae13bc3ffffffff6dfe1f6ffafffe7ffe74144122f240a43ffffffffffffffffffffffffffb7ebffaffffffffd1fd8fffa3ff01540a00028005053af8840a00000000000000000001441000003fffffffbedffeffffffffff7fef80000000000002828d34432710f
  | 4, 5 => 0xb43c3aaa0280300fc0de300b801fffff55405487fffffffe9370009000c0280000c0280000c000000e666999a663a91110082c100b0e3f32ddcbf79addcbfe5affd6bed7a7dabbfeffdff87fc3dff8ffedff0ffe8ff24d57ffffafffe8f80000088a621a000000004100b0
  | 4, 6 => 0xfffffffffffffffffffffffffffffffffffd56dfffffffffb77b83fffffebc5ffcfffffffffb7fcff1b9b6e6dbbfd7e65f72f7e6bdf6e828f5fe812cfff15480ffe7c00000000000000aabbedd0937003ffffffe8aa90fffffffffffe807fffffd78bff9fd79d7cff2739f
  | 4, 7 => 0x67577f4fb7ffbfcf3ef9ffce7bfe5541ff950211bbbaa9c1fffd024ff03fc0ff241557fffa36ee087fffffd78bff9ffffffffe4de90fffffaaa02a43ffffffff6dfa1fffff5ffffff7dfffffff5fffffe4aa03fc0a00000000000248000000000287400600000000090060
  | 4, 8 => 0xfeaa8ffa28000fffd54e0fffa004aaafe1e2ffe7e1e61b2fc9ce4005553c145ffc3c14ebe73939cfc81e055001400002e06f0005c00f7ff7fffbfffbfdffffffffffbe00001e0000000a0a20901c9c40000000000000000170138002e0037e1e7affebfe7ff9fb4e7ff3ff
  | 4, 9 => 0x21552f0c17f92d0d3af9ae4e63fff775ffff675dfffbfdf5ffffbc0f001540f52400008000248008731107e7d00947e7ca2607e7bc0ffffffff3fff3ffffffffffff3ffd551fffd0259ff42a001fe8f83fffffba8ceb0ffffffffdf7e87edffe7faffffe7faffffe7fffff
  | 4, 10 => 0xfffffffa3fed3aaa20917920020daaffe1fafffff5e75f3fc9cffffffffffffffffffffffff6ef787fffffffffffffffffffffffffffffffffffffffffffffffffffff2550154000000aabaa9c0937003bfdfff7ffffffffefff7fffdffc9fea7fa9fff87aaffffe7fff9f
  | 4, 11 => 0x93fc0ff03fc905053af88f6e23fffd79fffd06d9ffffedf9ffff82cff4bff0ffe4b577fffebfff8fc1ba07e01be482a2df7e47e791ffffffffffffffffffffffffffffa7fe1fe97ff31babffff1fffd7fffffffffeefbfffffffffffff7ff5547d7800907ffeaa7076ff80
  | 4, 12 => 0xdbffcaa002a40ff5ffffc49b801fffffddd67797fffffffeb379012f0f1557a0db3fc0fc873fd1f07ffffffd1ff69ffffffffeddc10fffffffffffffffffffffffffffff77555404405fffbfdf4937003fafaffffaa4bffff5778fffff025c1c2aafc9d67f80f90c7fa3ef
  | 4, 13 => 0xfffffffa3fed3fffffffffffa3fff775fffd465dfffbfdf5ffff83af8f3777f5ff3ff2fd973ff5ffffffffffffffffff9ffcffff3ffffffffffffffffffffffffffffe4aa81e1e2fb61e1e75f11c9ce7e4ff03b80ce201557fffa1f7e87ffffffffffffffd7986cbfb73f0
  | 4, 14 => 0xfffffffffffffeeeaef5f9a95e1ffffffffffffff5e75f3fedcffedff03ffcff6c3d7ffffa3fffcff9ff97fe5ffcd6eeffffd7fff5ffffffffffffffffffffffffffffffffffffffffffffffffffffffedff5fffcfffcfc3cebe7fdb9cffff5e7fffebfe7ffffb7e7fffff
  | 4, 15 => 0x4bc3c00000240aa02001400000002800a002a920a0074411c8847fffffffffffffffffffffffffff8e444199a4012199a88506194a0fffe8ffa3fc90ffffffe8fffa3fe7fe5ff07fd25bbbffff5fff47ffaaa2aa800002aa800000000007ffffd550bf69ffffffffa4dc1f
  | 5, 0 => 0x25557a0a02a43a0a2091700000002828a0a2afe140040029000a43f0ffeabf0adbeabf037dc02f70000002aafeade000000005b23fffffffffffffffaaa2ab1f9205fffffffffffffffffffffffffffc00505000000903c00e88710000075f9f6eeffbff7fc1fd0f7fa3ff
  | 5, 1 => 0x1ffffff5e2ffe75544122f000a400f503d40ff241554ffe23ff88fc9fe07f8154002aaffff47ffd00
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 107 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 107 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 651 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 651 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 651 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 651 then wireAt i else 0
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
  | 7 => 130
  | 8 => 64
  | _ => 0
def CH : Nat → Nat → Nat
  | 7, 0 => 0x56d2ddef548979ee510572814dcababa4c76b6584a4638e349632c64449cab7f447f0811421dfd19414c2a243d0d0d823caadeff3c7aba583b7ba0d23a13611739b588833976f41c3926d0fb36fff84635179ab53347b6d532f7a6263202a67731e429142e51cea52dc2b55f2d2626e52bb7946e2a52b62929a144a82795f4ba278a8ea827531fb92398168022ad9193228d49a220e5525020cdd001202c095d1c70dd7c1838238b182774591677a1761634d816137c4e38130cb9c812f79db512344f220f3ad1d20f352e630db22c3a0cbe7aec0b9cd77b0a8dbed6080d9ecc07c4f17b074f5184060a6a3f04f27c6e04bc78390469870f00fe0bba00ddacaa
  | 7, 1 => 0xe270f368e13c4d92e0f3cd27df752a01debad3e1db8df0b5db89aee9db640746dac79d07d40fa247d3a96ad8c5f7f547c412c2babf9eb5febd0f724ab9c33f71b7a087e6b14e9730b076beafaffadb47af2c57a6af18598aa890d603a5d11986a11191f4a0a1e15a9d693aad99e8769b97acbdb19114064c8eec82708e2cdb3d8b7973b789a81592896c9c9e893e6377879cb8be878099b385d32e13846045eb81f9df87800163fe7ef40c837ddf8e827d6d98b0758fe13d722f1a6070c409cc6f63ad416da7353367fe6ecb67bc2ba964b2fce363e0daa3617e618d60fd27c85e7a48b85e5e75555e542e935d2738d75c35b7855ac5551e58ff5b21588dd5fc
  | 7, 2 => 0xfcef2995f477ebd1
  | 8, 0 => 0xf4d53b27ea6b2033ea52f08fdef13f23dccf8335d98aad38cf539ec1c57106b6bf203be4b8c5c946b1c03c6daec60e88ad2b887fa58c226496d0746a92e93b1e9222e7708cbc55858bbd1c568a5c00317df89e587b9511f5762e800a75835276748f851c701cc08b6ffad12e687be4eb6673a3f364fe0ced628e8b8f5d931383586cdc5d55eec6f453064a7250a5f51e4999d4f84518904744bce07c40c7e7073ef803273ad1ad2e375cae6735758c3a353ad8eb31cd2cc22dbc729b2d86929829d9da5e298a64c9281f543524ebbc021aea0a4d166637bb15d593211583786213753dcd134c04e30e0eabe20dd52f7609cffd82053879fc00e490f200e34df1
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 7, 0 => 0x0
  | 7, 1 => 0x0
  | 7, 2 => 0x0
  | 7, 3 => 0x0
  | 7, 4 => 0x0
  | 8, 0 => 0x0
  | 8, 1 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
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
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 17 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 17 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_240 : ∀ i, 240 ≤ i → i < 241 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 240 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 241 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 z6_240))))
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
private theorem z7_992 : ∀ i, 992 ≤ i → i < 993 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 992 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 993 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split (range_split z7_112 z7_128) (range_split z7_144 z7_160)) (range_split (range_split z7_176 z7_192) (range_split z7_208 z7_224)))) (range_split (range_split (range_split (range_split z7_240 z7_256) (range_split z7_272 z7_288)) (range_split (range_split z7_304 z7_320) (range_split z7_336 z7_352))) (range_split (range_split (range_split z7_368 z7_384) (range_split z7_400 z7_416)) (range_split (range_split z7_432 z7_448) (range_split z7_464 z7_480))))) (range_split (range_split (range_split (range_split (range_split z7_496 z7_512) (range_split z7_528 z7_544)) (range_split (range_split z7_560 z7_576) (range_split z7_592 z7_608))) (range_split (range_split (range_split z7_624 z7_640) (range_split z7_656 z7_672)) (range_split (range_split z7_688 z7_704) (range_split z7_720 z7_736)))) (range_split (range_split (range_split (range_split z7_752 z7_768) (range_split z7_784 z7_800)) (range_split (range_split z7_816 z7_832) (range_split z7_848 z7_864))) (range_split (range_split (range_split z7_880 z7_896) (range_split z7_912 z7_928)) (range_split (range_split z7_944 z7_960) (range_split z7_976 z7_992))))))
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
private theorem z8_704 : ∀ i, 704 ≤ i → i < 717 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 13 704 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 717 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 (range_split z8_96 z8_112)) (range_split z8_128 (range_split z8_144 z8_160)))) (range_split (range_split (range_split z8_176 z8_192) (range_split z8_208 (range_split z8_224 z8_240))) (range_split (range_split z8_256 (range_split z8_272 z8_288)) (range_split z8_304 (range_split z8_320 z8_336))))) (range_split (range_split (range_split (range_split z8_352 z8_368) (range_split z8_384 (range_split z8_400 z8_416))) (range_split (range_split z8_432 (range_split z8_448 z8_464)) (range_split z8_480 (range_split z8_496 z8_512)))) (range_split (range_split (range_split z8_528 (range_split z8_544 z8_560)) (range_split z8_576 (range_split z8_592 z8_608))) (range_split (range_split z8_624 (range_split z8_640 z8_656)) (range_split z8_672 (range_split z8_688 z8_704))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 40 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 8 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 40 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340265751582176073270121705455745007616 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [4, 9]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [5, 11]⟩, ⟨.and, [6, 12]⟩, ⟨.and, [0, 11]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [1, 15]⟩, ⟨.or, [10, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_100951__k11_aux

theorem PEqualNP.Outside.V_meta_100951__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340265751582176073270121705455745007616 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340265751582176073270121705455745007616 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_100951__k11_aux.upper, PEqualNP.Outside.V_meta_100951__k11_aux.lower⟩
