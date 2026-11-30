import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_96285__k11_aux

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

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0x557f557f777f777f557f557f777f777f557f557f777f777f557f557f777f777f
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x1f1f7f7f3f3f7f7f1f1f7f7f3f3f7f7f1f1f7f7f3f3f7f7f1f1f7f7f3f3f7f7f
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0x11ff55ff33ff77ff11ff55ff33ff77ff11ff55ff33ff77ff11ff55ff33ff77ff
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_79 : Nat := 0xffff000000000000ffff
def goal_79 : Nat := 0x575f575f575f575f777f777f777f777f575f575f575f575f777f777f777f777f
def roots_79 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

def dom_87 : Nat := 0xff00ff0000000000ff00ff
def goal_87 : Nat := 0x1f1f5f5f1f1f5f5f3f3f7f7f3f3f7f7f1f1f5f5f1f1f5f5f3f3f7f7f3f3f7f7f
def roots_87 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x111f557f333f777f111f557f333f777f111f557f333f777f111f557f333f777f
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0x131f575f131f575f333f777f333f777f131f575f131f575f333f777f333f777f
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0x555f555f575f575f557f557f777f777f555f555f575f575f557f557f777f777f
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0x1f1f5f5f1f1f5f5f1f1f7f7f3f3f7f7f1f1f5f5f1f1f5f5f1f1f7f7f3f3f7f7f
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0x555f555f5f5f5f5f555f55ffffffffff555f555f5f5f5f5f555f55ffffffffff
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0x111f555f131f575f111f557f333f777f111f555f131f575f111f557f333f777f
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_47
def pairsG : List (Nat × Nat) := [(7, 3), (11, 3), (7, 5), (7, 6), (11, 9), (41, 9), (11, 10), (15, 13), (45, 13), (15, 14), (41, 33), (39, 35), (43, 35), (39, 37), (45, 37), (39, 38), (41, 40), (43, 42), (45, 44), (47, 46)]
def r1sG : List Nat := [7, 11, 7, 7, 11, 41, 11, 15, 45, 15, 41, 39, 43, 39, 45, 39, 41, 43, 45, 47]
def r2sG : List Nat := [3, 3, 5, 6, 9, 9, 10, 13, 13, 14, 33, 35, 35, 37, 37, 38, 40, 42, 44, 46]
def mpG : Nat := 0xfffff
def pool6G : List Nat := [51879698694915]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff00000000ff000000ff00f0f00000f0f0cccc0000ccccaaaa0000aaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffd20f57f2ceb8dabadffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffc00f03f0ce38ca9a4b07db7
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 20 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 20 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_47 == dom_47) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 6 := by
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

theorem low_47 : Lower dom_47 roots_47 goal_47 6 := S_47.noCircuit

namespace S_55
def pairsG : List (Nat × Nat) := [(7, 3), (7, 5), (7, 6), (22, 6), (22, 18), (23, 19), (22, 20), (23, 21), (53, 21), (39, 35), (39, 37), (53, 37), (39, 38), (54, 38), (53, 49), (54, 50), (55, 51), (53, 52), (54, 52)]
def r1sG : List Nat := [7, 7, 7, 22, 22, 23, 22, 23, 53, 39, 39, 53, 39, 54, 53, 54, 55, 53, 54]
def r2sG : List Nat := [3, 5, 6, 6, 18, 19, 20, 21, 21, 35, 37, 37, 38, 38, 49, 50, 51, 52, 52]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [60710285673219]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 4 => 5
  | 5 => 10
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf058dc5b9d1aa66e5964186e49e726cb0f7eddd5
  | 5, 0 => 0xaaf62263a5e2e6eb54055a6827b801ee236d2b7b2352f7d6199d117211927a6110d1578a0eb976a6
  | 6, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f000c000c0cc00cc00cc00ccff000000ff0000f000f000000000ff00ff00000000f0000000f00000c000c000c000c0aa00aa00aa00aa
  | 0, 1 => 0xff00ff0f000f000f000f0000ff000000ff33003300330033aa00aa00000000a000a000a000a0ff000000cc0000f000f000f000f0
  | 0, 2 => 0xff00ff00cc00cc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x188ca44a0c0429cc04290204188204
  | 5, 0, 0 => 0x2054180a32a0c052a08602950603d465301ca34180d51a046028ca80314a83016a32a0205
  | 6, 0, 0 => 0x32a0c05
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffff6dbfff4fc7ff00ffe01fa7e2db7fb5fa7
  | 0, 1 => 0x1fe000000b03a49006be00d7e9ff4fc7ffff
  | 0, 2 => 0x7ffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc78186c8f7e0f863c00ffc0180700180614fa3
  | 0, 1 => 0x3fe708c41f07e4dc229c000360be01863dce
  | 0, 2 => 0x7fe3d
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 19 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 19 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 17 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 17 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 17 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 17 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_55 == dom_55) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 10 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 0 = true)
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
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_55 goal_55 := by
    have h0 : isConstB dom_55 goal_55 = false := by decide +kernel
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

end S_55

theorem low_55 : Lower dom_55 roots_55 goal_55 7 := S_55.noCircuit

def isoMv_59 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_59 : Lower dom_59 roots_59 goal_59 6 :=
  lower_iso isoMv_59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47

def isoMv_79 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_79 : Lower dom_79 roots_79 goal_79 6 :=
  lower_iso isoMv_79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47

def isoMv_87 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_87 : Lower dom_87 roots_87 goal_87 6 :=
  lower_iso isoMv_87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47

namespace S_63
def pairsG : List (Nat × Nat) := [(7, 3), (11, 3), (7, 5), (7, 6), (22, 6), (11, 9), (41, 9), (11, 10), (26, 10), (15, 13), (45, 13), (15, 14), (30, 14), (22, 18), (26, 18), (23, 19), (27, 19), (22, 20), (23, 21), (53, 21), (26, 24), (27, 25), (57, 25), (30, 28), (31, 29), (61, 29), (41, 33), (39, 35), (43, 35), (39, 37), (45, 37), (53, 37), (39, 38), (54, 38), (41, 40), (43, 42), (58, 42), (45, 44), (47, 46), (62, 46), (53, 49), (57, 49), (54, 50), (58, 50), (55, 51), (59, 51), (53, 52), (54, 52), (57, 56), (58, 56), (61, 60), (62, 60)]
def r1sG : List Nat := [7, 11, 7, 7, 22, 11, 41, 11, 26, 15, 45, 15, 30, 22, 26, 23, 27, 22, 23, 53, 26, 27, 57, 30, 31, 61, 41, 39, 43, 39, 45, 53, 39, 54, 41, 43, 58, 45, 47, 62, 53, 57, 54, 58, 55, 59, 53, 54, 57, 58, 61, 62]
def r2sG : List Nat := [3, 3, 5, 6, 6, 9, 9, 10, 10, 13, 13, 14, 14, 18, 18, 19, 19, 20, 21, 21, 24, 25, 25, 28, 29, 29, 33, 35, 35, 37, 37, 37, 38, 38, 40, 42, 42, 44, 46, 46, 49, 49, 50, 50, 51, 51, 52, 52, 56, 56, 60, 60]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [34218524738307]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 1
  | 5 => 10
  | 6 => 44
  | 7 => 23
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x1d86563c
  | 5, 0 => 0xf20e1bcbe00e4f8bd5e02e399d9e253d986541a07a6f678b6e88dbee4ab887612dc7d5cc26b91d21
  | 6, 0 => 0xfdf4a2a0f54e52efecdb2a90e6527f1ce3963e6de00e4f8bd8fc9c9fd4ed6f8dd37f8013ca2c216cc9ac6cdec2d474bfbb25780fb34b2de9abd3209da8fc361192b57990902d5b0c8e6a85208c0b847c8a7a9a9d84fccbd182843189711184516ee525036a498d116014a9d05e199a5c58bcfd2351f4736e4ae5bac343e02b984323f83b3c153f903bcc4b8e38d4e1af34bd92e321f40ce01ae554351658ec56163ab96d0ed48efb0eccb74006e4120e
  | 7, 0 => 0xf92dd199f56a71faee12c54de5f2c308d43a869fc02871debc1d1430ba47a138b749d50ab03b1c5fa0e187958f8b65ae62a89ff75d017f514e31041e46d95771448b58423ef2c9303e51fe3b358f846f242a74e0196926bf043aed2d
  | 8, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3333333333333333ccccccccccccccccaaaaaaaa888888880000ffff0000ffffffff8888ffff8888ff00ff00ff00ff00f0f0f0f0f0f0f0f0eeeeeeeecccccccc
  | 0, 1 => 0xf0f0f0f0c0c0c0c05555555577777777cccc8888cccc88888888888888888888aaaaaaaa00000000ffff0000cccc00000f0f0f0f0f0f0f0fffff0000ffff0000
  | 0, 2 => 0xffffffffeeeeeeee00000000ffffffffccccccccffffffff55555555ffffffff00000000eeeeeeeeeeeeeeeeffffffff88888888aaaaaaaaaaaaaaaa
  | 0, 3 => 0xcccccccc00000000fafafafa00000000ffffaaaa00000000555555555555555555555555ffffffff0000000033333333ccccccccffffffff3333333300000000
  | 0, 4 => 0xfffffffff0f0f0f0fffff0f0fffff0f0ffffffffffff0000fafafafafafafafaffffccccffffccccffffffffaaaaaaaaffffaaaaffffaaaa00000000aaaaaaaa
  | 0, 5 => 0xfcfcfcfcfcfcfcfc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc20404
  | 5, 0, 0 => 0x2023c615480811855202046394808134b5202040314308118b5282046154808614952020451d420461445
  | 6, 0, 0 => 0x20219025765480814076542046404620204019062020502c760811902c462020501d764c8081185608119011764c80901c964c21902446202056190654808f190650808119064c808148c64480811906
  | 6, 0, 1 => 0x202046405620204642062020501d864c8086709654a08119065480817d0620278119064c8081707674808119064c2046704620204641b620204641a6548086409620205919062021902c962020464186
  | 6, 0, 2 => 0x4c20501c462020462cc64c8081350688808118b650808119c6008081185554808119c684808118b654808118562020462dc64c308119062020467176
  | 7, 0, 0 => 0x4c808148641c04c8081407601308119011932020467d074c80a404641d3202046407755320204641d320204640b74c80811905dd320204640c74e320204641c04c808119c689320204641d384808119074c808119071c05480811906
  | 7, 0, 1 => 0x13202a0119070080811902d8020204641769d320204641c04c808640964e620204641e54c80811907
  | 8, 0, 0 => 0x4c80811906
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x54324c6480440abcdb39b7fbbf5736dff6d8eef0006d7c000eeffffdbbbfffbbff2afc57f15fe2cd5e3eb8ebe1dfffffffffffff
  | 0, 1 => 0xcd5e3eb8ebe1da8c9200927110abcdb39b7fbbf0304939258aaf5736dfe480440fff9283fff11032a1c147141e2fff9283fff110
  | 0, 2 => 0x1b7fbbfffffffe480440fffffffffffffffffffeda7550ffffffe480440ffffffffffffffffffff6d8eef5736dff6d8eef
  | 0, 3 => 0xabcdb38000000df7effe480440ffffffe480440a8c9200927110a8c9201b7fbbf0000000000000abcdb39b7fbbf54324c6480440
  | 0, 4 => 0xfffffffcebe5dffff3ebffff1dffffffffff550df7efffefbefffffdbbbfffbbffffffff6d8eeffffffffffffff0000001258aaf
  | 0, 5 => 0xefdfbfbbfffbf
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc324e7fe066403cdb1801f99b03300fc018003000fffc001ffffff001bffe003f00fc03f01fe0cc0e3e38e1e1c03fdbfc01f99b
  | 0, 1 => 0xcc0e3e0001818fccff03fe7ffc03c001801e003030001801800303300fc000000fff000001e00033f1c1c71e1e3fff0003ffe000
  | 0, 2 => 0x3ffffff03fdbfc000000ffffffc01f99bffffffc927998ffffffc00000003fdbff6dffffffffffc01800303300ff6d8667
  | 0, 3 => 0x3cdb18000000cf3e3fc000000fff00fc000000fccff00927998fccff03ffffff0000003fe066403cdb1bfffffffc324e4000000
  | 0, 4 => 0xfffffff8e1e1cfffe3e3fffe1cfffffffffe000cf3e3ffef9e7ffffdb1bfff99bfffffff6d8667fff00ffffe66700000036d8667
  | 0, 5 => 0xcfcfbfb8fff9f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 41 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 41 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 41 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 41 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 5
  | 6 => 33
  | 7 => 23
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xd9fd38489741feee857c0bfc6c944aa35677f86b
  | 6, 0 => 0xf80adb2cebed4b1ae3bfbaaccf352890cad7f953c060a091bd15572dbb6e9c90b9653685acd99b96a9a8a99e9ad82e6b938081be90c0e8458c75019481f06d127b901b097a98c06579200ff0764d3db569904ec960c081b75d3edab75cb7917b55a8d8d043cfd02243a4ce573d7b1e3a3cc1177720c3fe2c2039fdd7178028050feca8e6
  | 7, 0 => 0xfe971ab2f9554771f61649e1eab44034c708d5a6c68acfd0c43bc065c0a94172b40748eeb158ad0fa42346309437159c8ff96af68302b3d677cbd18269904ec944efaef63d084ce73ba453601957081117a485a0167ebc1d0efe0b3a
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x52105200a020a40140414802808290053105200
  | 6, 0 => 0x200008400000000100002100000000020000000800828800000000100000004004144000080080000121000020a200000284000080080000000010002420000000004000000080000000000142000000000800030800000e1000000c2000000000000000010000e1000000000000000000000000080000001
  | 6, 1 => 0x2
  | 7, 0 => 0x400000010000000000000000000000000000000000000020000000000000000000000000000000000000020000000400000000000000000000000000000040000000800000000000000400000000000000100000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_55 roots_55 7 s ws hint
  | 1 => checkCutEntry dom_59 roots_59 6 s ws hint
  | 2 => checkCutEntry dom_47 roots_47 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 31 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 10 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 44 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 32 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 44 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 23 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 23 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 9 := by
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

theorem low_63 : Lower dom_63 roots_63 goal_63 9 := S_63.noCircuit

namespace S_95
def pairsG : List (Nat × Nat) := [(7, 3), (11, 3), (7, 5), (69, 5), (7, 6), (22, 6), (11, 9), (11, 10), (26, 10), (15, 13), (77, 13), (15, 14), (30, 14), (22, 18), (26, 18), (23, 19), (27, 19), (22, 20), (23, 21), (85, 21), (26, 24), (27, 25), (30, 28), (31, 29), (93, 29), (69, 65), (71, 67), (75, 67), (69, 68), (71, 70), (86, 70), (75, 73), (77, 73), (75, 74), (90, 74), (77, 76), (79, 78), (94, 78), (85, 81), (86, 82), (90, 82), (87, 83), (91, 83), (85, 84), (86, 84), (90, 88), (91, 89), (93, 89), (93, 92), (94, 92)]
def r1sG : List Nat := [7, 11, 7, 69, 7, 22, 11, 11, 26, 15, 77, 15, 30, 22, 26, 23, 27, 22, 23, 85, 26, 27, 30, 31, 93, 69, 71, 75, 69, 71, 86, 75, 77, 75, 90, 77, 79, 94, 85, 86, 90, 87, 91, 85, 86, 90, 91, 93, 93, 94]
def r2sG : List Nat := [3, 3, 5, 5, 6, 6, 9, 10, 10, 13, 13, 14, 14, 18, 18, 19, 19, 20, 21, 21, 24, 25, 28, 29, 29, 65, 67, 67, 68, 70, 70, 73, 73, 74, 74, 76, 78, 78, 81, 82, 82, 83, 83, 84, 84, 88, 89, 89, 92, 92]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [34218524738307]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 4 => 1
  | 5 => 3
  | 6 => 6
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd783a6ac
  | 5, 0 => 0x68afa5340954668807f04d35
  | 6, 0 => 0xfe90c564a78dd66b83d52acc2de53b5d2045feb6120d7f31
  | 7, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff0000000000ff00ff00f0f0f0f000000000f0f0f0f0cccc888800000000cccc8888ffffffff0000000000000000ffff000000000000ffff0000ccc0ccc000000000ccc0ccc0aaaaaaaa00000000aaaaaaaaf0f0f0f00000000000000000
  | 0, 1 => 0x3333333300000000333333330000000000000000ffffffffffffffff00000000cccccccc0f0f0f0f000000000f0f0f0faaaaaaaa0000000088888888ffffaaaa00000000ffffaaaacccccccc00000000ccccccccaaaaaaaa0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x3769b5a76985765145
  | 6, 0, 0 => 0x3761f463769106e376916376d9163791c46a769146
  | 7, 0, 0 => 0x3769146
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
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
  | 0, 0 => 0xf94fe27c57f0b9af977cebe3d9dedbb3dfefdfffffff080408fff9107ffc48277b6ecf7fbf77396efeb63b7f9af977080408
  | 0, 1 => 0x621244c201020000000f7fbf7ffffffffffffc6506883141c27396efeb63b7fffffffffffff9dedbb3dfefddce5bbf080408
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf80fe07c07f03183871ce1e3c01e003007800ffffffe000000fff0007ff80000036600019b0319063eb6193f183870000000
  | 0, 1 => 0xfe1264ff81930000001ffffffffffff807e6cce7c78e31e1c3319063806000fffc18fffe64f01ed9b007e6ccc6418e000000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xdc0183aa755dd7701e6d6962
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_87 roots_87 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_87 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_95 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_95 == dom_95) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_95 goalM u ys) : RunD dom_95 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_95 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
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

theorem low_111 : Lower dom_111 roots_111 goal_111 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffff000000000000ffff00000000, 9, 41)] (by decide +kernel) (by decide +kernel) low_79

theorem low_119 : Lower dom_119 roots_119 goal_119 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00ff00ff00ff0000000000000000, 5, 69)] (by decide +kernel) (by decide +kernel) low_55

namespace S_125
def pairsG : List (Nat × Nat) := [(69, 5), (41, 9), (45, 13), (77, 13), (53, 21), (85, 21), (57, 25), (61, 29), (93, 29), (41, 33), (45, 37), (53, 37), (101, 37), (41, 40), (45, 44), (53, 49), (57, 49), (53, 52), (57, 56), (61, 60), (69, 65), (69, 68), (77, 73), (105, 73), (77, 76), (85, 81), (85, 84), (93, 89), (121, 89), (93, 92), (101, 97), (105, 97), (101, 100), (105, 104), (109, 108), (117, 113), (121, 113), (117, 116), (121, 120), (125, 124)]
def r1sG : List Nat := [69, 41, 45, 77, 53, 85, 57, 61, 93, 41, 45, 53, 101, 41, 45, 53, 57, 53, 57, 61, 69, 69, 77, 105, 77, 85, 85, 93, 121, 93, 101, 105, 101, 105, 109, 117, 121, 117, 121, 125]
def r2sG : List Nat := [5, 9, 13, 13, 21, 21, 25, 29, 29, 33, 37, 37, 37, 40, 44, 49, 49, 52, 56, 60, 65, 68, 73, 73, 76, 81, 84, 89, 89, 92, 97, 97, 100, 104, 108, 113, 113, 116, 120, 124]
def mpG : Nat := 0xffffffffff
def pool6G : List Nat := [137977921864965]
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
  | 0, 0 => 0xffd08ffed6f83e0f89f0d6b9cd67cead6f7addbdfffffffffffffff01129
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffc00ffe00f83e0f81f0c639cc61cea5252a5dbd18dad19ffffffff00000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 40 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 40 (i % 8)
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

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]]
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

namespace S_127
def pairsG : List (Nat × Nat) := [(7, 3), (11, 3), (7, 5), (69, 5), (7, 6), (22, 6), (11, 9), (41, 9), (11, 10), (26, 10), (15, 13), (45, 13), (77, 13), (15, 14), (30, 14), (22, 18), (26, 18), (23, 19), (27, 19), (22, 20), (23, 21), (53, 21), (85, 21), (26, 24), (27, 25), (57, 25), (30, 28), (31, 29), (61, 29), (93, 29), (41, 33), (39, 35), (43, 35), (39, 37), (45, 37), (53, 37), (101, 37), (39, 38), (54, 38), (41, 40), (43, 42), (58, 42), (45, 44), (47, 46), (62, 46), (53, 49), (57, 49), (54, 50), (58, 50), (55, 51), (59, 51), (53, 52), (54, 52), (57, 56), (58, 56), (61, 60), (62, 60), (69, 65), (71, 67), (75, 67), (69, 68), (71, 70), (86, 70), (75, 73), (77, 73), (105, 73), (75, 74), (90, 74), (77, 76), (79, 78), (94, 78), (85, 81), (86, 82), (90, 82), (87, 83), (91, 83), (85, 84), (86, 84), (90, 88), (91, 89), (93, 89), (121, 89), (93, 92), (94, 92), (101, 97), (105, 97), (103, 99), (107, 99), (101, 100), (103, 102), (118, 102), (105, 104), (107, 106), (122, 106), (109, 108), (111, 110), (126, 110), (117, 113), (121, 113), (118, 114), (122, 114), (119, 115), (123, 115), (117, 116), (118, 116), (121, 120), (122, 120), (125, 124), (126, 124)]
def r1sG : List Nat := [7, 11, 7, 69, 7, 22, 11, 41, 11, 26, 15, 45, 77, 15, 30, 22, 26, 23, 27, 22, 23, 53, 85, 26, 27, 57, 30, 31, 61, 93, 41, 39, 43, 39, 45, 53, 101, 39, 54, 41, 43, 58, 45, 47, 62, 53, 57, 54, 58, 55, 59, 53, 54, 57, 58, 61, 62, 69, 71, 75, 69, 71, 86, 75, 77, 105, 75, 90, 77, 79, 94, 85, 86, 90, 87, 91, 85, 86, 90, 91, 93, 121, 93, 94, 101, 105, 103, 107, 101, 103, 118, 105, 107, 122, 109, 111, 126, 117, 121, 118, 122, 119, 123, 117, 118, 121, 122, 125, 126]
def r2sG : List Nat := [3, 3, 5, 5, 6, 6, 9, 9, 10, 10, 13, 13, 13, 14, 14, 18, 18, 19, 19, 20, 21, 21, 21, 24, 25, 25, 28, 29, 29, 29, 33, 35, 35, 37, 37, 37, 37, 38, 38, 40, 42, 42, 44, 46, 46, 49, 49, 50, 50, 51, 51, 52, 52, 56, 56, 60, 60, 65, 67, 67, 68, 70, 70, 73, 73, 73, 74, 74, 76, 78, 78, 81, 82, 82, 83, 83, 84, 84, 88, 89, 89, 89, 92, 92, 97, 97, 99, 99, 100, 102, 102, 104, 106, 106, 108, 110, 110, 113, 113, 114, 114, 115, 115, 116, 116, 120, 120, 124, 124]
def mpG : Nat := 0x1fffffffffffffffffffffffffff
def pool6G : List Nat := [122524394521347]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 3 => 1
  | 4 => 2
  | 5 => 10
  | 6 => 64
  | 7 => 553
  | 8 => 390
  | 9 => 34
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xcd5376b
  | 4, 0 => 0xaf4a20df5c90f81c
  | 5, 0 => 0xff05e190f53bd254dfe3e949c9c10478a36806ef9dc52a119dace89a91a2444b48d2bc803dae0ab0
  | 6, 0 => 0xfed3f6a6f53bd254ef3cdc3be897275ce566222ae1bc104ee022f424d96a81b3d658e4e8d45c7146cfc7053ecd769296ccf75477c69ed514c44fc790c100fbddc05539d8c001035dbf0d0e01bc013819b923140bb06c6f58afe6e276adf4fb33ad4127a2ac971cbdac1f25ba9aba24288cf978fa898de4ed84b85a5f8485198383d2c69880438d437ee23ca57ec9fb2e7c9c6c00789afcba77c822496bef9d3e697e389265fdddc0659bb2875f93c5ed5bd0e6a55a9b732b52c0e2164f0bacdd40cb923d338ca1e22ef89a7e2ed97d622c0753bf2b196b1d29efcf14290b8f5c1c09bae11ada4f2013ef032e13899c390eabba3105fa831d04becb9e0457ce92
  | 7, 0 => 0x1664e059166030cc153adc3914ff5b6014bbbd03125fbb1712542bc412373fbc1223746111c1248411bb6209113d029c10e956731015ad120f41c54a0f0ee0ba0e8866b00e87a4800e150fb00de1f5230d1cb5990c9430b00c68560c0c4ce6190c367db10bef5bde0bda75390b7d1f170b7620ce0b64a0fd0b54e87e0b4507a70b29201c0b09c8170af3449f0aa9374f0a570ccf0a35e04f09380fd408ec678308c240fe08b20ca808397a7d0800c97f07f6e6810657949e06343d89060a6a3f05bbb0bd04efe59204bfa9e604a0aa3103fd39d303804ce3036d37590339b3ef031edbc602f6ee5302754faf022ff09c0203f04501a4701e009a7e6800090fba
  | 7, 1 => 0x3816df6338095fd8376e41e036e9b4de367c44823675ac153641265835a6ead7350b97ca347febe23457204d3437b00232a63d72328181fc32420eb331cb1f3230e893b32fee56932ea2529b2e93880f2df7d7e62cc663a72becf9ce2bb7946e2b98791d2b4d2cc72a95d53728e73446286efd592763609f2720cd9e26eefae12631db79258bd4d225828054254d36b024e73e6624b20196249f76b3236d872b2340355e22bed46021fa416d21b9529521b0ac88205b4efb1dc832921d58dc8f1cbdc7791c61bdca1c5e9a9f1c1b4f211b56186d1b02b2151aa030a619b27fe01935201218c6294d184ad0d41825db8317c4581e1776e90c16cc650016b68a4c
  | 7, 2 => 0x5d896cd75d36a2cb59ff99ab59ef20cf593f69f9585a78fd57bb222d57a2c9bc577b847657500c3f555692d454e33bd453e84be7525e8cb151e7ab6751d60f315194edea5143c95d5138b716511834355014689250145d9c4fdeef984ef1dbd54dfe51f14cbe08404cafc42b4ba1a81c4b96cca04b8351fa4b12ac744a9e4dc54a9b4b264a4e736548c08ba648404e5648333c19481e3e98471af05446163cbf4537fad145341eb34496b35f446036eb4433d44b4388edf4426320434211d02242085da64154ef5240c821be4078527740669be03f0ca2f23edb950a3e5a9a453d57ec1e3ca96c023c1464d73bf207ad3b4d71413b09ebd6390fc92638e6c014
  | 7, 3 => 0x793f96427911f3f078d64f7c77322ee876ba1dcf7601603675fa884c75eb62dc7518f562740882087403e97c7318b350729fed6871aa6933719c77ad7197f39370e6e34f6fc74e8e6dcfd0f96db63f1a6c8a5b1b6c566ef36c3e369f6c0985766b47c2456aaaf78169fe916369d70fb969a23d03691db11f68e44eaa686eb7e967fb20c567dc0ae867a1f8e9677e67106769073667608054673f4c2866cf928f669b509e661640d4660b6b3d65d56cf365977d336546fc1965397e8764efd92c64e7d4c5645d12ab641bf16463f73fc6636292ca6224449161e984d560ad96c660504ce8603bb3735fbd65735eea09e65ec75ceb5e2280525e0a55745dc32743
  | 7, 4 => 0x95c8425495a3c70c953208b3949cb6d393c53f1393abb4bb92bcfabb92ac29d29240c041920424a691e912f391560a889151415f911ab68b90cc33c7903fded290279d5b8ff1716e8fa5c91d8f0d92708edc8e0a8e2797198ce629d58cab94bd8c9a81848c6793118bc699bc8b54bfd38b2e630f8b21f01589c1a697888863b0884a06e787cf0516875bae1687501d51868e9052859cd492852bcec2852a046e85259f18846045eb84068842838348b983631c42831cc39282f22bd482af60f1805cd3f87fb9bcc77f620f797ee50b877e738c597d65569f7c7db3d37c674eb07bffca097bfdb00e7b4e07a07a8c90b57a41601079e783ce7959983a795538f8
  | 7, 5 => 0xb2506c9cb18082f6b15d7dc9b15a116fb11e3baab11cd10cb0e4f8c7b07dc9feb0747da8b0121dedafb597fcafb58d06afa095e0af5c0aa0af476e04aec94ce9ae1cc239ad8eaf96ad7ae20eacd60d1aac954e47ab117aa0aa0b4670a9efa2cfa9c2b3cea999d69aa9872644a961c74fa8984b13a6c8dad4a67b17d6a60554f0a5b9fecea5368860a4e76e44a450281ba3cc07efa2d4b0bba19495eaa13bc272a127f717a04185529fc969229ef5815a9ee8402f9eb96a409e7cc4749d1992669ce9e0779cc06a8a9cbca1149b471c519af3de949a1892b09a0e4acd9982f66d993a630598825a8997b68f5e96ef91a79687521c96442825960465df95e2bbb0
  | 7, 6 => 0xcecab364cec118a2ceb9b6ddce6b3115ce4c67c6ce0d0bd6cde4a846cd787ffecd5cbc76cc6544b9cbedf5bbcaed35e5cac62f30c97f26a6c7e1ee4cc7846e85c70e0684c63c8008c639282cc45af3f8c3cdb157c3a53f24c2dfd697c2d18c7bc2babcf3c2906b34c1e6d52bc1d4f210c18604b2c07bc497bfc77b96bf1717e6be642babbda6d551bd2f0dafbd166e26bc58932abb7307edbb2066aaba879447ba23c616b99cdd83b94fde4eb88c586ab840ab8db7a1f54db78e29f2b720f2d4b71cb3e0b6e288a1b6c3b0efb6a7b82db62f9bfdb5f18713b55bb435b538a613b496adb4b4876615b487030ab4846b3eb40f1e9bb3aefa91b39c7094b3269d65
  | 7, 7 => 0xed1a1a08eccf1b85ec470c6eec3b2581ebfefb4eeafa1bbceaa26e6eea86bbddea7dac90ea3b138cea0168f0e9a2dcdfe9930e60e877d9dde822b4cee6fcdd80e6f19e3ce6a74c72e622398fe6036a68e5f53b92e508af4de4d4099de4d3fea7e4cb9d88e3e7be8ae36d6b55e2989782e14cbadce141bf2be123dac1e0512291df0e1470deed5ac8de97ca1fdd61d515dcd42ee6dc9f5b07dc966e78db6756b3db61b052db5596eadadbb832d8c02ba6d80a24e8d79a6020d7444a92d722c14ed7224e60d6d07c34d692fa7dd673f541d658e4e8d63ff00fd4a9e9a7d4a25d6ad40d082cd39b3615d2a0df49d25e9e0ad1a91410d157af5fd02833bacfd173f1
  | 7, 8 => 0xffd52eb8fedaab08fec228fbfd0d7f4dfcbac1d0fc29e059fb5af1a9fa4df165f9f4c989f9af7a37f920c278f8db926ff8a3bf3ef88a6de2f7aedcd5f75b0d17f75b0221f7103f38f66ec204f64efb5ff50fedf3f39b430ff33ec79ef2a55aa2f2840f3ff25ce390f2467e6df19ff405f19517eaf1809651f17aa4aaf0efa983f05d8cc3f05a6807efc8ccc5ee5d2287ee47db79edd93794ed88f429ed8889f2ed4b5bdb
  | 8, 0 => 0x2b1fd4852a8b9da729bd37e2298a64c9292cd5a02866c5e2281f543527b71d74254a64ef24ebbc0224582c84237cdf75209f6777204ed0fe20413c611f598dcd1d941fde1d29cf891c4e46341c429a3b1b7a5e6c1afe2ed51a69146e1a1f54ee1a05425419adf71319056fde18d249fc164c2c8e1526407d14e4c6381464369913e77ce413172ba7128e6dbe12034bf411aa665d100673930fd78a7a0f0eb80d0e9f1ec40e529aa90dcb36fc0d4abfac0d3268a60c5d09e50a7b81a90a39349c09bf261d08f35af208036762072f7f9a069910f8068a0226065836a3050fba77050b2bb104c0635404243801037eba8d02c61e3b029f3d0300ddf2a300274461
  | 8, 1 => 0x52da947052c743405288adbf51dcdb1f4f47666b4f3dc68f4f23b3f54ea4dd984dfdabbe4c976bcf4c3c1ed24c197ce34b8bd0864b3b30b14a3e12424999d4f84982a83a488128734719203d46f5708545ec0c4145e81771454ab35b44a1f912426fb33d423158284210a9cf416b83fa41063c8740bb7374404f1c0b404bf1993ed463d33d7fd0903c5a87423c0edef13b76a8443ac2405438e1339038d0a8e5379bce5137839df335d682b235c8138a35758c3a353ad8eb3415ef4932f7a62632a511943255c9aa321af59831cd2cc231a90883316461b030f503c12fa0f73f2ee480802e5ad0f42e591a172e4d59812dbc729b2d85324f2c87fdc02b760615
  | 8, 2 => 0x7610422375799391748f851c7433b9e773f2d57473ed845973c806ee739aba4d72b85b11724cc6ed723112c2722f1a6071a9fb3470c409cc6ffad12e6e99fac66def1a866ddf9bf86ccba2d86c6fb5386c3fb0cc6b70b38d6aad1ab56998238368d49d9f67f4ec4c67c3833566a00faf668492776673a3f36627b9f165a3f96a650b7181646192be640b0b2163f73fc663edca6b63c0dad36310ce0162d211796298b1d1627e9f3761c4ca0961aab76f611f4c9560e2837260de9ed7607f220d5fe8db155faa0f485f8fb3395f0070025ec4e5225df314645dc327435cdd937c5c09abb45b642e405abc8ed05a85d80d5878928156e4d51855b56957559dd18c
  | 8, 3 => 0xa1227608a0cdf1f5a011c4b79ff6a0259fdffdca9e172e6f9d5b548d9d4346a79cbba7049a352d209a24df7599f209fd99e605dd9980045f98a02c33971b78fa966a7ec493bd736393b48d9492e0a5cc925f47ca916cbbed90bdf7528f7e85b78f4f54978eab66738dfc005e8dec59b18d8d8c8c8c564a1f8c18df7f8bf9ac1f8af104c38abc432d891d8b73890870db86ca8c498679d8ee8655e290863e8dca8552cf1784833e2e847d64f584554d6183f95bee80f8674380761e008059a2527fd0a08c7f07cb617dc0c5337be06ce07b34b1e67b1e6e777b0689127a4dbe1a7a4a86af79eed83c79eac4a4796de2c778328dd477564bb977039448763302ef
  | 8, 4 => 0xcf539ec1cd80cb62cb9ed109c926dd4dc88e04d1c7bf2e41c6d9260ec625c1e1c584ead5c4f7e234c473b8cdc3cac511c35c2706c31a71ffc2838668c267a10bc01f313fbf8a0a7fbf50d252beaa9bedbe33af47be2a3a58bcde6e47bc7ec2e6bbaadb1ebb31b7f4baf17c84ba7e2584ba6412eaba5dd02cb9c254c7b917cd8fb7df36a2b588d7b8b4a29fe5b2b63c12b1c03c6dafe962b7afe6373aafb0ccd5af9765d9af0a6e30ad2b887facdaefa1ac72258eac5812f4ac0707d9ac040c56ac03c689ab2cfff0aaab0016aa3ca0caa9dcb0daa9769521a923d7a4a8f87ef0a850758ba8249728a7d6ccb2a7a34756a77df1eca6b70739a2dc573ea2059931
  | 8, 5 => 0xfbb7c077fb5af1a9fb443382fb43b527f9c60edff7705476f6b4635ef6b1a46cf5fca222f4a87c20f3b5d1abf2d80fa1f2d2750bf2d1f2adf2721ab8f19d3487f1551f9cf12fc9b2f0fd7c3cf0c94cbff08bbb4af023cf4bef8f5aa1ee9ef714ec02065ceb9a0147ea52f08fe9c11186e98519f3e955a311e85b1d81e815afe5e7f0a22ce7b68715e7484ecae646e807e5dfbd34e5b9d19ce4ee52bee47ff537e2ae8a03e1daa23be04b7191df333469deea97d0ded08536dd8e0151dc75c01fdb1f1e4fda3e4308d980a4dad92f797bd8bf007fd83ae811d744e4e4d6d9413cd6755d41d5a17579d57b2f68d3d4e951d303e22ad18f0176d1273473cf7e006a
  | 8, 6 => 0xff8781e4fdcbb131fdae81a5fd1bfcc8fcfc83f7fc481500
  | 9, 0 => 0xfe45f0f3fbb07c3ff4ea3e47f1b3c92fddcd7784cd087d4bcbc2a3a1c56e85b2be137c31b777c4cfb46c7d36b398956eb2f317faac905a35aa179779a31aba40a11191f49222e77085e9baae7be7163e6bf320536aa615615c4f4d0e586cdc5d4d8b8bdc4328eb013dd5d1c136c21e2330be63352a92cbe4227957f7120d0f3e11f2fca40c51f0e9
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaff00ff00ff00ff00ff00ff00ff00ff00eeeeeeeecccccccceeeeeeeecccccccceeee0000cccc0000eeee0000cccc0000aaaaaaaaaaaaaaaa8888888888888888f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0eeeeaaaaeeeeaaaaeeee8888cccc8888ee00ee00cc00cc00ee00ee00cc00cc00
  | 0, 1 => 0x11111111333333331111111133333333ffffaaaaffffaaaaffff8888ffff88880000ffff0000ffff0000ffff0000ffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f55555555555555557777777777777777ffff0000ffff0000ffff0000ffff000000ff00ff00ff00ff00ff00ff00ff00ffffffffffffffffffcccccccccccccccc
  | 0, 2 => 0xff00ff00cc00cc00ff00ff00cc00cc00ffffffff00000000ffffffff00000000ff00aa00ff00aa00ff00aa00ff00aa00f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0ccccccccccccccccccccccccccccccccaaaa0000aaaa0000aaaa0000aaaa0000ffffffffffffffff000000000000000000000000000000003333333333333333
  | 0, 3 => 0xff00ff00ff00cc00ff00ff00ff00cc00fff0fff000000000fff0fff000000000fff00000fff00000fff00000fff00000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0ffffff0000000000ffffff0000000000cccc8888cccc8888cccc8888cccc888855555555555555555555555555555555ffff0000cccc0000ffff0000cccc0000
  | 0, 4 => 0xffffffffffffffff8888888888888888f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0aaaaaaaaa8a8a8a8aaaaaaaaa8a8a8a8ffff8888ffff8888ffff8888ffff8888ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5aaaaaaaa00000000aaaaaaaa0000000033333333333333333333333333333333
  | 0, 5 => 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee00ee00ee00ee00ee00ee00ee00ee00e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e088888888888888888888888888888888ffffffffccccccccffffffffccccccccffffaaaaffffaaaaffffaaaaffffaaaaeeeecccceeeecccceeeecccceeeecccc0000ffff3333ffff0000ffff3333ffff
  | 0, 6 => 0xc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3f0f00f0ff0f00f0ff0f00f0ff0f00f0ffff0aa00fff0aa00fff0aa00fff0aa00fff0ff00fff0ff00fff0ff00fff0ff00cccc3333cccc3333cccc3333cccc3333f0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0aaaaaaaa88888888aaaaaaaa88888888eeeeeeee00000000eeeeeeee00000000
  | 0, 7 => 0xfffff0f0fffff0f0ccccc0c0ccccc0c0ffffffffffffffffffff0000cccc000099999999999999999999999999999999ffff0000ffff0000fcfc0000fcfc0000ee00aa00ee00aa00ee00aa00ee00aa00e0e0a0a0e0e0a0a0e0e0a0a0e0e0a0a0fcfc0000fcfc0000fcfc0000fcfc0000fff0ff00ccc0cc00fff0ff00ccc0cc00
  | 0, 8 => 0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0ffffffff00000000eeeeeeee00000000f0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0ffff0000ffff0000cccc0000cccc0000ffffffffffffffffc0c0c0c0c0c0c0c0fafafafac8c8c8c8fafafafac8c8c8c8a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0f0f00000f0f00000f0f00000f0f00000
  | 0, 9 => 0xffffffffffffffffcccc0000cccc0000ffffffff55555555ffffffff55555555aaaaaa00aaaaaa00aaaaaa00aaaaaa00ffff0000eeee0000ffff0000eeee000033333333000000003333333300000000ffffff00cccccc00ffffff00cccccc00aaaa5555aaaa5555aaaa5555aaaa5555eeee0000eeee0000eeee0000eeee0000
  | 0, 10 => 0xffffaa88ffffaa88ffffaa88ffffaa88ffffffffffffffff0f0f0f0f0f0f0f0f00000000ffffffff00000000ffffffffffffffffffffffffdddddddddddddddddddddddddddddddddddddddddddddddd44444444444444444444444444444444ffffaaaa00000000ffffaaaa00000000ffff000055550000ffff000055550000
  | 0, 11 => 0x333333330000000033333333ffffffff0000ccccffffffff0000cccc55505550555055505550555055505550ffffffff88888888ffffffff888888880000ffff0000cccc0000ffff0000cccc11115555111155551111555511115555ffffffffffffffff0f0f00000f0f0000ffffffffffffffff5555555555555555
  | 0, 12 => 0xffffffffffffffff0000cccc0000ccccffff0000ffff3333ffff0000ffff3333eaeaeaeac0c0c0c0eaeaeaeac0c0c0c0000f00ff000f00ff000f00ff000f00fffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0aaa0aaa000000000aaa0aaa000000000f0f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5
  | 0, 13 => 0x777700007777000077770000777705050505050505050505050505050505dddd5555dddd5555dddd5555dddd5555fffff0f0fffff0f0fffff0f0fffff0f0ff00ff00ee00ee00ff00ff00ee00ee00eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaffffffff44444444ffffffff4444444400ff00ff00cc00cc00ff00ff00cc00cc
  | 0, 14 => 0xffffffff11111111ffffffff1111111111111111111111111111111111111111ffff5555ffff5555ffff5555ffff555555550000555500005555000055550000ffff0000fcfc0000ffff0000fcfc0000ffffffff0c0c0c0cffffffff0c0c0c0cfff0fff0fff0fff0fff0fff0fff0fff0fffffffffcfcfcfcfffffffffcfcfcfc
  | 0, 15 => 0x3030303030303030303030303030303fafafafafafafafafafafafafafafafaaaaaaaa0aaaaaaa0aaaaaaa0aaaaaaa0aaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0a00005555000055550000555500005555ffffffffffffffff1111111111111111ffaaffaa00000000ffaaffaa00000000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0
  | 1, 0 => 0xffff1111ffff1111ffff1111ffff111155555555777777775555555577777777ffffccccffffccccffffccccffffcccc0000fcfc0000fcfc0000fcfc0000fcfcf1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f100000000aaaaaaaa00000000aaaaaaaaffffff00ffffff00ffffff00ffffff00aaaaaaaa80808080aaaaaaaa80808080
  | 1, 1 => 0xffffffff000f000fffffffff000f000fffffffffeeeeeeeeffffffffeeeeeeeeffffffffffffffffeeeeeeeeeeeeeeeeffffffffcccc0000ffffffffcccc0000fafafafa00000000fafafafa00000000ffffffffffffffff000f000f000f000fcccc0000cccc0000cccc0000cccc000000003333000033330000333300003333
  | 1, 2 => 0xffffffffaaaaaaaacccccccc88888888ff11ff11ff11ff11ff11ff11ff11ff1100000000000000007777777777777777ffffffffc0c0c0c0ffffffffc0c0c0c0aaaaaaaaaaaaaaaaaaaaaaaa8888888800000000000000002222222222222222ffff0000ffff0000ffff0000cccc0000aaaa8888aaaa8888aaaa8888aaaa8888
  | 1, 3 => 0xfff00000fff00000fff00000fff0ffffffffffffffff0a0a0a0a0a0a0a0a00000f0f00000f0f00000f0f00000f0fffffffff50505050ffffffff5050505000ff00aa00ff00aa00ff00aa00ff00aa00000000fff0fff000000000fff0fff0ffff0000ffcc0000ffff0000ffcc0000ff00ff55ff00ff55ff00ff55ff00ff55
  | 1, 4 => 0xfffffffff0f0f0f0ffffffffc0c0c0c0aaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa8fffffffff0f0f0f0ccccccccc0c0c0c0ffffffffaaaaaaaaffffffffaaaaaaaaffffffff000000ffffffffff000000ffffff0303ffff0303ffff0303ffff0303ffffffffffffffff050505050505050533332222333322223333222233332222
  | 1, 5 => 0xffffffffffffffff000000000f0f0f0fcccccccceeeeeeeecccccccceeeeeeeeffff0a0affff0a0affff0a0affff0a0affffffffffffffff4444444444444444003f003f003f003f003f003f003f003fff00ff00ff33ff33ff00ff00ff33ff33aaafaaafaaafaaafaaafaaafaaafaaafffffffffffffffffffffccccffffcccc
  | 1, 6 => 0xfff0fff0fff0fff0ccc0ccc0ccc0ccc0f0f0f0f0f0f0f0f050505050505050500000eeee0000eeee0000eeee0000eeeeaaaaaaaaaaa0aaa0aaaaaaaaaaa0aaa000000000fafafafa00000000fafafafafff0fff0ccc0ccc0fff0fff0ccc0ccc0fafafafafafafafac8c8c8c8c8c8c8c8ffff0000ffff0000eeee0000eeee0000
  | 1, 7 => 0xffffff0000000000ffffff0000000000ffaaffaa00000000ffaaffaaffffffff00005555ffffffff00005555ccccddddccccddddccccddddccccddddffccffccffccffccffccffccffccffccececececececececececececececececffffffffffffccccffffffffffffccccffff000fffff000fffff000fffff000f
  | 1, 8 => 0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e00000000777777770000000077777777ffffffffffffffff0055005500550055ffffffffddddddddffffffffdddddddd000000003f3f3f3f000000003f3f3f3fffffffff05050505ffffffff05050505ffffaaaaffffaaaacccc8888cccc888822222222000000002222222200000000
  | 1, 9 => 0xffffffffffffffff5555000055550000ffffffffffffffff5050505050505050f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f550505050505050505050505050505050a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8ffffffffffffffff0000555500005555ffffffffffffffff00000f0f00000f0ff0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0
  | 1, 10 => 0xeeeeeeee00000000eeeeeeeeffffffff00550055ffffffff0055005500ee00ee00ee00ee00ee00ee00ee00ee555f555f555f555f555f555f555f555fffffffff55550000ffffffff55550000ff50ff50ff50ff50ff50ff50ff50ff50ffffffffffffffff000000005555555500000000ffffaaaa00000000ffffaaaa
  | 1, 11 => 0xff00ff00fc00fc00ff00ff00fc00fc0033303330333033303330333033303330ffffffffffffffff0303030303030303fff0fff0fff0fff0ffc0ffc0ffc0ffc0f5f50000f5f50000f5f50000f5f50000ffffffffffffffff0c0c0c0c0c0c0c0cffaaffaacc88cc88ffaaffaacc88cc8800000000222222220000000022222222
  | 1, 12 => 0xffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaacc88cc88cc88cc88f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0ffffaaaacccc8888ffffaaaacccc88880f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0affff0000ffffaaaaffff0000ffffaaaacccfcccfcccfcccfcccfcccfcccfcccffffffffffffffffffcfcfcfcfcfcfcfc
  | 1, 13 => 0xf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f800000000555555550000000055555555ffffffffffff0000ffffffffffff0000000000000f0f0f0f000000000f0f0f0fffffffccffffffccffffffccffffffcc0000aaaa0000aaaa0000aaaa0000aaaafffcfffcfffcfffcfffcfffcfffcfffcffffffffffffffffffffffffcccccccc
  | 1, 14 => 0xffffffffff00ff00ffffffffff00ff00ffeeffeeffeeffeeffeeffeeffeeffeefcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f00a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0afffffffff0f0f0f0fffffffff0f0f0f0ffffffaaffffffaaffffffaaffffffaaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea000f000f000f000f000f000f000f000f
  | 1, 15 => 0xffffffffffffaaaaffffffffffffaaaa0000f0f00000f0f00000f0f00000f0f0fefefefefefefefefefefefefefefefe0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cffffffffffccffccffffffffffccffcc22222222222222222222222222222222fffffffffff0fff0fffffffffff0fff033330000333300003333000033330000
  | 2, 0 => 0xf0f00000f0f00000f0f00000f0f0000ff55ff55ff55ff55ff55ff55ff55ff5500330033003300330033003300330033fcfcccccfcfcccccfcfcccccfcfcccccfffffcfcfffffcfcfffffcfcfffffcfc000000ff000000ff000000ff000000ffaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0ff88ff88ff88ff88ff88ff88ff88ff88
  | 2, 1 => 0xffffc0c0ffffc0c0ffffc0c0ffffc0c0fffffafafffffafafffffafafffffafafafaf0f0fafaf0f0fafaf0f0fafaf0f0aa88aa88aa88aa88aa88aa88aa88aa880000cccc0000cccc0000cccc0000cccc00550055005500550055005500550055ffffffffffaaffaaffffffffffaaffaafffffffffafafafafffffffffafafafa
  | 2, 2 => 0xffaaff00ffaaff00ffaaff00ffaaff00ffffeeeeffffeeeeffffeeeeffffeeeeaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0ffffa0a0ffffa0a0ffffa0a0ffffa0a0fffffff0fffffff0fffffff0fffffff0ffffffffffffffffffccffccffccffccffccff00ffccff00ffccff00ffccff00ffffffffffffff00ffffffffffffff00
  | 2, 3 => 0x30303030303030303030303030303030fffffffffffff0f0fffffffffffff0f0fafaaaaafafaaaaafafaaaaafafaaaaaffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0fffafffafffafffafffafffafffafffaffffffffa0a0a0a0ffffffffa0a0a0a0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x802003
  | 4, 0, 0 => 0x30080a0140101000034
  | 5, 0, 0 => 0xc020281006a0a030080a03505018040307a8380c020280d40c020280c1aa0a0101400035050180a030628280c020282d414020280c12a020200010075
  | 6, 0, 0 => 0x50184c131284584806010140e1160500826210182581423010140e1160b0280c1311045814060108406206050080a08038258301f0104c0e116050780c130e01d82c1d0304c380760d818041a038458140601014101960501804050980d830170981c181160b05428130904581406010140e106
  | 6, 0, 1 => 0x501826210183182c350104c0e116050080a000401d81406028200e0c60b0d0041a0384582c06010cc0e1160501804131082d814061904c621160501804300980d8560a030085e0360c05c04080981d82c0a170b458116158a80c021484582e020981c501160501804050389d804040004c0e116
  | 6, 0, 2 => 0x501804050400d82c0a030087a1160b01878130e01d82c0a1d8e8261160b01872130e01d814380104c0e1160701804131080d82c0a030dc0e1160c05c04071004581406010140e036050185a1318845830170104c321160b0186c130384580c0209884060d60501804131880d80c02028200e0d6
  | 6, 0, 3 => 0xb0180413248458000a030080a03505018042f040c58560601120100760b0280c130e11d814060101438076030080a040401d8140601118260360501804050401d87c180b808260760b0188a132201d8140601014860760501884132084582c062004c7e076050f82e020981d81406010200e0f6
  | 7, 0, 0 => 0x288280c140981c22e160501828130c845c141701098260708b858a0060104c32117158280c2d0981c22e1605008264f03825c9c0a0300810130cb8ac14340104c0e1170b0a80c020993422e1605018340706045c564c03008260708b8280c130392c18117250280c020981c22e160508c04130c845c1406010bc263108b8ac0413038241a117
  | 7, 0, 1 => 0x158a80c020984822e060981c420c06845c2c0a0304c0e0c2cb858140601160322070b15c0c020981c22e160301c400c06845c1406010bc585508b8280c020981cac5570b0a82a020984822e1603008340706845c360a03008101303b8580c480981c181170b0280c022a04c32e161201804130c845c14060981c620c08b85814060114ca4117
  | 7, 0, 2 => 0xb02804132c06412e0a0b808260718845c2c1303830120d08b93814060101c401170b0280c600981c22e2b05018041323845c14060981c185f08b9780c020981c1a1170501804080388440e060104c0e3106845c2c0a03008265d08b8280c0209884b01972e02804130382422e2b03008260714045c2c060104c0e5b08b85814060104cb4117
  | 7, 0, 3 => 0x158600c020404c0ee0a0304c320c2a845c9c0a0300826580cb82846020981c421170505c04130397c22e0a03008ca1303845c2c0a0104c0e6408b8580c633101c1a1170300826070697c22e4e05008260704845c560a03008261c03b8580c020990c0e0d70501804132398422e0a01020260710825c2c0a010200e2004b8280c020981c06557
  | 7, 0, 4 => 0xb09004130382422e160300826070699dc2c180304c0e0c08b81804130c834aa1170b02828130382422e0a030085e3016045c2c0a0304c8e0c08b8900c020981c421170b0a80c130903022e16050085c130c845c14060a04c0e2108b8ac14060104c0e5870b0185a130383422e1605018280710045c566603008260708b8581c060104c0e037
  | 7, 0, 5 => 0xb0280c130396018e1605018041313865c2c060104c380706b858140609904dc1170501804050986422e160c05c041303845c2c0a03008da1308b8acd8062004c0e11715828d6020981c22e1605018d41306045cd20a03008261908b938a0060104c0e1170b0280c130c95818e1603008264706845c560a0104c0e6808b8280c020281c58117
  | 7, 0, 6 => 0x5018c6620395422e0a03008264303955c0c02038801a5508b9dc14060104c0e1170b0280c02161d822e0a0981c18092a845c2c060104c0e5806b858ea060104ce8117159cc0c020981c22e16050085c0710045ce40a0304c0e0c08b8280c0710030aa1170d828e2020981c22e0a0300834072a845ce00a03098260708b8580c020981cde117
  | 7, 0, 7 => 0xb02826072b03012e16030085e4816045c1406010140e2008b85814060104cfa1170b0280c020981cf8e0a030b426072a845c2c0601100340708b8583a060981c821170501826071095818e160300826123d845c560a030082607083858140603880ac0c70b0280c020981cf4e020981c120d2a845c147903008101303b8581406011e08e117
  | 7, 0, 8 => 0x158740c020981c22e0a03008421910045c2c0a0320c260708b8581c060102026077050602e020981c22e0a0300826472a845c14060981c188208b8590206010680e1170d8280c020986422e0a03008260740045c2c0a031880e7f08b85814020981c4e097050080a130382422e1605018fc0809905c2c0a0a808261908b8280c020981c42277
  | 7, 0, 9 => 0x501804300404c0ee5105018260706045c14060104c0e8608b8280c301684c0e117428280c020281c22e1603008260708035c560a030085e0803b8580c631c9880e1170b018041303a1022e0a0104c421904845c0c020981c1a8208b85814020c880121170501804130e01caae2b05018040809865c2c0a0304c0e100638581406178b458117
  | 7, 0, 10 => 0xb0280c080986418e0a0f018260706045c2c0a030091a1301ba3014060104c321170501916130383022e160e818260706045c360a030080e2008b938140209864121170b01872020404c0ee1605018041303a29c2c06012240e8808b8590e060104c0e1170b0282a020388022e2b0c01804130c845c9c0a03008322008b8280c020981cb0557
  | 7, 0, 11 => 0x602e020981c22c2b0b808260706845c2c2a03008269008b8ac14020404c0e097478280c020981c22e1605018264f03831c140203884400908b81804071012c1a117158282e130383022e160300810130c835c560a0300826580cb8ac0c13038301a1170b01878020404c0ee8e05018041318845c140603880960c08b85814170104c32117
  | 7, 0, 12 => 0xb2140c024486422e160505c040710045c2c0a030200e200638280c020981cbe1170b0280c132c06418e2b05018281303845c56180104c0e0908b8581406011e0321172e0280c130383022e1605018041303a49c2c0a0a850260708b938a0060104c321170b2440c020404c0ee1640818046a09845c5618030080e2008b8280c020981c62117
  | 7, 0, 13 => 0xb02810130383012e1605018041303a55c2c0601120101303ba3014020981c121170b0a80c020d04822e0a3c81804130c845c2c1d03008f00708b8280c020981c20557270280c130383022e0a030080a6203845cb8060104c0e0d08b8280c020404c0e3174a0280c020986422e16031205a1303845c2c0a03008101349b8280c080981c420c7
  | 7, 0, 14 => 0xb02868020404c0ee160500826074d845c30060104c0e3108b85804080981c120d705018041303a6822e4e03008260706845c569903008260708b8280c020404c0e5f70b02930020981c22e0601020260710835c2c0a031a8741308b8580c020401c400d70b0280c0209a5c0ee160300826580c835c2c0a4b008260708b8283c06011e00e117
  | 7, 0, 15 => 0xb0280c0209864ace160300826074f845c2c2a03008101309385814060981c189e705018fc8b0990422e0a0300810130c955c560a010b8260708b8580c140981c1a117158287c060104c0ee0a03008f00710845c30060104c0e5f08b8580c400981d3a1170b08c04130383422e16050185a080981dd380a03008261908b85848060981c18117
  | 7, 1, 0 => 0x520280c02098c422e0a0300860130c845c2c0a0300826030cb8ac14060981cac0c7518280c020981c22e1651018041303845ccc060104c0e5f08b858cc060104c0e1170b0600c020404c0ee9405008260704845c2c85012240e0908b8ac141f0104c0e1170b0280c020404c8ee0a3c818040710045c2c0a03008260750b85814060101d40117
  | 7, 1, 1 => 0xb0280c0209aa422e0a0300826580c955c0c13038301a5508b85950060104c880770b028fc132082422ea70501804080981dc362a03008260708b85814710304c38077158f830060104c0ee1605018041353045c2c0a1704c0e0c08b8280c7e09884821170b0280413039a022e16030e404130c845c2c0a0300826a503b85814063f10440117
  | 7, 1, 2 => 0x50180a130383022e16050085e2c04845c2c0a0104c0e5604b8ac140209864121170b028041303aac22e2b05018042903845c1406010bc422c08b8ac14aa0104c0e11705018041303884ace0a01020260704955c2c0a030080e202b38ac14060104c4a117158280c020c88022e160501804131f81dc2c021704c0e0d08b8280c020401c40557
  | 7, 1, 3 => 0xb02804130380c12e16030e4040710045c2c06011200e2c08b8280c140981caa1170b0280c020981d5ee0a030095c1303845c14060104c0e2101b8580c1303958180d70501804300388022e1656818260706045c2c0a030080e0310385814060104c32ac70508c04130395422e163601880080981dc2c0a0304c0e2706382804050004c0e117
  | 7, 1, 4 => 0x52c80c020981c22e160300890130c845c2c0a0300826b103b8580c0258020260770501804131886422e1605008d43b09845c140609884320c08b85872020981c121170b0280c191003022e5105018041a03845c2c0a03008341908b8280c0209864961170b01804130389c1ae2b05054041303845c48060104c0e5508b81804050981c1a117
  | 7, 1, 5 => 0x1581804130396c22e160501804130cad9c2c060104c0eb508b85814150981c18117270280c130c83022e160104c320906845c560a0101c400908b858140631988321170501804130c97c22e1605018041321865c0c0209884320d08b8580c020c8801a1170b0280c0209ad022e0a03008260759845c140601020260741385814130c83012117
  | 7, 1, 6 => 0xb028041a0382422e0a5d818040503845c14060101c622008b8581406012e810077050180e211003022e0a03008340710845c2c150104c0e0d08b944140601020260775c8600c020981c22e165c018041303845c9c060104c320d08b85814060104d6e0770d8280c130383022e16050185a130c845c140601020262101b85814340104c32117
  | 7, 1, 7 => 0x30080e211003422e1605018f00720845c14060981cac0c2ab8280413038c4121170b0600c020986422e0a0300826075f845c141e03008101303b8280c020981d7c1170504c0e210602422ebd05018041303845c140645808101303b8583a0601020260770b0280e200602422e160501804bc03845c2c06011200e2008b8ac14060404c0e0c7
  | 7, 1, 8 => 0x158282e020404c0ee1603008340709045c56180304c0e0c08b85814020990c0e0970104c0e210483422e160e818041323845c2c0203880120d08b8280c020981c4e55705018c6620388422e0a030080e2060045c2c0a03008261c0cb8ac0c020404c0e0d70b028042f170b022e0a030080e202f845c14060104c860710b85804480981c12117
  | 7, 1, 9 => 0xb0280c140d01c22e0a0300832202a845c2c0a1684c0e0908b85814170981c18117460280c130383022ec405018041303845c14060104c0ec308b8280c022302026077050185a130388422ec205018041303845c2c0a030b40e2008b85814340101c401170b0280c0209b040ee160518cc40704845c14020981c125f08b8283c060104c8e117
  | 7, 1, 10 => 0xb0280c020e01c40e4e0501804080981dc2c6c03100261908b85854020984812117158280c320981c22e160c018040710045c2c0a0304c0ec708b8582e020981c1a1170501804131091c22e1603020260706035c2c0a030088e2008b8280c020981d8c1170500826190495422e1615018041210045c2c0a03008260762b8ac30170104c0e117
  | 7, 1, 11 => 0xb0280c02098659ce1605018041303a79c2c0a0333426cc08b8280c02098859611705018041303884b0e1605018041303b29c2c0a011a8260908b85814060101cb0207158280c7e0990422e1605018041303b25c2c0a031e00e0c08b8581402098700e0970b0280c022a04c0ee160501990080981dc14060104c380710b85830020981c12117
  | 7, 1, 12 => 0xb0280c450404c0ee160501804130cb3dd28060104c0e0d08b8ac14060104c0e567000280c02028200ec1603009120748045c14060104c624108b85854060a04c24117050080e200495422e0a03008261941045c14790304c0e0c08b8280c020981c1e1170b01804780383422e160500826072c025c2c85032240e0c08b85814060a02026077
  | 7, 1, 13 => 0x288280c020986422e16050182607061f1c2c0a03008260705bb4c14060104c321170b029a4020986422e1636100260704845c560a03008260701b85814060104c0ed17000280c020988406c0a03008260768045c2c2a03008521308b858d8062001c40117270280c020981cb0e160a808801303845c2c02240b8260708b85814060104c32107
  | 7, 1, 14 => 0x5018041303b5c22e0a03008322025845c14060101c408208b8283c060104c321176b0280c020981c22e1605018042f0980dc140645808261908b8583a060104c321170b0280c2f1603022e2b05018261906045c2c0a0104c0ed508b85814060104da81170b0285c2d0981c22e0a03020260706155c2c063f04c820d08b8ac0c390104c0e117
  | 7, 1, 15 => 0xb0280c020993c32e160537004080981dc2c066d808261908b8ac14170104c321170b0280c1303831b4e0a030c0260706045c2c0a0304c0e030638580c02178b01a1170501804130388420e160300826072b035c14020981c128208b8ac0c02098641a1170b2b40c020981c22e0a6c818041303845c14060104c0ed808b81804080981c1a557
  | 7, 2, 0 => 0x52a804130397c22e16052a8041303845c2c0a03009c20708b94414060101c40117030080a040981c22e1605019c0130e01dc2c0a03008262508b8580c020981c060d70501804780395422e0a030080a080981dc2c061c84c0e0c08b8ac14df0104c0e1170b0a868020981c22e1605008260708025c2c0a030080ede08b85814060104c0edd7
  | 7, 2, 1 => 0x501804080988432e1605018c6130e01dc2c0a030081019103b1014060104c32117050780c020388022e160304c320c06845c1406458080e2008b8583a060101c401170b0280ce50404c0ee2b050180e2006045c140621008260708b97014060104c32117720280c020981c22e1605018260771845dc4060104c0e8208b8581415010680e117
  | 7, 2, 2 => 0x280c7e09904aa1170b0280c0209b980ee2b0505c040710045c140203880960908b85814020404c320971581804071003422e4e0501804130c845c560a0981c180908b8ac0c022404c0e117
  | 8, 0, 0 => 0x1514414060104c0e1180b0a814060104c32118000280413038841211700058140203880121170b0180413038641a1180b0280413038b012118000ac14060102026077740581406010202607815829ce060104c0e1180b0280c7e0981c18118000280c02038844011705018041303884581180b0280c020981d101181585814060104c321180b0280c1303864181180b02804130383012118
  | 8, 0, 1 => 0x23014060104c0e1170b029ce060981c181180b0280c020404c880780b3ac14060104c0e1180b028042f0981c12118052ec0c020981caa1184705814060104c0e1180b018041303835d411805018042f0981c42118000ac30060104c0e1170b0280c021781c401180b0280c020404c0e0380b0280c021484c0e1180b029d2060104c0e1180b018fc020981c1a1180b0280c020986440118
  | 8, 0, 2 => 0x5018041303884401180b0280c020981de0118150280c020981c421180b0280cef0104c0e1180b0a814060101c401180b21414060104c32118360280c020981caa118000580c020404c0e0d70b028e20601020260780b0280c020981ddc1181585814020981c121180b39c0c020981c1a118768ac14060104c0e1181585814060101c401180b0280c020981dd81180005814060404c0e0c7
  | 8, 0, 3 => 0xb0280c020981cbe1180b0280c0220020260780b0280c027884c0e1180b0280c020981c8e11805018fc020981caa1180025014060104c0e1170b0a80c020981c24118000590a06012240e11705018041303864aa1180b0280c020981c621187685814060981c18118000581406011e00e1170b02804130388012118158280c630104c0e1180b028e2060104c8e1180b0a814020981c12118
  | 8, 0, 4 => 0xb204140601020260780b0280c0246820260780b0280c02098641a1180b0280c020981de81180b0280c023504c0e1180b21414020981c121180539cf2060104c0e1180b0a814060a04c0e1187985814060104c321180b0280c630981c18118428280c020981c421180b0280c0209864a41180b0280ccd0104c321180b21414060101c40118158280c020981c821180b3c814060104c0e118
  | 8, 0, 5 => 0x7b85814060102026078158280c020981c24118000581406010bc581170005814060104c0e567000ac14060104c321170b029ec060104c0e1180b0280c020998832118000280c020404c0e5570b0280c020981d3a1180539c0c020981caa1180b0280cf50104c0e1180b028042f1704c0e1180b0280c020981c9a1180b0280c020981d961180b018c6020981c1a1180005814063f04c82117
  | 8, 0, 6 => 0x58140609864181170b0280413038241a1180b0280c1303831f8118158280c020981c18118000580c390104c0e11752058140601020260787985814020981c121180b0280c02038801a1180b0280c020404c380780005814060104c0e0377d85814060104c0e1187985814060101c401180b0280c020981df41187c85814060104c0e1180b0180413039041a1180b0280c0203881f0118
  | 8, 0, 7 => 0xb20414710104c0e11805018c6020981caa1180b0280c134481c18118000ac14020981c121170b02804133101c12118000580c02098641a1170b028e2060104c321180b0280c020981cdc118000ac14060101c401170b018041303835fc1180501804133101c421180b0280cfd0104c0e1180b0280c1303848181180b029760601020260780b02846060104c0e1180b0280c022984c0e118
  | 8, 0, 8 => 0x58141303830121170b0280c022004c32118000580c022404c0e11705018041303904aa1187f85814060104c0e1180b0280c020981cfe118000280c020981c62117000280c13038841811700058140603880181170b0280c13038b0181180b0180413038301a118000581406010680e117158280c021784c0e118051c43c060104c0e1180b1c43a060104c0e1180b1b014060102026078
  | 8, 0, 9 => 0xb0280c020404c0e1080b0280c7e0102026078000581406319880e117000280c020981cbe1170b02a00060104c0e1180b0a814150104c0e1180005814060104c860770b21454060104c0e118000180413038841a117051c40c020981c42118000580c02038801a1170b028e2060101c401180b0180413038b01a1180b0280c020981dd41185c85814060104c0e1180b0280c020404c0e198
  | 8, 0, 10 => 0x280c0209864aa1171585814060981c181180b0280c020981e0a1180b0280d040104c0e1180b018042f0981c1a1180b028e2bb0104c0e1180b40c14060104c0e1180005814061684c0e1170005814340104c0e1170b018c6390104c0e1180b20414060104c321180b0280c020981e041180b0280c2f0981c181180b0280c020981e02118158a814060104c0e118000580413038241a117
  | 8, 0, 11 => 0xb02804400981c121180b0280c1303880181180b1d414060104c0e1180b0a814060981c181187b85814060104c321180005830060104c0e1170b0280c13038320e118158580c020981c1a1180b029ce0601020260780b0280c020981cb01980b0280c022001c401180005814060104c8e117380ac14060104c0e1180005854060104c241170b02a0c060104c0e1180b0a81406010bc26118
  | 8, 0, 12 => 0x50180413038b0aa1182e05814060104c0e1180005814060104c0e5870b0280c020981e141180b0180413038801a118408280c020981c421185205814060104c32118000581406011a8261170b20414060101c401180b0a80c020981c1a1188485814060104c0e11805018041303830aa11815a1414060104c0e1180005814060104c380778405814060104c0e1181585814170104c0e118
  | 8, 0, 13 => 0x5018042f0981caa1180b1b014060104c321180b43814060104c0e11800058d8062004c0e1170b0280c022984c321187b85814060101c401180b0280ce001020260780b21414060981c181182705814060104c0e1180b0280d0d0104c0e1180b0280c020981e1811800028041303824aa11776858140601020260780b01804130383616118000280c0203880aa1170b02976060104c32118
  | 8, 0, 14 => 0x280c020981d041170b028e2063184c0e118052ec0c020981c421180b02976060101c401180b43c14060104c0e1185205814020981c121180b0280c0203881f41180b0280c020981cf6118158280c020981c1a1180b2a0140601020260780b0280c6301020260780b2040c0209a240e1185205814060101c401180b0280c020981d20118798ac14060104c0e1180b2140c020981c1a118
  | 8, 0, 15 => 0xb1b014020981c121180b02a22060104c0e11805018fc8b0104c0e1180b028e2060981c82118798580c020981c1a118360280c020981c421180b0280c13038301a1180b1b014060101c4011805018042f1804c0e1180b0280c020404c0e4187985814060981c181180005814060104c0e10705018041303880aa1180b0280c7e0104c32118150280c020981caa1188805814060104c0e118
  | 8, 1, 0 => 0xb028041303864121180b0280c020404c0e128428280c020981caa118470ac14060104c0e1180b01804133101c1a118000280c020388096117000581406010202619705018041303884321180b45014060104c0e1180b0280c0203864401180b029ce060104c32118000583a060104c0e1170b0a80c022004c0e118000ac14060981c181170b44c14060104c0e1180b02a24060102026078
  | 8, 1, 1 => 0x17014060104c0e117158280c021304c0e1180b0280c020404c0e0c8270280c020981c321180b1d414060104c321180005814060104c9e0770b028fc020981c121180b0280c020981cec1180b20454060104c0e118000ac14170104c0e1170b02a0c060104c3211805018fc020981c42118000ac0c020981c1a11715828e2060104c0e1180b0280c7e0101c401180b09014060104c0e118
  | 8, 1, 2 => 0xb1c40c020981c1a1180005814020404c0e097158280c020981c621180b0280c020981e2a1180b0280c025d04c0e1180013814060104c0e117158280c022004c0e118000280c020404c0e217000581406010200e2070539c0c020981c421180005814060104cb0197000580c13038301a1170b028e2060981c181180b029ce060101c401180b018042f2404c0e1187685814060104c32118
  | 8, 1, 3 => 0xb0280c02099043211815858140601020260787685814060101c401180005848060104c0e1170501804133101caa1180005814060a04c0e1174086c14060104c0e1180b0280c021782026078158280c020981cbe11815a0414060104c0e1180005814230104c0e1170b0280c2f1684c0e1180b45814060104c0e1180b0280c630104c321182705814060104c321180b0a81406010680e118
  | 8, 1, 4 => 0xb02a2e060104c0e1180b0280c1303831e81180b028c6020981c12118000280c1303830aa1170b2040c020981c1a11815a9014060104c0e1183805814060104c0e1180b0280c02098659811805018c6020981c421180b0280c630101c401181585830060104c0e1180b0a8140601020260780b20414060981c181180b028e206011e00e1187b8ac14060104c0e1187685814020981c12118
  | 8, 1, 5 => 0x159b014060104c0e118000280c020284c0e1170b0280c0209a24321185205814060981c181180b214140601020260780b028041303904121187b8580c020981c1a1180005814060981cac0c705018041303884821180b0280c0203904401180b0280c0209848321187b85814060981c1811800018041303834aa117051c40c020981caa1181582976060104c0e1187d8ac14060104c0e118
  | 8, 1, 6 => 0xb2ec0c020981c1a1181582830060104c0e1180b0280d1b0104c0e11800058140601064401170b0280ccd0104c0e1180b0280c02098b0321184a05814060104c0e1180b02868060104c0e118520580c020981c1a1180b02976060981c181180b0280c7e0981c821180b0280c0209864181180b02a34060104c0e1180b02a32060104c0e1180005814060104c0e2778c05814060104c0e118
  | 8, 1, 7 => 0xb1b00c020981c1a1180013814060104c321170b0280c021784c321185c8ac14060104c0e1187985814060102026078408280c020981caa118158280c7e0104c0e1180b028041303848121180b1b014060981c1811800058140209864121170b0280c021781c581188e05814060104c0e1180b0280c020384840118158280c020981c321180b0280c0209864e8118000280c020988432117
  | 8, 1, 8 => 0x7985814710304c0e1180b0280c02038823a1180b02804134481c1211805018041303884181180b0280c020404c0e0d80b0280c020388018118
  | 9, 0, 0 => 0xb0280c630104c0e1187685814060104c0e11800058140601020260770b029ce060104c0e1180b0280c7e0104c0e1180b0280c020981c321180b1b014060104c0e1180b02976060104c0e1185205814060104c0e1187b85814060104c0e118000280c020981caa1170b20414060104c0e1180b0280c022004c0e118000580c020981c1a1170b028e2060104c0e1180005814060981c18117
  | 9, 0, 1 => 0xb0280c020981c1a1187985814060104c0e1180b21414060104c0e1180b0280c020981c401180b0a814060104c0e1181585814060104c0e1180b0280c021784c0e1180005814020981c12117000280c020981c421170005814060101c401170b0280c020981c581180b0280c020981c181180b0280c0209a240e1180b0280c020981c241180005814060104c321170b0280c020981c82118
  | 9, 0, 2 => 0xac14060104c0e1170b0280c02099880e118
  | 10, 0, 0 => 0x5814060104c0e117
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 31
  | 4 => 40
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
  | 0, 0 => 0x5736dfbce5bdf5736dffdbb1eeff957e2bf29fe27957e15fe15ff0bffffff5dedddbffffffbf7fdfeffff240aef4841fff2481fbfc2205736dfbce5bdf030499d4ab1aafe6af1d74d7c5de6af1faf1ebf0f7ffffffffffffffff6f77fffeeffe55f8aaca6e89e55f855f856fc2
  | 0, 1 => 0x2884889000000102008047fffffffffffffffedeeffffddfc001b7e0006f7c001b6f80007bbe65438a2ca0e88654381438503c2a8c920431a420fcfb662b54e5507ffc903fff2107ffc920ffff08803540ea06b00ec3540f500f5007bfffffffffffff579b73addff77f
  | 0, 2 => 0xf2afc55653744f2afc2afc2b7e17fffffc8000807ffffff48802203cabf15f94ff13cabf0aff0aff859abc75d35f1779abc7ebc7afc3dabcdb6477b676abcdb1c6cff3bbab98001e720002b98020edd80003ffffffffffffc000020408020100000000000000a8648c52200880
  | 0, 3 => 0xf2afc57e53744f2afc2bfc2b7e17fffffc8000807ffffff48802203ffe481fff9083ffe4907fff84419abc75d35f177129872ac5af43dffffe51000100ffffe6a910044055e6db23bdb3b55e6d8e367f9ddea324810c69082a3248009138441fff240aef4841fff2481fbfc220
  | 0, 4 => 0xfffffffffffff030499d4ab1aafe6af1d609581966af1fa70ebb0d55cdb7ef396f7d5cdb7ff6ec7bbffffb6cfffecedfffb6bbfffe777fbeff77f7bff6fbeff3ffcffffbb2cb8d555ae4db2cb8fae3ccf8755cdb7e40004015cdb7fa4401100a864937109312a8649c72601888
  | 0, 5 => 0xffffffffffffffffffffffffffff957e2bf29fe27957e15fe15ff0b3578eba6be2ef3578fd78f5f87a06092c08c24ac06092389162557ffffffd77b776ffffffefdff7fbfffffffffffffffffffffffffffffff6d9fffd9dbfff6d77fffceee000dbf510b7be000db7e0403ddf
  | 0, 6 => 0x996c73512b132996c71670d725ae6ac72b4d71b266ac725f1eb078bffff95fffff93ffff9affffffc5ffffcafffffc9ffffcd7fffffe2abcb69c77ada9abcb6a26cfed5466af1d74d7c5de6af1faf1ebf0f55cdb7e5184d595cdb7fb66c5bafffffff2000201ffffffd2200880
  | 0, 7 => 0xffff3affffcbbabcd3956effb1effffffffffffffffc960ffff48a00c125811849580c1247122c4aaffff240fffc841dfb2483dffc220f2afc57e53fc4f2afc2bfc2bfe166af1d74d7c5de6af1faf1ebf0f7bf6481bff9083bf64907bff8441ffffcaaef6ec9ffffcd5fbfefe2
  | 0, 8 => 0x5736dfbce5bdf5736dffdbb1eefffffffc8000807ffffff488022033578eba6be2ef3570f578f5e87bfff240fffc8415792402ddfc220fffffffffffff894c39562d7a1eefbf7feab59bb6fbf7ff7cfbb7dd14586aa29626d14587d70e4783b9ab040d35c0419ab0483c7ac020
  | 0, 9 => 0xfffffffffffffabc92816efe9147fffffe98d2907ffffff5aa72a815cdb14f396f115cdb1af6ec7b85fff240fffc841fff2483fffc220543249900010054324e291004407ffff2abbdbb27ffff357effbf895cc000f3900015cc01076ec0001fff240fffc841fff2483fffc220
  | 0, 10 => 0xfffff77fffff6fffff7fffffffbfffffffffffff9950e458f144f28000001bfffbfc0000005bbfeefffffffffffffff579b73addff77fabcdb6477b676abcdb1c6cff3bbd46490218d210546490012270883fffffe4000403ffffffa4401101fff240a634841fff24816a9c220
  | 0, 11 => 0x2884889000000102008047fffffc8009ab7ffffff4880b75ea324810c69082a3248009138441ffffff28c26adffffffdb362dd70006df80013560006dbe00016eb8000000000000000000000000003ffffffffffffcca8420478a2411fffffffffffff51925024c9d228
  | 0, 12 => 0xfffffffffffff000499d0201aaffffc903fff654fffc920ffff48a37dfbff44ac4cb7dfbffbc75d96a00003500000360000328000001defdfbeefffeffefdfbfdeffffbfc4a619209581944a618a306b90d55cdb7e40004015cdb7fa44011019abc75d35f1779abc7ebc7afc3d
  | 0, 13 => 0x249800098900024a20000c441040800108200104080002040802af24811de9082af24801b3f8441fffe75ffff977fffe7ebffffe3df2afc57e53fc4f2afc2bfc2bfe17fffffffffffffffffffffffffffffffff4c69483ffffffad5395401aa07502500641aa07a803a8035
  | 0, 14 => 0xffffff9000100ffffffe91004400000000000000000000000000003ffe481fff9083ffe4907fff844151924086348415192400489c220fff9207ffe420fff9241fffe1107fffffcb283a27ffffff4e942f0bffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 0, 15 => 0x1020411000100102040210000406fbf7ffef7dffefbf7fffdfbf7fd5cdb7ef396f7d5cdb7ff6ec7bbeae6dbf79cb7be244191634411ca0000000000000000000000000007ffffffffffff800004081004023deff7e4000403deff7fa4401101579b6c8ef6ced579b638d9fe777
  | 1, 0 => 0xfff9207ffe420fff9241fffe11054649035cf654d464900932748a3fff6d9fffd9dbfff6d77fffceee000d3d00035be000d3780003d5fcd5e3ae9af8bbcd5e3f5e3d7e1e8000001672d6f8000000a558d57fffff95fffff93ffff9affffffc4ae6dbf2042224ae6dbfda322c95
  | 1, 1 => 0xffffff9000100ffffffe91004407ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffaef4a41ffffffdfbfcaa0df7eff9000100df7effe91004407ffffffffffff800004081004022af24811de9082af24801b3f8440000493000131200049440001888
  | 1, 2 => 0xffffffbce5bdfabcdb9d4ab1aaff957e2bf29fe27957e15fe15ff080000000000003f3ed98ad539541ffffffa256265ffffffde3aecb55736dfbce5bdf5736dffdbb1eef80000000000002a1923148802203ffe481fff9083ffe4907fff8440ae692c79ca4acae692bbb762557
  | 1, 3 => 0x6df8001bdf0006dbe0001eeffffffffffffff89106458d1047280003140000d1000030280000385ffffffa214241ffffffd628c8a00d503a81ac03b0d503d403d401e80000037fff7f8000000b77fddffffe481fde9083ffe4907f7f8441e55f8afca7f89e55f857f857fc2
  | 1, 4 => 0xfffffff9af9bbffffffff3d7e5eab9b6fde72defab9b6ffedd8f77fffffffe6be6eeaf36e758b5e87bffffff79cb7bffffffffb763ddfffffff900011bffffffe910044efffcb0bfff2907ffcb21ffff0a83ffffffffffffc82042041822410a864937109312a8649c72601888
  | 1, 5 => 0xfffffffffffff00000810e289a555e6db37fff7fd5e6d8eb77fddffffe795fff9d93ffe792ffff87c5fffffffffffff51925024c9d228041008808400904100c003000047957e2bf6bfe6f957e15ff15ff295cdb7ef396f7d5cdb7ff6ec7bbfffffffffffffffffb7bbffff77f
  | 1, 6 => 0xfffffffffffffabcdb9d6effbbfe6af1d74d7c5dc424140912340a0001b7e0006f7c001b6f80007bbeae6dbf79cb7beae6dbffb763ddf0000006defaff00000016af7abfffffffebbdbbb7ffffff7effbfdf7dfbfff7beffe2d32e75abdeafffff240fffc841fff2483fffc220
  | 1, 7 => 0x6fffee400000016effbb1000000377bf6f8000000b75ddd7ffffffe4000403ffffffa4401101579b6c8ef6ced579b638d9fe777fbeff77f7bff6fbeff3ffcffffbf7efdf77fff7ff7efdfef7fffdfffffffffffdddbffffffffffdfeffff240fffc841fff2483fffc220
  | 1, 8 => 0x32a1c5165074432a1c0a1c281e100000035cf6548000000932748a3ffffffffffffc2100a040912051ffffffaef6eedffffffdfbfeff70000002ed4ecd00000010e289a57fffffc9082807ffffff4a842a03ffffffffffffeaf36e75bbfeefea864932000200a8649c52200880
  | 1, 9 => 0xfffffffffffffa8c9281264e9147ffffffffffffc424140912340a3b77cebaeff2efb77cfd79f7fc7b10904082140411090400408c02047169eace5adf47169fdcbb1eaffffffffffffff800004081004023ffffffffffffc000322c08023959abc75d35f1779abc7ebc7afc3d
  | 1, 10 => 0x6fffeff00000016effbbfffffffc8840907ffffff48a222803540ea06b00ec3540f500f5007b51924086348415192400489c220ffffffd31a520ffffffeb54e5507d77f2bfadff27d77f15fe37ff8bffffffffffffc0000204993a450000000dfffdfe0000002ddff77f
  | 1, 11 => 0xf2afc57e53fc4f2afc2bfc2bfe12a1924dc424c4aa19271c9806223ffffffffffffc408120c4802111ffffffffffffff7dff7ffdfffffedd9206bbe420edd9241e7de1107ffffffffffff9140c4487144d2bdeff7f59cdd5bdeff7fbf6edfae000000510911200000020401008
  | 1, 12 => 0xf7bfdffef7fdff7bfdffffbbfeffbdfefff7bfefd1c6cceb75ddd7f3578eba6be2ef3578fd78f5f87bffffffaef6eedffffffdfbfeff732a1c5165074432a1c0a1c281e17ffc903ffff7ffffc920ffffddfeaf36d91ded9daaf36c71b3fceeffffffffffffffdfbf7fbdffff7f
  | 1, 13 => 0xcf5ebeedefaffcf5ebfdebf7ebf800000218d210000000012270883fffffffff9483ffffffffff95400000000ca0c8800000001850342fffff77fffff6fffff7fffffffb80036fc000def80036df0000f77fffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 1, 14 => 0xfffffffe53fc4ffffffffd2bfe17fffffffffffffffffffffffffffbf7cebbfff2efbf7cfd7bfffc7a24418a2880688244181430401c2fffffff9af9bbffffffff3d7e5effffffffffffffffffffffffffff7dfbfff7befff7dfbfffefdfbfe000000000000000000000000000
  | 1, 15 => 0xfffffffffffffffffffffffffff80030d4000c4d80030da0000f077ffffffffffffffffffffffffffe4503080ca0c8845030101850342ffffffff7bff6ffffffffdffffbaa1924dc424c4aa19271c9806223ffffffffffffffffffffffffffea860007108000a8600832600000
  | 2, 0 => 0x32a100165040032a10001c281007d77f2bfadff27d77f15fe37ff88104022021002410403000c00011dfbb6cdffeceddfbb6bbdffe777ffffbeffffeffffffbfdfffffbf80000d400000d80000ca000000755cdb7ee29666d5cdb7ff4e4793be75faefce7fade75fa7ff977fd7
  | 2, 1 => 0xfffd327fff432fffd355ffff31affffffffffffffffffffffffffff7df8ebf7be2ef7df8fd7efdf87aa64dae78c37aca64da7fb163dd70004960001256000491c00012ab8420100084010042010000220083fffffffbdff7fffffffffeeffbffffffffbdf7ffffffffff7efdff
  | 2, 2 => 0xf7bfc57ef7fc4f7bfc6bffbbfe17ffffffffffffffffffffffffffd5cd86af39626d5cd87d76ec783bfffe75ffff977fffe7ebffffe3dfffffffffffffffffffffffffffffffffffffffffdf7fdfff7fffffefbf95fdeff93efbf8aff3fffc5fffffffffffc9ffffffffffffe2
  | 2, 3 => 0x1104822a21222510483860c03011ffffffffffb77fffffffffffebddf7efffdefbffdf7effffbf7efffbdfefff7bfeffbdfeffffddff7ffffffffffffffffffffffffffffffffff714b337fffffffa723c9d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x330079c641c703300ffdbb0e67f807e03f01fe07807e00fe01ff000ff6de01ed8d80ff6ff800fc66607e00000f000007e000000780000330079c641c7030000c0030001e6071c30c1c1c66071f8f1e1f0f00fc01e71f071c0fc003000f0006001b000006c00001b0000006300
  | 0, 1 => 0xfc02487f849c9fc02401ffc0e667ff803fffe0e3fff8006fffe000c003ffe000fffc003fff8000fffe67e38f3cf8f8e67e381c38783c3fccff8639be38fcffff3ffcfffe7ff8003ffe0007ff8000fffe00003fc0fe07f00fc3fc0ff80ff007fffffffffffffe079b618007e333
  | 0, 2 => 0xf00fc00003600f00fc0000031807fffffc0000007ffffff00000003c00001f800703c000007f003981980000c30000198001e3c781c0c03cdb6007b63603cdb0c003f1998198000e320000198000edd80003ffffffffffffc000000000000000000000000001f8649e7ff81ccc
  | 0, 3 => 0xf00fc07e03600f00fc01fc031807e07fc00000007e07ff800000003f00001fe00003f000007ff00001981c70c30707000186000006030ffffc00000000ffffc00000000001e003003c00301e0006001e000ff33fe18e6f8e3f33fc00913c661ffe00000f0001ffe00000078000
  | 0, 4 => 0xfffffffffffff030000c0030001e6071c000181866071f8000180c00cc01e01800180cc03ff0ec381fffe00cfff800dffe001bfff8003f00ff07e03ff0f00ff01fc03ff81860e0010c3001860e78e3c67c300cc01e00000000cc03f80000001f86493ff09393f8649e7ff81ccc
  | 0, 5 => 0x3fdb79c7f7f703fdbffdbbffff8006c00e01be00006c00ec01ff000030c0000c0c00030fc70e0f87806000c00c000c06000180060003ffffff807b636ffffffe003f199fff803fffe0e3fff807ffffe733c0ff6d871fd8d80ff6c376efc666001fffff0fffe001ffffff87fff
  | 0, 6 => 0x303c719e071f1303c7021c030786600e3f0c03e3e600e07f1e00f0ff00001fe00703f000007ff03981f81f80ff07f81f81f803ff87fc003c24980789c903c24f2003ce6666071c000181866071f8e1c1f0f00cc01e01800180cc03f800c000607fb6f000000007fb7fc0000000
  | 0, 7 => 0xfffe387fff83803cc300003f0187fffffffffffffff8000001e0003fc09398f8203bfc0903091c0007ffe000fff80019f80003c7f80000000001c001c00000001d800e6000000000000000000078e1c070333f000187e00033f000078ff0001f81f800006c01f81f8000006300
  | 0, 8 => 0x1c001c000000f1db80e667fffffc00000001fedff000000033038e1860e0e33030c078f0c061ffe000fff800007800000078000fffffffffffff000c3000003018679f1fc03181b679f1ff001980cc000000000000000003c70e03819980000c3000019800003c780000
  | 0, 9 => 0xfffffffffffff03c0000003c0007ffffff1cdf1c7ffffff12278cc00cc00071907000cc00076ec3981ffe00038f8001ffe0003b778000fc32498000000fc324f200000007fffe0003db007fffe00001f8c000cffe0719f8e00cffc076ecc66007e00038f800007e0003b778000
  | 0, 10 => 0xfff0067ffc1c6fff000dfffce61fffffffffffff99f8e070e1e0f0c000001ffffffc0000007ffffffffffffffffffffff9fe1848fe333ffcffe63fbe3effcff0c247f1998066d8000db180066d8000078cc3ffc01e0000003ffc03f80000001ffe000c730001ffe00004898000
  | 0, 11 => 0x7f849c90000001ffc0e667fffffc001b1b7ffffff00018ccff03fe18e0f8e3f03fc00910c661ffffff00c000dffffffc0060003000fff8003636000fffe0003199fe07fc31c1f1c7e07f8012218cc3ffffffffffffccfc000070f0001ffffffffffffff99fe00489e330
  | 0, 12 => 0xfffffffffffff000db0c0003199fff8003ffe4e4fff8000fffe73300cf0de000c0c00cf0ff8000c06007e07f00f807e07e07fc007803fcfcfbe61fbe3ecfcfbfde3fff9f80061800018180006180000180c0000000000000000003c00000001981ff0c307c71981ffe3c787f3c
  | 0, 13 => 0xff98003ff9000fff20003ffe1860e0010c3001860e0002060c03ff3fe18fef8e3ff3fc0091fc661fffc70ffff071fffc7e3ffffc3cf00fc01c037c0f00fc01d803fe001f803ce3e0e381f807fedde733ffffffe006d8c3ffffff8003c6601fe07f00f006c1fe07fc0078033
  | 0, 14 => 0xffffffe380808ffffffe24400007e012431c04047e0120012200003ffffe1ffff8e3ffffc07fffc661f98000c730001f9800004898000fff00061f8000fff0001e3fc0007fffffc03c3037ffffff001e0c0ff03fe1fe0ffe3f03ffc7ff0fff9ffffffc3f7c7dfffffffc7fff3f
  | 0, 15 => 0x3030419e041c130304021c00060679f1ffef3cffe79f1fffdf9f3fc0cc00071907000cc03c76ec399806600f38c838e066001c30600c3000ff80003e38000ff0000031987fffffffffffffe0120012200003ccff1e0000003ccff3f80000000001b600006c60001b6000006330
  | 1, 0 => 0xfff2487ffc808fff2401fffc0007e67fc3fcfffcfe67f80ffe7fff3fff6d9fffd8dbfff6c37fffc666001f7c0007c7c001f7f80007f3ffc0e786383838fc0e7f1e7c3e1e0000000e320e38000000edd8733fffff01fffff03ffff007fffff8006600f000000006601fc0000000
  | 1, 1 => 0xffffff807c007ffffffe003c001ffffffce3fbfbfffffffeddfffffffffffffffffc0ff6fff6efffffffffff00f0001ffffffc0078000cf3e3f8000000cf3e3fe00000007ffffffffffff81f8007001e000c0f000001e00000f0000000f0000000493000139200049e40001ccc
  | 1, 2 => 0xffffff9c641c703cdb0c0030001fe07e43fc1fe47e07e00fe21ff000000000000003f3fffcfff3fff9ffffff0006061ffffffc00060300330079c641c703300fe003000180000000000000018079edc07333ffc001fff0003ffc000000f000006600c38c800c066001bb760003
  | 1, 3 => 0xff80003ff8000fff00003ffe7ffffffffffff81980070c18030c00071e0001f1c00070380000787ffffffc307071ffffffc40860300ff00781fc0070ff00fe03fc0078000003fc1ffc0000000ffe1fff3ffc001f9e0003ffc0007f0f0001e01ff0fc07ff1e01fe03f807ff0
  | 1, 4 => 0xffffffe183838ffffffe00030180180030e300e3018007eedd8733fffffff860e0e00f36c30000c061ffffff38c838ffffffffb761ccfffffff800003fffffffe000001ffff820fffe0e0fff8201fffe0303ffffffffffffcc3070001030601f86003ff08383f8601e7ff81ccc
  | 1, 5 => 0xfffffffffffff00000001c3c1e181e6db0e3fbfb81e6d86eddfffffffc01ffff071fffc003ffff0187ffffffffffffe019b600001e3300ff00f81fc00f0ff00fe03fc007f807e03fc3fe4f807e00ffe1ff300fc01e71f071c0fc03ff6ef399fffffffffffffffffb61bfffe333
  | 1, 6 => 0xfc0ff87f83ff8000db00000319866071c30c1c1c6607180102180c00036de000dfdc0036ff8000fffe06600f380038006601ffb701ccc0000007de79ff0000001fbf3e7ffe07fc0001b187e07ff800018cc33cf8fff79e7fc0c30c3000cc067ffe000fff800007e0003b778000
  | 1, 7 => 0x7ffffc00000001fffffe00000003f33fe38000000ffd9ff3ffffffe000f8e3ffffff8000c660079ffc00f7c7c079fe18007e333f3cff67e7bff6f3cff0dfc3fff981e6db003db1b01e6dfee1dffcfffffffffffd8dbffffffffffc667ffe00ffff800fffe001ffff8003
  | 1, 8 => 0x3f1879c7c7c703f180e183c1e18000003fcfffc8000000ffe7fff3ffffffffffffc3300c000130061ffffffc7f7c7dffffffc48fe3330000007ffcfcf0000001fffcfe7ffffffc10c3007ffffff02060c03ffc01ffff071c0f0003000f0006006003000000000601e40000000
  | 1, 9 => 0xffffffffffffffcc0000244c0007ffffffffffffe607180102180c3f33fe18e6f8e3f33ffc79f3fe79981c70c307071981c6004086030030006006000603000fdc3b0e07fffffffffffff8007f8000018cc3ffffffffffffc00070380000787981c70c30707000187e38707c3c
  | 1, 10 => 0x1c7f7f70000001dbbffffffffffc0cc01c7ffffff002600c00fc0de01f00dc0fc0ff80ef007fffffffc7ffc7fffffe1c48fe333ffffffe398000ffffffe244c0007e07fc3fc1ffc7e07f80fe21ffc3ffffffffffffc0000000913c660000000fff838e0000003fff9ccf
  | 1, 11 => 0xf00fc06003e00f00fc01e003f807e01243fc04e47e01278ffe07333ffffffffffffcc0c10087000181f81ff0ff07ff1e01fe03f807ff0fcc0006398000fcc0001e7cc0007ffffffffffff81e0c06001e0c0fccff1e018d81bccff3f800cc60600000038083820000003b701ccc
  | 1, 12 => 0xf33fc7fe67fc7f33fcffffb3fe7f99fe3ff33fe38186c0600198c0f3038e1860e0e33038fc0000c061ffe00f00f000dffe01fc007800333f0079e7c1c733f000e1c3c061fff8003ffe0e3fff8000fffe733c0ff6de01fd8dc0ff6c3800fc667fffffffffffff9f9f7fbc7fff3f
  | 1, 13 => 0xcf0e3e61e383ecf0e3fde3f3e1f80000031cdf1c000000012278cc3fffffffff0003ffffffffff00000000003cf8f8e000000038783c3fffff67fffff6fffff0dffffff9800003c0000e3800007f0000733fff3ff9ffefffbff3fff7ffffffffffffffffffffffffffc007e333
  | 1, 14 => 0xfffffffe03fc0ffffffffc03fe079fffbff3fffbf9fffffffdfffff3f38e187ee0e33f38fc78fff87806600f38c838e066001c30600c3ffffffe183838fffffffe3c3e1e7fffe3fffffe3ffffe7fffffff3c0cf0de719c7dc0cf0fff6ecf9fe07e00f00f800e07e001c0078003
  | 1, 15 => 0xfffffffffc1c7ffffffffffce6780071c0001c1c00071f80001f0f33ffefff7fffff3ffefffefffffe07830c00f0c0c07830180078303fffffffe7bff6ffffffffc3fff9801800ce020e08018079edc07333fffffffe0ffe3fffffffff0fff9f86000ff08001f860003ff80000
  | 2, 0 => 0x33f0001e7c00033f00001c3c0007e67fc3fcdffc7e67f80fe27ffc030c026061002430c03c80f000199f9b6cc3f6c6d9f9b61bc7fe333ffffbe7fffe3effffbfdfffff9f80001fc00001f80001ff000000fc0cc01e00000000cc03ff0e03819e61f8cfcc7f8de61f81bf867fc3
  | 2, 1 => 0xfffc307fff030fffc301ffff0187fff1fffffcffffff1fffffff3ff3cf8e1f79e0e33cf8fc7efcf87806000c38c038c060001bb061cc3000db60003636000db0c000319986601c00cc01c0660180002600c3fffffff99ff1fffffffffecff9ffffffffbcf3ffffffffff7e7cff
  | 2, 2 => 0xf33fc07e67fc0f33fc01ffb3fe07ffedbffffbfbfffedfffffffffc0cc00071900000cc03c76ec3819ffe000fff8001ffe01e3fff9c0cfffff87fffff8ffffff1ffffffe7fffffffffffff9e7f86fe1fffcfcf3f01f9eff03cf3f007f0fff81fffffffffff81ffffffffffffc0
  | 2, 3 => 0x3300821860202330083c78f03819ffffffffff071fffffffffffc3ccf3007fde41c7cf300fffbf0e67f807e03f01fe07807e78ffc1ff33fcffffff9fffffcfffffffcffffffffff0000001fffffff8701c0c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 109 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 109 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 286 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 286 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 286 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 286 then wireAt i else 0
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
  | 5 => 2
  | 6 => 44
  | 7 => 756
  | 8 => 655
  | 9 => 28
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x68be98cf557022a8
  | 6, 0 => 0xed311dcdea6111b4e7d29980e68c085ce2acd8fbe043718ddc0ba569db61b052d690940ed4377066cadb4e8dc6e5f21dc28d71cabb7508cdb5f470d6ad4e36c1aa75ff77a72bfb1aa301c7e6a29d2afba034275792f51e3082b5c2807df282935ab6fbef5899f1c1585dd847528ad37c4ee476cd4a16ae2d48012c1445340e1f43b99b6d412152cb3f5631ab3b66347633b6e93b264f979617facf340dd5b3ba0cf009a60adb091d09ab9d5c02d2952d
  | 7, 0 => 0x18de981818a974001866f37617e67a60175861371720c0661700d23a169b127516737176165ad6cc15ceaad414f4073814c5b4c514b2d46a14445eca142b73981404aaa313e77ce413a9910b12e2719812d31a6712c994d3120d0f3e11b81b06115d2bf21145b3e510ffcc9c101631ce10138c7f100a20cb0eb046160e529aa90ddd04c10dd284ef0cd661dd0c51f0e90c50b1400bd197cd0b81e4470af51e0309f2ad4309d1cbb009a77f1707eb0ef10796f16d07441413071e734d06702c4b05d6b1d205af99e505adbcb60587632c0559ef3a04eaf06b041708a303f1578502dd727602cb6a39029b16b601f7827100d4f4d80075054a0074be3a006590fa
  | 7, 1 => 0x2fc963242f89bf642f2ce4cc2dd621082dd03e132c6d3bcb2c5edd722c59084e2c21148f2c045f422bac924d2b8f25252b41ce8e2b30777a2a9d14172a61419529cea10f29689b0728e7c89828a985ec2890f6602879f2b52866c5e22803e99a2786bf9e26bde4b624a1ae6b2460eddc244f18fe23f4269a23daaaca23981680237cdf75231151c222ee679722b6e41b22776461225eb2ef2199a33a21955250213bbbe8206a9523205e06a11fc761ff1fab9c821f84e77c1f61a33d1f3b29621ed7b4ba1e8327411e419d601df284521dd253aa1cbc460c1cb79d901bf9c2941bf5e1041bda33fb1bc2a1191b2430691a8af6b419a37236195bc1fb19011df9
  | 7, 2 => 0x4896ed0a48471d16483e998a47690df2472b46ac4713196346cef281463e2f8c45ec0c41450f31e6446cccf2440954f44361a93f42f0e936428bfec142843a2242315828418fb1e94128b85840f555e240cb0ceb404af7313f2839c23f1495483e6a1c753e37de0c3e2400eb3e09836d3e05ac293e02b9c43da1925e3d6d90453c0edef13be2130d3bdd40a63bcb07e53b77e5f63adea3863a8aed1439db9451395d73d2390aed1838b0b17a3812d84c375336a0360fe99035b22631349c32e33447ef07341521d833a2557d338ca3333374073f335a973e331f0b9c3283629332794d97321b92e7311bb38730be633530790b92305d900f30166e863000cc94
  | 7, 3 => 0x5ab0ddec5a85d80d5a7c5bdc5a25d2055a1db2ef59c7dc1a59beda5659b50b9859b2f5d35923a62658d6503157f528ec571c0e9656fee7b256923764562564d9560ff16e56090c6555fc400455e8acb955e5f96d55cf86e7558e6c9d5561def5549072755489188853e2c5295391adec531b31dc52eae2e95283250452775c4e52313ac05205269551803d21512e1e7d511d87d051130c5b50fd552950984c775084811c506e1bf9500991ba4fa73e7e4f25f3274ec464284ebea1d94e520b5f4e3b135b4e2db7b74e26fee24d706c1e4c761c6b4c6ab4684c30b8a94c1cf48f4aae21e24a5068994a4e790749da3a1a49c47349496ad4d2494d308d48a6f855
  | 7, 4 => 0x70f2bb8470e28eb7708c04e06e295eb96e1219f96d80e6b96d80bd476d035f566ce4cf136c1d50d16bfe34726bf320536ba5a53a6b952bdd6b1180626a61d7f4699823836985103f695fc0e768d49d9f6810395f6805d10f677801c766daff706697757f662b2c41662799f5659b0385653497ab6524d4b464e4a61b64cfab4a64ba5b5864b776ef64b2fce3647e4f7463e9474d63e67dd563e0daa3639f37af638bf39d6380c29a633afe7f62981dbd628b827362198d1b61c56d4a6145a553607ac5af6075211c606bfc41601628c45f8fb3395f722f0b5ed8cf1d5ebc5bb65e542e935e1597525e0928005e0501665d514b225bcfa0de5af9b9cd5acaf7bb
  | 7, 5 => 0x840fbd9f83e9d2f583d55b4e83b5fb2483abaf398395fa128323c83582fc66b882f7c01a82c033d1828f9701828103d2826003ca81412754813cd66a80b062337fca414b7f962de77f7740317f1d50387f0541c27e2162c47dc0c5337d6d98b07d5f779a7d4c2e8a7d44022a7cfd474b7cfa965e7cc6eb497c5d75767bf0e1537b92d5907b6057077a4dbe1a79da405178a24d63786f45397842c00778273e62781e80ad780f5ad77802883377af1fef779110357787a42877564bb97713c9a17654765275fc96b075f9ddf475ddd2ff75dbf21975d861e67595b2317480cfe873fb52aa73bfa58872cd1a4d722f1a6071f93285715feca8715367b170ff8aad
  | 7, 6 => 0x9b97af869b14c1819ab3a5e799a96ef6996006bc98ff66e498ede31198b731ef988b170a9805368397332a1496b50f789677aed4966a7ec496673857961fefa29603d67795b05fc195099b7f94b41c9b9487959f943088ac93c5aa7593b6f3a19344488f934384e792f51e3091e8810f91c34b28913362cd9113a2ba90fffff890faa97290ca6f0490a8663e9058e3418fe67b148edc28b08e758db28e40b9f28dfc33d78df3f5888da15e9c8d9ed34a8d025f3b8cd964bb8c5bedf68c2d62ba8abfe65b8a965e518a89fb0789a4f14a8952466988edf03288db1f0e88d964438896c6c187e6404787a8d57085ce54ab85ad787d858d57f885325e86848f9194
  | 7, 7 => 0xae536968add406afadc0bf04ad55c482ac9d4b7eac970a52ac52b293abf300d8ab7f581faafa63baaab77baeaa6898b7aa1af31aa9cfe486a9769521a872fa8ea8564541a84eb3eaa84c7657a80f07dda7a34756a73b2015a70b66daa6a1fa46a68b9523a658f42ca610798ba5d20994a5c41861a5b70c88a5475634a5436c51a4d32d8aa46f8489a46c77f8a454e127a3aa845ea357db3ca2939595a28a4511a23a6db9a20951b7a1dc9d88a1a089eca18251f9a17fdd7ea11191f4a0f73425a0d8e4b1a096083ea06de1c39f884dfc9eb466349e36c5729dede79d9d65f69e9d30928d9c5c98c19c54ffba9c542b6c9c0371299bfd82819bfa3b6f9b983eae
  | 7, 8 => 0xc1609695c14fac5fc11baa46c10e3cb7c0dd8786c0d4ca20c047c27ebff17c52bfcbdab7bfba1f23bf9620bdbf5a0d45bf2e94b3becab730be8e421abe2a3a58bde1f5c5bd816734bcf8789abca68e0abb396065baf17c84ba94c3b2ba3d9ccfb9ff00ceb9604032b92198a4b89a4bd5b7df36a2b7ae08a2b777c4cfb75a3104b73af671b710088cb6983ed9b678c9cab6595b28b5b41ea3b4d9d4e0b46c7d36b45d2689b44c6f97b398956eb36ec44cb2df2d80b2de4f3db2dc8055b2c888ccb2998481b218955db188dad1b17be717b100fa23b09e25f0b099d506b0616476b023b70cb01b55ccaff01394af489187af16551daec08c48aea20834ae7c3ac0
  | 7, 9 => 0xd6aa6eaed5669d3bd4f474f5d443c86bd3cda65fd2f4a8c9d23122e5d1e92d5cd1d9204fd13922fdd130158dd1154594d0d7dc28d06dac55d02b0a51cfddd77ecf007eb0ced50b03ce143b7dcdd53e1bcd679067cd5ae5fbcd53c50ccc85fe7dcc2e2b6ccbf53717cb77d926cb214f4fcad960adcab28e00ca0578e5c9c08c47c945605bc926dd4dc8ec387fc8bc9a67c861f688c829e1b2c7bf2e41c7a5d554c76ff2e0c71fac89c70458cbc70007e1c63a18c2c5c6048cc5bcbad1c56630fac56497b8c506b13dc4d6d259c4cb2b35c49de94bc47926ecc473b8cdc3f91132c3e25d53c325296ac320d880c2ad8d95c2931cfdc21c33c4c213b17fc1ef4465
  | 7, 10 => 0xf0b17957f0af8180ef707ef7ef2f28daef1f004cef1ce00eee5af4e4ee232b98ee0d1c3aedbd5e8cedb1d2a7ec951fcaec214fa1eb4ff979eac088c8ea4e01d6e9d2a346e9c6fc6ce9a9c4c8e961c1b9e90ad821e8adb58be89fd68fe88adf22e7e832ffe7dad2e7e7b68715e7876fb1e6995d45e575d4bfe53bde67e47ff537e3cd5a8ae3aa4360e3a7b7ace353c64ce34fb9cce135bd76e02ea024e0277a65dfb3d40ddf8152ffdf186f9bde6b731ade2a75dddd568e15dd4a099fdcd3cf97db8b9fa6db17a115dae8fa02dad51e53da93d699da208f12d994136ed969bdaed91e700dd9153944d8c8f5ffd85bfd9ed7bdbfb5d74b9fccd6bffdf6d6bf9d92
  | 7, 11 => 0xfff47b90ffd7375effc7040affa11d82ff744fa0fe702171fe45f0f3fe4105c2fe3e28e3fd75e451fd5d2f32fd28e004fbaa49f4fb3a3c78fb3a3182fb35be29fadfdbfffa89f122fa87ee04fa7b3f14fa7ade33fa61d661f9ff19d6f951264cf83246ebf82ee9e9f821ba8bf7d58224f7335d8ef6d84120f6955893f687e403f5edb246f5e18264f5bee625f574474bf546e5a4f4eaee5df494a606f490a8b8f482c93ff3e928d1f3bf6d37f3bcc0f0f3991c26f264f621f1e87b9af1b528b0f19d3487f19545e5f1900529f0b53a11
  | 8, 0 => 0x179e92531795e89717200d3a168f19c1166637bb165c071915fa284515ecdf7b15c9f8f414a557e013d5d67113741cbf12afea60127e08431203cd3d11f56dd8118dea8810fb98ac0fccaf800fc3b1df0fb337cb0f06994d0ebc67fb0e6d5e210e0815b50dd52f760d82bce40d552f9b0c773f860c0d30c80bfe0a830bec28f30b0609310ab35a530a944c7d0a6e173a0a1fa6d609d68ccf09b19a350833f08108194032074f616d06f173f90674480d0630f1ee04dcbd2404d926380449746d03f7cd4703c2c1ef03b7b653039fa6b50335e21d030fadac02aad2c502364b0c01f7827101dbcf08019a688e011ae94c00e490f200be36b10028e6e6002734cd
  | 8, 1 => 0x3674907336703f8936650291351f28e73517af4534f2412834d4c7a5345e83af3396ca93326090e231e4c1ee30f8a7682fb62c572f5549492ecb0af82e8161812d8ab2772adb030f2aa9980d2a709c152a6313172a4383fa2a2fc9032a134ad929c14690299e18fb2946da2728c93b4a27700177276d1af32651bd622629e4ba2617efd525d8f38525050bbd2406283b234f5f792337f35b231e9d2122a83ace224ab559224177ba20e76f1520d44a15207832041f1de2f31dedaf2f1de7d8d11dc9027c1d4ba48b1cf51ab41cca14431c4f9d401bfa5e071b676a4e1b5837d81b23c1681a97e4a01a8a871e1a23b76719cec221191da05118391aa417beeb92
  | 8, 2 => 0x5259d3f651e8ca485146eedb50a5f51e4fd860234fb656414f7001984efcab694ef8d9b44d582e4a4d1f0d0a4beff0934b7de2204b68370a493fdda948dc8e6448c49ed047fcc98a47aa8650479eb2bf4747e7a84729fcca46710d20460f73274575e0da455463f4455186bb4518904744fa1db344e8ce4a447cadc94464ac9d428905764273a13c426ce242423f6bc241a5e6104127055140fbaa5140f0ab7340c7e707402ec0493f3c68383e70b6583e5b36bf3e1d5bad3d5b38783d421e443cecc7523c82caf53c4fa66a3c1a0eb13b7a38d33adea3863ab903833a93fdb63a18cd32394fb8b438b598033794f8c7378e462f376d5ad836c157f036b8da2f
  | 8, 3 => 0x69a020e96990f250698745fb6905f1de68745794686b79bd67fd978d67a27639676d939b670c27f9666135b46633c4bb658d4dec6589e6d0653f837665241277650d018564fe0ced640af82f6400e06063e0daa3632cf898631141836256236e623d59bb615fcb715f4adbd55e76f40d5e48a0085e46c38d5e10b92b5d5d45e55d220a4f5cd9d4965ccd19515c435a695b104e755b0571925ab1743c5a3189ca5a1e39ba59beda5658afec95586cdc5d5843cc145783654a573356b75709eed657071c3856f6dacc56cab36256bc14ea55eec6f455ca6f1f54faa4b654b7c9be549db724547a381d53af9a6d53a138d5536d36bc53064a7252f4ce4052d9dbb3
  | 8, 4 => 0x7eb028c67e66cd0b7e4d01797e439ce07e29b6107e29734e7df89e587dbe67387d7af2fe7c5139427bf5a68f7ba151157b71e4607b6994847b4f81ea7b0410d47a7d51517a73dcc57a72d595796cd8a3792ebd0677666fac775fe21d76f5200b769239d87656ba3b75ae762f75a33844757c98e97546e97a7506df3b744b2fc673f5bfea736d6e9f73691db57304fa8a72f0848b7276fc04716e180b712e11c771246430709f29e0709007b36ffb47d66ff842d26fe334a96fdeeb236fb267426efb5b9c6ecbe70b6dd35ccc6dc9ac696dbc2b046db13d6a6d7021b16d3d86646cf810de6ce1db266c2af9786be59fe46bdfc9916ba28d866b75ace06b6945db
  | 8, 5 => 0x97628b17971576b396d0746a96bfd52d96a4d8cf9615928f95cf9faa95beaa3695a5e4029403e07a93ef512a93ed392e92e93b1e92b76c1d924c0e4492271bc392251e769036465c9016997d8fac24848fa7fb968f7e68f48ed83cbc8e6174548dcdc0d78dbb17a38d9ed34a8d7050208cf9d90f8cf5db518cbc55858ca08ee28bfe1f158bd5dd3d8b313f378a80765f8a59084f89b41fc0898adeb0878f7c00874dc0b6873abcfc869920c385d3a58185d2e5c484c9034d84be5e83848e733983f51b8583a757a58379858d82912c53825646de81a96b4a81825f16815d8ac980ce378f80bf2f2980808c41805cdfa17f85e4ba7f4e6f717f3ab4d37eb1fcf2
  | 8, 6 => 0xb229dd29b1fbc708b07cfb78b03aa971aec60e88ae13f666adda541dadb40031ad50cfe1aceab540ac905a35ac857047aba72f48ab8343f3ab623f55aaaa1b96aaa0bd87a9244f92a9167427a8d2b317a7b45779a7a3524ca787170ba7451c10a7325707a6c36e48a6132c8fa54897d8a4dee54fa4219285a4050625a3bc95ada390573ea22ad984a1f93924a1dd5d1fa1af7b6ca0f9be8ca0580e3aa02f27bea025d6c4a01ea3699fa8003b9f8059509f7083209f665d639efa078e9ea809f79e7fde839e6b37349e2ebeaa9d88b8ae9d7dd3be9c702a6a9b983eae9b1796dd9af4a6149ac5a49b9a6fb1559a1ae87b99f3538199a889eb991d9b8b988a940b
  | 8, 7 => 0xc93813c2c9142890c894752ec8056c20c78ef939c78e6c5ac74fc98cc749d4ecc5abd254c4fea445c4c3a943c401c7bcc3c94e1ec397ce49c2e67cfec28895cfc24a4dcbc23db30dc1c961a3c1c7c6d9c1a17268c1162fb5c0b1d38bc0847af0c06a8db6c036677ebffa6377bf043721be91d0bebe9151c1be46a967be3cff8dbd29a123bceb6dddbc61b383bbe65413bb73ec4ebb055daabaf6b536ba1e598ab995bea1b94a71c2b91526ddb907877eb8d96746b8c5c946b8a6039ab87c35b6b84fe4f7b7f3667ab7304f88b6e81122b6c6f64cb6b87180b5f3d32ab5416367b45f4dd8b43e4dd5b3a73663b36f1e86b34c7600b2eae545b29d1a79b23fc7a6
  | 8, 8 => 0xe2b31bb3e2699555e1c2d238e1b418c1e1777f9de145aa89e0d02450e052c65fdffc3c88dff6d8e6dfb9ecf3df995cf2df752a01df632782de410a85de08ce13dd2676c2dcdb46dbdcae7700db9cc1d4db9571fcdb78bcafdb22e5a3db1011a3da3bba91d9ce1a0cd9859841d8a178c2d8a058a1d85ec19bd7a73494d76b586dd7575791d7202886d70629ebd56e1b5dd51ac2fbd4cda1f0d4950c5cd4029aa7d3803890d3360f72d2ef6187d2cc32a8d170931fd12c9509d0a58c92cf2bfc21cf1ff9efcee4c0d7cea2770acdfdc547cd75390ecd087d4bcc72b8d1cc2fba9bcb56f0a8cb4cccc0cb0a7545caea6e3dcad798a1caa8a944ca5ab8dac95f5877
  | 8, 9 => 0xfb7f6cb6faea3f8cfae06f9dfad91c3efaa33a0cfa3b72c5fa227f4ffa15893bf9cf5244f9305a69f8df323ff886cad6f8213c27f7e6f7f4f71737b6f65a6128f644a5d5f6434feef6201f8df5d284e5f59dd27af589f083f50052a3f4ea3e47f4d53b27f4062968f3f7ad9df3a65cd3f3481209f1585dc2f11ca230f110d2ecf0cb414af09436ceefced22eef56e089ef463ff4ef3b14b5ee43f5cfee40ed3bed4cb68ced407379ecc251f9ec49cb77eb6e52dfead33249e9b0e5b2e98d012ee93f53c7e90c618ae83dbd95e7b46f4be7919837e682d354e65b423de5c574c0e5b3348ae548998ee5439b84e48b24f7e3e7eb29e3db6be9e3bc4c74e39c45fa
  | 8, 10 => 0xfff93da4ff6abe67ff51b11bff4ee851ff1600c5fea82cddfe9a5094fe803dfafe1aa226fd95197efcfd74c7fc959272fbdf11d5fbd7cab9fb8c9ad2
  | 9, 0 => 0xf98822def7e6f7f4dec9a6b6d54d50f2d292fa8ecd3d5fe9c2f82f95aa83b7faa68b9523904481bd7b9511f56992b6f763e0daa3506e1bf9475dbbe83f2081f13d421e44343d60ba31caa44b2efa42272eaf124019d9378515d5932113753dcd12859ef00ebf39420a79ceff0542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x2ea32a0080800004160145300
  | 6, 0 => 0x3002a901000018c41480c03004028a600000051441200000019040101806218c514c000320c028a60001816014530000c8318a29800070159100c000300a0a8a600001e60145300000019040101800018c41480c0230c0192600004016540300008ca8020180006418c514c000000c620a40600006310520300c0318a29800070145048c00033864a8a600018002945300000000000002000008420080c00000000000200000000000000003002a9010056184324c000230c2192600000006055202
  | 6, 1 => 0x20b00a2980000018c41480c0000c00aa40401800394530000e028a031800071101500c000000000000020000500402000000100421018060184324c0002b064a1a600019063145300
  | 7, 0 => 0x19262900000008051480000000021820600000380a20000001020110000001191008000000000000020000001051030000000000038000000000000000000000000000000000004000000000003800000040040c00006c908400000000006103000001c0310000000c104880000000000000e00000000000000000000000080000c950080000006480c400000000000009000000000003800000650080000000000000400000000610000002b20110000000000000100000aca08400000000000001
  | 7, 1 => 0x380000c90088000000c628a400000000000002000000000000000000000000800000000000c00000000000700000000000000000000000180000a2824400000056484200000000040081800000000001c000082a084000000000000070000192a4900000000000001c00000000000e00005608120000002b0031000000000000010000005024400000021484200000000000003800000000000400008c1924000000000000060000014a2900000018432480000000020a206000064145200
  | 7, 2 => 0x42081800000000001800000001420400000388120000000000708180000d810480000004002440000000481620000002b2201000000158324800000000000006000000000001000028040900000008020480000006490a4000000460c9200000000c4090000000000084080000c220240000000000000300002b060900000000002840c000000000012000000000007000000009081000000a0588000000a2a0240000000000000400000000000000000000000040000c620240000000000a103
  | 7, 3 => 0x3800001240480000000000c20600000000610000001b242100000000000001000000000000600000000000000000000000280000c950080000000020a20600000000000700000002608100000c901880000000001c2040000165402000000014809000000000000004000020880400000000012102000000000003800000000001800000000000e00005140220000002b20110000000000184080000000000000000304162000000000000030000000000018000005024400000000000006
  | 7, 4 => 0x5080000000041440c00000000000600000480220000000000000380000000000080000a280c40000000000000500000000708180000001544080000a0080400000000000007000000407100000000a0088000000000000080000000c8103000028001100000000000001c000000014206000000000003000000403100000000000000400000000000e00004644020000002304290000000000000040000c4202400000004816200000000000003800000000000000000000000e000000100103
  | 7, 5 => 0xc05100000001205880000000000000c0000421092000000000000020000184404800000003280400000000000007000000000003000004151480000000000000e00000000a1020000004a4900000000015440800000502c4000000200812000000000200800000000000004000000024206000000000000000000028081000008005880000000100c400000000084103000001ca2900000000000001000000000000e00006050420000002b2011000000000000008000000000008000000012103
  | 7, 6 => 0x1c091000000000000018000080a8040000000000000100000008288180000595008000000c828a4000000214842000000034a2900000000000000000000000000800000008410300002800910000000c951480000004280440000000181220000002020b10000000000000000000c620a406000000000001000001c051000000000000014000000000004000046041200000001ca0100000018051480000000000000e00000180e200000000009081000000a500800000000000002000000000000
  | 7, 7 => 0x1403100000000000001c00000b0044000000008062000000300a2900000000e5248000000ac00c400000000002102000000000000800000000002000002082440000006214520000000000000300000000000100000aca0840000002604120000000000000380000000000180000c028a400000001949200000000000002000000000001000000301c4000000365082000000000000030000099008800000000000006000000000001000008205100000000015440c000003280400000000000001
  | 7, 8 => 0x48000159008800000000004206000000000001000000000000000000000001c000000000000000000000007000000000003800000000001000000000000e00000000000700001920910000000855008000000000000000000214062000000320a29000000000000008000003024400000000000000000000000003000000242480000000000000e0000600c9200000000040081800000000001800000000000400000080e20000002008090000000000000180000a0004400000000000002
  | 7, 9 => 0x3800000e05880000000301c4000000000021020000000000010000000000000000003280400000001816200000000000000800000000001c00000000000e00000000000000000000000180001895148000000ac908400000041504200000000000000800014520480000000000000c000000000006000000000003000000000000400000000000e00006050420000000000000080000180188000000c2192400000000000003000000000003800008503880000000001c206000000000002
  | 7, 10 => 0x1800000021040c00000000000e00000010510300000002a881800000000000000000000000800000000000700000000000380000000084080000c22024000000641452000000014409000000041058800000000108200000000084103000000042081800000000001800000000420000003254520000000002a881000000e424800000084212400000000000004000030864900000000000001c0000a0212400000000080103000000c84900000000e50080000000000000c000000000006
  | 7, 11 => 0x380000c9028800000000000002000000000007000000000001800000004840c00002088040000000000000200000300b100000000000001c0000000aa20400000000000100000000000380000c920080000006482c4000000000061020000000000010000000000000000000014204000001816200000008220100000000251480000000000420000000000000700002820110000000810488000000aca0840000000000000000000000000380000000000100000000aa206000000000000
  | 7, 12 => 0x5081000000000001c0000a280c400000000000007000000ca0900000018141080000000001c204000040101200000000000003000000000000400000001c206000000002100000000000003800018432480000000000000e00000080a20000000000000100000000184080000000a020400003241220000002b020900000000000000c000000000006000000000007000023042900000000002840c0000000aa204000000000007000000000000000000000000800000002420400000000e102
  | 7, 13 => 0x318a2900000018432480000000010820600000000000000000b2a01000000145048800000000000006000000000007000000000003800000000000000000000000c000000105103000000000002000000000000800000000000400000000000500002b0031000000000000004000000000000000030402200000001ca290000001183248000000072824000000000000000000014a2900000000015440c0000c028a40000000081220000002b2421000000000000018000082a08400000000000001
  | 7, 14 => 0x4a290000000060488000000ac88040000000000000100000002a881000018032480000000501c4000000600552020000230209000000000000018000000000004000000000007000000005080000000000001000000102440000000000000400000000000380001455248000000c028a400000002940200000001403100000008020480000000000c20600000000000200003088090000001450188000000000000020000200812000000000000010000081058800000000000008000000000002
  | 7, 15 => 0x20000098104800000000004206000000000005000000007081800000000001800000002420600002154520000001b28410000000000084080000ac80440000000180a200000000082881800000000000800000000c20400000000000500001920b100000000e04880000000000000e00003054020000000006408180000063048000000050244000000069452000000000000000000118104800000000000004000000000009000000080081800004110080000000000000e000050012200
  | 7, 16 => 0x80000000000000000c828a40000000000000600000000000300001191008000000c01924000000500122000000024a490000001884048000000030244000000401012000000004051000000000008408000000000004000000000007000000000000000000002840000000000000e00000000210300001b242100000008000880000000102c400000026041200000000c09100000000000001000000000000e0000460852000000000000030000000000010000005292400000000000000
  | 7, 17 => 0x70810000000000010000000200206000000000003000000000001000000000001c00000000c206000000000007000000000003800008504880000000d192400000056101200000000000003000000015440c00008080440000005640220000000000000380000000184080000c0a08400000051509200000001ca2900000000000840000004c0aa404000000000005000010a0510000000000000100000000042000000008122000000000000038000000008408000007014400000051406200
  | 7, 18 => 0x1c05100000000000001c00008c0824000000000000050000000010818000098018800000000000002000000000001000000000003000018051480000004001c4000000038162000000014a0100000000020040c00000502c40000000180a200000000000000800000020040c000000200206000000000006000000000003800000014040800000000000e000020140200000030880900000008001880000000302c4000000600c9200000000000001000000000001c00000000000c00000000a103
  | 7, 19 => 0x30000000000000000007202400000016540200000000064081800009810480000006ca10400000040540200000000000003000000000001c0000000000000000019012000000000000008000012424800000000000006000000000001000001c09100000000605880000000001c204000000000003000010a42100000000000000400000d28a400000000000007000000000003000014004880000000902c400000001812200000000000002000000a42480000000000000e000062101200
  | 7, 20 => 0x8000181410800000000000012000063105203000000005081000000e00880000000000c20400000000000300000000000180000000000040000000aa20400002141620000002800110000000060088000000c828a400000000000000000030064900000000000000c00000000c2060000000000000000282a2900000010040480000000000000800000000a102000000000000000001805880000000000420400000000000400000000000380000020588000000c2202404000000000007
  | 7, 21 => 0xca0100000000000840c00000100c40000000000e10200002120b10000001450488000000a082440000000000000700000002a881000000000000000000702c40000000000000400002b003100000000001840800000000000c0000460c9200000000c0b100000018032480000000000c20000000294520000000000908100000000184080000a081440000000000000600002b20110000000410088000000000000040000000551030000318a290000000000000180000c420240000000000a100
  | 7, 22 => 0x6408180000410188000000000000020000560c9200000000000000800000000001000008c19240000005600620000000000000000000000000040000000000020000605042020000000000038000000000004000000000000000000000005000019286900000000000001c0000000000080000039402000000300a2900000000000840c00000000000000000180e20000002304290000001084248000000a2982400000063145200000000001081000000000001c000064804400000000000004
  | 7, 23 => 0x1460900000000000000000000c02c400000000000007000000000004000000000001c00000728a40000001040e200000000000000000000000001c00000000000e00000281220000000008408180000000000140000001902060000105402000000320a2900000015910080000000000000c000060545200
  | 8, 0 => 0x9081000000000000800000000000c00000000210000000000908180000000000040000000000040000000000070000000a2880000000000001c00000000000e000000000006000000000000000000010440000000000000e0000000000010000000a2880000000000001c000000000002000000000002000000000000000000000000800000000000e00000000000200000000308000000000000180000000aa2040000000121030000000000018000000104400000000004204000000000002
  | 8, 1 => 0x1c00000021a20000000000e102000000000000800000000000800000000000400000000a100000000000000000000000000c0000000000040000001041000000000030810000000008400000000014200000000006100000000000000000000000000c00000000000e000000002100000000003080000000042040000000000000e0000001011000000000000010000000000000000000000002000000055103000000080080000000000001c00000002c200000000109100
  | 8, 2 => 0x42080000000050040000000000c20000000000a1020000000a6880000000000001c000000280200000000000001000000003080000000000000000000000000400000000e10000000008288000000000000080000000000020000000551030000000a0080000000005840000000000c200000000002100000000020080000000000840000000000c200000000000001000000000000800000015440c000000000000000000141100000000000003000000004840000000000000e000000012100
  | 8, 3 => 0x5840000000000c200000000101100000000001081000000000000800000020a206000000149100000000042880000000003840000000000000c000000000002000000062880000000050040000000028a200000000006100000000000001800000040440000000028a2000000000000020000000a088000000001044000000000000040000000000040000000090810000000000018000000000002000000000006000000020880000000000001800000020820400000000e100
  | 8, 4 => 0x1000000000840c00000000000c000000000002000000000001000000000001c000000000002000000145100000000001080000000000000000000000000c000000012100000000042080000000000000c00000000000200000000e100000000000003800000000000c0000000aa20600000000000300000000000300000000000080000000000000000000000010000000848800000000000008000000014200000000012100000000000001800000000001c0000000aa206000000002102
  | 8, 5 => 0x1800000000001800000000000c0000000021000000000a4880000000000840c0000000aa20400000000a1000000000a6880000000000001c00000001c204000000002100000000007081000000000001c00000000c2040000000811000000000000010000000404408000000004200000000006102000000000002000000041440000000000000e000000081100000000000002000000015440c000000000002000000000007000000001080000000051440000000000000e000000000000
  | 8, 6 => 0xb08000000000000080000000000060000000000070000000a4880000000050040000000000000600000000610000000000000380000000000080000000242000000000021000000000000030000000000000000000182200000000002100000000000003800000000000c00000000000c000000000000000000000003000000000001c00000000c206000000012100000000064880000000000000c00000000000c000000000006000000000001800000000840c000000014200000000000003
  | 8, 7 => 0x708180000000184000000000142000000000000020000000a888000000000000040000000000020000001451000000000000038000000038400000000200206000000016100000000003081800000000000c0000000000060000001081000000000420800000000000018000000000004000000140100000000000000000000001840000000020020600000000e100000000003081800000000000c000000280200000000006100000000060880000000004840000000001c200000000000002
  | 8, 8 => 0x3800000000000000000002c200000000000004000000082080000000021440000000000420600000014910000000000908100000000184080000000000060000000000020000000000020000000000004000000000004000000145100000000001080000000000000800000020820000000000000200000002a881800000000000000000001c20000000010d1000000000a2880000000000000c000000004200000000000006000000001081800000000001800000020020600000000a102
  | 8, 9 => 0x40080000000001840c00000028a200000000085100000000000001800000042040000000000420000000000a1000000000000038000000008400000000000004000000000006000000000003000000004840000000019220000000000a100000000000001000000000000c00000000420600000014d1000000000a2880000000032440000000001c20000000000000400000000000380000000000000000000142000000000c11000000000000008000000000000000000000006000000000003
  | 8, 10 => 0x300000004204000000000000060000000000060000000000018000000000004000000192200000000141100000000000001000000002840000000020a2000000000c5100000000000003000000040040c000000000002000000002102000000003081800000015440800000002420000000000e1000000000a0080000000000000c00000000c20000000000000000000002a88100000000484000000002822000000000000020000000a00800000000000008000000200206000000006100
  | 8, 11 => 0xa28800000000018408000000000006000000000003000000082080000000000001c000000000004000000000003000000000003800000052440000000021a2000000000000020000000000038000000038400000000000004000000000000000000007080000000042440000000000000a000000140100000000080080000000040440000000000c200000000000002000000080081800000000000c0000000042000000000000020000000030818000000048400000000100206000000000002
  | 8, 12 => 0x380000000584000000000142040000000000020000000400800000000500400000000014204000000000003000000003080000000053440000000020a20600000004010000000000b08000000000000040000001022000000000000070000000000000000000000004000000000004000000000007000000000001000000004840000000000000400000000210000000000708100000000000100000000000060000000161000000000628800000000000004000000014200000000000001
  | 8, 13 => 0x38000000514400000000000002000000105103000000000001000000000000400000028a20000000000a103000000060880000000041440c0000000142000000000c510000000000b080000000000000c000000080200000000000000000000020880000000051440000000000000c00000000000200000000908100000000000080000000142000000000000020000000a088000000000084000000000242040000000000030000000a2880000000000000400000001c200000000000006
  | 8, 14 => 0x7080000000004840000000000000600000000a100000000000001800000000001c000000014206000000140100000000003080000000001840000000000000600000014010000000000000180000000084080000000242000000000000070000000808800000000424400000000014200000000109100000000000001000000000000c000000000002000000000006000000064880000000051440000000000000400000000e1030000000000010000000028400000000108206000000000000
  | 8, 15 => 0x41440c00000010a200000000012100000000005081000000020440000000000000400000001210000000004088000000000184000000002a220000000000e103000000000000800000004840c00000000000e0000000000020000000050800000000018400000000004200000000000004000000009080000000000000000000001c206000000000007000000000001000000000001c0000000000020000000000010000000a88800000000000008000000014206000000000003
  | 8, 16 => 0xb080000000002840c00000000000400000000000200000000000380000002004000000000000000000000c11000000000000038000000000004000000004206000000000007000000000003000000000001c00000000000c00000000e102000000000000000000000000800000020a206000000016100000000001080000000001840000000000000400000014510000000000000300000000184080000000aa204000000000001000000000001800000032440000000020a200000000145100
  | 8, 17 => 0x9081800000003840c0000000000040000000000030000000090800000000200400000000280200000000016100000000003080000000004840000000000000e000000000000000000000001800000004840c000000292200000000000002000000009080000000003840c0000000142060000000161000000000000018000000000000000000000006000000000004000000005080000000000000000000028a200000000000003000000000001800000000000000000020a20600000000a100
  | 8, 18 => 0x1800000001420400000000000400000004288000000000284000000000000000000000c8103000000009080000000000001c000000208200000000000002000000007081800000051440000000000000c000000000003000000080880000000000000c000000108200000000002100000000005080000000000001c00000000000400000010010000000000508180000000000000000002a220000000000a1030000000000000000000038400000000004200000000000003
  | 8, 19 => 0x40080000000000001800000000000e000000000007000000000002000000001840000000001c200000000000003000000000003800000000000c00000001420000000010010000000000000100000000584000000002802000000000000030000000a0080000000001840000000000000e00000010d100000000020080000000004840800000000c206000000012100000000000002000000000001c000000004204000000000004000000000003800000000000800000000000e000000000005
  | 8, 20 => 0x154408000000000004000000000002000000000000000000002840000000002c2000000000121000000000648800000000038400000000192200000000145100000000000002000000000000c00000002c200000000012103
  | 9, 0 => 0x10000000000008000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000004000000000000000000000001800000000000c00000000000000000000000000000000000180000000000000000000000060000000000000000000000018000000000000000000000000000000000003
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_63 roots_63 9 s ws hint
  | 1 => checkCutEntry dom_59 roots_59 6 s ws hint
  | 2 => checkCutEntry dom_95 roots_95 8 s ws hint
  | 3 => checkCutEntry dom_119 roots_119 8 s ws hint
  | 4 => checkCutEntry dom_79 roots_79 6 s ws hint
  | 5 => checkCutEntry dom_87 roots_87 6 s ws hint
  | 6 => checkCutEntry dom_111 roots_111 7 s ws hint
  | 7 => checkCutEntry dom_125 roots_125 7 s ws hint
  | 8 => checkCutEntry dom_47 roots_47 6 s ws hint
  | 9 => checkCutEntry dom_55 roots_55 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 49 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_79 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_87 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z5 : ∀ i, 0 ≤ i → i < 10 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 0 = true)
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
private theorem z6 : ∀ i, 0 ≤ i → i < 64 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48))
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
private theorem z7_544 : ∀ i, 544 ≤ i → i < 553 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 9 544 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 553 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 (range_split z7_240 z7_256))))) (range_split (range_split (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320)) (range_split (range_split z7_336 z7_352) (range_split z7_368 (range_split z7_384 z7_400)))) (range_split (range_split (range_split z7_416 z7_432) (range_split z7_448 z7_464)) (range_split (range_split z7_480 z7_496) (range_split z7_512 (range_split z7_528 z7_544))))))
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
private theorem z8_384 : ∀ i, 384 ≤ i → i < 390 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 384 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 390 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split z8_144 (range_split z8_160 z8_176)))) (range_split (range_split (range_split z8_192 (range_split z8_208 z8_224)) (range_split z8_240 (range_split z8_256 z8_272))) (range_split (range_split z8_288 (range_split z8_304 z8_320)) (range_split (range_split z8_336 z8_352) (range_split z8_368 z8_384)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 34 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 2 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 34 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (22759568668368003229519377613465810815 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 3]⟩, ⟨.and, [7, 5]⟩, ⟨.and, [4, 1]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [9, 0]⟩, ⟨.or, [3, 2]⟩, ⟨.or, [10, 8]⟩, ⟨.and, [12, 11]⟩, ⟨.or, [13, 1]⟩, ⟨.and, [15, 14]⟩, ⟨.not, [16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_96285__k11_aux

theorem PEqualNP.Outside.V_meta_96285__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22759568668368003229519377613465810815 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22759568668368003229519377613465810815 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_96285__k11_aux.upper, PEqualNP.Outside.V_meta_96285__k11_aux.lower⟩
