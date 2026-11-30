import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_113476__k11_aux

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

def dom_110 : Nat := 0x5555000055550000555500005555
def goal_110 : Nat := 0xfcc0fcc000000000fc00fc0000000000fcc0fcc000000000fc00fc0000000000
def roots_110 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfff0f000fff00000f000f00000000000fff0f000fff00000f000f00000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_117 : Nat := 0x330033003300330033003300330033
def goal_117 : Nat := 0xfafaa0a0fafa00000000000000000000fafaa0a0fafa00000000000000000000
def roots_117 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xfce0fce000000000fc00fc0000000000fce0fce000000000fc00fc0000000000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffaf0a0fffa0000f000f00000000000fffaf0a0fffa0000f000f00000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfff0fcc0fff00000fc00fc0000000000fff0fcc0fff00000fc00fc0000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xfafae0e0fafa00000000000000000000fafae0e0fafa00000000000000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffafce0fffa0000fc00fc0000000000fffafce0fffa0000fc00fc0000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_110
def pairsG : List (Nat × Nat) := [(10, 42), (12, 44), (14, 46), (34, 42), (36, 44), (38, 46), (38, 102), (40, 42), (40, 44), (70, 102), (74, 106), (76, 108), (78, 110), (98, 102), (98, 106), (100, 102), (100, 108), (104, 106), (104, 108)]
def r1sG : List Nat := [10, 12, 14, 34, 36, 38, 38, 40, 40, 70, 74, 76, 78, 98, 98, 100, 100, 104, 104]
def r2sG : List Nat := [42, 44, 46, 42, 44, 46, 102, 42, 44, 102, 106, 108, 110, 102, 106, 102, 108, 106, 108]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [114771800501290, 114514068908588]
def xsM : List Nat := roots_110.map (· &&& dom_110)
def goalM : Nat := goal_110 &&& dom_110
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf4e039d6
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5555000000000000555500000000aa000000aa000000aa000000aa0141400001414000014140000141422220000222200002222000022225555000055550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 111 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7e1f8c3b0e669d83b36ffe00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7ffffebb7f6edd97b76ffe40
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_110 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_110 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_110 == dom_110) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_110 goalM u ys) : RunD dom_110 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_110 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_110 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_110 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_110 roots_110 goal_110 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_110 goal_110 := by
    have h0 : isConstB dom_110 goal_110 = false := by decide +kernel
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

end S_110

theorem low_110 : Lower dom_110 roots_110 goal_110 6 := S_110.noCircuit

namespace S_124
def pairsG : List (Nat × Nat) := [(12, 44), (20, 84), (24, 88), (28, 60), (28, 92), (36, 44), (40, 44), (52, 60), (52, 116), (56, 60), (56, 120), (68, 84), (72, 88), (76, 92), (76, 108), (80, 84), (80, 88), (100, 108), (100, 116), (104, 108), (104, 120), (112, 116), (112, 120)]
def r1sG : List Nat := [12, 20, 24, 28, 28, 36, 40, 52, 52, 56, 56, 68, 72, 76, 76, 80, 80, 100, 100, 104, 104, 112, 112]
def r2sG : List Nat := [44, 84, 88, 60, 92, 44, 44, 60, 116, 60, 120, 84, 88, 92, 108, 84, 88, 108, 116, 108, 120, 116, 120]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [61797874291756, 123266439326808, 123266506697812]
def xsM : List Nat := roots_124.map (· &&& dom_124)
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x65563edd
  | 5, 0 => 0xdb77178
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x22220000222200002222000022220001111111111111111000000000000000088888888000000008888888800000004400440044004400440044004400440202020202020202020202020202020211110000111100000000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x3a8c5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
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
  | 0, 0 => 0x30c3cf7ff800fc0fc061d974334dde18000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3adfcf7ffd16fc8fd36ddbf5775fdf5bd16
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_124 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_124 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_124 == dom_124) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_124 goalM u ys) : RunD dom_124 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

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

def isoMv_117 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_117 : Lower dom_117 roots_117 goal_117 6 :=
  lower_iso isoMv_117 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110

theorem low_111 : Lower dom_111 roots_111 goal_111 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa0000aaaa0000aaaa0000aaaa, 100, 101)] (by decide +kernel) (by decide +kernel) low_110

namespace S_125
def pairsG : List (Nat × Nat) := [(12, 44), (13, 45), (17, 81), (20, 84), (21, 85), (24, 88), (25, 89), (28, 60), (28, 92), (29, 61), (29, 93), (36, 44), (37, 45), (37, 101), (40, 44), (41, 45), (49, 113), (52, 60), (52, 116), (53, 61), (53, 117), (56, 60), (56, 120), (57, 61), (57, 121), (65, 81), (68, 84), (69, 85), (69, 101), (72, 88), (73, 89), (76, 92), (76, 108), (77, 93), (77, 109), (80, 81), (80, 84), (80, 88), (97, 101), (97, 113), (100, 101), (100, 108), (100, 116), (104, 108), (104, 120), (105, 109), (105, 121), (112, 113), (112, 116), (112, 120)]
def r1sG : List Nat := [12, 13, 17, 20, 21, 24, 25, 28, 28, 29, 29, 36, 37, 37, 40, 41, 49, 52, 52, 53, 53, 56, 56, 57, 57, 65, 68, 69, 69, 72, 73, 76, 76, 77, 77, 80, 80, 80, 97, 97, 100, 100, 100, 104, 104, 105, 105, 112, 112, 112]
def r2sG : List Nat := [44, 45, 81, 84, 85, 88, 89, 60, 92, 61, 93, 44, 45, 101, 44, 45, 113, 60, 116, 61, 117, 60, 120, 61, 121, 81, 84, 85, 101, 88, 89, 92, 108, 93, 109, 81, 84, 88, 101, 113, 101, 108, 116, 108, 120, 109, 121, 113, 116, 120]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [123477699155025, 62901682992172, 123270750874712, 123270817983572]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 6 => 6
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xd61221bdce189fc0bcaf0a72ab927ca7a08308d773bf584e
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c30303030000000003030303000000000cccccccc00000000cccccccc000000033330000333300003333000033330000cc00cc00cc00cc00cc00cc00cc00cc0222222222222222222222222222222220c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f3333333333333330000000000000000
  | 0, 1 => 0xcccc0000cccc0000cccc0000cccc0000000333333330000000033333333cccc0000cccc000000000000000000000000000000000003333333333333333
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x5372b064372a065372096854372643762065432106
  | 7, 0, 0 => 0x5437206
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0x1c1e7078fe6c0700001e3800fff0007ffe003803801ff07fc1e01f87831f8c60c65b99b656fe3e18f870193fffffe000000
  | 0, 1 => 0x1ff1ff803e00c003ffe0007ffe00e000000000000001ffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x4bd5e72fbfe6d2f4510befa83fff1447ffea0fd4baefff07fc9e89f87ab7f8ce1ce5b99b656b42a18d040193ffffff55257c
  | 0, 1 => 0xad144003e00c003aee00057cf52ebbd5415f0000000aada83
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
  | 5 => 1
  | 6 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x43bd525e
  | 6, 0 => 0xc3e03a508b6345505c549113328aca9e20e0c8c4
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x190100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x269
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 1 => checkCutEntry dom_117 roots_117 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) := h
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
def pairsG : List (Nat × Nat) := [(10, 42), (12, 44), (14, 46), (20, 84), (22, 86), (24, 88), (26, 58), (26, 90), (28, 60), (28, 92), (30, 62), (30, 94), (34, 42), (36, 44), (38, 46), (38, 102), (40, 42), (40, 44), (50, 58), (52, 60), (52, 116), (54, 62), (54, 118), (56, 58), (56, 60), (56, 120), (68, 84), (70, 86), (70, 102), (72, 88), (74, 90), (74, 106), (76, 92), (76, 108), (78, 94), (78, 110), (80, 84), (80, 88), (82, 86), (82, 90), (98, 102), (98, 106), (100, 102), (100, 108), (100, 116), (104, 106), (104, 108), (104, 120), (112, 116), (112, 120), (114, 118), (114, 122)]
def r1sG : List Nat := [10, 12, 14, 20, 22, 24, 26, 26, 28, 28, 30, 30, 34, 36, 38, 38, 40, 40, 50, 52, 52, 54, 54, 56, 56, 56, 68, 70, 70, 72, 74, 74, 76, 76, 78, 78, 80, 80, 82, 82, 98, 98, 100, 100, 100, 104, 104, 104, 112, 112, 114, 114]
def r2sG : List Nat := [42, 44, 46, 84, 86, 88, 58, 90, 60, 92, 62, 94, 42, 44, 46, 102, 42, 44, 58, 60, 116, 62, 118, 58, 60, 120, 84, 86, 102, 88, 90, 106, 92, 108, 94, 110, 84, 88, 86, 90, 102, 106, 102, 108, 116, 106, 108, 120, 116, 120, 118, 122]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [114514102463530, 125474119887956, 125474086070872]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 6 => 4
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xfb022fcec9dcc0d177c76deb4900c2cb
  | 7, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaa00000000aaaaaaab555555555555555400000000000000000000000000000002aaaaaaaaaaaaaaad5555555000000005555555500000000aaaa0000aaaa0000aaaa0000aaaa000154015401540154015401540154015402828282828282828282828282828282844444444444444444444444444444444
  | 0, 1 => 0x2a802a802a802a802a802a802a802a85050505050505050505050505050505
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x4310966432086632107665432106
  | 7, 0, 0 => 0x4321066
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xfffc000fffffffffc0000000000003fffffffff0003fff000f00f003fc0ff80e00fe3830fe701c0f1c78ef1ec03ccd864dcd5
  | 0, 1 => 0xf1ff01c7cf018fe3f0e38710e1
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf56c000ab8ffffffe508ab80000001af7547fff0a93fff547f90f56ffc0ff8aeaafe3af7fe755d5f1d7aef1ec27ccd8e5dcd5
  | 0, 1 => 0x515501c508018aa2a0e28510e1
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 10 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 10 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 10 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 10 then wireAt i else 0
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
  | 6 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xef1d8f74d37497c9a17fd5a84d54fdfa14e06d24
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0xd
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_110 roots_110 6 s ws hint
  | 1 => checkCutEntry dom_124 roots_124 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 4 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 0 = true)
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

def isoMv_119 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_119 : Lower dom_119 roots_119 goal_119 7 :=
  lower_iso isoMv_119 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111

namespace S_127
def pairsG : List (Nat × Nat) := [(10, 42), (11, 43), (12, 44), (13, 45), (14, 46), (15, 47), (17, 81), (19, 83), (20, 84), (21, 85), (22, 86), (23, 87), (24, 88), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (34, 42), (35, 43), (36, 44), (37, 45), (37, 101), (38, 46), (38, 102), (39, 47), (39, 103), (40, 42), (40, 44), (41, 43), (41, 45), (49, 113), (50, 58), (51, 59), (51, 115), (52, 60), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 58), (56, 60), (56, 120), (57, 59), (57, 61), (57, 121), (65, 81), (67, 83), (68, 84), (69, 85), (69, 101), (70, 86), (70, 102), (71, 87), (71, 103), (72, 88), (73, 89), (74, 90), (74, 106), (75, 91), (75, 107), (76, 92), (76, 108), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (80, 81), (80, 84), (80, 88), (82, 83), (82, 86), (82, 90), (97, 101), (97, 113), (98, 102), (98, 106), (99, 103), (99, 107), (99, 115), (100, 101), (100, 102), (100, 108), (100, 116), (104, 106), (104, 108), (104, 120), (105, 107), (105, 109), (105, 121), (112, 113), (112, 116), (112, 120), (114, 115), (114, 118), (114, 122)]
def r1sG : List Nat := [10, 11, 12, 13, 14, 15, 17, 19, 20, 21, 22, 23, 24, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 34, 35, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 49, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 56, 57, 57, 57, 65, 67, 68, 69, 69, 70, 70, 71, 71, 72, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 80, 80, 82, 82, 82, 97, 97, 98, 98, 99, 99, 99, 100, 100, 100, 100, 104, 104, 104, 105, 105, 105, 112, 112, 112, 114, 114, 114]
def r2sG : List Nat := [42, 43, 44, 45, 46, 47, 81, 83, 84, 85, 86, 87, 88, 89, 58, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 42, 43, 44, 45, 101, 46, 102, 47, 103, 42, 44, 43, 45, 113, 58, 59, 115, 60, 116, 61, 117, 62, 118, 63, 119, 58, 60, 120, 59, 61, 121, 81, 83, 84, 85, 101, 86, 102, 87, 103, 88, 89, 90, 106, 91, 107, 92, 108, 93, 109, 94, 110, 95, 111, 81, 84, 88, 83, 86, 90, 101, 113, 102, 106, 103, 107, 115, 101, 102, 108, 116, 106, 108, 120, 107, 109, 121, 113, 116, 120, 115, 118, 122]
def mpG : Nat := 0x1fffffffffffffffffffffffffff
def pool6G : List Nat := [110378283848037, 115617909058602, 87098167405158, 90500941243731, 115617892215340, 125685295632724, 110188347599462, 125478397618776, 125590823119914, 125474133856596, 125582233130067, 110378282668389, 109098148703274, 62901463689772, 61806263807018, 62910304102956, 61797657029164, 109088835972197]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 1
  | 5 => 4
  | 6 => 95
  | 7 => 1026
  | 8 => 735
  | 9 => 48
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xdb3789d5
  | 5, 0 => 0x89927d887af509de2fb50f7b1197f2f5
  | 6, 0 => 0xac64267da609d9bea5f08ea8a3e46eba956b4d97941b4767931880a292b6c424903893de8cf978fa8cdb9e198c59647d8c0b9a07899d4c978086f014802fb1347b020ab179d2610373c9cf5c737ddcc66f617d356c49f6406a780a7069eb281867b082e66698db0f664b10996615789b5f0090775cfa36285ab09445594311d4591270ca58c2330d5411d7954e99625d4a219f003cf4a1a13ca30d563ca1a9b23bbc372839c8791a39839cdc386e5ce637fb2b2d3701c37136e475c534dac2733301a99f31ef756b30bfb17b2ae629321a9d741d17f6bf5a16e120440f1a39050bd56c660aff280d097f324403493880032e02cb01c6b55201b1e65200bfa99f
  | 6, 1 => 0xf87081e8f6869cc5f5e8d7e1f5089399e824240ce704dad0df4548b4de10032edd75c3f4d8afe356d51b3af9d5003eabd2400657d1d41624d12d4ba0cfa4e5dccb60ca63c9b9a188c2639a9ec18e893ec1241bf5c0ed3237bff2e6a8bf52368ab9dbd0d5b96108cfb935e12ab8d90a10b36cc8c7b0ae145cae5895bd
  | 7, 0 => 0x12a98643122f385d11949130115b71501129b4bb10cb774d10c2f5050f2a234b0f00e8f20efe9d130eda3acc0e150fb00dcbec5d0dba13390d69f8b30cd582ae0c51f0e90ba052fb0b9faaee0b74babf0b6c7e5f0b66c6c60b37ca880b1c73410a8910280a8682730a5779500a40403c0a35e04f0a15f3e709e8b8d709e815d9098f4acd0975d7d2090bc326090b87f80891d3ec080ed28007b3f6a5076ca8b50752c675070a751206eb86ba06cb4f90067fba65067b72fa05fab79005d549730562d82e053fd13905386cf704dec94f04c274a2045ad592039fdf87037872b202d6b59702c3a51a027a1092010daddf00e3454100bd337000957acb008cadbf
  | 7, 1 => 0x20d44a1520ae554020a3fdbf2094ee51208cfc252014f6c6200418631fdd55ed1fc027a71f7ed8bb1f5c86281f53d4e01f0ebbb21ed15e401e22fe391df8bd821d61ae8c1ca7503e1c71e4881c60ea6b1c58d3871c1b4f211bf5e1041ac69b8f1abab8251a8ed1bd1a8af6b41a7a907b1a7a4d4019dea58d1931313f190d62d619011df9188ddd571881bb0a1833f094181c0ca3179f56e01720c06616e1204416db87d516ac241d16658c1a166030cc165248d915e1007b15c9631715b1abb6158ea45c15622a0e152e337514e9bf2214ba806414a2713214706c4e1441992f143cdd421414fd4d1392af8013870ab2137d159a13525e14130d36ff13007f45
  | 7, 2 => 0x2f3605002f01caf22ee83a8a2edfd7012ed0eb082ea2529b2e920c8b2e5488252e44bd4a2e30869a2de1a7bd2d9ef2452d62ead42d4018832cc663a72c0e6a0c2be83dee2bc090202bbf38c12bbb2e692b57f9062adb17f52a994cca2a8b64882a6230c029e34875295b615629018c1128e7344628c747de289969d02877ab4128727a4427c9f28b278bf34b274327e326c4706526bb0ee126892c86265d765726089d152604191425fe02b425c807b925b64e9e258e4f9925615580251ff9a0250a137524a7126b246cacb823f4142323dab2aa23daaaca233cdc41233bb58923283cb8224177ba22296db4221a2c9c21dba33e21af3d442182218f2174f911
  | 7, 3 => 0x42749ce741dca50e41af5a8141add908414eaa5040de502140bdba3d40bc82d5406937c63fc23a413f746fcb3f66c3a93f61959f3e97322d3e956d863e47a3103e2281c93dbcd7213db1bfa33dab0aa53d6d90453d3d0f3f3ca1a9b23c763adf3c2e3a943bce382f3a7944eb3a6769953a15bdcf39f0b0df399d3ed8398e6beb39732b50395d73d2390150a3386169bc383f061138087fa7380140bd36d04aee36c2c61036b585e236ae2358369a158a366f70bd36630e693652973f35d2ac593582d567352a8abe350338fa34d99d89347ab70e33a2557d3315346132bf066232b539f6328181fc32385ea93226858530c1874830be6335300cc5472fa440a7
  | 7, 4 => 0x54ff3522549c90a65497707f5442c4755422d80d53fe502253b1fdf552f5349d52c2e26e529eb8125283bea751f3d5ae5143c95d503ee005500c4cd3500371b34fe0084d4f8361d94ec40e8a4ea913474e9def4f4d8076044cdeec904cd215fd4cd089404cc975b84ca055284c83a5fa4c30b8a94bdc2bbb4bd677dc4b5668024b4b224f4b1ddb444abebfee4a77870c4a70f5784a43093d49a2a269498c6bec496638ed494dc8ea49372780491384b748ee065148977e174884a17c48471d1647bc7a9a47690df2464e6ea44598f8e7459003fa455c6ceb45553f88450e38bb4501609d44a83e89446036eb43dd4b3943a169a24398d6e6434e2aa4428bfec1
  | 7, 5 => 0x6319bb1d630a18df62fa3f2962f2ad8e62d1bbfe6236c44d61dffa8f61c56d4a6176ff935fe8db155fd8f5d75fd6473d5f722f0b5f57bf115f4173ee5f24d4995efdb0f25ecd45525e53586b5e21f32a5e0501665dfd2e695de5ef405ddd122b5d8215b45d378f395c90bf815c8581a55c6f06355c3ef3485c071ca95bf9ce315bbbe13e5bb5aa935b5f7c945b2f385c5b21f82e5b1e81915b0e71645ae63bb05ad0b71b5acaf7bb5a3f1ea55a25d20559fde2ca59cac03a59b96e7759936b9e596704bc593f69f9593190ac5821f3d65744d1d656fee7b256e1778d56c6a0c756b3e7e055eca32755e5f96d55e1adfc55e12e3d55d44682556ef3b35566d9d9
  | 7, 6 => 0x74ffc07c74c34c0c7473effc744c7a9973a2ad45738459b97318b35072b1571271f9328571ab680f713b168570dfdc7e70de518b70d40c7e70abd6ca708c04e0705cf0cc70509656703e3a6a703d20ac6feafa706f0d31046eb8d1a76e94f23d6e93a4626e57fb536e1219f96de78ef06dc9ac696d82a8a26cf638bd6cf2899a6cec92016c8a5b1b6c5f0b096c41dfd46bc734426b34f9f16b1513196b12ba7569fc76466927007e686eb7e967f8662167b06867679e9220679d2e7c67828600672b96f9672999ac66ee1dd566e948406602c52a66028f3c65c90ccd65a3f96a6548fcf3651e888164e4a61b64638a6963d7187c63d279b563a10d95632f3cb5
  | 7, 7 => 0x85b558cd85af16cb85ad787d852758b6848f9194847892e484554d6183c67bf483bdb7d78395fa12836a57f882649a2081d5aa2681a8115581a401858142ead880c26a0880b0623380adb41f80a2ed72806297bd8028538a7fefb15a7f0d5c5f7eedf7c97ec6f2887ebd748f7eb5b3787e36f1407e0913087dd0fff87d7f39fa7d0eb5667cfd474b7ce0a9cc7caee35a7c8e66227c8b92417c107dbf7c0960437bd4fcb57bc7e97e7b6994847b3f20127b35e3317b205a2c7ae2c92f7a33cbf279f31e1879269ed078bfda4378af36c178975718786ac26e77f5cd5477539711773e6581772f54ba7708e95a768628ac75d861e675ae762f758401bd7567283f
  | 7, 8 => 0x974ec90197457b0a9709c67596c3850396908a2096319dc4960ed42695738f3a9564ff67950e8f5a94782491928f37499254013c9248a434922e1c5991d10b0191c827d091abe7fd919a97cf91945fd99162ab09914db187914695639110fd659110daea910866ae90fb7e4b90faa97290f0952e907d2a238f89be728f5a87fa8f5371058f4736618ebddac68e999fa78e4eecf88e0122828dc931fe8d391bff8cd964bb8cb4192a8c1fe3e28b02c9b08aa8e5f58a0e8f9289fc1541898c180c8973e9a4895b62858959ec9e88de689b88dc4f8288d4e9c98879d7fe884d9693880cee8687ef607b879e27248799327c875bae1686a577988687d549867d885d
  | 7, 9 => 0xa5ecd2b1a5d9f735a59c86faa586cc79a5317235a52edc54a4dd9dcda4cde5cda47572e7a45d8df3a454e127a44f2b4aa40160d4a3c6529da3781b69a302407da2feb719a2d4b0bba28ae4e9a279b444a269bdb0a1b31c21a18c6aafa17419bfa10bcbd8a0c97d86a00816c69f8324429f4f3b7b9f3b1ca49ef5815a9eed522e9e9a6f8f9e78d8189e6fd3f19e57715f9e3c8ef89d1992669d0baa739cbc98229ca0039b9c96a6b49c8253ef9c1b8ba89bc0095d9b0e5f319b0e22cd9ad5a06a9a8db0ae9a602d159a5d01ff9a552cae9a1ae87b99f0740999d39a8b994f0535993a6305991a769d98df513a98deb09c987b95bc983c5c4797ee91d1979656a2
  | 7, 10 => 0xb2e488ceb2df2d80b2b73e45b2b322e4b287db5cb2789a5bb265586eb2115aa0b1ea7882b1d82ae6b12eba5eb12b8a76afe89d7eafc067caafa095e0af7c2f46af52cb6aaef18a41aeb1f0d4ae996afaae4ba084ae322b3fae0e2001adf88a58ade460c9adadf1bbad3a037dad3007c6ac9d4b7eac65e7a8ac5bd2c7ac564c50ac523555ac2d1129ac2c6002ac05a4c8ab739c09ab5dfb1eab392a54ab2b35feaafa63baaa98bc22aa51cc28aa34e810a9de45e6a9b0b1b9a9a095b1a9998792a96c599ea964a337a93de178a8d2b317a8c8c70fa85d9abca82e5aaba7beda6da77c7965a761974ea6d67604a6971700a696b787a6672961a638dc61a610798b
  | 7, 11 => 0xc1ef4465c18604b2c17e92afc1609695c1031900c0c99b53c083484bc066d261c061a8ecc05b6139c049af93bf96f89dbf7ad17dbf16cc31bebb03bdbe80d422be14056cbdd59133bdb248eebda6d551bd816734bd7c0a4ebd4bc386bd339cbebce80808bc5c52a1bbc3745abbbb3b4dbb887c7fbb3418a8bace928bbace1b3bbaa00935ba7e2584ba4d14c4b8ec665fb8dfe71fb89a4bd5b84bc6d0b7d46b43b7abe818b754e947b739b4d9b710088cb7071ed1b6fad843b6c626e1b6925245b5d99231b5a3bbd3b574d8fab55bb435b5548f5cb54488cab5422f97b50de9bfb50cda0bb500b7beb4ca88c3b4b2ed48b3d7dd0cb3d6707ab3bfe351b2e6f780
  | 7, 12 => 0xd168923cd15acd80d0f9b3c2d0d19668d0ced0ddd0c9ffecd0af28cfd0aaf3fad0942b99d06dac55d045cd86d0141cb1d0100f4bcfe00e55cfa4cb5dcf007eb0ceb75b5dce85770acd88a925cd3d5fe9cd2dcdf1cc8bc1fbcc88d239cc6737a0cc669e25cc6544b9cc57ed5fcbedf5bbcbc5e90bcbbac237cb8040fecb7526edcb214f4fcb03894ccad7001bcad384d9cab28e00c9f7080bc952a32ec945605bc9172d44c8ca003fc8c84686c861f688c83e3575c7dde41ec7d6f5bac7adb006c78dc860c6725583c5ba0898c5afee9bc56630fac55a2346c5464492c537b917c5321e52c5186684c4bc01dac4852277c465a25dc43be9b6c403ad38c3246cf4
  | 7, 13 => 0xdf565032df32c877df281c36deea97d0dedfcd84de50faa1de09b503de096a95ddbba01fddae5ff1dd749ccbdce012fedcd3cf97dcae06e2dc9f5b07dc40dd8fdc203b73dc198727dc185a64dbb49797dba99926db8828b0db4c28afdb19108ddae355f5dab1d0d2daa84752d9ec8cf9d9e84218d9c529f5d969bdaed92f797bd8c552dad8c02ba6d8b3a6c1d8726130d8444f58d83a5d53d7f3419cd786c149d76134f7d74b9fccd72631afd723b091d6e6c563d66a4724d64c5e49d624b7ebd5fe0f03d4550fcad43ee6d4d42cda16d41b7416d41a7bfbd411b917d40d082cd3bf3db6d3b1d570d3984e2ad2fc7aced2d5c605d240b5b8d1a91410d17ec85a
  | 7, 14 => 0xef998f0bef1f004ceefdf988eeddb2bbee5ea42fee5c41c7ee0f2c2aedf84031edc280a3edc161b4edb4ffc6edb1d2a7ed8889f2ecdf4bdaecb0f16ceca30d89ebbd9affeb477ce2eb36cd51eab89a10ea993233ea4dbb54ea267ae4ea19ac87ea010cc7e9d2a346e984d8d0e95de944e8bdf12de8b96856e8a85c02e8a753b5e8975068e7f9ecdfe7911db5e7828379e716cb7ce7084873e69d1a69e63a5bb8e603d098e6036a68e5eb0704e5d3c32de5abbc3ae592816be4d7559fe485ba91e43165f4e3d48edae2fbba84e24ea647e2134819e1e899f6e1db59c8e1d46842e18e4544e1805d51e0f8803fe0d06929e02fe6a6e01cd84adfc005fcdf669d13
  | 7, 15 => 0xff68985bfe3e28e3fdfcc605fde8b654fd667321fd0886c5fc792c06fc6ae0b8fc6a6169fc699d43fc5fb3e8fc5978d2fbb3eaeffbaa49f4fb9fd784fb7b65c8fb70e3a1fb3ad9bffb05dc33fa0986f3f9ff19d6f9be4f4df9bbbc7df905cab7f8e643b8f8b68fc1f88a6de2f8718d19f85763bff83ca36cf7f624edf7f4781ff7aedcd5f7ae3510f7a0f4e2f771dbe4f74d9b57f6d8e25cf6be1b59f6819ca5f64e45d9f5d119b6f51b9b1bf4b52652f4a5a048f48dc47df47c8197f4628877f4216b0bf41548bef3f55c56f3e928d1f3c77e48f3667e36f2a5904bf2713c5bf264f621f1f919cef1ee5b8bf1e5d68df19ff405f0f5b7c2f05a6807f008d9a9
  | 7, 16 => 0xffb09ff9ffa8cb86
  | 8, 0 => 0x13f2b34813e03d4013b9b2991398ef5013525e1413172ba712afea60127e084312621fea12125046120d0f3e1203cd3d12034bf411f2fca411aa665d1134d98b10cf47f7100673930fd78a7a0f6354fd0ebf39420e6e27760e0815b50d82bce40d7d6c860cd5cba30c7be21b0c5d09e50c51f0e90bec28f30b8bc3500b66c6c60b0609310ab35a530a7b81a90a79ceff0a6e173a0a4627ff0a2c15650a1fa6d609c00ece09362f25090539cd07db97c807778738072f7f9a06f8520306e1b52405dedabf04c06354048b09aa03b7b653039fa6b50335e21d030285c302c61e3b02b2e7c002b1b26b029f3d0302073845019e5401012c952501203cb500274461
  | 8, 1 => 0x2a134ad92a03bd0c29cf964b2946da27292cd5a028f77bf628e43b1e28d33cda28c7ba9328501ec7283e1289279ef9052770017727335ae826e82b0126bb1858263c19f42629e4ba2603f20d25050bbd24b7414724582c8422cbe4a522a83ace224ab559224177ba21fceae32197367121746136211ed87820d53b2f20d44a152073dbac1f6c42e51f598dcd1f1de2f31df557b81dedaf2f1d6cc1251d48f2521d29cf891cf51ab41cb620801ca7503e1bcad3701b7a5e6c1b5837d81b2c93f61b23c1681afe2ed51a8a871e1a69146e19d9378519adf71319056fde18f6971718d249fc17beeb92179e9253168f19c115ecdf7b14e4c63814d87607143b447a
  | 8, 2 => 0x4129e34b4123d2d4411db98440fbaa5140c24e1740bb73743fb6052e3f96d4a93f6bf1183f2f8ff33ea9d6383e97322d3e95daab3e8e344a3e70b6583bef7fd43b6409d33b6203c23ac240543ab903833a5d6d8d39a231d3394fb8b4392c4c5d391d2efe38bf936638b59803379bce5137839df33758d8c136c21e2336703f89360b2631357b3705351f28e73517af4534f241283415ef49340a2dc333fa8a6f33af252d3380ffa7326090e2316461b030f8a76830be63352f822b562efb36e42ee480802ecb0af82e8161812e5ad0f42e33970b2de250752d8ab2772d3767d92c54b4db2b7606152b61d0852b1fd4852adb030f2a92cbe42a4383fa2a23fcd8
  | 8, 3 => 0x5709eed656f6dacc56e4d51856bc14ea562090c7561f193b55802c59555817c95531749d5497707f52ffcd5b52f4ce4052c74340528778155259d3f651b693ab5184b1505169f3c24fd860234f8361d94f3dc68f4f23b3f54ef8d9b44eca5aec4ea4dd984d8b8bdc4c976bcf4c197ce34beff0934bc1e32f4bb054c54ba432784b7de2204b5668024982a83a4974c04748c49ed04884a17c48812873485d335648262bfc47fa03ff47aa8650479eb2bf475dbbe84750e8494747e7a84729fcca462e36a1460f732745c4a49d455186bb454ab35b451c491b44fac76444a1f912449bf73f44542e9c431145a4428f55044273a13c4210a9cf41dca50e416b83fa
  | 8, 4 => 0x6c6fb5386c3fb0cc6c2af9786c21c35c6bdfc9916b6945db6aad1ab56a9e979869f4777369a020e96992b6f76990f250698745fb694327da686b79bd67c38335679d2e7c66a00faf668492776633c4bb65b7cff065a3f96a6589e6d0655ad6176548fcf3648b31c7632f3cb562fb68196256236e61cbcfb861c4ca0961aab76f619d587e6176ff93615cecf961437d3a60de9ed75ffebdc45fe8db155f42f66a5ee1b02f5ed814615ec4e5225e7a70745e76f40d5e46c38d5e2929975e10b92b5df314645d7a22bc5d220a4f5cf92bd15cd9d4965ccd19515c09abb45be9bf4c5bbbe13e5b104e755b0107145abc8ed05a659f515a3189ca59e3bf5458afec95
  | 8, 5 => 0x805cdfa18059a2528028538a7faddb687f4e6f717e64327c7e439ce07e29b6107e29734e7e22d36f7dbe67387caee35a7c9d6db97be7163e7be224367be06ce07b6994847b4f81ea7b0410d47adff66a7a915ed17a72d5957a4a86af79fcbc3979eac4a4796de2c778bbf1df7823d80b781bbe887761408c770394487656ba3b7610422375d9148e75ae762f75a33844757c98e97433b9e77432ac4a74202eff741e585273f2d57473effae773d6544573c806ee739aba4d723112c271e3484c71219ea5709007b37057f1b56ffb47d66fe334a96efb5b9c6ecbe70b6e9f6f316def1a866deb298d6ddf9bf86ddf391b6dc9ac696d7021b16d58edfc6c9dac1a
  | 8, 6 => 0x9856c76d980b9786973ed5bb971b78fa971576b396c7ac3d961097e3943c37c09422854893ef512a93bd7363924c0e4492271bc392251e76916cbbed913ca0a890bb5efa904481bd9016997d8ff294fe8fd5b8278f76f72b8e51afca8e446f9c8e2a5d028d8d8c8c8d7050208d3fc2168d2efb318ca08ee28bf9ac1f8bf8ef468bd5dd3d8b313f378af699a08af104c38abc432d8a59084f8a31c0758a2c30a989bf6639891d8b73890870db88895147887fc317887d9a7e878f7c00873abcfc873a781286b12f5d869920c38679d8ee863e8dca863dcb34862c0e7885096e75848e733984554d618379858d8335bccb82912c53814eb24380bf2f2980761e00
  | 8, 7 => 0xadeac070adb40031acf5c393acd12ef0ac905a35ac857047ac0707d9abd1ae2fabb93d63aba938e9aba72f48ab8d39dcaaab0016aa83b7faaa51cc28a9fe99aea8d2b317a787170ba76ef207a7451c10a7325707a707e295a6cad64ca6ca2c42a6c36e48a69ea38aa641cd3da6132c8fa4c972f6a45d8df3a2dc573ea2bcd0bba2856c09a22ad984a1227608a0580e3aa01ea3699fdffdca9f8dc5079f7083209f665d639eb0b8559e7fde839e6b37349e57715f9ddc40279d7dd3be9d74f3089d5b548d9d4e86f59d4346a79d1eedb49cf57c319c702a6a9b2729919af4a6149ac5a49b9a24df759a1ae87b99f3538199563c299953801d98a02c33988a940b
  | 8, 8 => 0xc5abd254c57e8c6bc57678aac50d2899c4c3a943c4852277c3c94e1ec397ce49c3951c46c35c2706c31a71ffc29e68eec24a4dcbc22f99e2c2054b3fc1c7c6d9c1162fb5c0ded9e4c01f313fbffa6377bf043721be9151c1be3cff8dbda79e73bd29a123bceb6dddbca76cc7bc61b383bc493651baf6b536ba7e2584ba6412eaba5dd02cba193071ba0d321fb94a71c2b917cd8fb8fca74cb8a6039ab873dd03b7f3667ab777c4cfb7304f88b6e81122b6b87180b6ad522db5f3d32ab574d8fab4c678f3b3a73663b36f1e86b34acaf8b3491b5db3294770b2f97e81b2eae545b270e6dfb1e4d48fb1b9b89cb1835a13b12b8a76b0ba412eafe6373aafb0dd90
  | 8, 9 => 0xdb34880bda67937eda3bba91d980a4dad92f797bd909a4cbd8bf007fd8a058a1d886ad6cd85153c2d76b586dd7575791d744e4e4d7202886d64c5e49d6069045d5e16ecbd553ab03d54dbb4ed54d50f2d4f48d21d4950c5cd4029aa7d3261dd9d303e22ad2ef3c3dd271b2e9d220727dd1bae1c4d18f0176d134612bd0a04b2ccfe6e6c3cfa4cb5dcf7e006acee4c0d7cee280cbcecdbb2dcdfdc547cd8669b3cd75390ecd3d5fe9ccaea0ebcb9ed109cb510693cb4a5d35cb0bf4d2caea6e3dcaada87dcaa8a944c9d64155c9c2ec3ac95ae30ec954b4f9c93813c2c8ca003fc8056c20c78ef939c74fc98cc705df31c6baaf4ac6ac745fc647bb61c5d12534
  | 8, 10 => 0xf412b20ef2d80fa1f2b86089f2301733f1b3c92ff16dda4df1585dc2f1551f9cf0fa02bdf0c94cbff06e3af4f02010b5f00a7f76efced22eef56e089ef463ff4eeddb2bbee9ef714ee43f5cfec49cb77ec02065ceb9a0147eb6e52dfeb5d2db6e9ece1f0e9c11186e955a311e8975068e8509b6ce7b46f4be7ab06f8e7a23e5ee6e25abfe6dd75bfe6c9add1e6b6c017e6666fb2e646e807e60659a2e5ca1755e5b3348ae59728e6e548998ee5439b84e4fa4eb6e4ee52bee48b24f7e3e7eb29e3db6be9dffc3c88dff6d8e6dfae7212df7e4a35df6958f2df632782df333469df281c36deea97d0ded08536de2301cddd836026dd2676c2dcdb46dbdb9cc1d4
  | 8, 11 => 0xff26a433ff1600c5fea82cddfe1aa226fd7c02acfcfd74c7fc6c8787fc481500fbfa4a8afbec77adfbd7cab9fbb7c077fba678c4fb8c9ad2fb615ed6fb070523fa3b72c5f9eda84ff8213c27f81e769cf7e6f7f4f7705476f6e3b16bf5fca222f5d284e5f589f083f4e5aef1f4a87c20f45aea18f43ab31cf425906e
  | 9, 0 => 0xfbec77adf7e6f7f4f4ea3e47f1b3c92fe0183b01dec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cbc2a3a1c56e85b2c2f82f95be137c31b777c4cfb398956eb34acaf8ac905a35aa83b7faa11191f4904481bd85e9baae7be7163e6aa615616992b6f763e0daa35c4f4d0e5c19f3644d8b8bdc475dbbe84328eb013dd5d1c13d421e4436c21e2331caa44b30be63352efa42272eaf12402a92cbe4227957f719d9378512859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xccccccccccccccccccccccccccccccccff00ff00ff00ff00ff00ff00ff00ff00aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffaaffaaffaaffaaffaaffaaffaaffaafff0fff000000000ff00ff0000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffccccffffccccccccccccccccccccffff0000ffff00000000000000000000
  | 0, 1 => 0xffff000000000000ffff000000000000ff00ff00ff000000ff00ff00ff000000ffffffffffff00000000000000000000fcfcfcfc00000000fcfcfcfc00000000f0f0f0f0f0f0f0f00000000000000000ffffffff00000000ffffffff00000000fff0fff0fff0fff0ff00ff00ff00ff00fcccfcccfcccfcccfcccfcccfcccfccc
  | 0, 2 => 0xffffffff00000000ff00ff0000000000f0f0f0f0f0f0f0f0f000f000f000f00000000000ffffffff00000000fffffffff0f0f0f0f0f0f0f0f000f00000000000ffffff00ffffff00ff00ff00ff00ff00ffff0000ffff0000ffff000000000000ff00ff00ff00ff00ff00ff0000000000ffffffff000000000000000000000000
  | 0, 3 => 0xf0f0f0f000000000f0f0f0f000000000ffff0000ffff0000ffff0000ffff0000ff00ff0000ff00ffff00ff0000ff00ffaaaaaaaaaaaaaaaa0000000000000000f0f0f0f0f0f00000f0f0f0f000000000cccccccc00000000cccccccc00000000ffffffffffffffff00000000000000000000ffff0000ffffffffffffffffffff
  | 0, 4 => 0xffffffffffff0000ffffffff00000000ff00ff00ff000000ff00ff00000000000f0f0f0ff0f0f0f00f0f0f0ff0f0f0f0f0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0ffaaffaaffaaffaa0000000000000000ffff0000ffff00000000ffff0000ffffaaaaaaaaaaaaaaaaaa00aa00aa00aa00fafaaaaafafaaaaafafaaaaafafaaaaa
  | 0, 5 => 0xfcecfcec00000000fcecfcec0000000000000000ffffffffffffffff00000000f00ff00ff00ff00ff00ff00ff00ff00f55555555555555555555555555555555ffaaffaaffaaffaaf0a0f0a0f0a0f0a0f0f0f0f00f0f0f0ff0f0f0f00f0f0f0fcccccccccccc0000cccccccc00000000f0f0f0f0f0f0f0f0f0f0f000f0f0f000
  | 0, 6 => 0xffaaffa0ffaaffa0ff00ff00ff00ff00fffff0f0fffff0f00000000000000000ff00ff0000000000ff00ff0000000000f0f0f0f0f0f00000f0f0f0f0f0f000000f0f0f0f0f0f0f0f0fff0fff0fff0fff00ff00ff00ff00ff00ff00ff00ff00ff33333333333333333333333333333333ff00ff00ff00ff000000000000000000
  | 0, 7 => 0xfff0fff000000000fff0fff000000000ffaaffaaffaaffaaff00ff00ff00ff00cccccccccccccccccc00cc00cc00cc00f0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000fffff0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0fffafffafffafffa0000000000000000ffffffffff00ff000000000000000000
  | 0, 8 => 0xffffffff00ff00ffffffffffffff0000ffff0000ff000000ff000000fcfcccccf0f00000fcfcccccf0f000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fff00ff00ff00ff0000ff00ff00ff00fff000f000f000f000f000f000f000f0000f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0ffffffffff00ff00ff00ff00ff00ff00
  | 0, 9 => 0xcccccccc00000000cc00cc0000000000ffffffff00000000ffffff0000000000ff0000ffff0000ffff0000ffff0000ffffffffff0000000000000000ffffffffffffffffffff0000ff00ff0000000000fff0fff0fff0fff00000000000000000f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0ff0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0
  | 0, 10 => 0xffff0000ffff0000fffff0f0fffff0f0ccccccccffffffffccccccccffffffff0000ffff0000ffff0000000000000000ffffffffffffffffff00ff00ff00ff000000ffff0000ffff0000ffff0000ffffffff0000ffff0000ffff5555ffff5555ffffffffffffffffffffffff00000000fffffffffffffffff0f0f0f0f0f0f0f0
  | 0, 11 => 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee000000000000ffffffffffffffffffff0000000000000000ffffffffffffffff00aa00aa00aa00aa00aa00aa00aa00aafffffffff0f0f0f0fffffffff0f0f0f00f0f0f0f0f0fffff0f0f0f0f0f0ffffffffff0f0fffff0f0fffff0f0fffff0f0f0f00000f0f00000f0f00000f0f00000
  | 0, 12 => 0xfff0fff0fff0fff0fff0fff0fff0fff0aaaaaaaaffaaffaaaaaaaaaaffaaffaa33333333333300003333333333330000f0f0f0f0f0f0f000f0f0f0f0f0f0f000ccccccccc0c0c0c0ccccccccc0c0c0c0f0f0f0f0f0f0f0f0f0f0f0f000000000aaaaaaaaaaaaaaaaaaaaaaaa00000000ffff0000ffff0000f0f00000f0f00000
  | 0, 13 => 0xffffffffffffffffaaaaaaaaaaaaaaaafaaafaaafaaafaaafaaafaaafaaafaaa0f0f0f0f0f0f0f0fffffffffffffffffccccccccffffccccccccccccffffccccccccccccccccccccccccccccfffffffffff0fff0ff00ff00fff0fff0ff00ff00ffaaffaaffaaffaacc88cc88cc88cc88aaaaaaaaaaaa0000aaaaaaaaaaaa0000
  | 0, 14 => 0xff00ff00ff00ff0000000000000000aaaaaaaaaaaaaaaaffffffffffffffffffff0000ffff0000ffffffffffff0000fafafaaafafafaaafafafaaafafafaaa03030303ffffffff03030303ffffffffffffffffffffffff000000000000ffffffffffff00000000ffaaffaa00000000aaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0a
  | 0, 15 => 0xfffffffff0f00000fffffffff0f00000ffffffff00000000f0f0f0f0000000000f0f0f0f0f0f0f0f0f0f0f0f00000000aaaaffaaaaaaffaaaaaaffaaaaaaffaaffff0000ffff0000ffffffffffffffffcccccccccccc0000cccccccccccc00000055005500550055005500550055005500003333000033333333333333333333
  | 1, 0 => 0xaaaaaaaaaaaaaaaa8888888888888888fffffffffffff0f00000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f00000ffffff00ffffff00ffffff00ffffff00ff000000ff000000ff000000ff000000ffaaaaaaffaaaaaaffaaaaaaffaaaaaacccccccccccccccccccccccc00000000fefefefe00000000fefefefe00000000
  | 1, 1 => 0xffff0000ffff0000aaaa0000aaaa0000ffaaffaaaaaaaaaaff00ff0000000000fcfcccccfcfcccccfcfcccccfcfcccccffffffffffff0000ffffffffffff0000cccccccc0c0c0c0ccccccccc0c0c0c0cffaaffaaaaaaaaaaffaaffaaaaaaaaaaff00ff00ff00ff00ffffffffffffffff00000000ffffffffffffffffffffffff
  | 1, 2 => 0xfcfcfcfc00000000fcfcfcfcaaaaaaaaaaaaaaaafafafafafafafafaaaaaaaaaaaaaaaaaffffffffaaaaaaaaf0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0fafafafa00000000fafafafa00000000ffffffffff00ff00ffffffffff00ff00000f000fffffffff000f000ffffffffffffff0f0fffff0f0f0f0f0f0f0f0f0f0
  | 1, 3 => 0xffffffff0f0f0f0fffffffff0f0f0f0fffffffffffffffffccccccccccccccccffffccccffffcccc0000000000000000ffffccccffffccccffffccccffffccccffffffffffffffffff00ff0000000000f0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0ffaaffaaffaaffaaffffffffffffffff
  | 1, 4 => 0x55555555555555555500550055005500cccccccc88888888cccccccc88888888aaaaaaaaaaaaaaaaaaaa0000aaaa0000faaafaaafaaafaaaf000f000f000f000000000000000000000ff00ff00ff00ffffffffffffffffffffff0000ffff0000faaafaaafaaafaaa0000000000000000ccccccccddddddddccccccccdddddddd
  | 1, 5 => 0xfffff0f000000000fffff0f000000000ff00ff00ff00ffffff00ff00ff00ffff0f0f0f0f0f0f00000f0f0f0f0f0f0000fffffcfc00000000fffffcfc0000000000550055005500555555555555555555ccccccccccccccccfcfcfcfcfcfcfcfcffffcccc00000000cccccccc00000000000000000000ffff00000000ffffffff
  | 1, 6 => 0xffffccccffff0000cccccccc00000000aaaaa0a0aaaaa0a00000000000000000ccccccccccffccffccccccccccffccffff00ff00ffffffffff00ff00ffffffffffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff000033333333000000003333333300000000aaaaaaaaaaaaaaaaaaffaaffaaffaaff
  | 1, 7 => 0xffff0000ffff0000aaaa0000aaaaaaaaafafaaaaafafaaaaafafaaaaafaffafafafafafafafafafafafafafafafa00aa00aa00aa00aa0000000000000000fcfcfcccfcfcfcccfcfcfcccfcfcfcccffffffffaaaaaaaaffffffffaaaaaaaaffaaffaa00000000ffaaffaa00000000fffffff000000000fffffff000000000
  | 1, 8 => 0xaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0fafaeaeafafaeaeafafaeaeafafaeaeacccccccccc00cc00cccccccccc00cc00aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0ffeeffee00000000ffeeffee00000000ff55ff55ff55ff55ff00ff00ff00ff00ffffffff000f000fffffffff000f000faaaaaaaaaaaaaaaaffffaaaaffffaaaa
  | 1, 9 => 0xfafafafafafafafa000000000000000055555555555555554444444444444444ffffffff00000000ffccffcc00000000ffffffff03030303ffffffff03030303ffffeeeeffffeeee0000000000000000ffffffaaffffffaaffffffaaffffffaaffaa0000ffaa0000ffaa0000ffaa0000ffff0000ffff0000ffffff00ffffff00
  | 1, 10 => 0xfffafffa00000000fffafffa000000000f0f0f0fffffffff0f0f0f0fffffffff000000000000000000000000ffffffff00000000fff0fff000000000fff0fff0fffffffffffffffff0f0f0f000000000ccccccccccccccccccffccffccffccffccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ffaaffaaffaa0000ffaaffaaffaa0000
  | 1, 11 => 0x55555555555555550000000000000000ffff0000ffff0000cccc0000cccc00005555555555550000555555555555000000000f0f00000f0f00000f0f00000f0ffffffffff0f0f0f0ffffffff000000000f0f0f0f0f0f0f0f0f000f000f000f000000ffff0000ffff0000ff000000ff00aaaaaaaaaaaaaaaaaaaaffffaaaaffff
  | 1, 12 => 0xffff0000ffff0000ff00ff00fff0fff0ff00ff00fff0fff0fffffffffffffffff000f000f000f000ccccccccfcfcfcfcccccccccfcfcfcfcf0f0f0f0f0f0f0f0f0f0f0f0f000f000ffffffffffffffff0f0f0f0f0f0f0f0fffaaffaaaaaaaaaa000000000000000033333333333333333300330033003300
  | 1, 13 => 0xffffffffffaaffaaffffffffffaaffaaffff0000ffff0000ffff00ffffff00fff0f0f0f0f0f0f0f0f0fff0fff0fff0ffffffffff00000000ffff00000000000000000000f0f0f0f000000000f0f0f0f0ffffffffffffaaaa0000000000000000ffaaffaaffaaffaaaaaaaaaaaaaaaaaaffff0000ffff00000f0f00000f0f0000
  | 1, 14 => 0xf0f0f0f0000000000000000000000000000000000f0f0f0f000000000f0f0f0fffff0000ffff0000ffff3333ffff3333ffff0000ffffffff00000000ffffffffffccffccffccffccffccffccffccffccfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffff0000ffff0000ffff0f0fffff0f0ffcecfcecfcecfcecfcecfcecfcecfcec
  | 1, 15 => 0x3333333333003300333333333300330000550055005500550000000000000000cccccccc00000000cccccccccccccccc005500550055005500ff00ff00ff00ff0f0f0f0f0f0f0f0f0f0f0f0ffffffffff0f0f0f0f0f0fffff0f0f0f0f0f0ffffffff0000ffff0000ffff0000ffffffff0000000000000000ffffffff00000000
  | 2, 0 => 0xfffaffaafffaffaafffaffaafffaffaaf0f0f0f0fff0fff0f0f0f0f0fff0fff0ffff0f0fffff0f0fffff0f0fffff0f0f0f0f00000f0f00000f0f00000f0f0000ffffffffffffffff00000000fffffffffffff0f0ffff0000fffff0f0ffff0000fffffffff0f0f0f0000000000000000000000000ffffffff00000000ff00ff00
  | 2, 1 => 0xfcfcfcfcfcfcfcfc0000000000000000ffaaf0a0ffaaf0a0ffaaf0a0ffaaf0a00055005500550055ffffffffffffffffffffffffffffffff0000ff000000ff00ccc0ccc000000000ccc0ccc000000000ffffffffffff0000ffff0000ffff0000fffcfffc00000000fffcfffc00000000cccccccccfcfcfcfcccccccccfcfcfcf
  | 2, 2 => 0xfff0fff0f0f0f0f0fff0fff0f0f0f0f0ffffffffffffffffffaaffaaffaaffaa55555555555555555050505050505050aaaaaaaafafafafaaaaaaaaafafafafaafaaafaaafaaafaaafaaafaaafaaafaa000000ff000000ff000000ff000000ff00000000ffffffff00000000000000000000ffff0000ffff0000f0f00000f0f0
  | 2, 3 => 0xff00ff00ff00ff00ff00ff00ffffffff0000000000000000ff00ff00ff00ff00ccccccccffffffffccccccccccccccccffffffffcccccccc0000000000000000ffffffff00000000ffffffff00ff00fffffffff0fffffff0000000000000000003033333030333330303333303033333aaaaaaaaaaaaaaaaffaaffaaffaaffaa
  | 2, 4 => 0xf0f0f0f000000000f0f0f0f00000000ffffffff00000000fff0fff000000000aaaaaaaaaaaaffffaaaaaaaaaaaaffffffffffff00000000fcfcfcfc00000000ffaaffaaffaaffaaffaaffaa0000000005550555055505550555055505550555aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbb000f000f000f000f000f000f000f000f
  | 2, 5 => 0xff0fff0fff0fff0fff0fff0fff0fff0f0f000f000f000f000f000f000f000f00f0f0f0f0f0f0f0f0f0f0f0f0ffffffff55555555555555555555555500000000ffffffffffffffff00000f0f00000f0f0055005555555555005500555555555500000f0f00000f0fffffffffffffffffffffffffffffffffffffff00ffffff00
  | 2, 6 => 0xaaaaaaaaaaaa0000000000000000000033333333222222223333333322222222ffffffffffffff00000000000000000000ff00ff0000000000ff00ff00000000ccccccccccccffffccccccccccccfffffffff0f0ffff00000000000000000000fcfccccc00000000fcfccccc00000000fffff0f0fffff0f0ffff0000ffff0000
  | 2, 7 => 0xfffffafafffffafa0000000000000000ffff0000ffff0000ffaa0000ffaa000033333333333333333333333300000000ffffffff00ff0000ffffffff00ff0000f0f0f0f0f0f0f0f0f0f00000f0f0000000ff00ff00ff000000ff00ff00ff000000000000000000000f0f0f0f0f0f0f0fffffffffaaaaaaaa0000000000000000
  | 2, 8 => 0xffff0000ffff000000000000ffff000000000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafaf0000000000ff00ff0000000000ff00fff0f0f0f0fffffffff0f0f0f0ffffffffccffccccccffccccccffccccccffccccaaaaaaaaaaaaaaaaaaaaaaaaffffffff55555050555550505555505055555050
  | 2, 9 => 0x33303330333033303330333033303330fffafffafffafffafffafffafffafffaffffffffffffcccc00000000000000000000ffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff00000000aaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0affaaffaaffaaffaaffaa0000ffaa0000fffa0000fffa0000fffa0000fffa0000
  | 2, 10 => 0xf0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0cccccccccccccccc0c0c0c0c0c0c0c0c0000000000000000ffffffffffff0000cccfcccfcccfcccfcccfcccfcccfcccfff00ff000f000f00ff00ff000f000f00f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0aaaaaaaaaaaaaaaa00000000aaaaaaaa0000ffff0000ffff0000cccc0000cccc
  | 2, 11 => 0xffff000000000000ffff55555555555555555555000055550000f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a00f0f0f0f0f0f0f0f00000000000000003333333330303030333333333030303000000000ff00ff0000000000ff00ff000000000000000000fffff0f0fffff0f0
  | 2, 12 => 0xffff000000000000ffff00000000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a000003333000033330000333300003333ffffffffccccccccffffffffccccccccfafafafaaaaaaaaafafafafaaaaaaaaafffffcfcfffffcfc0000000000000000ffffffff00000000ffffffffffffffffccccccccffccffccccccccccffccffcc
  | 2, 13 => 0x55555555000000005555555500000000000000005555555555555555ffffffccffffffccffffffccffffffccccccccccccccccccffffffffffffffffffffffffeeeeeeeeffffffffeeeeeeeeafafafafafafafafafafafafafafafafffffaaaaffffaaaaffffaaaaffffaaaafffcfffcfffcfffcfffcfffcfffcfffc
  | 2, 14 => 0xffffffffffffffffffffaaaaffffaaaaffffffffffffffffeeeeeeeeeeeeeeeeffffccccccccccccffffccccccccccccfffff000fffff000fffff000fffff000ffffffffff000000ffffffffff000000ffffffffccccccccccccccccccccccccaaaaaaaaffffffffaaaaaaaafffffffff0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0
  | 2, 15 => 0xffffffffffffffffffff000000000000ffffffffffccffccffffffffffccffcccfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffffffffffff0fff0fffffffffff0fff0ffffff00ffff0000ffffff00ffff0000ffeeffeeffeeffeeffeeffeeffeeffeef0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c000000000333333330000000033333333
  | 3, 0 => 0x50505050505050505050505050505050000f0f00000f0f00000f0f00000f0f0fefefefefefefefefefefefefefefefefff0f0f0fff0f0f0fff0f0f0fff0f0f0fffffffffffffffffafafafafafafafaf0f0f000f0f0f000f0f0f000f0f0f000fffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0
  | 3, 1 => 0xffffffffffffccccffffffffffffccccfcfcfcfcccccccccfcfcfcfcccccccccffffffffffffaaaaffffffffffffaaaa0303030303030303030303030303030300000000000000003333333333333333ffffffffffffffffff000000ff000000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00
  | 3, 2 => 0xfffffffffffffffffcfcfcfcfcfcfcfcfffffffffffffffff0f00000f0f00000ffffffff00000000cccccccc00000000fffffffffafafafafffffffffafafafaffffff00ffffff000000000000000000ffffffffff00ff00ffffffff00000000fffffcfcfffffcfcfffffcfcfffffcfc0000ff000000ff000000ff000000ff00
  | 3, 3 => 0xffffffffffffff00ffffffffffffff00ffffff00ffffff00ffff0000ffff0000fffffffff000f000fffffffff000f000fffffafafffffafafffffafafffffafaffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffccccffffcccc00f000f000f000f000f000f000f000f0ffffcccc00000000ffffcccc00000000
  | 3, 4 => 0xfffffffffffffffffffff0f0fffff0f0ffffff00ff00ff00ffffff00ff00ff00fff0fff0fff0fff0f0f0f0f0f0f0f0f0fafafafafafafafaaaaaaaaaaaaaaaaafffffff0fffffff0fffffff0fffffff0f0f0f0f0f000f000f0f0f0f0f000f000fcfcfcfcfcfcfcfcccccccccccccccccffffffffffffffffffccffccffccffcc
  | 3, 5 => 0xffffffff00000000aaaaaaaa00000000fffffffffcfcfcfcfffffffffcfcfcfcffffffffaaaaaaaaaaaaaaaaaaaaaaaafffffffffffffffffff0fff0fff0fff0ffffff0000000000ffffff0000000000ffffffffffffffffffffffffffff0000ffffeeeeffffeeeeffffeeeeffffeeee00ff000000ff000000ff000000ff0000
  | 3, 6 => 0xffffffffffffffffffffffffccccccccfffffffffffff0f0fffffffffffff0f0fff0ff00fff0ff00fff0ff00fff0ff00fffff0f0f0f0f0f0fffff0f0f0f0f0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x40180802005
  | 5, 0, 0 => 0x50101202008018000a048200a0050001006020380140c03010040a006
  | 6, 0, 0 => 0x182e020388400c000f018401f0d06580018050182c0702b000140604014000b6000182e160381400c000f074040702865800060b8080e050030000c170101c001c600018361a0286400c000c0182e0203815800060b01c0a1500300014060a01c0a0060501026020380016e00090440407028418000f070080e0506b0000c0c03814000b6
  | 6, 0, 1 => 0x283c2d0381432c00050182c0710801800060b8080e2c003000141e030ac0e0b6000780c2a0381432c000f0183629028658000a030a00e0500300014060b01c0a0060009c0c160381400c000f0983607028658140403008020005b8003c06038144a196000283c061201c46c0005018040702889800060f8680a0005b00014060b01c001c6
  | 6, 0, 2 => 0x283c370101c6cc00050182c07160018001e0306c34050cb0003c041a8d00e1960004404070284000c00050180e0519801800170101c0a320030004c0203814200060009804070283400c000305c040518801800040305c04070030000c030101c0a0060005c04070280060c000f0185e02028658001e0200c04070cb0005c1e030080e056
  | 6, 0, 3 => 0x7808061780832c000f0fc7c02038658000a0f02410050cb000141e030580e2360501012020381400e000305c043d02801800060b808340500300008350101c20006000282c07028c800c00050187807028658003b030080e050cb00014060b014620060002808060b01c00c0a09824040702801c000a0f01874071cb0006a020381470006
  | 6, 0, 4 => 0x784c02038141ac000f018184802865800060101c0a470030000c17010040a0060005c8c020381460c000f0188a1f028658141e0202404070038281206010040a007000182e070291000c00050182c3d028018000a0f0080e0521b00014092101c0a006000280c160d01400c00050780c4103815800401a8080e050030001406010f4001c6
  | 6, 0, 5 => 0xf0106a0203835800060b8089e05003000141e048080e236001380c020381400c00050182c01028018000a268080e050cb0003c060101c0a4c60002808090101c00c000312c0407028018000a0f0f804072530003c110101c0a0d60001836290286400c0005018043d10801800260d81c0a19003000141e0301c0a496
  | 7, 0, 0 => 0x283c0603814b419700028b2062c0680a19700028ae060101c0a197000780806011582a197000283c5003814640b7000283c0e0381488197000280c020386438557000780c0c0101c58197000283c540381488307000280c0203814a60d7000283c3e1a8080e19700028a4060101c0a197000283c0628014620b70014424060101c0a107000283c04031400e0b700078041a028c82a197
  | 7, 0, 1 => 0x283c0601014ca197000283c063201c0a197000780456028c82a197000283c04048080e19700028a80203814a63070016c3c060f98c0a19700174141e031880e057000283c063101cc2197000280c600381488197000780c0c0117c0a197000280c46038148819700178141e030080e057000780c200101c2a19700174141e0101c645c700018040716054320070016c0c1f0381432007
  | 7, 0, 2 => 0x283c060381488197000283c060391032237000780c02360142a19700018040702854000b70009c3c060381488197000280c020381432557000283c06011ac0a19700078d4350101c0a197000282406010680a197000283c060101cd2197000780c02039a02a19700078ce060f8680a197000280c0518910a6197000281c0203814a6197000780c02039982a19700028080603910a6197
  | 7, 0, 3 => 0x780c0203814e6197001743c3f030080e057000283c54030080e237000280c020394c32237000283c060101c0a727001741406010040a007001443c063101c0a107000283c671f0080e197000780871030080e197000283c06039c088197000283c060101cde237000280e05220c8a6197000283c063701c881970017414060381488007001b4141e031400e057000283c061a01c58197
  | 7, 0, 4 => 0x280c02039f0a6197001ecba060101c0a15700174141e03008621c700174141e088080e057001d8ba0a030080e007000283c110101cc21970002812060101c0a007000280c023d01432007000283c06010c4f2197000280c02029e032007000280c020381400777000280c6e0101ca6197001443c060101c58107001d8141e030080e19700174ea0a030080e057000283c063a0080e197
  | 7, 0, 5 => 0x29088303814881970007904060101c2a1970001804051885432007000100c020385432007000283c02038c8f219700174141e0300902057000780c800101c0a197000000c170101c0a006001fc3c060f81c0a197000780c023f0680a197000780c02039702a197000780c07161102a197001743c06010680a157000283c0603814fa197000280c1603814a6197000780806060080e197
  | 7, 0, 6 => 0x22414060101c0a00700174141e020180407700220a21e030080e057000080e051905432007001ec14060101c581970001804071614c2a1970016c0c1f03814a6197000780c1f2c0680a197000780c0203a1c2a197000283c06310680a197000283c060101c0a867000283c060101c6c1c7000780c020f98c0a1970007818020381464197000283c064281c0a19700174141e0101c641c7
  | 7, 0, 7 => 0x174141e0101c0a327001443c06012040a107000283c06470080e197000280c1a0291032007000283c02039846419700174141e339080e057001383c060101c0a197000780c8d010142a197002303c041a8080e197000283c060b01c0a007000283c061a01462197000283c064581488197000283c04030d00e197001743c06011580a15700174141e4501804077001443c110101c0a107
  | 7, 0, 8 => 0x787e06010680a197000283c063d0148819700254141e030080e197000283c064a01c0a197000780c93010680a1970017414060381488537002486a020381432007000283c340381464197000780c020381522197000283c060101c0a367000280c0202a3c62197000280c9003814000b70002808060101d1e197002301e060101c0a0d7000780c170113c0a197000780c02038142a0d7
  | 7, 0, 9 => 0x283c06038848819700029081e1f0080e19700028a806010f40a00700078a802038142a307002703c06060080a197000280c9b0101c0a00700028a806010680a00700268141e032640e05700028040702a3c64197001443c06010146210700260141e030080e197000283c060115858197001443c04030080e107000780c02038152e197000283c064b0080e197001d8ba0a0f0180e447
  | 7, 0, 10 => 0x283c020d0c8321c7000280c020381470007000180460038142a197000780c0c03814320b7000188c02038142a197001d8ba0a030080e537000283c06012800a1970027c3c06010680a197000280c023d014a6197001443c020381464107000283c06012780a9d7002301e0e0101c0a197000780c05189102a197000781c02038142a197000780806039102a197000283c04098080e197
  | 7, 0, 11 => 0x2944060101462007000283c3e0101c32307000294404030080e007001ec14060101462197000780c350101c0a0d70001804051894c2a197001ec1404030080e197000100c020394c2a197000283c060a01c0a197000283c060101cd00d700174141e030080e797000283c060400858197000283c06280680a0b7000283c060101c32a17000780e05220c82a197000280c02038b020007
  | 7, 0, 12 => 0x283c0e0101cd019700028040719170320070022014060101c0a007000283c06012900e197000780c16038142a197002483c3503814881970002944020381464007001ec140203814641970006014060101c0a0b7000080e051914c2a197000780c6e0101c2a197001740c02038142a007000283c020381546307000780c02038142a197000780c020385432237001743c06060080e057
  | 7, 0, 13 => 0x283c06012a40a197002486a0203814a619700174141e030d00e05700078a8170101c0a30700174141e020d404077000780c020381550197000283c0403008ac197000280c0203800161c70002824060381488197000280c1a02910a6197000283c060101d4e197000283c3e030086219700174141e030094c057000280c62038143200700174141e030080e617000283c0603a9488197
  | 7, 0, 14 => 0x284c020381432007000283c06038155a1970009c0c0203814000b7002b03c060101c0a197002110602038142a1970009c4c0203814320070000014060b01c0a006000182e460101c0a197000283c022b014641970017414060101c0a8f7000283c3e0101c64197000283c060101d56197000780c170101c321c700174141e032a804057000780c020f868581970504c0c0203814000b8
  | 7, 0, 15 => 0x280407028c820007000780c170101c0a197002bc3c06010680a19700174141e03008341c7000280c021481432007000fc0c020381432007001ecba0a030080e1c7000283c0601068f21970009c0c0214814320070006014060101462197000601404030080e197000283cae0101c0a197001443c060101cc2107000280c0203814000b7000280c02028c4200070002808060101c20007
  | 7, 1, 0 => 0x28040719064001c700028b2062c01c0a367000280c024081432007000780c170b01c0a197000283c07220c8b8197050100c0203814000b8002cc0c020381564197000283c06228080a19700018041a0285432007000283c06010b162197000283c02160c464197000280c0218864001c700060140203814641970002822020381432007000283c060101d60197001743c060381488157
  | 7, 1, 1 => 0x28040719170a6197000283c04030900e1970009c0c02028c43200700174141e030087a0570009c08060101c32007000283c06012dc0a197000283c060101c6cb67001d8ba1e030080e157000283c06012d40a197002301e06011e80a197000280c5003814000b7000780c023d0142a1970007808b40101c2a197000280c02038b032557001ecba0a030080e057001740c0203814a6157
  | 7, 1, 2 => 0x280c010291032007000280407028c83200700028ce420381432007000280c020d0151e1970009c0407028c8320070001804560285432007000780c02038842a1970002914060101c32007000283c060101c1a1c7002e83cb9030080e197000283c0e0101c0a0d7000280c6203814a6197002e03c060101c0a197000283c061a0680a1970007808060107c341970002808060101c32007
  | 7, 1, 3 => 0x28a8460101c0a307000780cbd0f8680a197000283c060101c0a0d7000283c0618910321c7000283c0e0101c321c7000283c1103814881970009c3c060101c0a0d7000283c02038c832bc700028a8060381488007000283c540101c601c7001443c06010680a10700174141e03008ac057000787e06038148819700174141e1f01804077000283c065d8080a19700078041f0d01464197
  | 7, 1, 4 => 0x60ba0a030080e057003043c060101c0a1970017414c00f01804077000283c07220c8321c7000280c02038157e197000fc0c0203814a6197000283c040300962197000280c1b0381432007000283c0640814881970009c3c060101c0a107001640c58038142a197000283c0604014320b70009c0c1b038143200700028a806010040a007000283c060101d7c197000780c1a029102a197
  | 7, 1, 5 => 0x283c040301c88197000294406010680a007001ec1406010680a197000480c02038142a19700018041a0294c2a197000280c02028c432557000283c0202ac464197000283c0203b10641970002808060101c325570007986060101c0a197000780c0203a942a19700174141e0300858317000280c021894c321c700174141e030200405700028220203814a6197000283cc2030080e197
  | 7, 1, 6 => 0x280407028c832557000283c0403008021970001818020381432007000283c540b01c0a30700174141e0101c58327000780c170101c42197000780c56029102a1970002804071914c321c70017414060101c001c7000283c8a0301c88197000280c02039e432007000283c062801d8e0b7000280c0240814a61970002880060101c0a007000283c06630080e19700174141e030098a057
  | 7, 1, 7 => 0x283c3e0300834197001d8141e0300862197000283c0200814641970002914060101ca6197000283c0203b1c64197000280c460b01c0a197000780c1f0d014320b7000283c060101c0acb70002808060101ca6197000283c070291064197000283c065e8e80e197000283c060b01c321c7000283c060101c58367000280c5003814a60b70002994c9030080e1970017414c8030080e057
  | 7, 1, 8 => 0x280c020381400cf7000280407028c8007770002808350101c32007001d8141e0101c641970016c3c060f81c321c7000283c060101d9c197001743c060107c34057000280407028c8a61970017414060101c0a007000280c02530143200700028ce4203814a6197001744e060101c0a007000799a060101c0a197003303c060101c0a1970001804560294c2a197000283c060101c32237
  | 7, 1, 9 => 0x283c06011e80a0d7000780c0203815a819700174141e0201804317000601406010680a197000283c066981c0a0b7000780c62038142a197000280c020d01420007000283c06013480a197000780407191702a197000280c4203814000b7000787e06013440a197000283cd0030080e197000280c340381432007000283c061401c0a197000283c060b01c0a19700174141e03008c6057
  | 7, 1, 10 => 0x280c020d064001c70036c3c060f81c0a19700174141e020080e327000283c0603815b4197000283c060101d3a1c7000280c0203815b2197000780c0c0381488197001741457030080e057000283c060101db0197001440c02038142000700079ae060101c0a19700174141e0301c881c70016c3c060f81c0a197000780c020d015ac197000283c0603910f2197000780c0203815aa107
  | 7, 1, 11 => 0x283c060101dba1970017414060101c0a55700018180203814a619700018040102854320070017414060101ca61c7000280c0203814004a7000280c5803815b8197000280c02039e4a6197000283c060101462367000283c04030080e367000180e052205432007000283c020d0b0641970507808060101c000b800174141e030080ab1700174141e030080ec4700174141e0101462327
  | 7, 1, 12 => 0x283c0601015c0197000280c021e8143200700174141e0300802057000780c0218854321c700174141e030080ec77000782202038142a197000283c06010c432df7000283c041a81c881970009c0c020d01432007001500c02038142a0070002808060101dbc197000283c540101c42307000283c02038146436700174141e0301c0a447000283c065301488197000283c060398488197
  | 7, 1, 13 => 0x2808350101ca6197000283c060101c0a397000283c061007c0e197001d8ba0a0f0180407700078040719054321c7000280c0702b8888007000283c045a0080e197000283c0601014f0197000283c02038c832df7000280c02038b0000b70017414060101c0a537000280c0253014a61970002804076f01464197000780c02408142a197000280c0702a3c88197000283c060101c32e17
  | 7, 1, 14 => 0x283c060d110321c7002301e060101462197000280c020381546007000280c022b01432007002301e04030080e1970007808060101c2a197000283c067281c0a0b7000780c170101c58197000287c060101c32007000283c350101c32237001443c060381488107000780c02720142a197000283c067181c0a197000780c50038142a0b7000280c3403814a6197000780c9b0101c0a107
  | 7, 1, 15 => 0x1ecba0a030080e2c7000780c020d015d6197000283c060101c0aea700174141e030080ee97002301e020381464197001440c0203814a6107000780407028c82a197000280c0702911d0197000283c060b01c4219700078ce42038142a197002483c350101c321c7001ec14e7030080e057000280c1f03814000b700079cc02038142a1970007914060101c2a1970002824060101c0a107
  | 7, 2, 0 => 0x29e2060101c0a197000283c06780080a197000283c061000862197003bc3cb9030080e19700029dc060101c0a197000280c02160c432007000280c080101432007001500c170101c0a007000283c067681c0a1970002944060381488007000280c020d01432557001ec14060381488197000180e052214c2a19700174141e03008342c700029d8060101c0a007000280c020d14c321c7
  | 7, 2, 1 => 0x283c3e0301c88197000280c021e814a619700174141e0325804077001ecec0a030080e197000280c02028c4000b70002808060101c000b7001752a0a0f01804077000283c200101c6419700174141e03009a2057000280407160c83200700079e606060080a197000283c06791200a197000280c026281432007000283c064801c0a0b7000782e020381432307000283c061e81488197
  | 7, 2, 2 => 0x283c060101c580d700029f0060101c0a00700174141e030080edf7000780c170101462197000780c02039e42a197000280c020381400f770007808060b8080e197000780c030101c0a197000283c02039a064197000283c062b014881970017414060101dbc057000780c1f03815ec19700029ea060101c0a19700018040702bd032007001d8141e030083419700260ba0a0f01804077
  | 7, 2, 3 => 0x280c070291020007000283c060381466197001ec14060101c0a007000280c022b014a6197000283c063101c321c7000280c02318143200700174141e03009fa057000782e020381464197000283c060101df8197000287c060101ca619700018041f0d01432007000283c0603815f6197001743c060101c2a1c7000283c067d01c0a197000280407028c8000b700029f2060101c0a197
  | 7, 2, 4 => 0x283c0601015fe197000280c020081420007000782202038143210700175180f030080e057001743c060101c0a157000780c02530142a197000780c02039842a197000283c060101c32fe7000283c06160c488197000283c0e0101c58197000283c06040148819700174141e02018041a70006014060381488197001ecba0a030080a317001ecba0a0201804077000283c540101c58307
  | 7, 2, 5 => 0x280c0801014a6197000283c06010680a367000601454030080e057000283c063101c0a197000280c020381602007000283c07161106419700174141e010680a327002301e061a01c0a197000780c020381600197000280c0722064001c7000780c34038142a197001ecba0a0101c0a3270007808350101c2a197000283c066281488197000280806010c432007001b414060101c0a007
  | 7, 2, 6 => 0x174141e0308004077000280407160c8a619700028a8060101c001c70017414060101c58007000283c040323404197000280c024c81c0a007000280c023001c0a0b7000283c0203a1c64197000787e060101c321c7000280c0262814a61970002a04062c01c0a197000280c0202ac43200700018040702a3c2a197000280405188c832007000280c02160c4a6197000280802038c832007
  | 7, 2, 7 => 0x283c06014200a197000283c060101c460b7000283d07030080e197000780d06038142a1970009c3c260101c0a197000780c020d054321c7000780c1f0d01488197000283c060b01c58197000283c060106832df7000280c0702910320070002a0a060381608197000283c0601014620d7000283c04030080e0d7000283c110101c321c70009c0c07029103200700018040702c0c2a007
  | 7, 2, 8 => 0x9ca8060101c0a007000283c062801c161c7000283c061a01cd0197000787e060101c0a197000283d0e030080e1970009c3c06010a40a197000283c0203814640d700434141e030080e197000280c0203814a70c7000787e060142c0a19700174141e030080e687000283c063181488197000283c8d0101464197000797206010680a1970002a14060101c0a0070007a12060101c0a197
  | 7, 2, 9 => 0x280c0231814a6197000283c06010ac0e197000280c503001c0a0b7001ec0c02038142a197000283c04030c488197001d814060101c32007001743c060b8080e057000786a0203814323870016c3c060f81c5819700018041f0d014a619700028a8060101c0a007000798604030080e197000780c351a01c0a197001d414060101c0a19700078ce350f81c0a197000280c0203814010f7
  | 7, 2, 10 => 0x283c040391064197000283c672101c321c7000780c0203c502a197000280c023001462197000280806011800e197000280c46010146219700028a8060b01c0a007000780c021e8142a197000280806230080e197000780c022b054321c7000283c0603c4c88197002301e06010680a1970002906020381624197000780c020381607117002880c02038142a007000280c020381620197
  | 7, 2, 11 => 0x174141e030080e5c700174141e0301c58447000280c072214c321c70009c3c060101462197000280c027281c0a00700028046003814641970009c3c04030080e197000288c020381464197000283d16030080e237000283c06013900a197000280806010c4a6197000283c062801c0a0b7000283c0602ac488197000283c0603b1088197000283c051891064197000283c060101e2a197
  | 7, 2, 12 => 0x283c061000834197000280c0202ac4a6197000780c022b0142a197000280405188c8a6197000280c020d0b03200700174141e8c018040770007a2e060f81c0a197000280802038c8a619700174141e41018040770017414060101462007000283ce60101c0a197001741404030080e007000280c070291032557000280c0203ba432007000787c060101c2a197000283c06010c432237
  | 7, 2, 13 => 0x780c028e8142a197000280c0702910a6197000280c02038146c007000280c02038163800700174140203814640070017414060101c585370046c3c060101c0a197000283c060081488197000283c0603b1c88197000283c060b0146219700174141e030080e877000283c060101c0b1a7000283c04030580e197000283c060101632197000283c02038c8322370009c3c020381464197
  | 7, 2, 14 => 0x780c17010680a1970009c3c060d81c0a1970007808350101c32107000780c02160c42a1970016c3c060f8146219700079ae04030080e197000780c08010142a1970016c3c040307c0e197000600c02038142a19700174141e0323404057001d8141e0301c881970001804070285420007000280c026881432007000283c160381464197000280c020d014000b700224141e8f0080e057
  | 7, 2, 15 => 0x283c420381640197000780407160c82a197001d814060101ca61970016c3c1f03814641970001804070a864001c7000283d1f0101c0a1970002808130101c320070507808090101c0a198000280cf203814000b7000283c061a01c0a0d7000280c020386400df700078e2060101c0a197000780c02628142a197000780c17010f40a197000283c060d81c0a197000780c0c0101c321c7
  | 7, 3, 0 => 0x280806010683200700028a8060101c42007000283c060d0b088197000283c060101d8836700174141e03014624470007a4c060101c0a19700174141e070080e057000283c060101e4a197000780d240101c0a19700174141e020180e447001ecba0a0300834057000283c060101cf2197000283d23030080e197000283c0603ba488197000283c060101e44197000283c060101e42197
  | 7, 3, 1 => 0x17414060101462537000780c02318142a1970002a50060101c0a007001741404030080e537000283c060381488367000280c0203ba4a61970027c3c06038164e19700174141e0381488327000186a02038142000700018040702854320070002824063101c0a197002483c350101c58197001741406011800e057000283c061a01c321c7001741406230080e057000283c0e1a01c0a197
  | 7, 3, 2 => 0x174141e031b804077001443c060101c201c7000283d2f038165c19700174141e030080e057000283c069681c0a19700174141e030080e237000283c060101e58197000283c04030080e397001d8ba0a0f01804317000283c060101c0b2b7001744e1e030080e057000283c066881488197000283c060101e5419700028041a028c832007004a4141e030080e057000280c020d0b0a6197
  | 7, 3, 3 => 0x780c0722054321c7000283c060101c0b32700174141e030580e057000281e060101c0a0d7000283c06010680a0d7000283c06988080a197000283c060391032df70002a60060101c0a007000283c06550080a197000280c0203814a6367001d8ba0a0f0080e32700018040702aa032007000280c076f01488197000780806010c42a197000283c061a01c0a1970017414020381464537
  | 7, 3, 4 => 0x2824110101c0a197000780c0202ac42a197000283c060101c0b357000780c0203b102a19700078ce060601c0a197000280c0203815c4007001443c060101c0a0d7000780405188c82a197000780802038c82a197000283c060101c941c7000283c0203884641970027c3c060d01488197000283c040101e68197000283c06014cc0a197000280c0268814a6197000280c025481432007
  | 7, 3, 5 => 0x283c04033c00419700028b2062c01462197000282406012040a19700028b204031600e1970001804070285432557000280c020381670007000283c040306888197000283c060101c1b377001ec14060101c321c7001743c060101c5815700174b61e0307c0e05700018040729854321c7000283c06010166c197000280c020394c32df7001443c060101c0a107000280c020381606007
  | 7, 3, 6 => 0x283c1a0291064197000283c06010167a197000780c0203b1c2a197000280c46010f40a1970007880350101c0a197000283c063101c58197004f03c020381464197000280c02300680a197000280c029d81c0a007000280c46010680a197000283c020381674197001741484418080e057000182e020381432007000283c0603816720b7002301e060381488197000780c07029102a197
  | 7, 3, 7 => 0x283c02a1014641970009c3c06010680a197001ec14060101c0a1970001804070294c2a1970016c3c0603815ac197000283c060101e82197000280c170101c0a0070002824060101462197000282404030080e19700028080601068a6197000283c060101e80197000280c020b01c0a007000283c060101c0b3f700028093e030080e19700028b2580381464197000780c02008142a197
  | 7, 3, 8 => 0x283c092101c0a197000283c060b0680a1970006014060101c0a107000280c025b81432007000283c061001c88197000282402038146419700028041a028c8a6197000283c060101e28197000280c071611032007001741406010680a007000283c0203a9464197000283c0601158321c7001d83c060101c2a197000283c350101cf2197000780d4303815d6197000283c060106832237
  | 7, 3, 9 => 0x283c06011580a197000283c061a1e80a197000283d49030080e19700028a8060101c58007000280c0203840001c7000280c0702910000b70002a9004030080e197000180407028568e197000283c113101c0a197000787e060101c58197000283c06039a088197000280c02038168c007000283c060101e8a19700174141e03008f4057000283c060b0f40a197000786a020381688197
  | 7, 3, 10 => 0x9c0c02038141a007000280c0203816981970007808350107c0e197000283c020381696197000283c060391294197000780c170381488197000780c020d0b02a197000280c0200814000b70016c3c060f8680a197001743c060101462157001743c04030080e15700174141e030080e217000283c110101c58197000283c06312040a197000780c0203ba42a197000283c0604008321c7
  | 7, 3, 11 => 0x283d530381488197000780c02038142a367000283c06a901c0a197000280c020381420007000780c0203856a2197000283c062801c580b7000283c0631014621970009c0c020381420007000283c06014740a197000283c04031880e197000280c0203816a0197001743c020381464157000283c06010169e197000283d4e030e80e197000283c060101c0b4d7000280c02038141a007
  | 7, 3, 12 => 0x283c820301c88197000280c051891032007000281c020381432007000283c672101c58197000280806039103200700554141e030080e057000780c022b0b02a19700028a8020381400307001741459031600e057000283c0603910b8197000283c62038146419700174141e030680a447000283c06015500a197001ecba0a0301c0a447000780c02688142a197000182e0203814a6197
  | 7, 3, 13 => 0x280c0716110a6197001741412030080e057001741406010680a5370002ab01e030080e0570507812060101c0a008000280806010043200700174141e030080ea57000283c06ab81c0a197000283c0603a1c881970007808b90300834197000780c020385432df7000780c02038148e197000780c020f868321c700175241e1a8080e0570001804076f0142a197000283c0602912ac197
  | 7, 3, 14 => 0x283c064681488197000280c020386400237000280401028c83200700028a8060101462007000283c06ae01c0a197000780c170101c0a007000280854030080e007000283c0603815c55b7001d8ba0a0f018041a7000283c0601016b4197000787e060101462197000780c0203815e819700079680203816b2197000787e04030080e197001ecec5d0501804077000280e05220c832007
  | 7, 3, 15 => 0x283c02188c8321c7000283c060101c0b627000280c022c01c0a36700028a8020381464007000280c6e0101c32007000283c0603814880d700585f01e030080e057002303c110101c0a197000780c02b00142a197000787e020381464197000780806010682a1970003c0c0203816be197000283c061201c0a19700078ce3f2101c0a197000283c060101ebc197000283c06ae81c0a197
  | 7, 4, 0 => 0x283c06012c4321c7000280c160381432007
  | 8, 0, 0 => 0x283c06014ec0e050cc000141e032f40e052206600000050780c072206438e00050780c02b301c0a198002483c060101c0a150cc000141e030080e050cce200000050780806010c432e00050780c0203816ca19800029441e030080e190e40001404030080e050c80200164050780c02038b033000050780c022b01c0a198000280c0203814320005c000141e0358c0407028660000a0f018040702c0c330000507804070291064198
  | 8, 0, 1 => 0x280c0203814a7670cc001741e030080e050a8660000a032f404070294c33000052883c060101c0a19800000ba0a0f0180407163800000a030080e530c871c000a0f19c0c0203864390000f0180407028c82a198000280c50011800e050cc000141e030080e059a0660000a0f0182e020381433000050780c020b01c0a19800000141e030080ab10cb800000a0f0080a3119065c000a0f018a0020386439000000283c040101c64197
  | 8, 0, 2 => 0x283c060101c0b460cc0003cf3030080e050a8660016b050780c020381433000000283c06010040a197000283c06280080e050cc000141e02018043a038660005b0f018041f0381433000050780c0203da80a198000283c0403008be070cc00015690f0197a02038660005d050780c020d014330000507ad0060101c0a19800000141e0301c0a440cb80014590f0180407028da0007b2e8280c020381433000000280c020381432557
  | 8, 0, 3 => 0x23014060101c0a19004000ba51050780c02038160000a0f018040702db833000288283c060101cc219800000ec0a0f01804070cb800141e020180e05220660000a0f03c0c02028c43300005078a8060101c58198000283c0f0201804070cc000141e030080e1908072000000501804070294c32e00050780c0702910320b80002ada1e030080e050cc000141e338180407028660000a0f008be07028c833000b60283c060101c0a198
  | 8, 0, 4 => 0x283c06015c00e050cc000149c0f0180407160660000a0f018040702864470002c8780c02038142a198000283c060101c0a19084000141e030080e05b786600164050780407028c833000050780c024f01d0e1980002808060101c0a530cc00014060101c0a530c82e0000a0f0180407028641b000050781e02038146419800174141e030080e05224000141e030080e057b066001640507808060101c330000f018041f038142a198
  | 8, 0, 5 => 0x283c06015c80e050cc000141e030080f71028660000ab48780407028c833000050780c02038164e198000280cf20101c0a190040013e0a0f0180e05220660000a0f15004070286461000000283c060106858197000283c060101c0b200cc000005d050780c02028c5c000a0f018dc02038143300000174141e020180407700000141e030080ee90cb80015690f0180405188660000a0f4bc0c020381433000055a43c04030080e198
  | 8, 0, 6 => 0x2ae81e030080e050cc000141e0101cde05190660005d053e03c060101c0b00005078a8060101462198000283c042a01804070cc001180a0f0180e05220660000a420780c020386439000050780c022401c0a198000283c06011bc0a310cc000000a0f0180407028d9c000a0f0100c02039bc330000f0186a020f81c0a198000283c060101c0a0005c002e60a0f0180407028660009a050780c02038143300000174141e0101c0a327
  | 8, 0, 7 => 0x23014060101c0a530cc000141e030080e19180720000aba8780c020381433000051640c022c01c0a198000780cbd0101c0a150cc000001e030080e150c871c000a0f1500407028c833000050780c020081c0a198000283c06010680a440cc000ba0a030080e050c80200000050780c0203865bee00000280c0203b780a19700174141e03008be0702c000141e030093c070c8720000a0f01804420386439000288283c06010680a198
  | 8, 0, 8 => 0x16c141e030080e2c0cc000bb64050780c02038160000a0f01804051886401000050780cf20381488198000283c04030080e19004002c20a0f0180407028660000a0f19c6a020381433000052703c04030080e19800174141e07818040702c00014ca0f0180407028660007b2e8283c060101c0b000050780c0203816f01980002aee1e030080e050cc00014840f0180407028660000a0f01805760381433000138283c060101c0a198
  | 8, 0, 9 => 0x174141e03009320702c000141e030080e320c8720005d055a43c060101c0b000050780c02038b02a1980016c141e0307c0e050cc0001406790080e0529866000762e8283c060101c0b000052883c060101d4a19800000141e010680a320cb800ba0a0f39c0c02038160000a0f0080e051906401000052703c02038146419800001180f030080e050cb800001e030080e050a865c00000507808060106832e00490283c060101c321c8
  | 8, 0, 10 => 0x2af61e030080e050cc000141e7981804070c8720000a0f5e80c020381433000050780c0203814329d8000283c060101ef2050cc000000a0f018400203865c001e030080e050aac8330000507a2e060101c0a1980000014060101c5819003800141ea70100c02038660005d050780c070291033000050780c0203815b81980007808060101c0a150cc000141e030080e059c86600092050780c0203814330000f018040702854320b8
  | 8, 0, 11 => 0x283c060101c0ad50cc00014060101cde05478660005b0507808060101c33000050780d7d0381488198000283c045c81804070cc002f80a0f018040702866000762e8283c060101c33000050780c020f81c321c8000283c09030080e050cc000141e07818041a028660005d05078a8060101c0b000000280c0203814000b7000283c06011880e050cc000141e030080e050c9de0005d0501804070294c330002e8283c060101cde058
  | 8, 0, 12 => 0x283d84030080e050cc000141e0360c0407028660000a2c8780c020386439000050780c02c101c0a1980016c141e0101c0a320cc000141e036040407028660000a0f018040702e0033000050780c02028c4a6198000280c02038148819004000141e020180407298660000a0f5fc0c020381433000288280c020381432008000283c061a8080e2c0cc002fc0a0f018040702866000000f0182e020381432e002d8283c060101462198
  | 8, 0, 13 => 0x283c020381464150cc000000a0201804070c801c0000050780c071611032e0000174141e0300834057002303c060101c0a150cc000007b2e8280c0203815c000a0f0080e051914c33000448283c060101c0a19800174141e030080e0500400015690f018041a028660000a510780c02038b033000050780c02028c42a198000283c060107c0e050cc000141e0201804070a8660000a0f018040702d7c330002e829381e030080e058
  | 8, 0, 14 => 0x283c540300834050cc000141e0314004070282e00189050780c020381433000000280407028c8320070000014060101c58530cb800141e3381804071606600188050780c020381433000050780c020d1bc0a198000283c060101c0b870cc00014590f0180407028660000a030080e0529e1833000050780d850101c0a198000283c06280080e2c0cc000141e79819e40202866000000507904060101c32e00000280c02028c432007
  | 8, 0, 15 => 0x283c060101c5819084000141e338088407028660001e338fc0c020381433000050780c020381432388002303c061a8080e050cc00014060117c0e050c8020008c050780c02039a033000050780d8a0101c0a198000283c670307c0e050cc000000a0f018040702835c0000050780c8d0101432e00288283c060381488198000780cf20101c0a150cc000141e2a018043d0286600092050786a020381433000050780c9b0101c0a198
  | 8, 1, 0 => 0x283c060101c0b8c0cc002c80a030080e050c8020005d0f01804070285433000050780c020381716198000283c060101c0b670cc000141e0101c0a329a06600000050780c051891032e00000283c0e0101c0a19700000141e020180e440cb800ba5b050780c02038160000a0f018041a028640100005018040702910a619800000141e2a0080e0518380014a20f0180405188660000a5107808060101c33000288280c0203814a6198
  | 8, 1, 1 => 0x283c06011f80e050cc000000a02018040729865c000a0f19c08060101c330002e8283c060101c0a1580063c141e030080e050cc001100a0f01804070286600000050780e05220c832e00050780d8e0101c0a198000001406011800e050cb800141e098180407028660018d050780c020381433000000280c460101c0a197000283c06280080a310cc000ba0a0f01804070294e0000a0f0100c500101c33000052883c020381464198
  | 8, 1, 2 => 0x141e030580e050cb800141e030080e05890660000a0f018be0702910330000f01804070285433118000283c060f9600e050cc000000a0101c0a3229865c000a0f19c0407028c833000000283c06370080e19700000ba0a030080e0500380015020f01804070286600000050780c020386446e000009c3c060101c0a197000283c500101c0a320cc000141e030080e1905872000000501804051894c32e0005078ce060101462198
  | 8, 1, 3 => 0x283c06468080e050cc00014060117c0e05298660000a0f018049e038b0330000507914060101c0a198000283c06011080e2c0cc000141e078180e05220660000ac88780c0203814330000501804073781432008000283c04030080e1911c00014060101c0a53c80660000a0f01804070286417000050780c02028c432108000283c06038148819adc000141e0201804070c8420000a828780c070291033000052103c060101c58198
  | 8, 1, 4 => 0x283c06010680a530cc000000a4220c040702865c141e0201804070286417200050787e060101c0a198000283c06010d00e050cc000141e030080e2c0c8c20000a0f019260203814330002e8283c061a8080e058000003c060101c58150cb800b60a0f018041a0286600164050780c070291033000c90283c060101c0a19800000b61e0307c0e050cb800141e0101c0a320c8420000a2a01804070286401000460283c060101c0a0d8
  | 8, 1, 5 => 0x283c022c01c0a320cc000149c030080e050c802000002e8283c060381488e000507a2c060101c0a1980027c141e030080e050cc00015690f0180e05220660000a0f018a0070286417000460283c060101c321c8000283c06010680a150cc001240a0f0180407160660008c050781c0203814330002e829441e030080e058000283c060381489040cc002c80a030080e05298660000a0f0180458028c433000050780806011600e198
  | 8, 1, 6 => 0xba0a030080e0529b800ba0a0f19c0c02038160000a0f0180e6f0291033000053283c04030080e198005b0ba0a0f018040702c000141e030080e2c190660000a420780c02028c433000052103c04030080e198003bc141e030080e050cc0003c060101c0a440a8660000a0f0180407ca81433000000280c020d0143200700174141e03140040702c000a21e030080e050a86600194050780c020381433000050780c020381433938
  | 8, 1, 7 => 0x2b301e030080e050cc000141e79818040716066000000f0100c020385432e0005019200203814320080007968060101c0a150cc000141e02018049e038660000a0f01b2e020381433000052103c020381464198000283c06016580e050cc000141e033c804070c8720000a0f1500c070291033000001d8ba0a0f01804077000283c06011580a150cc001180a0f0180407028660005d050780c830101c0b000050780c0203814f2198
  | 8, 1, 8 => 0x283c40030080e050cc00014a20f018041a028660000acd0780c020381433000490283c06010146219800029381e0301c0a440cc000141e020d4040702866000920507808060101c33000050780c020381732198000283c060107c0e2c0cc000001e0101c0a320a865c000a2a01804070294c330002e8283c060101c0a108000283c024f01c0a320cc000141e023240c02038660000a030080e6f0294c33000000780c02028c42a197
  | 8, 1, 9 => 0x174141e03008b00702c00000920f0d4040702865c000a0f018a0020d014330000f018045f038142a19800028b21e030080e2c0cc001240a0f0080e05190660009a2e8283c060101c0b0000507af404030080e1980016c14060101c0a19004000159c0f01804070286600000051640c580381432e00000283c060d0148819700174141e03478040702c000ba0a0f01804070c8720019b050780c020381433000050780c070291032008
  | 8, 1, 10 => 0x674141e030080e050cc000ba0a0f0180407028660000a0f018040702d10330000501804070285432008000781e060101c0a150cc000149c0f018049e0286600000050480c020381432e00000280c020d014a6197000283c670300834050cc001740a0f0180405188660000a0f018180203814330005d0283c04030080e198000283c54030080e0500400014af0f0180407028660000a4e01804070294c330002d8283c060118c0a198
  | 8, 1, 11 => 0x174141e030093c0702c000ba0a0f018044203816001612e8283c060101c0b000cf8283c060101c0a198000283c060107c0a310cc000141e02018041f038660000a0f018041a0286421000460283c06011e80a198000283c062101c0a1905c000ba0a420780c02038160000a0f19c0cf20381433000b20780c02038142a198000283c060101c0a1967c000141e0101c0a320c9de000ba050780407028c833000056783c060101c0a198
  | 8, 1, 12 => 0x283c060381488530cc00014061a8080e050c8020000a2c8780c02028c433000000283c02038c8b819700028b21e0201804070cc00014060101c0a530c9560005d050780c02038146100005078041f0381464198001fc141e030080e050cc000b60a0f0180e0522066000002e8780c02038142ae000507b40060101c0a198000283c060101c0a1988c000a21e030080e050c842001690f01804070285433000050780c02be81c0a198
  | 8, 1, 13 => 0x2944060101c0a190040003c54030080e050a8660000a2c8780407028c833000050780c07029102a19800175240a0f018040702c000b60a030080e05298660000a0f0197a1f03814330000f0180407378142a198000283c06016880e050cc000141e03008b01a028660000a0f01804070286495000050780c02038170c19800000141e031880e050cb800141e0300b4207028660001e030080e050abac33000288283c060101c0a108
  | 8, 1, 14 => 0x3c3f030080e050cb800141e0301c0ae222066000000501804010286400e000f01a8602038142a19800175740a0f018040702c001740a0f01804a6028660000a0314004070286401000052103c06010680a198000283c060101c581905c000ba0a0f0180407028ca0000a0f0180407d2014330000501804070294c2a198000283c060101c88190e4000000a0301c0a440c801c000ad18780c020381433000288283c060101c321c8
  | 8, 1, 15 => 0x283c06d28080e050cc000141e030d40e0522066000000f018041a0285432e00050780c1f03814320b8000283c060101c0a440cc000ba0a0f3cc0c02038160000a0f0197a02028c433000000283c06010c4321c7000283c04032f404070cc000141e030080e05518660001e030080e050a86401000000283c110101c0a197002703c060101c0a150cc000a20a0f01804070286600000051500c020381400e000519c0c020381432008
  | 8, 2, 0 => 0x141e4501804070cb801661e030080e050a8660000a030d404070294c33000000283c04030080e19700078a8060b8080e050cc00015a60f01804070286600092050780c020d01433000052883c060381488198000283cb4030080e050cc00014060101c0a1908002000892e8283c060101c0b00005079d8060101c0a19800000141e031400e0505b800ba0a0f018041f038160000a0f2f40407028c833000000283c02038c8321c7
  | 8, 2, 1 => 0x283c04030080a310cc000141e03140040763866000ba050780c020d01433000050780c02028c4320b800230141e030080e2c0cc000141e0201804070c82e0000a5101804070294c33000050780c0203815ac1980002b4e1e030080e050cc000000a0f0080e0519065c000a0f018a00702910330002e828b21e030080e05800000141e339080e050cb800141e350180407028660000a0f0180f6a0291033000000780c022b0142a197
  | 8, 2, 2 => 0x283c060101c0a19adc0001406010040e050c8020000a3381804070294c33000054143c060101c0a198000283c06010e80e050cc000b61e030080e050a8660000a0f0100407028c833000b20283c060101c321c8000283c0203814641905c0001406280080e05298660000a7c0780c020381433000050780407028cb50198000283c060101c0a197bc000141e0320c0e052206600000050180e052214c32e0005078ce060381488198
  | 8, 2, 3 => 0x174141e032f4040702c001240a0f01804c502866000002e8283c060101c38e000507a2c04030080e198006a8141e030080e050cc000000a0f01804073c865c000a0f4bc0c0702910330000f018040702856b2198000283c060107c34050cc00015a90f0180407028660000a0f019e402038b033000052100c020381432008000283c060381488190840004e0a030080e050c8020007b050780c0203814330000f01804070294c2a198
  | 8, 2, 4 => 0x1d8141e030080e050cc000141ed60180407028660000a030080e050c80061000051643c06010680a198000283c060134c0e050cc001de0a0f0100c02038660000a0f018040702866030000001804070285432007000280c0203814a619084000141e0301c0a44938660000ad58780c02038143300005018049e0381432008000280c022101c0a19004000141e033c8045f02866000000f01818020381432e00368283c060101c0a198
  | 8, 2, 5 => 0x28a806230080e050cc000000a0f018680702865c008c050780407028c8330000f0180456038142a19800000141e020d404070cb801240a030080e050c8020001e030080e05818543300005078a8060101c321c800174141e030080e2c0cc000005d050780c0203815c000a0f01804990381433000460283c06010146219800230141e0201804070cc000141e0201804073c8660000a0f0180407d681433000050780c580381488198
  | 8, 2, 6 => 0x2e814060101c0a19004000141e02019e402038660000a030080e05190640100005078a8060101c0a198001441412030080e050cc000141e030080e050cc3e0005d0507808060101c0b000050780c0203ba40a19800029081e0301c0a440cc000ba0a0f01804070282e0000005018040702a3c32e000f0186a02038142a198000283c060101c0a10004000141e3381804d1028660000a850780c020381433000050780c0203815d6198
  | 8, 2, 7 => 0x29e6060101c0a19004000141e0350c0407028660000a0f0180e05220646100005079e4020381464198000003c060381488150cb800141e2a0182c07028660000a4201804070294c33000050780407028cb32198000283c065e80834050cc000000a0f018041a0c871c000a0f0193c070291033000510780c02038142a198006b8141e030080e050cc000141e031080e052206600000288780c020381420e00052703c060101c321c8
  | 8, 2, 8 => 0x174141e0101c0a320cc000ba0a0f0180405188660000a030080e0529864610002e8283c04030080e1980000014a2030080e0500380014060107c0e050c8020001e0320c04070285433000490283c06038148819800000f60a030080e050cb80000060101c0a530a865c001e3381804070285433000050780c02038175e198000283c06013940e050cc0001406012780e05298660000a0300884070294c330000f018a002038142a198
  | 8, 2, 9 => 0x141e1f01804070cb800141e02018041a028660000a598780c0203814330000f0180407028543210800029381e033c804050cc001740a0f0180e05220660000ad80780c020381433000050780c020d014320b8000283c060381488320cc0001459030080e050c8020000a0f0180407028646d0002ea30141e030080e05800144141e031880e050cc001240a030080e05298660000a0f0180e05224b833000050780c0203814331c8
  | 8, 2, 10 => 0x14060101c0a10003800141ed88180407028660000a0f018040702864ab0000f0180407b88142a198002e814060101c0a530cc000141e798180e05220660000a030080e051914c33000050780cf203814320b80016c141e030080e190e4000141e030080e2c220660000a0f5380c020381433000000283c06011580a197000780cf2060080e050cc000a20a0f0180407160660008c050780c340381433000050780c900101c0a198
  | 8, 2, 11 => 0x780c350101c0a19084003640a0f0180407028660000a030093c076f01433000288283c110101c0a1980016c141e030080e050cc000141e2a0180407108660000a0f2e40c020381433000053cc0c0203814a619800028b21e030080ec40cc000000a0f018042c18865c0000050780c080101432e00050780c0203854321c800000300a030080e050cb800141e0307c0e05220660001e03008b00702854330002e8283c06790080e058
  | 8, 2, 12 => 0x4e060101c0a19003800a20a0f018040518866000510507808060101c33000460281e060101c0a19800230141e0300834050cc000141e030080e050a866000840f018040702854330000504c0c02038143200800028b21e0301c0a440cc00015280f0180407028660000a030083e070294c33000288283c06012040a19800000141e0101c58320cb80014065e8080e050c802000db050780c020381433000000280c0203864001c7
  | 8, 2, 13 => 0x141e032f4045f038660000a0f018040702b88330000f0180407028543230800144141e0101c0a320cc000141e030d404070c872001b3050780c020381433000000780c020f8680a197000283c060101462440cc000141e02018040722066000000501804070286400e000f018049e038142a19800028b2060101c0a530cc00015300f0180407028660001e0300884070285433000461443c060101c0a198
  | 9, 0, 0 => 0x50780c020381464198490283c060101c0a198050780c020381432308000780c02038142a197050780c024f01c0a198050780c022101c0a198052103c060101c0a198050780c022c01c0a198050780c020381432108050780c830101c0a198000280c0203814a619705078ce060101c0a198050780c500101c0a198000283c060381488197052883c060101c0a198050780c350101c0a198
  | 9, 0, 1 => 0x283c04030080e197050780c020381488198288283c060101c0a198000283c060101c581972e8283c060101c0a198050780cf20101c0a198460283c060101c0a1980507808060101c0a198050780c0203814320b8000283c060101c0a197050780cbd0101c0a198000283c060101c321c7051643c060101c0a198050780c020f81c0a19805079e6060101c0a1985d0283c060101c0a198
  | 9, 0, 2 => 0x280c020381432007050780c02038142a198050780c0203814a61982d8283c060101c0a198000283c06010680a197050780c020381432008052703c060101c0a19805078a8060101c0a198050780c02039bc0a19800174141e030080e057055a43c060101c0a198b20283c060101c0a198050781e060101c0a198050780c022f81c0a198000283c020381464197000283c060101462197
  | 10, 0, 0 => 0x283c060101c0a197
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 49
  | 5 => 58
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
  | 0, 0 => 0xe000f9c7879e203c383c7e1e65981f80003fff007e001e00fffc0fc0e0398199966f8ccdccd66655d407e1cc0ffff37fe66fe6bfffaff03ff000000000fc003c0000000000078003fc0fe01fe01fcff03cf3f003e7fe1e7880f0e0f1f879967f80003f00000000000000000000
  | 0, 1 => 0xfc00000000000ffffc00000000001f80000000007e001e00fffc003ffffffe00000000000000000001c01ff0000000007ff07fc000000000f0007f81fc000000000000007fffff00000007fffffff00000000ffc001fffff3f000f007ffe07fc001f38fff3c40787078fffccbf
  | 0, 2 => 0xfffffe0000000fc003c0000000000078003fc0fe00000000ff000f0000007ffffffc00000007fffffe001e000ff03f800000000000000fff001ffffe00fc003c01fff81ffe0000fc000007fffe00000000000fc0001fff803f000f000000001fffffc000000000000000000000
  | 0, 3 => 0xf00000000003fc03f80000007e0000fc000007fffe000fffff000fc007e0007fff000f000001f800701cc0cccb3600000000000000000f00000000003fc03f800000070007c000000001e1c1e30000003ffffffffffffc0000000000000007fffc0ffffffffffffffffffff
  | 0, 4 => 0xfffffff800000fffffffe00000001f80000000007e001e000000003ffc3f81fe07f3f00ff01ff81e78001e000ff03f806600663fc0a3c03f0e607fff9b000000000000007e0000fc0000000001fff00000fc0e0398199966f8000c0066640540701cc0cccb37c7fee66bff2fea
  | 0, 5 => 0xe000f8000000003f383f6000000000000fffffffffffffff0000003f003ffffe000c000f001ff801f9f8fe33f3334c839991994ccd51503f0e607fff9b03300331fe051e000780fc03f0181fe01fc00fc30f8003e700000000f0e0f18000000001e000ff03f807f80003fc0f3c
  | 0, 6 => 0x3f00007fff98fc003c01fff81ffe0780fffc0fe0000000000000000fc0000000003f000f000000000001e00000000007f807f3fc0f00fff0fff807e03fffffffe01ffe1fe07fffc000ff81ffe1ff0003f007ffc18e1e1877f0f1f0e078669807e0000fffc0000000000000000
  | 0, 7 => 0x3ff000000000fffc3ff800000001f87303fffcdfe001e00fffc0ff8003e71e1e7880000000787806607e1fc000fc0607f8780ffc0f03fc000007fffffffffc00000001f80000003fc0cc01980198ff028f00fff981fffffc00000000000001fffffc0fffc0000000000000000
  | 0, 8 => 0x1fffffff03ffc3fffffffffe0000fc000007e000000fffc0038003e000000000ffe0f1ff81e01ffe1fff00fc07f807f80c03f0c303f00007ffe0003ffc3fe0007e000000003fc00000000000ff000f3ffc3ffe01f80c0ff00fe7f81e79fffffc0fffc01f8007803fff03f
  | 0, 9 => 0xe000f80000000000000000000007fffff00000007ffffe000000000003ff800007fff0000fffffe001fffffc000000000000003fffffffffffff800000fc003c0000000001ff8003ffffe000000000000000003c001fe07f3f00ff01807e1860000000f003c007f80783fc0f30
  | 0, 10 => 0xfc0001f800000ffffc3f9fffffe70007cfffffff81e1c1e3ffffffc0ffff81fffffc00000000000001ffffffffffffff8007803fff03f03fffe07fffff00003ffe00001ffe0000fc000007fffe665fffff57ffffffffffffffffffff8000001ffffffffffffe07f807f3fc0f3c
  | 0, 11 => 0xe380ffc7e7dfbe3f3f3f7f9f77d80000003fffffffffffffffffffc0000000000003fffffffffffffe0001cc000033606668668000ac0fffffe07f81fcfffffffffe079e7ff87fffffffffe01fe0300fc3fff03c07ffe07f3ffff0fe7fffff8000000000000007f80003fc0f00
  | 0, 12 => 0x3ff0007ffffcfffc3ff9ffff9f81c07303fffcdf199b99afffebfc7ffc18e000003f0f1f0e0786680001e000ff000007f807f3fc0f3ce000f807801e003c383c7e0061800078003fc0fe01fe01fc00000000e0398199966f8ccdccd0000001f80003f00000007f80003fc0f00
  | 0, 13 => 0xfffffffffffffe333733599957501c07303ff2cdf199b99affcabfbffc3ffe01f80fffffffffffffffc001f3ff0f3c40787078ffffff3e000f9c7879e203c383c7ffffff81ff8003fff007ffe1ffcfffc0fc0fc3981fffe6c0c0c0c178791660701cc0000001c666e66b332ac0
  | 0, 14 => 0xfc0ffff8001ff0000000000000001c07303332cdffffffffffffffff00007e000003ffffffffffff800701cc0ffcb37c7fee66bff2ffe1ff007ffffffffc007c01fffffffffffffffffff8000000000000fffffff80000003fccdfcd00000000701cc000c807c666e6680320c2
  | 0, 15 => 0xfffffe0000000fffffffffe07807fffff000000001fe01fc0000003ffc3ffe01f80ff00ff01800000007e1cc0ffff37c666fe6b332afffc0001f800000fffffffffffffff0007ce00000001e1c1e3f0f3203f03c67e00019003320328000a0007fe0c00f0c3bf878f8703c334c
  | 1, 0 => 0x380e6066659b030303058184517ffffffffc0fe000000000000000003c001fe07f00ff00fe7f81e01ffe003ffffc01fffff803ffffff0000000000000fc000001fff80001c07303332cdff99b99afffebab8003e71e1e7880f0e0f18000001c71ffc0000001c7ffe7fc000000
  | 1, 1 => 0xfc0001f800000e333400199956001f87303332cdfe001e0000000038003e71e1e7880ffe0f1fff9f67fffffff000001ffffffffffffc0e000f9c00780203c383c601e04181f87303332cdff99bf9acccaba80fc0001fff803fffffffffffffe000003fffffffffffffffffffff
  | 1, 2 => 0x1c7ff9fe00000001ffe7df81c07303332cdf1ffb9feffcbff80e0398199966ffffffffe6655d4001e000f003c007f807f3fc0f30038fe60000000e3ff73fc0000007fffff03fff007ffffffffffc0fff003ffffffffc000f001ffffffff81e03fff03f807f807f3fc0f3c
  | 1, 3 => 0xfffffff807e03fffffffe01f861fffffffffffff81e1c1e3f0f32cff003e7fe1e78800000000000001f801f3ff0f3c5ffff878ffffff3ffffffffffffffc003c0000000000078003fc0fe7fffffffffffffc00000000000000ff00fe7f81e7807e1cc0ffff37ffffffffffffff
  | 1, 4 => 0xfc7f19f999a641c000c0066680af0007c03030c101e1c1e3c0c22880e0398199966f8ccd00066655800701cc0ffcb3600000003fc003c000000000000003ffc3fe0007e07ffffffffffffffffe000fffff000e03981ff966c00000000000001c001f3ff3f7cc0787078fcfddb7
  | 1, 5 => 0xfc0f000000000ffffc3f800000001f80003ffffffe001e00fffc0ffffc3ffe000003f00ff01807e181f81ff00000001ffff87fc000000fc0f19f8000641ccc8cca666a8af0007ce3c3cf101ffc1fffff3efff003e000000000f0e0f180000000000000fffffe00000003ffffff
  | 1, 6 => 0xfc00f9f80000003c383c600000000000003300cc0000000000000038003e7fe1e7fc0f0e0f1f879fe607e003ffffffff8007803fffffffc0001fffffffffffc001ffffff800000fc0000000000000fffff007ffc180000003f0f1f0e00000000701cc0cccb37c7ffe7ff332fea
  | 1, 7 => 0x3fffe07fffff0000333400001501f87f0333fcdf199bf9bcccabac0e3f981ff97ff8ffdcff7fe5ffc0001cc000033600000000000000e000f9c7ff9e203ff83c7ffe7dfffffff03332cdffffffffcccaba80fc3980000003fccdfcd0000001fffe000000001fffffff0000000
  | 1, 8 => 0x380e6066659b0330033198051401c07303f32fdf1ffb9faffcbfeb8003e01e1e0000f0e0f1f8780660000000cc0331c6668663332ae8e3f0fe0000000fff3fff60000007fff8cfffff327e001e00fffc0ffffffffe00000ffffffff80001800701cc0cccb37ffffe66bffffea
  | 1, 9 => 0x38fe607fe5ff000000000000007e3f8cfcccd32006040613031047fffff80000003ff0eff18000001fffffc7000c03fffffffc003040ff80ffffe7dfb000000000000007ff873fffffcdffffff9affffffc0000000000003fccd0007fff581f80003f000001fffff803ffffff
  | 1, 10 => 0x3ffe60000000ffff7ffc0000007ff87fffffffffe01fe03ffffffc000000000000000000007fffffe0000000fffff800000003ffff3ffffffffffffff03fc03f800000070007ce3c3cf101ffe1fff0f3fcc0000001e1e7800f000f0787986607e1cc0000001fe66fe6bfffac0
  | 1, 11 => 0xfc7f19f999a64000000000000007e0000fc0000001e1c000f0f3203f1fc67e0000007332332999aa0007e1fc000fc060000780c000003fffffe07f81fcfffffffe0000007ff87ffc03f01fe001e0000fc00c0ffff81fffffc0000f00000007e0701cc0cccb37c666ffff332aff
  | 1, 12 => 0xffffc001ffffe001f80003ffffe7e001e00ffffcffffffffffffffc00000007f80079c001f38fff3fc0787078fffcfbf000f0007f81fc03fc03f9fe001e7fffffffffffffe01fe0300fc30c0fc398199966c000000000000003ffe0c70f0c3bf80078003c300c
  | 1, 13 => 0xfffffe07fff9bfffffffffffd7ffe0000fc000007fffe1fffffff00003c001fe07f00fff0ffff81ff9fffffc0000001ffff800000000000000007f81fc00000001fe079e7fffffff332cd8000000000000000fc3981fffe6f8ccdccd66655d5f80003f000001f807800003f0c0
  | 1, 14 => 0xf00000000000000000000000000000fc03f018000000000fc30ff00007e000003fffff0e7ffff99f80003ffffffe00000003ffffffe3f0f9c7fffe2ffc3bfc7fffe5ff007fce3ffcff01ffc1fffff3efff00007e000003fffff01fffff87c001f38fff3f407e707efffcebf
  | 1, 15 => 0x1fff060078600fc3c7c381e18067e078cfc000320000000000000038003e000000000f0e0f1f879967f81e33f0000c807ff87fc000fc0fff0fff807e03fc03fc07ffffff80078003fffff81fe01fcff03cfff00007e000003ffff0007fffffe0000000000001fffffffc000000
  | 2, 0 => 0x3f0e607fff9bffff7f35ffffff80078003ffffe01fe01fcffffcffffc3ffe01f80ffffff01fffff87f80003f000001f807800003f0c0fffffffffffff00000001fffffffe0780fc000007fffe1fcfffff03fffff81fe07f000000000000000000003ffffffe00000003fff03f
  | 2, 1 => 0xe00ff9c7ff9fe0000000000000000000003fc0cc7f99a198fffebf3f03c67e000193ffffffffffffffffffffffffffe0000780000003f000000000000003c003c00000007ffffffc000007fffe000fffff038fffe00000003fffefff8000001c001f3ff0ffc60787078fc3fcf3
  | 2, 2 => 0x3ff0007f81fcfffc3ff9fe079e7ffffffffffffff99bf9afffebfff1fc67e66699003300321980a280701cc0ffcbffc666e66bff2ffe03f0e60667f9bff337f3599fd758007ff00000ff800001ff0000000000007ffffffc0000000000000007fffc0fffffe000007f000003c
  | 2, 3 => 0x3f00007ffe00fc003c01ffffff80000000000007e001e00fffc0ff8003e7ffffffc0f0e0f1f879967ffffff8f0f3c400000000000000fffffe0000000fffffffe0007e07fff80ffffffe0000000000000007ffc18e1e1877f001f0e00060980701cc0cccb37fe66fe6bfffaff
  | 2, 4 => 0xfff0fe0000000fc03fc060000007fffff00000007ffe1ffc00000000e03981ffffff8ccdccd66655fffffffc000000007ff07fc00000003f0e607fff9bff337f340000007e3f8cfc00d320e66466500354040e0398199966ffcfdfcf67e77ddf801fff0000060007800c0000c0
  | 2, 5 => 0xfff0ffffffe03fc03fc07fff87f81f8000003f007e001e0000fc00c003c001fe07f00ff00fe7fffffff8fe33f3334c839991994000000fffffffffffff00003c06000001fe078cfcccd320066406533354540fc3f8001f80fffffffffffffffffffffffffffffffff803ffffff
  | 2, 6 => 0x380e60000000000000000000000fff83003020cfe1e3e1c0c08923ffffffffff80000000000000001f81ffc000000007ff87fc000000e000f9c7fffff03c383c7e1e65ffe0780fc000000000000000000038003e000000000ffe0f18000001f81e03fff03f9ffff8003ffffc0
  | 2, 7 => 0xff8fe7fffe5ff000000000000007e0000fc000007f99a000fffeb007ffc18e1e1877f0f1f0e0000001fffffff000001fffffffc000fc0000f0007f81fc03fc0001fe07807e07fffc0000001ffe1ff0003f000000000000003f00ff01807e187fffffc0cccb3600000000000000
  | 2, 8 => 0xfc0001f80000000000001ffffe0000000000000000001fff00000fc0e0398199966ffccffcde67f5d6000003f0003fe00000000000fc0000f01fffffff03fc03f9fffffffe007cffc3cf101ffe1e3f0f3fcc0e0398199966f8ccdccd7fffffff81e03f3300c839990190ccd514
  | 2, 9 => 0x3ff00007861cfc3c3c381e198601fff303fffffffffbffeffffffffffffffe1e7880000000000000007fffc0fffffe00007ffc000000fc0ffff8001ff03ffc3fe00000001c07303332cdf001b80200c83080fc3981fffe6ffccd0007fff5800000000000001fffe8003ffffc0
  | 2, 10 => 0xf0007f81fc03c003c1fe061e70007ce3c3cf10001c00300f020c0000000000003ffffffffffff81f801ffff0f3c60787878fc3ccf303f0000007e00fc003c0001f80180078003fc0fe01fe01fcf0030c00e0398199966c000000066655d407fffc0fffffe0000078c000033
  | 2, 11 => 0x7fffff0000000000001ffe3f8cfcccd320e6640003335400003c001fe07f00ff00fe6601450001e000cc033007f807f3fc0f28fff0fff807e03000000000000000fff83003c00e7e1e3e1c0f00c300000001fff80000000007ffe07e0000000000001ffff87f3fffffc
  | 2, 12 => 0x3fffe000000000003ffe00000000078003300cc01fe01fccc028a00ffc1801e18740000f0e0000019ffffff8f0f3c5ffffffffc3ccb3038fe6066659be3ff73fd9995757e07fcffffcff000000000000003fffff80000003ffffffffffffffc001f38ffffc40787078ffffcbf
  | 2, 13 => 0x1f999a6400000000666a8a80000000000000e6646653335457ffc3e7fffff8bffffff1fffffffc001f38f0f3c5ffffffffffffffffffffc7e7dfbfffffffff9f77dfff87fff33fcdff99ff9bccfebaffe039ff99966fffffccd7ffffd5c7fff38fffffdffff7fffffffbf
  | 2, 14 => 0xffffffffffffffffff335fffff57fffffffffffff1f9f9fbfcfbbeff003e71e1e78bffff0f1f879967f80003fff0001ffff8003fffffcfffffe0000000fffffffffff8007fffffe3c3cf101e1c1e3f0f32cc0e039ffffffff8ccdccd7fffffe001e000f003c007f807f3c00c30
  | 2, 15 => 0xfffffffffffffffffc0000000007fffffe3ffff17fffffffffff2ffffc3fffe1ff8fff0fff1f87f9e7fffffc0fffff9ffffffffffff3ffff001f800000fffffc01ffffe071f87fe3ffffdfff9fffbffffbfc003c001fe07f00f000f0780186000000070f0c3a000000003c334c
  | 3, 0 => 0xfc7019f801a001c008c0200680080078003fc0fe000001fc00000f38e3fff1fff7ff8fffcfffffdffe001e000ff03f9fff807f3ffff3cfffffffffffffe3ff73fdff97ff00000003fc00001fe0000ff03cf3fffff81fe07f00ff00fe7f81e78001e000ff03f806600663300a28
  | 3, 1 => 0xffffffff879e2fffffffffffff9f007fce3c3cf101ffc1fff0f32cffffffff99966fffffffffffffd43fe00c7000c03f800f8000030400000000000000fc3c7c381e19a67fffffffffffffe000000fffc003ffffffffffffffffffffff81e79ffffffffffffffffffffffff03f
  | 3, 2 => 0xfffffffffffff03ff83ffffe7dffffffffffffff81fe0000ff03c03fffff800000000f0e0f18000001fffffc0ffcbffffffffffff2ffefff001ffffe00000000000000007fffff03fff007fffffff0000003f03fe7fffe7fbffff0ffffffffe07e0000fffc000000780000003f
  | 3, 3 => 0xffffffffffe00fffffffffffffffff800fffff007fffe000fffff03fffff81fe0003fffffffff80079ff1fcffffcbffffffe7fbfffffefffffffffffffffffffff9995757ffffffffffffffffe1e3fffffcc003c0000007f00ff00fe0001e01f801f00000001ffff878c000000
  | 3, 4 => 0xfffffffffffffffffc3f9fffffe7ff80003fff007ffffe00fffc0fc0ffc001fffff00ff00fe7f81e78071fcc0ffcbffc666e66b332aeaffff01ffffffcfffffff9ffffff80078003fc00001fe01fcff000f3803fe71ffe7f80f0e0f1f879967fffffffffffffff877f8ffffcbf
  | 3, 5 => 0xfffffe0000000e33373340000007fffffe3ffcff7ffffffffff3efffffff8199966f8ccdccd66655d5ffffffffffffffff87ff3ffff3ffff0000000000fffffc000000007fffffffffffffffffffffffff03fe03ffff9f7efffffcfdffffff7f80003f00000007ff8000000fc0
  | 3, 6 => 0xfffffffffffffffffffffe1e659fffffffffc0fe7fffffffffffff00fc0001fff803fff0f007fffe7ff81e000ff03f9ffff87f3fc0f3c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe092f9c7879e227c397c7e1e659c9fa2893fff007eaadeaffffc0fc9e0799399966f8ccdccd66655d56febeedffff37feeffefffffaffdbff7a0555150fffdbffeaaa01fa497954bfc0fe25fe15fcff03cf3fb6bf7febffbedfaf5f1fd7ffe7fc910bf555d5f25548002aabfc0
  | 0, 1 => 0xfe48840000000ffffc000aaa00049fa2893fff007eaadeaffffc0ffffffffffffffe4aa90a85557f81d37ff40aaa2a0dfff7ffd55403f492f2a97f81fc02a802a15407807fffff02aa8a87fffffff55500ff6ffdeedfffff3fff6fffffffe7fc36df38fff3c4dfaf7fbfffccbf
  | 0, 2 => 0xfffffe0555150fffffffeaaa01fa497954bfc0fe25fe15fcff03cf0000007eaababc00000005557f80925e552ff03f897f857f3fc0f3cfffcd5ffffeaffffffd5fffffffff2442fd55757ffffe000fffff024fd1449fff803f556f57fffe07ffffffc0aaa2a125548540000000
  | 0, 3 => 0x492f2a05501504bfc2bf8aa001e7f2442fd55757ffffe000fffff024fd14375542bff556f57aaa9ffe4f03cc9cccb3704448442222ac0492f2a97f81fc4bfc2bf9fe079e70497c02828a013e1cbe350500cfffffffffffffe4aa90a85557f80036ef40aaa2a0daab7ffd55403f
  | 0, 4 => 0xfffffffffffffffffffffffffffc9fa2893fff007eaadeaffffc0fedb43524ab42b2d00f501d529e06925e552ff03f897f857f3fc0f3cb7f5f76ffff9b92224221555d607f2442fd55757c9553eafaaafffc9e0799399966f8ccdccd66655d4df13cdbddcb7fd7fee66bff2fea
  | 0, 5 => 0xe1b7fa05551506ff7bffeaaa01f800000fd55757b6aadeafffffffc9492113fe000d2559a567f801f9b0fc3363334c839991994ccd515b7f5f76ffff9bdb766b79ff5d7e249795b6a97a9a5fe15fc55ac3f3824be71e1e7889f0e5f1f879966925e552ff03f897f857f3fc0f3c
  | 0, 6 => 0xb7f5f76ffff9bff77ff7ffffd7fffb7d7fffd7ffc9552150aaaff024fd1401554003f556f57aaa807e925e552ff03f897f857f3fc0f3cb6d0d56807e03b403d40601f861b605d76c000ff815521500003f007db418e1e187760f1a0e078669927e8a24fffc0120000002aab000
  | 0, 7 => 0xdbff7a0555150fffdbffeaaa01fdbfafbb7fffcdffbbffbffffebff824be71e1e7889f0e5f1f8799669130a1255a15897f8280ffc0f03fe48840000000ffffc000aaa00000929103fc0cc25ba15bcff028f3ffffffffffffe4aa90a85557f81fffffe4fffea125548542aab000
  | 0, 8 => 0x1faaaeaf00000001555fe07f2442fd55757ffffe000fffff03a26be25eb47b1bffe5f1ffa9e676da1aad00fc076807a80c03f0c393f45127ffe009000000155580000920003fc00024aa14acff000f2db4355a01f80f6559a562ad61f9fffffe4fffea1fffffffffff03f
  | 0, 9 => 0xe092f8050514027c397c6a0a019ffffff02aa8a87fffffff55500fe490cac8aabd43f5560a87ffe001fffffc0aaa2a125548540000000fffffffffffffffffffffffffffedffbddbffffe49540150aaafc0124bcaa5fe07f09aa65a9d529e069014512f503d897f80783fc0f30
  | 0, 10 => 0xfe4885faaaeafffffe959fffffe70497cffd7ff793e1cbe3fafffcc06dde8155454000000a80000001fffffffffffffffffffffffffff01b77a055515000003ffe00001fff2442fd55757ffffe625fffff57ffffffffffffffffffffffffffffffffffffffffb7fcd7f3febffc
  | 0, 11 => 0xe793ffcfe7dfbe7f3f7f7f9f77d800000000000036aadeaf55500fc0000000000001b556f57aaa807e48034c900033604448440000ac0fffffe97fd1fcfffffffffea79fdb686ab403f01da01ea0300fc30ffdbebfffebfffffffafe7fffff8901001255015897f80003fc0f00
  | 0, 12 => 0xdbff7bb7ffffcfffdbfffffff9f93c0f3b7777cdf199b99aeeeeba87db418e1e187760f1a0e0786698925e552ff03f897f857f3fc0f3ce092f887851e027c397c7e0a619a497954bfc0fe25fe15fcff03cf09e0799399966f8ccdccd66655d5fc910bf555d5fb7fc8003febfc0
  | 0, 13 => 0xffffffffffffff3bb73b5dddff513d2f327ff2cdf5bbbdbeffcabfadb4355a01f80ff55ff57aafe1ffc125f3ff5ffde4f872f8febfff3e092f9c7879e227c397c7e1e659edffbd93fffa87ffedffffffc0fedfd7ddbfffe6edd8f5d9fd7f5e64f03cc9cccb37c666e66b332aea
  | 0, 14 => 0x6c0baed8001ff02aa42a00007e013c0f327332cdf7bbffbfdddabfff92217eaababffffff57ffffffedf5bcdbffcb7fd7fef6fbff2ffe164005faaaeaf90004001555fe07ffffffffffffc9552150aaaff03fffff81554543fffffffaaa807e4f03cc988ca27c666e6691320ea
  | 0, 15 => 0xfffffe97fd1fcfffffffffea79fffffff02aa8a86dff35fc55000f2db4355a01f80ed00f501807e1864f6bec9eeeb37c666feff332afffe4885faaaeaffffffd5ffffffff0497ce3c3cf113e1cbe3f0f32cd202822400019002200200000a00024a0400a00209028507014000c
  | 1, 0 => 0x2781e64e6659ba32353259195717ffffffffffffc9552150aaaff0124bcaa5fe07f12ff0afe7f81e79fff9abffffd5ffffffabfffffff92400122aae00fd558001fff8005be0f3b7777cdffbbf99afffebab824be71e1e7889f0e5f1f879967df7ffc0aaa2a1dffffffd55403f
  | 1, 1 => 0xfe4885faaaeaff3bb4001dddfe05bfafb27bbacdffbbffbfdddabffa26be75ebe7b9bffe5f1fff9f67fffffffffffffffffffffffffffe092f9450794227c397c6a1e059dbfafb27bbacdffbbffbfdddabfe4fd1449fff803f556f57fffe07e000003f555d5edaab7abfffffff
  | 1, 2 => 0x1d2aa8ae000000015547c013c0f327332cdf5bbbdbeddcabf89e0799399966fbddffdfeeed5fe925e552ff03f897f857f3fc0f3c6fafee0554150ebff7bfcaa801f7fffff93fffa87ffffffffffc0fc900217eaababc00090005557f81fedf5ffff5fffb7fcd7f3febffc
  | 1, 3 => 0xffffff6d57f53fffffffeabf87ffffffffffffffdbf5ebf3fafffcffb6bf7febffbe4aa90a05557f81fdb5fbff5ffdfffffaf8ffffff3fffffffffffffffffffffffffffa497954bfc0fe37fedfffff53cfc00000000000012550a562a800796febeedffff37feeffefffffaff
  | 1, 4 => 0xd87e19b199a641ccc8cca666a8af0497c23838e113e1cbe3d0d22cc9e0799399966f8ccd08866655804f4bcc9ffcb3796ecd6f3fe2afc0000000000000000000000000007ffffffffffffffffe150fffff009e97993ff966e08890885545581c125f3ef1f7cc4f872f8fcbddb3
  | 1, 5 => 0xff6fae0550150ffffebf8aaa01e49fa2893fff007eaadeaffffc0fedb4355a01f80ed00f501807e187fffffc0aaa2a1fffffffd55403f480a0890000640ccc8cca22228af0497ce3c3cf137ebdfeff5f32fffb6bf01414502dfaf5f1a828066000000000000000000000000000
  | 1, 6 => 0xfedafdffaffefb7ebd7c7f5fff99380d327312cdc1112110888ab03824be77e1e7bc9f0e5f1f879fe727e8a3ffffd5ffaab7abffffffffe4885faaaeafffffc001ffffe0000000fd5575780000000aaaff007db418014004360f1a0e02800184f03cc9cccb37c666e66b332aea
  | 1, 7 => 0x1b77a0555150000033b400001513c8fb2733acdf199bb9bcccabadbebfbb7ff97ffaffdeff7fe5ffc48034c900033604448440000ac0e9bef9d7ff9ee6fffbfdfffe7dfffffff27bbaedffffffffdddabfedfd7d81554443fddffdfaaa807ffffffc0aaa2a1fffffffd55403f
  | 1, 8 => 0x2781e64e6659bc332633199157437c5f76ff72fff5ffb9faffcbfeb824be41e1e5009f0e5f1f8780664e034c9cc4b37c666c663332ae8f7f7fe0555150fff7fffeaaa01fedff2cdbfff327eeedeeffffd4fffffff9355454ffffffffaaa81fe4f03cc9cccb37deefe66b776aea
  | 1, 9 => 0x6fafeedffe5ff82aa42a15517e06c3f0cd8ccd320a6442613235447fffff81554543fffffffaaa807ffffffc5aaaea3fffffffd55707fffdbffffeffff92aa42a1555fe07ffefbfffffdfffffffbfffffffed90215aaaba2ffddf0007fff581fc910bf555d5ffffffabfffffff
  | 1, 10 => 0xfffffe0555150fffffffeaaa01fdb686afd57f57da01ea03aafff0c0000000000000000000000000000000036555d5800000002aabf00fffffffffffffdbfe6bf9ff5ffe70497ce3c3cf113e1cbe3f0f32cf0249e61e1e7809f065f1f8798676febeedffff37feeffefffffaff
  | 1, 11 => 0xd87e19b199a6410880080444a807f2442fd55757dbf5e000fafff0361f866c6669907332332999aa2a0120a0000a0000000280c000003fffffe97fd1fcfffffffffea79fdb686ab403f01da01ea0300fc30c06dde815545400000fff800007e4f03cc9cccb37c666feff332aff
  | 1, 12 => 0x6d558000aaa00049fa28dbfff567eaadeafffffcfffffffffffffff6ff9afe7fd7ff9c125f3af5f3dc4f872f8febcfb3492f2a97f81fc4bfc2bf9fe079e7ffffffffffffdb55eb53aafff0edfd7d93ddd66e488908844455803eda0c70f0c3bb078d0703c334c
  | 1, 13 => 0xffffff6ffffdbfffffffffffd7fff2442fd55757ffffe000fffff0124bcaa5fe07f12ff0afe7f81e79fffffc0aaa2a1ffff854155400000000092a80ac000000015407807ffffffffffffc9552150aaaff02dfd7ddbfffe6fcccdccd77775d5fc910bf555d5f6d578002abffc0
  | 1, 14 => 0x492f2a055015002a802a0000000000000b4017018000000000ac303f92217eaababfffffa067ffff99fc910bf555d5f25548002aabfc0f3f6f9e7fffe2ffd7bfdffffe5ff4dffdebffcff37ffdffffff3efff92217eaababfffff501fffff87c36ff78fff3f4dfef7fffffcebf
  | 1, 15 => 0x1f6d062078610d83c68381e18062405044800032004400400001403824be014145009f0e5f1a82806690141120000c801100100000500b6d0d56807e03b403d40601f861a497954bfc0fe25fe15fcff03cf3f92217eaababfffff0007ffff800000000000000daab7abd55403f
  | 2, 0 => 0xfffdf7fffffbfffffff7fffffffa49795dbfd7fe25fe15fcffafcf3fb6357eabfabfffff501fffff876c810ad005c076807800003f0c0fffffffffffff92aa42a1555fe07fb7d7fffd7fffffff5fcffffff3fffffa5ff47f24aa90a85501e00000003f555d5e00000002aabfc0
  | 2, 1 => 0xe9bffbd7ff9fe02aa02a15547c05bb2d3b7fd7cdffbbf5bcfffebf12028224000191b776f77aaa8a7ffffffffffffff2554fffeaabfffc09278050514027c197c6a0a019fffffffffffffffffe150fffff03efffe81554543fffefffaaa807fc125f3df0ffc64f872f8fc3fcf3
  | 2, 2 => 0xdbff7a97fd1fcfffdbffffea79fffffffffffffffffffffffffffff61f866c66699063302321992a284f03cdbddcb7fc666e66bbb2feab7d1f76e67f9bf733f73799fd7580019500000a8000001500000000000007eaababc00000005557f80036ef40aaa2a0000057f000003c
  | 2, 3 => 0x93f45127ffe00fd55bd5ffff81f800000000000036aadeaf55500ff824be7febffbc9f0e5f1fd7ffe7ffffff8faf3e525548542828c80fffffe0555150fffffffeaaa01ffffffffffffffc9552150aaaff005d9418a1418464001a0e00060984f03cc9cccb37deeffeff776aff
  | 2, 4 => 0xb6d0d40005000b403d40600a001ffffff02aa8a87fffffff55500fc9e0799399966f8ccdccd66655d5fffffc0aaa2a1fffffffd55403fb7f5f76ffff9bff77ff7ffffd7fec2d0cd800d320a44424100354049e0799399966facddecf66e55dc4801089000006000480000000c0
  | 2, 5 => 0xb7f4d56fffe03fd57fd5ffff87fc968289003f005a00ca0300fc00d24bcaa5fe07f12ff0afe7f81e79b0fc3363334c839991994ccd515fffffffffffff92aa56a7555fe1a40504d8445320044004022254000241400014001b556f57aaa807ffffffffffffffffffffffffffff
  | 2, 6 => 0x2781e64e6659b822242211115600fb683043820cec1e341c0d08933ffffffffffffe4aa90a85557f80d8175c00002a005548540000000e092f9c7879e227c397c7e1e659ffb7d7fffd7ffc9552150aaaff03a26be01414501bffe5f1aaa8067fedf5ffff5fffffff8543ffffc0
  | 2, 7 => 0xffefeffffefff92aa42a1555fe07f2442fd55757ffffe000fffff007db418e1e187760f1a0e0786699fffffdbaaa3fffffffffd554fff492f2a97f81fc4bfc02a1fe07803605d76c000ff815521500003f00000000000000090065018028007fffffc9eeebb725548542222ac0
  | 2, 8 => 0xfe4885faaaeaf92aa4001555fe0000000000000000001eaf00000fc9e0799399966f9ccfdcde66d5d6000001b00015e00000000000fc0492f2bfffafff4bfc2bf9ff5ffe764d7eefc3cf793f5ebe3f0f3fcc9e0799399966f8ccdccd66655d5b0dc1363314c839991190ccd514
  | 2, 9 => 0x1b6d02307861cd83c28381e19867fffffffffffffffffffffffffffffffffffffffe4aa90a85557f80036ef40aaa2a000007ffc00003f6c0baed8001ff02aa42a00007e013c0f327332cdd111a91288cab0adfd7ddbfffe6ffddf0887fff581fc910bf555d5fffff8003ffffc0
  | 2, 10 => 0x492f2a97f81fc4bfc2bf9fe079e70497ce3c3cf11341cb43a0f320c0000000000001b556f57aaa807fc925fb9f0f3c64f87af8fc3ccf393f4512557e00fd55bd5eabf81fa497954bfc0fe25fe15fcff03cf09e0799399966e08890884445580036ef40aaa2a000002fcc000033
  | 2, 11 => 0x6c3f0cd8ccd320e664040333540124bcaa5fe07f12ff0afe7f81e78925e552ff03f897f857f3fc0f3cb6d0d56807e03900240000158600fb683083c00e6c1e341c0f00c300000048aab800000000055560000000000000000daab52b155403c
  | 2, 12 => 0x1b77a055515000003ffe00001fa4979503b80ec25fe15fcdd028f004940801400400000a0e0000019ffffff8faf3e5ffffffffd7ccbf6fafee4f765dbebff7bfdbb957f7ffffffffffffc9552150aaaff03fffff81554543fffffffaaa807fc125f3cf5ffc44f872f8febfcb3
  | 2, 13 => 0x1b088a2400000000444a800000000000000062246251110057fffbf7fffffbfffffff7fffffffc125f38f0f3c4dfaf7fbfd7ccbfffffffcff7dfbfffffffffbf77fdbe8fbb733fcdfb99fb9bccfebafff279ffbbbeffffffccd7ffffd5f7fff7efffffdffff7fffffffbf
  | 2, 14 => 0xffffffffffffffffff3b5fffff57fffffffffffffbfdfbfbfefffeffb6bf71e1e78bffff5f1faf9967fed90bfff5d5fffffd2b3fffffcffffff27fff50fffffffffff81fffffffe3ebcf95bf5ebf3f0f32cc9e079ffbbbeff8ccdccd7777fd4925e550fa03e097f857f3d40c3c
  | 2, 15 => 0xfffffffffffffffffc2a1ffffe07ffffff3ffff97fffffffffff2ffdb4bf7be1ff8edf0f5f1f87f9e7ffffff6fffff9ffffffffffff3ffffcd5ffffeaffffffd5ffffffffbfbfff7ffffdfffbffffffffbfd24bcaa5fe07f00fa00f87d01e600000007050c1a00000000283340
  | 3, 0 => 0x9050112001a001400840200680080939502a80a8000015fc00000f3beffff7fff7ffbfffffffffdfffb6de576ff5ff9fffb57f3ffff3cffffffffffffffbff7bfdffdfff2496004bfc05625fe14acff03cf3fffffa5ff47f36ff9afe7f81e78925e552ff03f887704763b80f28
  | 3, 1 => 0xffffffffffffffffffffffffffff4dffde3ebcf937ffdffff5f32ffffffffffffffffffffffffffffe2c80085000c03200080000030400000000000000481428180a00067ffffffffffffffffe150fffff03ffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 3, 2 => 0xffffffffffffffffffffffffffffffffffffffffedff2150ffaff03fffff81554542dfaf5f9a828067fffffdbffebffffffffffff6ffffffcd5ffffeaf92aa4001555fe07fffff93fffa87ffffffffffc0ffffffffffffffffffffffffffffe0368a00aaa00000007abc00003f
  | 3, 3 => 0xffffffffffffffffffffffffffffffe6afffff57ffffe000fffff03fffff81ff4543fffffffffa807fffdfdffffdffffffff7fbfffffeffffffffffffffffffffffffffffffffffffffffffffebf3fffffcd202caa40007f00aa00a80001e01fdb5f80a0a281ffffaf8d554033
  | 3, 4 => 0xfffffffffffffffffebf9fffffe7ffe6a93fff007ffffeaffffc0ff6ffdeedfffff36ff0afe7fd7e78df5fddbffcbffc776e76bbb2feafffffffffffffffffffffffffffa4979503fc0a825fe15fcff000f3a6ffef5ffe7f89fae5f9fd79f67fffffffffffffffffffffffffff
  | 3, 5 => 0xfffffe0555150f3bb73b48880157fffffebffcff7ffffffffff3efffffff93ddd76fceedced66655d5ffffffffffffffffffffffffffffffcd40555000fffffd5eaaa01fffffffffffffffffffffffffffffff6fffffbffffffffdfdffffff6d81109b00015e05548000000fc0
  | 3, 6 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff6ff146dfffab3fff6f57ffffe7ffedf5d2ff03f9ffffd7f3fd4f3c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 109 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 109 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 436 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 436 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 436 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 436 then wireAt i else 0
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
  | 6 => 1
  | 7 => 573
  | 8 => 511
  | 9 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0x20b4061c
  | 7, 0 => 0x1c7cdbcc1bcad3701bb5f83619f6988819edad7f19a37236195cd32619564e12193520121815c0da180d010817bf34b4175808f015ff762c157da31b146ac20b1451c2091288ee5b124f981e12373fbc12344f22120d0f3e119b4df511279cb410b3a9d90fa26a3a0f6354fd0f3ad1d20c5e15e80c56ccd00c3670f10a91bd830a6e173a0a4627ff0a3ba75e0998f67109717e6809380fd408ff05a508d25643085d631f08574190079c6dbe0777873807689f95074f5184072f7f9a06e1b52406702c4b062261d505adbcb60531292b04bc7839048b09aa047e33be03b66013030285c302f837d302dd72760285c8da01d9bbc601c0a2e7012c01f600ddacaa
  | 7, 1 => 0x3837bc743762894336e9b4de34d6e72334b1ebf233af252d330fd5ca32efd1de32607e9c3174876130fdd95130fdb59830f8a76830e893b330cc821c3084f21b30166e862fce003c2f822b562f2ce4cc2e2d98992dc2b55f2d3c4e342d3b36c72cd3970b2cb24ee02c76e7bc2b6264c42aff62512ae907422a9d14172a5c92ff2931c02928f77bf628a985ec283e12892822d25f27c49a3a279ef90526cf67d326bde4b626668a432616ccf425fbf885256d331d254d36b023e7ab3f23aa1506237cdf75231f235d231151c222ee67972277646121fc0c0b21811b9d20a9d5a31ff036351fd811c61e9a3b961e4bb9171cf51ab41cbc460c1caf01861cadccc4
  | 7, 2 => 0x5517ad0b5476faa353f4d42853877f18537e628e533d8a49532dee84530f619e52ffcd5b529265b751bceae651b27c0b50ab23cf5025c54b4f794c924f3dc68f4e04f6154deb8f024d8ff10f4cafc42b4c940c4e4c87408b4bf172314bd606374bb054c54ba432784b49022a4b38e61c4b19e1294ad4bf8d49dd75b7498803884982a83a4974c047494aa0a1492d725748eba98648d1af47485aadf0472878c54634331744a775204405252043c02be1438657244345d1d142b5b8a0427f1bbf42281bed420739404128b85840b9507d4062af3140383abf3fd82b493ea6761b3da1925e3d79f0be3c1464d73b8dcaae3b56b80b39a231d3399a680e391d2efe
  | 7, 3 => 0x72bce2ca72b66a127261ed7972311bb1709007b36f61bd9c6f11c6f56e295eb96def1a866d9e203b6cd6c8606c8448876ba5a53a6b828e3b6b7f01cc6af397156a5d6d8d69cebe9e68c920746889e0736770f19467480a9866cbbb60668d86cd655ad6176501af0364e7d4c564cfb056640f483563e0daa362fb681962ccf2c4626fbeda61c4ca0961109d0b60ad96c65fb203bb5ef28c9d5ee1b02f5ec9c80b5e7a70745e5e75555d81b6995d2738d75c4423e25c19f3645c09abb45be9bf4c5bc1c96e5bac8a5f5b5bdba75b4549cd5b3480da5a9e3d925a659f515a257fa2585f81d5577cac46571ac8f057070c4f56b5173b56b3893556996fef55cf1240
  | 7, 4 => 0x8d6c3d408d6196138d44168d8d31ab898b7232308b4205528b313f378b00c48f8a6c67b389a81592890870db88895147882df267881bae0988177ad287e6404786c4cffe86a6bff68698f625868e9052868ac88b857d0f5785325e8684408b8683fc51d983d55b4e8386b1e28319158282c7909582af60f1816145a28159c9f08141899c81123de180761e008031dae5800163fe7f7740317f16c98d7f0181c57d2cd0197c35fc257b4e07a07b2246947a9af9cf79a807f8782763937823d80b77fcaf74779996537780c70b7756b3d07752afe977210dc97713c9a176e2be9a7655c9c176547652758df98c7522dad3746f70fc746f14e6743ee0ce72e6cfca
  | 7, 5 => 0xae42d19aadc0bf04ada54cd5ad3bdcdaacf5c393ac52b293ac0f5dc7ac013418aba17a17ab8d39dcab53afa1aaaf3a22aaab4b85aa1d5a1ca9cf8fa6a9430d46a84c7657a76ef207a7466edca6897f7da67bea5ba668c145a616e4bfa5b70c88a5b5c75aa5475634a4d55030a4c3c76aa3d65963a20951b7a13bc272a11191f4a02c1f6a9fd08e859fc25e919fa80ac89f5aee8e9f473ef19ee33ce79dbfc3e49d693aad9d1eedb49c6c5b109c542b6c9c1267809bab27c59b8cf9d09b680f909b48784a9a9a9c9d9876011e98283c37980233ce97acbdb197332a14937bc7e49334d6a19113a2ba903084ac8ff1716e8e51afca8e446f9c8e112fb38da15e9c
  | 7, 6 => 0xccf611f9ccba9fc1cb9fec7acb82671bcb1b72d4cb034330caaacbaaca82e4d1c9e741a6c90df1b9c7ffeebcc7f433a2c7e7b523c6ccbd27c671ebdfc647bb61c639282cc61e73d1c5ce7ccec5ce5269c57678aac4a1cf13c45af3f8c3487105c24e5a2fc219e298c1816788c07bc497c047c27ec03691f8bff9f808bea24833bdbe8c31bd8f8998bd67066db9b1511cb966b376b8f1c043b89f86c5b8326cf4b7ae08a2b7a1f54db777c4cfb76678ceb7599c14b71603e4b6b87180b5f12616b5c738d6b5a4d64fb57b861fb51290e2b4c678f3b44b4698b398956eb374fb76b34acaf8b2de4f3db17be717b03607c1afb0dd90af473628af2f0684aedc33f9
  | 7, 7 => 0xe6d02b6de668c321e619fd63e5e8cc9de55f3bdfe4cb9d88e49fa958e489a12de3d9d697e3bbf1cfe2a5312be193a092e1923675e13c0a65e123dac1e11b01c6e02ea024e0277a65e01c9ac7e0183b01df7e4a35df358e02df2f56a6de98d7abdda7b50cdd1950dedc2f9540dc16dd87dbef145fdb80ec10db640746db57c61adb5565aedb17a115db126aabdae8fa02da9b2f8cda208f12d9541a87d8c49050d8211faad7b762f6d79fc674d6cee20ad69cffafd633f60ad5858dc8d4f9c91cd4a27a0dd466244cd3e96be5d39c51fed321735fd1adceddd0328d07d02833bacfd87c68cfcce651cfb91ec9cee280cbce860bb7ce143b7dcdd53e1bcd679067
  | 7, 8 => 0xffed5e5cffdf9f6affd52eb8ffa51c9eff8e117aff5e4a71fe41f3a9fe2600bafdb3b671fdacc1effd9c6aa0fd3b8b21fd0dbf9cfcef2995fc6c8787fc38c45cfc16a82bfc09642efbec77adfb48ea22fb44f4a7fb070523faf72a31faa06856f9dc8960f7b43823f766e720f65f197bf5ef30d3f4a87c20f494a606f425906ef350e6d7f3401de4f29d48ebf180fe26f1710cb0f0af8180f06e3af4f00a7f76ef2bee39ef250cecee9f484bee587d50eda1b045ecfb6a2aecd6a87fecc76811ec007132ebcdba36eba62559eb7388ebeb5b6847eb1afea8eb0b6a65ead661aceab87239ea86bbdde8439837e7ce666ee6e25abf
  | 8, 0 => 0x1f233dd11cca14431c726da01c4f9d401bfa5e071aea0a4d1ab270b819cec221194af0fa191da0511795e897165c071915dc6f6415d5932115c9f8f41526407d13d5d67113a0aeff13753dcd13741cbf12859ef01207000811f56dd811984aaf1133706110fb98ac0fc3b1df0f3fa5900f3ad1d20f0eb80d0e5a47ce0dcb36fc0c773f860c0d30c80bfe0a830abeb7b10a944c7d0a7c280e0a39349c09de22d109d68ccf09b19a3508f35af2089092cb0833f08107c4f17b074f5184069910f8068a0226060e48370542e9eb053879fc04d926380449746d030b9f2e025d084f02364b0c02211b0c01dbcf08011ae94c00e490f200e34df100ddf2a30028e6e6
  | 8, 1 => 0x3ebff62d3dd5d1c13d79f0be3d5b38783d4653de3d421e443cecc7523c82caf53c5a87423c1a0eb13b7a38d33b26574a3a93fdb63a4adc8f3958a0f338e13390378e462f375cae6737599ab236b8da2f3674907336650291360eea8235758c3a353ad8eb343d60ba330fd5ca32f7a626321af59831e4c1ee31cd2cc231caa44b3157935130290db42efa42272eaf12402eada9342e4d59812e1d54c32dc2dfc42dbc729b2d85324f2c76797b2c07c3d52b6edaf12a709c152a2e847a29c14690299e18fb298a64c928c93b4a281f543527b71d742788a41f254a64ef24ebbc022406283b23c8f7f1237cdf752337f35b22e94729227957f7209f67771f521a9e
  | 8, 2 => 0x5dfdfb1f5d9313835c99a7b05c4f4d0e5c19f3645b642e405b4549cd5b03cc9f5ab1743c5a04d7e25985c23758d9d417586cdc5d5843cc1457071c3856cab3625628883b55ca6f1f54faa4b654acda40548865cf547a381d53af9a6d53a138d5536d36bc52d9dbb35288adbf51e8ca485146eedb50a4bc874fb656414f47666b4ddd2f934d654bd94d625a1e4d1f0d0a4b8bd0864b1a6c944afeb5044988038848f2133348729a8747b97a1f4732c7a14719203d46710d2045f2116544bce07c4464ac9d4328eb0143007ac4429afbc4426ce2424223348341bedf3841a5e61041579f7d41270551404f1c0b404bf1993ff68f7c3f3c68383f2081f13ef80327
  | 8, 3 => 0x7b71e4607b34b1e67b0689127a7d51517a73dcc579eed83c789c2ad678684b4e775fe21d76f5200b769239d875835276757993917506df3b75001a6b744b2fc673f5bfea71d9b716716e180b712eded37124643070c409cc709f29e06ff842d26fdeeb236dbc6b376db13d6a6ce1db266ccba2d86c7230226be59fe46ba28d866af34b896aa61561696c7d4d6905f1de68cac957687be4eb6820446d67fd978d670c27f96673a3f3661c891c65a9e554658d4dec657e3cb1653f837665141a55650d018564fe0ced640b0b2163e0daa363ce40ab632cf89862e4a82462df2e22623d59bb61ef8f45615fcb71611f4c9560e2837260b4fdac5faa0f485f007002
  | 8, 4 => 0x960e6f8095f6170295dafd7595a5e4029575775e9501a08594ba15be93ed392e93bc1949936e5d7d92e0a5cc92b76c1d9292db569222e770920cf37f9193bfe890bdf7528fac9e2b8f7e85b78ebcff4e8e8a72468e6174548dbb17a38d6ad0bf8d6196138cf9d90f8cf5db518cac0e998c564a1f8bfe1f158a80765f8a4c211089e55ab888d6de5487d44ae6878bfb7786ca8c49866a8faf85e9baae85618e77847d64f584515c6283a7510f8245fc6c81a96b4a81825f16817a4a49813494a080f86743800163fe7fd0a08c7f3218677eb1fcf27e6dab6a7e66cd0b7e1902957df89e587d7af2fe7cd1c3137c5139427c35fc257bf5a68f7ba151157b9511f5
  | 8, 5 => 0xbf604b5fbf203be4beaa9bedbe46a967be137c31bca839f7bbec2fc5bbe65413bb73ec4ebb3c7291bb314856bac7e909ba84f501b9797ea2b91526ddb8d96746b89f86c5b893fc46b64c94f2b54ee1f2b398956eb359fd8cb2f317fab1c03c6dafb0ccd5aec60e88ae42d19aae0204a9ade1302bad2b887fac03c689ab8343f3ab80dad7ab31a285aae6729eaa913bfaaa8f5ebaaa179779a9dcb0daa9167427a87d0737a854886da8249728a7d6ccb2a7b45779a4219285a3bc95ada31aba40a250b03aa1f93924a11191f4a02f27be9ea809f79e2ebeaa9d99e6009c2db8489a6fb15599e605dd9980045f975a855b96f806e596d0746a96bfd52d9676bde9
  | 8, 6 => 0xe02ff8c6e0183b01dfdc66f4df752a01df3041e7dec9a6b6dde4342cddcd7784dd4e61d9dcae7700db22e5a3da3e4308d9ce1a0cd8a178c2d85ec19bd72c1efbd70629ebd702bf77d6d9413cd5a17579d5785759d56e1b5dd4a43cbbd3360f72d2ef6187d2e7ae7fd2cc32a8d292fa8ed20732cdd170931fd12c9509d0a58c92cf2bfc21ce88a557cd12eb77cd087d4bccf611f9cc48fdc4cbf8a2e1cbc2a3a1cb56f0a8cb4cccc0caff024acacc134fca247a61c88e04d1c7b2b977c749d4ecc6961c3bc665ab70c56e85b2c541960cc4fea445c401c7bcc3fbbc62c37a77fbc2f82f95c28895cfc2838668c25b793ec1c961a3c1a17268c0b1d38bbf932072
  | 8, 7 => 0xff4ee851ff42f187fe2600bafe02d276fdcbb131fdae81a5fbb07c3ffb7f6cb6fb443382faea3f8cfad91c3efa8ae9a3fa551912fa15893bf98822def98187cef9305a69f83aaf27f7cc7253f6ba45b7f6b1a46cf65a6128f50052a3f4ea3e47f4d53b27f3f7ad9df3e99500f3b5d1abf3481209f2d2750bf29d48ebf284aa95f2721ab8f1c13b9ff110d2ecf0fd7c3cf0ec9208f0cb414af0ca0198f0787967ed4cb68ced407379ed235708ea52f08fe9b49d18e9b0e5b2e98d012ee90c618ae79942e3e7919837e7484ecae682d354e5b9d19ce4f1973be39c45fae2b31bb3e2a438f4e2699555e1daa23be1b418c1e18cd7c5e11b01c6e052c65f
  | 9, 0 => 0xfbb07c3ff98822decd087d4bb2f317faaa179779a31aba409222e7707b9511f5586cdc5d3f2081f1343d60ba15d5932113753dcd
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x21010024040001001029905080400121010005040400161010050040401041010035040b501420100350404000a10200058408000e1020003840400121020000840800000040002840400061020001840400811010000000400000060000000c0000005000000080000000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | 7, 0 => 0x7b9406b14a1ad452052320ca40a08730ca520c41
  | 7, 1 => 0x20c0321c444095505143a446d089420cc419460a
  | 7, 2 => 0x531a1c1221588b752083288476bc24ba880b1d40
  | 7, 3 => 0x50c3a224242e485160a4280cb504aa1954f18a02
  | 7, 4 => 0x458407bc432506528f74093057e863604ea00833
  | 7, 5 => 0x20c25be84a108859a8ae10c8d518a21c46a24041
  | 7, 6 => 0x2b5001004210461b84e3b6a05508711ad4012880
  | 7, 7 => 0x8dca018e6a608371905c10d4128dc11ab8a18441
  | 7, 8 => 0x50b050a0a53152a50c5115271098859906318084
  | 7, 9 => 0x10440004620844708a881c070531c5d20045ac69
  | 7, 10 => 0x54c8a50c830c1ef528441338320442159501346e
  | 7, 11 => 0x2a8a3c320520c6601065289420086f2144188b81
  | 7, 12 => 0x1094000c23e24620e06e28d44194a60b38886b49
  | 7, 13 => 0xd08a9ce613287120a945622a7da021942b20461
  | 7, 14 => 0x114241bc032288321d4164ca210a872900312476
  | 7, 15 => 0x884a1a141b084a239c5c0ec510842b00a36a023
  | 7, 16 => 0x862715162280c4a10c65d108a128015080572841
  | 7, 17 => 0xc7b02208ca5208010d0115082410f0252804
  | 8, 0 => 0x7970a28b84000252842e8046129541294580850a
  | 8, 1 => 0x184cf50542188a2a048514c361e8a228c250bb45
  | 8, 2 => 0x18ca308465096e41b26e104412958140ca51893a
  | 8, 3 => 0x2842428ca308c534147c286fc0d8210942150823
  | 8, 4 => 0x8c6941a61330a5394215146214445115c5188a1
  | 8, 5 => 0x185410a0a2194a30b4a2184830c04110ce271549
  | 8, 6 => 0x1060a1042a8046358c31b04a152ec120c6e0854c
  | 8, 7 => 0x134251aac21e0a138ca52cf82104ac0840320842
  | 8, 8 => 0x28925094a3084c3190836858f29483095fc29041
  | 8, 9 => 0x50cc5184a5890a9207515e944304a50904308842
  | 8, 10 => 0x99482115a2b3d6169c41b9c23286c51e03128481
  | 8, 11 => 0x284280846818d43110650842228c21004a498603
  | 8, 12 => 0x80ca50c4a112c21160a20e0b72b822114227b845
  | 8, 13 => 0x194612084529d28084b10a8251e341088a1088a2
  | 8, 14 => 0x86e1514459b4aa08c43184fc2c1e3605ab184ac
  | 8, 15 => 0x1465515257844528ca530c5a1c0651043709565
  | 9, 0 => 0x5294250842129421
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 1 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 2 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 3 => checkCutEntry dom_119 roots_119 7 s ws hint
  | 4 => checkCutEntry dom_110 roots_110 6 s ws hint
  | 5 => checkCutEntry dom_111 roots_111 7 s ws hint
  | 6 => checkCutEntry dom_117 roots_117 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 5 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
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
private theorem z6_80 : ∀ i, 80 ≤ i → i < 95 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 80 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 95 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80)))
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
private theorem z7_1024 : ∀ i, 1024 ≤ i → i < 1026 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 1024 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1026 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 z7_240)))) (range_split (range_split (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304)) (range_split (range_split z7_320 z7_336) (range_split z7_352 z7_368))) (range_split (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432)) (range_split (range_split z7_448 z7_464) (range_split z7_480 z7_496))))) (range_split (range_split (range_split (range_split (range_split z7_512 z7_528) (range_split z7_544 z7_560)) (range_split (range_split z7_576 z7_592) (range_split z7_608 z7_624))) (range_split (range_split (range_split z7_640 z7_656) (range_split z7_672 z7_688)) (range_split (range_split z7_704 z7_720) (range_split z7_736 z7_752)))) (range_split (range_split (range_split (range_split z7_768 z7_784) (range_split z7_800 z7_816)) (range_split (range_split z7_832 z7_848) (range_split z7_864 z7_880))) (range_split (range_split (range_split z7_896 z7_912) (range_split z7_928 z7_944)) (range_split (range_split z7_960 z7_976) (range_split z7_992 (range_split z7_1008 z7_1024)))))))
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
private theorem z8_720 : ∀ i, 720 ≤ i → i < 735 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 15 720 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 735 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 (range_split z8_96 z8_112)) (range_split z8_128 (range_split z8_144 z8_160)))) (range_split (range_split (range_split z8_176 (range_split z8_192 z8_208)) (range_split z8_224 (range_split z8_240 z8_256))) (range_split (range_split z8_272 (range_split z8_288 z8_304)) (range_split z8_320 (range_split z8_336 z8_352))))) (range_split (range_split (range_split (range_split z8_368 z8_384) (range_split z8_400 (range_split z8_416 z8_432))) (range_split (range_split z8_448 (range_split z8_464 z8_480)) (range_split z8_496 (range_split z8_512 z8_528)))) (range_split (range_split (range_split z8_544 (range_split z8_560 z8_576)) (range_split z8_592 (range_split z8_608 z8_624))) (range_split (range_split z8_640 (range_split z8_656 z8_672)) (range_split z8_688 (range_split z8_704 z8_720))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 48 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 48 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340256342133336686891267320707945594880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [11, 1]⟩, ⟨.and, [12, 10]⟩, ⟨.and, [5, 13]⟩, ⟨.or, [9, 14]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [15, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_113476__k11_aux

theorem PEqualNP.Outside.V_meta_113476__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340256342133336686891267320707945594880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340256342133336686891267320707945594880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_113476__k11_aux.upper, PEqualNP.Outside.V_meta_113476__k11_aux.lower⟩
