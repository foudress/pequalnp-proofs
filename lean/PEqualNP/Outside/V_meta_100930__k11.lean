import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_100930__k11_aux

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

def dom_118 : Nat := 0x550055005500550055005500550055
def goal_118 : Nat := 0xffffccccf0f00000ffffc0c000000000ffffccccf0f00000ffffc0c000000000
def roots_118 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xffccffccff80ff80c0c0c0c080808080ffccffccff80ff80c0c0c0c080808080
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xffffccccf0f08080ffffc0c080808080ffffccccf0f08080ffffc0c080808080
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffffccfff0ff00ffffc0c000000000ffffffccfff0ff00ffffc0c000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffccfff0ff80ffffc0c080808080ffffffccfff0ff80ffffc0c080808080
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_118
def pairsG : List (Nat × Nat) := [(6, 38), (16, 48), (18, 50), (20, 52), (20, 84), (22, 54), (22, 86), (32, 48), (34, 38), (34, 50), (34, 98), (36, 38), (36, 52), (66, 98), (68, 84), (70, 86), (70, 102), (80, 84), (80, 112), (82, 86), (82, 114), (96, 98), (96, 112), (100, 102), (100, 116)]
def r1sG : List Nat := [6, 16, 18, 20, 20, 22, 22, 32, 34, 34, 34, 36, 36, 66, 68, 70, 70, 80, 80, 82, 82, 96, 96, 100, 100]
def r2sG : List Nat := [38, 48, 50, 52, 84, 54, 86, 48, 38, 50, 98, 38, 52, 98, 84, 86, 102, 84, 112, 86, 114, 98, 112, 102, 116]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [90461174116436]
def xsM : List Nat := roots_118.map (· &&& dom_118)
def goalM : Nat := goal_118 &&& dom_118
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xa2c26e8c
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x550055000000000055005500000000aa000000aa000000aa000000aa000140014001400140014001400140014220022002200220022002200220022550055005500550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 119 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1e01f800f003f60761e4334ecbffe000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1f53fafaf697f62f65e5735ecbffe450
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_118 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_118 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_118 == dom_118) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_118 goalM u ys) : RunD dom_118 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_118 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_118 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_118 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_118 roots_118 goal_118 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_118 goal_118 := by
    have h0 : isConstB dom_118 goal_118 = false := by decide +kernel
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

end S_118

theorem low_118 : Lower dom_118 roots_118 goal_118 6 := S_118.noCircuit

namespace S_111
def pairsG : List (Nat × Nat) := [(3, 7), (5, 7), (6, 7), (6, 38), (8, 72), (9, 73), (10, 74), (11, 15), (11, 75), (12, 76), (13, 15), (13, 77), (14, 15), (14, 46), (14, 78), (34, 38), (34, 98), (35, 39), (35, 99), (36, 38), (37, 39), (40, 104), (41, 105), (42, 46), (42, 106), (43, 47), (43, 107), (44, 46), (44, 108), (45, 47), (45, 109), (64, 72), (65, 73), (66, 74), (66, 98), (67, 71), (67, 75), (67, 99), (68, 76), (69, 71), (69, 77), (70, 71), (70, 78), (70, 102), (96, 98), (96, 104), (97, 99), (97, 105), (100, 102), (100, 108), (101, 103), (101, 109)]
def r1sG : List Nat := [3, 5, 6, 6, 8, 9, 10, 11, 11, 12, 13, 13, 14, 14, 14, 34, 34, 35, 35, 36, 37, 40, 41, 42, 42, 43, 43, 44, 44, 45, 45, 64, 65, 66, 66, 67, 67, 67, 68, 69, 69, 70, 70, 70, 96, 96, 97, 97, 100, 100, 101, 101]
def r2sG : List Nat := [7, 7, 7, 38, 72, 73, 74, 15, 75, 76, 15, 77, 15, 46, 78, 38, 98, 39, 99, 38, 39, 104, 105, 46, 106, 47, 107, 46, 108, 47, 109, 72, 73, 74, 98, 71, 75, 99, 76, 71, 77, 71, 78, 102, 98, 104, 99, 105, 102, 108, 103, 109]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [15578976880422, 111236113451106]
def xsM : List Nat := roots_111.map (· &&& dom_111)
def goalM : Nat := goal_111 &&& dom_111
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x8166842f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000ffff00000000ff000000ff000000ff000000ff00f0f00000f0f00000f0f00000f0f0cccc0000cccc0000cccc0000ccccaaaa0000aaaa0000aaaa0000aaaaffff0000ffff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 112 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff0007fff8000000007fe07ff0f0fc078187e0e00e3e0787f1cdcc1b966560da3fffff80000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff8247fffa008aa553ffe07ff0f0fc87a9afe8f55ebe2f9ff5cfcc3b966561da7fffffd5654b70
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_111 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_111 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_111 goalM u ys) : RunD dom_111 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_111 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_111 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_111 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_111 roots_111 goal_111 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_111 goal_111 := by
    have h0 : isConstB dom_111 goal_111 = false := by decide +kernel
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

end S_111

theorem low_111 : Lower dom_111 roots_111 goal_111 7 := S_111.noCircuit

namespace S_119
def pairsG : List (Nat × Nat) := [(3, 7), (5, 7), (6, 7), (6, 38), (16, 48), (17, 49), (18, 50), (19, 23), (19, 51), (20, 52), (20, 84), (21, 23), (21, 53), (21, 85), (22, 23), (22, 54), (22, 86), (32, 48), (33, 49), (34, 38), (34, 50), (34, 98), (35, 39), (35, 51), (35, 99), (36, 38), (36, 52), (37, 39), (37, 53), (66, 98), (67, 71), (67, 99), (68, 84), (69, 71), (69, 85), (70, 71), (70, 86), (70, 102), (80, 84), (80, 112), (81, 85), (81, 113), (82, 86), (82, 114), (83, 87), (83, 115), (96, 98), (96, 112), (97, 99), (97, 113), (100, 102), (100, 116), (101, 103), (101, 117)]
def r1sG : List Nat := [3, 5, 6, 6, 16, 17, 18, 19, 19, 20, 20, 21, 21, 21, 22, 22, 22, 32, 33, 34, 34, 34, 35, 35, 35, 36, 36, 37, 37, 66, 67, 67, 68, 69, 69, 70, 70, 70, 80, 80, 81, 81, 82, 82, 83, 83, 96, 96, 97, 97, 100, 100, 101, 101]
def r2sG : List Nat := [7, 7, 7, 38, 48, 49, 50, 23, 51, 52, 84, 23, 53, 85, 23, 54, 86, 48, 49, 38, 50, 98, 39, 51, 99, 38, 52, 39, 53, 98, 71, 99, 84, 71, 85, 71, 86, 102, 84, 112, 85, 113, 86, 114, 87, 115, 98, 112, 99, 113, 102, 116, 103, 117]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [23524129517652, 111408336610864, 111407509483618, 38578795185958, 90461191604052, 37479065474096, 23446820095828, 24623400300582, 111485590636336, 38578795205670, 111407744364628]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 5 => 12
  | 6 => 87
  | 7 => 40
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xff5e1852d9038a77b04be6229a11d66699a9330e8887ed7288693c527dfb43ed6ea3d6995518ac7a1dc87aa70188d1fa
  | 6, 0 => 0xcb219187c722e95dc6ff8b21c29f321cc120e3dfc077cac1b91d70d1b726baddb57a6182b3932d14b149e093af1a4cadac8561aca7844403a76764ac9e8b45489d85a9549b456af09b19da8394540e1f8d931706886f96a685c3903d818005377a68051b79e044d47993b58077eb383f7751cc367527128e6bfe2a8468a04e1867c37bdf6679b06064980b296390cb3c5fce0b355c9173975abe33c854e35e6554986e09507a9e874edae85f4e7510c54cd1fa774c026c3249d7b28a444d6ecd437697bb3b0fcc9434c942222bb7cfd62533f2ce164fe456135bf421123a46f00f722d4a0e0204c60d79006a0a53520d0861fe9d0188d1fa01739f520011eca8
  | 6, 1 => 0xfee325e5fe32368efcf6bc6afcb86c3df9a4a7f9f4caeefbeda32f29ec1dc68beb787581e7adb4d4e69571d9e46cd0d5e422cd46e0bba9aadf952a18de988989d895eedad52f0985d3ddc970d2e2d68ad20785f6d1b30fc8cd5892cd
  | 7, 0 => 0xfee325e5fe93ff06f8ad5c21f8739231eda32f29e1bfe3c0dcd4d7f1da8dfe87d3ddc970c5580fd0ae8b2317ab989b5c9c3a8c3992f883ab87baa2dc85e85c638381e5777fb5030879675eb67751cc367364ddb36fad8d066c19aef86ad3d4086981f9dd66c2c4d16502e0db64980b2963548af55fbc4a4a5b2202474c026c3246782875292c55cc200bb9b715eddc021465009814543f840e7a6fca0c0f5fe5
  | 8, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc000c000c000c000c000c000c000c0aa00aa00aa00aa00aa00aa00aa00aafc00fc00fc00fc0000000000000000ff00ff0000000000ff00ff00000000ff000000ff000000ff000000ff0000f000f000f000f000f000f000f000f0cc00cc0088008800cc00cc00880088ff00ff00ff00ff0000000000000000
  | 0, 1 => 0xf000f000f000f000f000f000f000fff00ff0088008800ff00ff00880088cc00cc0000000000cc00cc0000000000000000ff00ff0000000000ff00ff3300330077007700330033007700770000000000000000ff00ff00ff00ffff00cc0000000000ff00cc00000000880088008800880088008800880088
  | 0, 2 => 0xcc00cc00cc00cc00cc00cc00cc00cc5000500050005000500050005000500000ff000000ff000000ff000000fff000f000f000f000c000c000c000c0cc00cc00cc00cc0000000000000000cc00cc00cc00cc00c000c000c000c0f000f000f000f00000000000000000cc00cc0080008000cc00cc00800080
  | 0, 3 => 0xf000c000f000c000f000c000f000c0ff00ff00ff00ff00ff000000ff0000ff000000ff00000000000000000000ff00ff00aa00aa00ff00ff00aa00aacc00cc00c000c000cc00cc00c000c0ee00ee00aa00aa00ee00ee00aa00aaff00cc00ff00cc0000000000000000ff00ff00f000f000f000f000f000f0
  | 0, 4 => 0xff00f000f000f000ff00f000f000f0ff00ff00aa00aa00aa00aa00aa00aa550055005500550055005500550055af00af00af00af00af00af00af00af440044004400440044004400440044ff00ff00ff00ff00f000f000f000f0a000a000a000a000a000a000a000a0330033003300330033003300330033
  | 0, 5 => 0xff00ff00a000a000ff00ff00a000a0bb00bb00bb00bb00bb00bb00bb00bbf000f000a000a000f000f000a000a0ff00aa00ff00aa00aa00aa00aa00aaff00ff0000000000ff000000000000ff00ff00cc00cc00ff00ff00cc00ccff00cc00ff00cc00ff00cc00ff00cccc000000cc000000cc000000cc0000
  | 0, 6 => 0xf000f00000000000f000f000000000ff00ff00f000f00000000000000000ff00f000ff00f000ff00f000ff00f0f0000000f0000000f0000000f00000ff00ff00ff00ff00ff00ff00000000ff00ff000000000000000000000000ff00ff00ff00000000000000000000ff00aa00aa00aa00ff00aa00aa00aa
  | 0, 7 => 0xff00cc00ff00cc00cc00cc00cc00ccff00ff00f000f000ff00ff00000000000000005500550000000000550055ff000000ff000000ff000000000000fc00fc00fc00fc00fc00fc00fc00fcff00cc00cc00cc00ff00cc00cc00cc00000000aa00aa0000000000aa00aaff00ff00f000f000ff00ff00f000f0
  | 0, 8 => 0xee00ee00ee00ee00ee00ee00ee00eeff00ff00ff00ff00f000f000000000ff000000f0000000ff000000f00000ff00ff00ff00ff00ff000000000000fa00fa00aa00aa00fa00fa00aa00aaff00ff00ff00ff00cc00cc00cc00ccff00ff00ff000000ff00ff00ff0000ff00000000000000ff000000000000
  | 0, 9 => 0xfa00fa00fa00fa00fa00fa00fa00faff00aa00ff00aa00ff00aa00ff00aaff00ff00ff00ff00aa00aa00aa00aa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x80809500a101940c4d420324188a8406088005080c08f00a381821a0141820230028406085805141018202a24182100142030e182a8406080805
  | 6, 0, 0 => 0x101822e182b00080d1170c45800e080c11700c002030485000600101822e040300080cf970c0180043c08b863ac002022e20a80600702032e3c0300080c11b0c018004060868800c002030468b80600101822e18cb000010182020140040660b8600c00203045cb006
  | 6, 0, 1 => 0x101822eb0030406ac1170c01c004045c31500c002032e50300600a81821a18030038101824001800a0608b8618c0022904a0300600113832e180300080c1174c01800a080c1174ac00203045d200600101822e8c0300080c10640018004041901500c002022e84a806
  | 6, 0, 2 => 0x11ab42e1803000608b88180180330608b8664c00203045d700600101822e198b0008c01822e0180032e1878c00c005040608b88600bc203045c0300080cba51e018004060972000c0020304b4b8060070203045c030038101172a01800a080cb861ec001822e946006
  | 6, 0, 3 => 0x241822e180300080c13f0c01800406092a000cf8203045c300700101822ef4030008f01170c01800a080c10640c00203761c30060011d030418030014101822e858003045c63900c00e04060808060010197103c0300700db970c0180040608b866cc0020304043006
  | 6, 0, 4 => 0x101828c5c3300045c315180180048a08b8600c002032e9078060028e040608bb00080c3201e01800407101170cc002022e94a8060010197423c0300080e1822e018004060a10626c005040608b866000c1064030030083001170c01800a0808b862ac001822e846006
  | 6, 0, 5 => 0x80cb861e01801c0608b8c00c00203044830060010b861e540300080c10840018004520c10800c001822e186006
  | 7, 0, 0 => 0x80c1170c540380080c1170c01820304d0b8600e002022e18a80682101822e180384060a1170c01c21e0608b8600e002030419000600101822e840338080c1170c01c203045c30f00e101822e18011700101822e20031c080c1170c01c203045c30064ea8203045c3007
  | 7, 0, 1 => 0x28203045c33046a0c1170c01c5040608b8600e101826e5c3007080c117901803840608b861801c2034408b8600e101822e1c3007080c1171a18038407001170c01c203045d40600e00e040608b80666101822e1803840608b864001c203051cb8600e11483045c3007
  | 7, 0, 2 => 0x101970c3c03040608b860075c2039408b8600e12483045c3007000c1170c300300080c1174a0182037608b8600e101822e180137
  | 8, 0, 0 => 0x203045c3006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 39
  | 6 => 53
  | 7 => 53
  | 8 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 120 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe00007003333306d9c439a3f0f0ff80000003fc0001ffe000000ff000007ffc3c003f1e01fe0e00c00307e00607fffffe0000000
  | 0, 1 => 0xfff0387f807c7ff000dffe018100000007e0000003fffe001ffffff3ffcf81ff9f8000001fffffff00000007e0000003000c1c00181
  | 0, 2 => 0xf0e387e70734c00390601c60cff00fffff8003fc003f0001c00c00f0e38000000003c38e001c00cf000fc000000000000001f80000
  | 0, 3 => 0xe00007f833fffffe001fff000ff0000000003ff306dffe39a30000e007e7003333306d9fc39a300ffe380000003fc03f1e01fe0e
  | 0, 4 => 0xf000fc7807f83bff306d9c439a33333e498ef19733ffc6f9fe39f30030e080e70133ffffffe01fe0ec000186000e00bfc3c71e063e32
  | 0, 5 => 0xff00187ff8e00bff3c7dfc63fb3f000187800e00b33fc6d9c439a3ff000000000003ffc38ffffc1cd00ffe387e7fff403c000001c1c0
  | 0, 6 => 0xf0000078000003fc03f00000000f0fffc7807fff8000000001fe00fffffffff80003fc00000000000ffff000000000333306d9c439a3
  | 0, 7 => 0xffe387e70737fc03f1ffe00000033e48007197003fc000000000f0f0ffffe7ff3c03c38e1f9c1cd00cc1b0000e68ffc03f1ffffe0e
  | 0, 8 => 0xccfcfbe7f7e7bfffffffe0000000000000007f803fffffe0000000fccc1b7f10e68ffffffe1f9c1cdffff007fffffc00000000000000
  | 0, 9 => 0x3f333fdfc5ffafccff1b6717ffcfffffff9c439a3
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5050e92927223f3330ed9c479a7f5f5ff84849003feaa0bffe9378aaff54525fffc3c157f5e49fe8f55e0abafe3273ffffffe1212400
  | 0, 1 => 0xfaa0286d805c3ffaaafffedbff55a082afe205200155f40016c87aa1f54501cd8c0000001ededbffffaa82fffa4de11300ac9c04987
  | 0, 2 => 0x55f0ebafe7273cc0471060986085500abada0003fc157f4a49ec8f55f0eb8484000157c3aeb69c88ff055fd000490015782aebf8c9cf
  | 0, 3 => 0xf055fd7927fa3fffffff5b7fff0aaff5400049003ffbaefffefbff55f0ebafe7273f77b2efbfcf9efffffff84849003fffffff69fe8f
  | 0, 4 => 0xfafffd7b7fffffffbaef9e479a73333c498ee19633fb8ef9f679f71130c088e60123fffffff69fe8fc044396101e21ea83c514063630
  | 0, 5 => 0xffeebbfffbefffbb3cfddc67fb7f044b97923ea3fbbfdfd9c57da7ffaa82d6da4dc3ffebaffffdbfffffffffffffffc03c100091c9c0
  | 0, 6 => 0xf0008079224823fffffe1212400fafffd7b7ffffe815551401fe80fffffffffedde3feaa0a1200000ffffd684849003bbb8eddd6fbf7
  | 0, 7 => 0xffffffafe7b73ffffffffffb77800114400041002abfd51497b770f5f5ffffe7ff3fffebaffffdbff0044390001a21ffffffffffffff
  | 0, 8 => 0xddfcfbeff7e7bffffffff69b608aaff54525fffc3ffffff5b7b770fcccbb7f33eebffffffebf9edcfffffd6ffffffe2aaa8014969370
  | 0, 9 => 0x3f377fdfcdffafeeff7f775fffdfffffff9e57da7
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 75 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 75 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 75 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 75 then wireAt i else 0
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
  | 6 => 21
  | 7 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xfa3cc45cf610c9ebedbd8510e7ff289fe1d11418e1bfe3c0c88860fec211ee2ab73a2bf3a9f705dd9854dde98f4cbc8c7763797b66c2c4d1467828752a69763b235584151b88201e178a9df5146500980f1db71a
  | 7, 0 => 0xfdf919b2e37a9bc3b99b7f08b81bd132b16773e67ec2570e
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
  | 0 => checkCutEntry dom_118 roots_118 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_119 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_119 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_119 goalM u ys) : RunD dom_119 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_119 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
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
private theorem z6_80 : ∀ i, 80 ≤ i → i < 87 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 80 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 87 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 40 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 8 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 40 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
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
  scr dom_119 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_119 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_119 roots_119 goal_119 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_119 goal_119 := by
    have h0 : isConstB dom_119 goal_119 = false := by decide +kernel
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

end S_119

theorem low_119 : Lower dom_119 roots_119 goal_119 9 := S_119.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(6, 38), (8, 72), (10, 74), (12, 76), (14, 46), (14, 78), (16, 48), (18, 50), (20, 52), (20, 84), (22, 54), (22, 86), (24, 56), (24, 88), (26, 58), (26, 90), (28, 60), (28, 92), (30, 62), (30, 94), (32, 48), (34, 38), (34, 50), (34, 98), (36, 38), (36, 52), (40, 56), (40, 104), (42, 46), (42, 58), (42, 106), (44, 46), (44, 60), (44, 108), (64, 72), (66, 74), (66, 98), (68, 76), (68, 84), (70, 78), (70, 86), (70, 102), (80, 84), (80, 88), (80, 112), (82, 86), (82, 90), (82, 114), (96, 98), (96, 104), (96, 112), (100, 102), (100, 108), (100, 116)]
def r1sG : List Nat := [6, 8, 10, 12, 14, 14, 16, 18, 20, 20, 22, 22, 24, 24, 26, 26, 28, 28, 30, 30, 32, 34, 34, 34, 36, 36, 40, 40, 42, 42, 42, 44, 44, 44, 64, 66, 66, 68, 68, 70, 70, 70, 80, 80, 80, 82, 82, 82, 96, 96, 96, 100, 100, 100]
def r2sG : List Nat := [38, 72, 74, 76, 46, 78, 48, 50, 52, 84, 54, 86, 56, 88, 58, 90, 60, 92, 62, 94, 48, 38, 50, 98, 38, 52, 56, 104, 46, 58, 106, 46, 60, 108, 72, 74, 98, 76, 84, 78, 86, 102, 84, 88, 112, 86, 90, 114, 98, 104, 112, 102, 108, 116]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [90461308334164, 77146710618210, 46309719561254, 48499950757424, 110046831978032]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 1
  | 6 => 7
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x29d6492c
  | 6, 0 => 0xef1d8f74d37497c9c9dcc0d1a17fd5a877c76deb4900c2cb01993be9
  | 7, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8888888888888888888888888888888955555554000000015555555400000002aaaa2222aaaa2222aaaa2222aaaa22255554444000000005555444400000000aaaa0000aaaa0000aaaa0000aaaa000154015401540154015401540154015402828282828282828282828282828282855555555555555550000000000000000
  | 0, 1 => 0x2aaa80002aaa80002aaa80002aaa911111111111111111111111111111110a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0b1111111000000001111111100000000000000002aaaaaaa800000002aaaaaaa80000000000000005555555555555555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0x6217d066321c066327b066321a06321790686321766532106
  | 7, 0, 0 => 0x6321706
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
  | 0, 0 => 0x38e61c3b332d7f0003fff0000003fe61c3bfffd40000070e0000003f000003fff0000003fc0ff03ee00f8e0c3c3ce7ffffc00000000
  | 0, 1 => 0xfc0fffffc000fff1c678f13334a1ff071f3c3c3180000070e0000003fff0003ffffc00003ffffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x278e63c7b332d7f9213fff555d1b7ff67dfffffd6d9211f7f555d193f504997fff01248affc0ff03ee09f8e4cbc3ce7ffffe488aaa2e
  | 0, 1 => 0x6c0afb668000ff61c670e13334a1f6071b343c31898210f1e4449101b7b0002aa8b800001b77555d1
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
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
  | 6 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xfb022fce3960d27e14e06d24
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_118 roots_118 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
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
def pairsG : List (Nat × Nat) := [(3, 7), (5, 7), (6, 7), (6, 38), (8, 72), (9, 73), (10, 74), (11, 15), (11, 75), (12, 76), (13, 15), (13, 77), (14, 15), (14, 46), (14, 78), (16, 48), (17, 49), (18, 50), (19, 23), (19, 51), (20, 52), (20, 84), (21, 23), (21, 53), (21, 85), (22, 23), (22, 54), (22, 86), (24, 56), (24, 88), (25, 57), (25, 89), (26, 58), (26, 90), (27, 31), (27, 59), (27, 91), (28, 60), (28, 92), (29, 31), (29, 61), (29, 93), (30, 31), (30, 62), (30, 94), (32, 48), (33, 49), (34, 38), (34, 50), (34, 98), (35, 39), (35, 51), (35, 99), (36, 38), (36, 52), (37, 39), (37, 53), (40, 56), (40, 104), (41, 57), (41, 105), (42, 46), (42, 58), (42, 106), (43, 47), (43, 59), (43, 107), (44, 46), (44, 60), (44, 108), (45, 47), (45, 61), (45, 109), (64, 72), (65, 73), (66, 74), (66, 98), (67, 71), (67, 75), (67, 99), (68, 76), (68, 84), (69, 71), (69, 77), (69, 85), (70, 71), (70, 78), (70, 86), (70, 102), (80, 84), (80, 88), (80, 112), (81, 85), (81, 89), (81, 113), (82, 86), (82, 90), (82, 114), (83, 87), (83, 91), (83, 115), (96, 98), (96, 104), (96, 112), (97, 99), (97, 105), (97, 113), (100, 102), (100, 108), (100, 116), (101, 103), (101, 109), (101, 117)]
def r1sG : List Nat := [3, 5, 6, 6, 8, 9, 10, 11, 11, 12, 13, 13, 14, 14, 14, 16, 17, 18, 19, 19, 20, 20, 21, 21, 21, 22, 22, 22, 24, 24, 25, 25, 26, 26, 27, 27, 27, 28, 28, 29, 29, 29, 30, 30, 30, 32, 33, 34, 34, 34, 35, 35, 35, 36, 36, 37, 37, 40, 40, 41, 41, 42, 42, 42, 43, 43, 43, 44, 44, 44, 45, 45, 45, 64, 65, 66, 66, 67, 67, 67, 68, 68, 69, 69, 69, 70, 70, 70, 70, 80, 80, 80, 81, 81, 81, 82, 82, 82, 83, 83, 83, 96, 96, 96, 97, 97, 97, 100, 100, 100, 101, 101, 101]
def r2sG : List Nat := [7, 7, 7, 38, 72, 73, 74, 15, 75, 76, 15, 77, 15, 46, 78, 48, 49, 50, 23, 51, 52, 84, 23, 53, 85, 23, 54, 86, 56, 88, 57, 89, 58, 90, 31, 59, 91, 60, 92, 31, 61, 93, 31, 62, 94, 48, 49, 38, 50, 98, 39, 51, 99, 38, 52, 39, 53, 56, 104, 57, 105, 46, 58, 106, 47, 59, 107, 46, 60, 108, 47, 61, 109, 72, 73, 74, 98, 71, 75, 99, 76, 84, 71, 77, 85, 71, 78, 86, 102, 84, 88, 112, 85, 89, 113, 86, 90, 114, 87, 91, 115, 98, 104, 112, 99, 105, 113, 102, 108, 116, 103, 109, 117]
def mpG : Nat := 0x1ffffffffffffffffffffffffffff
def pool6G : List Nat := [111175988162644, 77151896471334, 91444606414946, 77323018121300, 111408337540144, 88081647077204, 111236115482722, 111407643701346, 46309517305392, 49607362217766, 23524260989012, 91384747001684, 111175956312148, 91444654524514, 46308793583398, 47464808122160, 77116591781926, 91384743086164, 111235845015650, 77152198461222, 48499950757424, 23524715931184, 90341522023984, 89185453803348, 111484971918896, 111407660478562, 46309518234672, 23446680455252, 111407878582356, 47409247966246]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 2
  | 6 => 139
  | 7 => 815
  | 8 => 592
  | 9 => 39
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xddbbf429adda9202
  | 6, 0 => 0x78ec0041789afcba770d9cc3754f46587469a04c72dec60a6c54ebef6b9ea88a6b19a8866b0b114d6a8bc5a76a296a3a69c0f39467dcec6866f8971d6580375a630250e1622ff5755cd5f99359647001594311d458fda48b56b4a63a56044cd2553cc3b554ebdcaf545903ac53b4238a4bf5caac4bf1aee64a219f0047805fdd46cd137d40e915b04045dc70402876353adf3746386e5ce6377b55f33701c37136d08c11344097ed31e0ea3b2d405aef2ae7813227853c9a262a7433252c62dd23c322e321a6e7b1216b52d81fb9fc2f1fa072d41aab640a177179171610a48815eb2fb415b7a10e141653f909d6e5b40863b3ff04ee6d6703c4be4e0390095a
  | 6, 1 => 0xe5723185e2cf6dd3e29529a0e18c7c1cdfec6c39df4548b4df35b466dee8e4c8dea9dffcddc62592dc9d364dda3d8c4dd456a8ced12d4ba0d092358dce9b8a79ccc3688fc405e489c3efc2bdc3e3d5a9c08f8a83c067cfb8be28b754be193466bb94bef9bb759a82b7da06f8b7d8e9d1b36cc8c7b1c02771b111c59aae29d803adf4fb33add0bf06ad522c33abd5e041a973f9fba89786b6a4086779a3f1db4da0d7db39a06a2a819c318bbf9ac912509928b3019866d2569402a5e4936d94ac915510a090c15e3b907e80cf8fddd0fb8f86f9798f417b398cf978fa8cdb9e198b063fe6882324b487e3e4d686b1080585bb19ea7f1426547cbb4c977b0eda2d
  | 6, 2 => 0xffe95376fa31745bf7e85b63f79eb6c1f4e80c0ff307fcc5f01c8a0aeafc7e66e76cbab5e617d1dde5a78a8e
  | 7, 0 => 0x16aed34e166030cc160187df15b7a10e153e33c313ecef1313b0aa691385109f137d159a135606d11320877212a578e812542bc4124a94ac12373fbc1234443f1145b3e5112d10cb1105c6a51101aadf10d0e741109bab8d107ee1450fbdee220f944e600f1d5d6a0ee0f71e0e9ae28d0e3a65150e2613790d69f8b30d65691d0cfb183d0cf472090bdd0f760ac3c2f00a40b7300a35e04f09b6b7170908571508ec05ad089a90f1080ed28007f02249069ee05905e8b3f905809f57057d9fd90538722e048598db046c66430453a71603e94812037b898702dd7276021f21580217f6ea0184448501520e140104198300e3454100bd3370008b908d005fcfe3
  | 7, 1 => 0x295b6156290b1ed128f20b2728e7344628da5ab328a985ec287b3a16282935fc28124cda27db75e5267a268c265d76572650a4c8262a74332608a2b82604191425fb628a25771f2b24e08d7224b2ba81246cacb82457c97323f4142323daaaca2304fb0d22ee67972290d0282287ca952141864720bfad6f20bf63c920404435202fec441fb56d7a1fa8382e1e9b53ed1e15127d1d74b63d1cd19f961caf01861c98c68b1c76082a1c71e4881c1b4f211bf5e1041bc4a2331bbca6341b8667f21b697d621abab8251a74c3591a20c47019d9ebef19a37236195e111b1939f47c18fa93691874ded0182d10ee18110f5d17c116be17bf34b417643bc317496375
  | 7, 2 => 0x3dd4e5803dab0aa53d6763583d64600a3d2edc593c94d2bd3c766e513c338dad3c1464d73c0aa5b93b8770e43b56b80b3a6dfa2b39f0f12a39cae2fd39c9e253399419c339799c453966426b38b4604b381e1c9037c08119379404a1377b55f336c2c610366f70bd35b22631341521d833abf1fe32f95b2332607e9c3204fa4d31fd01b231d5f72f31d1db693164e7e83109063e30ea050630e893b330de91cc3096061d301b0d462fe2ccf22fb9dcdc2fa77c282f3b37e52f3605002f30353c2f2788eb2ea2529b2e3c25af2e17c79a2dcef4e22dbddca92cad40002c76e7bc2c6000622c0bc31d2bc41b672b45ab802b2ee6b12a994cca2a4e6ff529984ed2
  | 7, 3 => 0x50eb3dd0508cb812505c8c7950163bdf4ff89ab04ff417044fabcb124f9b58fd4f56601e4f475a144ea8df604e890bdc4e50438c4dd8066a4daf738d4d9065bf4d6c88044d3320ad4d32f97f4d2bcbe84d0eb2024ce7ac624cafc42b4c999c884c940c4e4c5c6bea4c350c634ba9c4c84b4d97c54b0072974abd17144a9105ab4a50ca2949fd1e3349d14abc495d7fa14935f30748e27d6448b19c8a484b38dc48471d16481ce815468b8dc14640145345f9c488457ec83c45553f8844acb68144390ab243e3e15643c02be1432281ad428bfec14286ca78424d1e514234e402421b482841551bd73f9a5c103f8ec7693ec585cf3e5784fc3e4b1ee13e06d4c3
  | 7, 4 => 0x6938c5786920167868619d0b67f50e076782860067607f7d66fc8cd366dbb40166028f3c65b31ead65aaf259657a267a6566451d6522b22b64e7d4c56401096263e67dd5636865346252acaa61d3d5a461a561286065d5ef6062d4eb604d690f5f57bf115ef28c9d5e6720a05d448e255c8581a55c5a7e655beec3b25bee5de45bc1c96e5b2f385c5a49cccf5a25d20559091d7258fc3f3e57efe95c57896fd057070c4f56cf2e8f56650c99563011c75627727b55e5f96d55d15a34556ef3b35549304454adaf955463fdb55455a11554357bce53ba1c825392541d53580fea530a146a52d7e4e852ab43455235187251c743a151b27c0b51133db950ffbcde
  | 7, 5 => 0x7e09bf007e0913087d996a0c7d9141827d6c15fc7d16a8c67d0d2faf7d0a8db37cbb4c977c0960437bfd909a7bf5e21c7ba719f27b7453dc7b3f20127a9d797479f6d08479bc33b47907e91678bfda437897571878804a33783dceec78273e6277454c1d77353d2376a18abe761b003275d8b593758401bd755bd4ce754e146e750cc31e74cef600744c28c07404f1e47318b350721be5d971bb6861719afeef70e66c6970bf0e7c70abd6ca705255ab701d973e6fea429c6f4ed3d16e295eb96e0351376df680d76df22b9e6d9e77176d3284296cf2899a6c895a616c30ddd46b03f0276af45aa56af397156ab67ff26a9942516a8fa54c6a38353a69745b96
  | 7, 6 => 0x965f42d89641f0a5962b347495dcf3a895cf48e8957fab21948a098a9458c1d993dbdd1891e919b991d10b019113a2ba90faa97290c20f4b90a06d219079741d9063591e8fa43def8f7062738e56dac58df3f5888dc931fe8d1c1ad58ce1a0a78b6e4a548abe55c889ba2550897912928951777288d88a2d881f9cfd880948ff87ef607b875bae168750cffc874670d28744ca7f86a4b7d6864a5704864a1761861c2e0f847892e48469c0f9845e76be842ce847841b593183ed57578327345182f8a7a782bdd06b82b9ab558269d18282649a20810d294c80b0623380722047804e43567f708b5d7f20a91b7f1426547edf43b67ebd748f7ea358697e1cc0b3
  | 7, 7 => 0xaa5f4975a9f54c86a9de97f6a9bdbe5fa8e4a05ea816a15ca7df69cca7d8b92da71f4004a71a47eba6c104b2a6a4e888a6971700a60554f0a5ecd2b1a5df2d46a5577d20a5037e37a4dddfcfa4a9a228a49e2640a48c7509a454e127a445b05fa3b43106a39e92f7a38a8f9aa31ddd0da30fcab5a2d6218ba2c9a55ca2a3d085a28f9fb3a257c8cfa1d88848a1d49452a1bba7cca17c56d2a13bc272a1237dda9fabd1cf9f2e7a269ef5815a9e9ddfd89e0341399dd8ccc79d94ea5e9d65f69e9d577f529d16fe069c1426b59a8dcbac9a552cae9a1f04419a16eac299f0740999890587993a630598d1428798840e31984822e4981dae7297047a5c96bb7341
  | 7, 8 => 0xbd3adb21bd3a3532bcf52ed7bcb8b0f6bcb49530bcaeb2babc8a20bebc50956abc346a2ebc21c0afbc09f5bcbbe8989fbbc864ccbb70eca8b9b0e6b0b9509c4ab94cd0e8b9344ae2b9012b50b8d0c4b4b89a4bd5b88c586ab81bab46b7d46b43b7ae08a2b7abe818b78ff9c7b739b4d9b6a0808bb69bac16b5b8f130b58e7cbeb57b861fb50ca888b4ac0da2b32dd002b30c7f63b2df2d80b2b65ccfb28eac9cb20a6775b1cfdef2b167f2d4b0eb5c7fb034ae14b0040d53afc067caaf7c2f46af2ac814af24759cae59e497adbefb81ad8742aaacc4bd5cac82173dac65e7a8ac5bd2c7ac523555ac013418aba21d90ab92c3c0ab5ee949aafa63baaa9420a4
  | 7, 9 => 0xcff07d63cfdb168ecfc1de9bcf1008b0cec1974ace9ae0cdce0d269dcddc2cc9cdb5eb8acd97494dcd679067cc9c318dcbaffdf0cbaf31f0cb84bd7ecb82671bcb761153cb214f4fcb1f7bcccb03894cca3cff01c952a32ec8af9a56c8a925afc8a1028ac89a8419c8844109c7778c84c6db6c58c639282cc61e73d1c579d2b2c57107dbc56630fac515e0e9c4f17584c4e97dd7c47e3942c47709d4c46b04dbc3e3d5a9c3a65215c3246cf4c2cd0c77c2b96698c219e298c2033928c1dcdf04c1ae50e5c16ce0f6c11c134cc0c99b53c0ad224fc095ffadbfee87bcbf9a88d3bf83f7c1bf6e1062bf40bc43be28b754bda6d551bd816734bd67066dbd482c64
  | 7, 10 => 0xe12bb335e0d10892e0cbc117e08e32fbe02ea024e01c9ac7dfc005fcdfbb6003df2502f8dee69a17dedfcd84dede61eade096a95dd7ee344dd749ccbdd5b4fa5dd53bd86dd3d3700dd17d239dc71d6f2dc40dd8fdc3e8f5edc185a64dbef145fdbcdf797dbb82133db2135bedaf1cd85da8f5cb3da5b08afda1b93c2d9c529f5d969bdaed92b7bc2d8c02ba6d8ab8c6dd7bd41c1d7989f31d75359d8d74fbb92d74b9fccd743ead6d72631afd6fc854ad6ecf6dfd6e6c563d633f60ad5d00441d53a5323d460756dd4501e62d42cda16d3c5372bd39f0defd2f06e18d2c617f7d25b286bd23122e5d2270463d2218c4dd1a23c66d108534dd02833bad008803e
  | 7, 11 => 0xf78595cbf75ce064f72cb833f6f0e634f6e9a8adf6650233f64e45d9f5ef83e5f5aa601df4f61812f4e6690cf4cd8230f496d472f4959a9af494a606f3c09ea2f383f695f2fc3cbbf2cf0fadf264f621f25056e8f2426102f16413b5f0f7485cefd58197efc8a02fef189e53eefdf988ee5ea42fee5c41c7eca9b022ec953893ec7bd2e2ec1a55b1ec171f70ebd1c077ebcbeb6cebc656c8eb477ce2eafc7e66eab6c049e9d6bf0ce9d2a346e9c7d1f7e8314373e7ed8c62e73c13c8e7216365e6249c66e5d3c32de5abbc3ae52c8696e4d0d922e4b06ecde4ae07dde4107ca4e3fe676ce3d9d697e29529a0e2326e0de20e9720e1d5255de16b748fe13cfe9d
  | 7, 12 => 0xffef333fffc39132ffba6adbff797c13ff625247ff3f7254fed01455fea3eab2fe7be5dafe52d258fe2600bafe204b9ffd97ee0efc792c06fc72b043fc6db308fc67ec09fc5978d2fc09642efc05117dfbc92630fbc1fe0ffb7b65c8fb48fb2efaa06856fa9bb945fa88a085fa3c768dfa157eacf9ff19d6f9b23920f9a492cff9807218f97bbcf7f95093e6f9348253f905cab7f8e60afef8cce7b9f8b68fc1f8b26794f87c35dcf8652d4af8230059f7fd7f57f7aedcd5f7ae3510
  | 8, 0 => 0x1afe2ed51a80a4a91a69146e1a0a904719adf71318f6971717beeb92179e92531795e8971783eafc15ecdf7b15b7a10e1526407d14e4c638144d75e4143b447a13e03d4013b9b29913b0aa69139e092c13741cbf12afea601203cd3d11f56dd811a74fbc1134d98b10cf47f7105fae6e0fd78a7a0fccaf800f6354fd0f3fa5900e0815b50dcb36fc0dadfa5a0d82bce40bfe0a830b0609310ab35a530a7b81a90a6e173a0a39349c0a332f5109d68ccf09b19a35091c8009089092cb074f616d072b442105dedabf04d9263804c063540449746d03b7b6530335e21d02c61e3b029f3d03020738450163536b0149a9e5012c952501203cb5006724390028e6e6
  | 8, 1 => 0x3320e7c33271372f321af59831a908833158e5f730f8a76830ef0df930ba657c2f2788eb2eeb9d9e2ee480802ecb0af82e8161812e5ad0f42de250752dc2dfc42d9c2f0a2d85324f2d5eedfb2d4e2c012d137bb42c54b4db2bef5f272b61d0852b1fd4852adb030f2a9d954d2a7f57d22a4383fa2a23fcd82a134ad929cf964b29bd37e22946da27292cd5a028d33cda27fb74ab27b71d7427700177265163082617efd52603f20d25eb3ab625cf8ed224582c8423771c992337f35b22a83ace224ab559216a7a5e20fe59dd20e76f1520d53b2f2073dbac1f6c42e51f1de2f31e4a28f41dedaf2f1da0ad9c1cf51ab41c21cf931bfa5e071b7a5e6c1b23c168
  | 8, 2 => 0x49d14abc4982a83a493fdda948c49ed048262bfc47aa8650479eb2bf4747e7a84732c7a14729fcca4719203d46a7880d467d24f3465f8381460f732745c7f056451c491b451304ac44fac76444a1f9124464ac9d44474d234424224d43ef3faf431145a4423aaae841ce8a6741a5e610416b83fa4129e34b4127055140fbaa51404bf1993e95daab3e70b6583d4653de3ceb48163c72e43a3c5548163c47a3c83bef7fd43b20111c3ab903833a5d6d8d3a3de66b39def1f939c157c7394fb8b438e1339038b59803379bce513758d8c136b8da2f36703f8936650291360b263135d682b2351f28e73517af4534f2412834a6bbf33415ef49340a2dc33380ffa7
  | 8, 3 => 0x689a8b93686b79bd67fd978d668492776633c4bb65386bc5650d018564f452d764bf7039648b31c7640b0b2162e4a8246252acaa61ea5a3f61c4ca0961ba2ea6619d587e61437d3a6123ef4760de9ed75ffebdc45faa0f485f42f66a5ec4e5225e76f40d5e46c38d5df314645d2578a05d220a4f5cf92bd15cd9d4965c99a7b05c2d31435c1482955c09abb45b104e755ad63cb15abc8ed05aaf22835a3189ca58afec955709eed657071c385627727b55b0691a54b439e853580fea52f4ce4052d7e4e852c743405288adbf5193eedc5169f3c24ff417044fd860234f3dc68f4ee79c974ea4dd984c976bcf4c5c6bea4c197ce34beff0934b68370a4b4f885c
  | 8, 4 => 0x800a23d07ee8f9c37eb1fcf27e439ce07e29734e7d7af2fe7c6652a27c5139427b6994847b34b1e67b0410d47a915ed17a7d515179eed83c796de2c778bbf1df789c2ad6781bbe8877e7dc9d77cf2def7761408c7703944876f5200b768099a475ae762f75846a72757c98e9757993917546e97a74b531aa7470eef17433b9e77432ac4a73f5bfea73d6544573c806ee739aba4d735d9251731551ac72f0848b72973ea3723112c2709f29e0706ee542702538916fe334a96ecdba586ecbe70b6def1a866ddf9bf86dd68e346dc9ac696db13d6a6c6fb5386c3fb0cc6c2af9786bd100ab6b6945db6aad1ab569f7689d6990f250698745fb6905f1de68d49d9f
  | 8, 5 => 0x9c2db8489ac5a49b9a24df759a1f04419a1ae87b99e605dd999d40fd99601a5b99563c299953801d98a02c33988a940b9856c76d973ed5bb971576b395a5e40294f64d1293ed392e93676f2d925f47ca924c0e4492271bc39176e311913f15cc90bff9e98fd5b8278f9deae28f7e85b78f76f72b8ed83cbc8e51afca8e158a828d8d8c8c8d7050208ca131358ca08ee28c2c63ac8bf9ac1f8bf8ef468bd5dd3d8af104c38abc432d8a31c075896abc1d891d8b73890870db88f3d1a2878f7c00873abcfc869920c3863e8dca85a5fba6848e73398338b34d8335bccb8319792382bdd06b8269d18281609163815e91d780f8674380bf2f2980761e00805cdfa1
  | 8, 6 => 0xb91bb9acb917cd8fb8a6039ab873dd03b820a032b7f3667ab7304f88b6e81122b6074455b5f3d32ab3a73663b2eae545b2de2e72b1902a73b1835a13b12b8a76b0ba412eafb0ccd5ae97cbcaae13f666ac0707d9aba72f48ab5143c1aaab0016aa2928b5a9dcb0daa9c4022ca8836763a87d0737a7b45779a7a52599a787170ba7451c10a7325707a707e295a6c36e48a6762c30a641cd3da6132c8fa5e1048ba53e5d47a4dddfcfa4219285a408e3d7a390573ea2856c09a230c1eda1f93924a0580e3a9fe86e8d9fdffdca9fabd1cf9f7083209ed6f20d9ea809f79e80c2f39e6b37349ddc40279d88b8ae9d7dd3be9d74f3089d5b548d9d4346a79c702a6a
  | 8, 7 => 0xd6d774dfd64c5e49d6324223d5a17579d56e1b5dd4f48d21d4950c5cd46d5c29d3803890d2ef3c3dd2cc32a8d134612bd0a04b2ccf2a06eacf1e1ca8cee4c0d7cdfdc547cd75390ecd1d64afcd12eb77ccb1442eccaea0ebcbf8a2e1cb9ed109cb0bf4d2caea6e3dcaada87dc9a9074bc95ae30ec93813c2c88e04d1c8755623c8056c20c7b2b977c7ac80f8c78ef939c6b13515c665ab70c5d12534c5abd254c4fea445c4c3a943c4724e40c35c2706c31a71ffc292d9e1c28895cfc24a4dcbc23db30dc2054b3fc1c7c6d9c1162fb5bffa6377be9151c1be447e4cbd803bb0bceb6dddbca76cc7bc493651ba7e2584ba304ae5ba193071b94a71c2b9344ae2
  | 8, 8 => 0xf9cf5244f8213c27f5fca222f589f083f52ca743f43ab31cf3481209f2d80fa1f2cdd8a2f0fd7c3cf0fa02bdf0ca0198f0c94cbfefd70c9eefced22eefac982cefa22a00ef8f5aa1ef56e089ef463ff4eef680fbee936416ee5c5056ee43f5cfed4cb68ced407379ec49cb77ec02065ce9c11186e945017fe87f2d23e8083267e7b46f4be7a23e5ee7919837e7484ecae6c9add1e6b6c017e682d354e646e807e60659a2e591dc4ae548998ee5439b84e5427ecae3e7eb29e24d3f82e0ad28e6e079795bdffc3c88df7e4a35df14aed6deea97d0de2301cddd4e61d9dd2676c2db9cc1d4db1011a3da67937ed92f797bd85ec19bd76b586dd7575791d744e4e4
  | 8, 9 => 0xff39ff32ff1600c5fe9888c1fe2600bafe02d276fdcbb131fcfd74c7fcd07d12fc566e63fc53be82fc481500fbd7cab9fbb7c077fba678c4fad91c3efa3b72c5
  | 9, 0 => 0xfbb07c3ffb97cd91f98822def7e6f7f4f4ea3e47f1b3c92fdec9a6b6ddcd7784dac79d07d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2c2f82f95be137c31b398956eac905a35aa83b7faaa179779a11191f4904481bd867a875885e9baae7be7163e6992b6f75c4f4d0e4d8b8bdc475dbbe83f2081f13dd5d1c130be63352efa4227227957f719d93785120d0f3e0ebf39420c51f0e90a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffcccc00000000ffffcccc00000000ffffcccc00000000ffffc0c00000000088888888888888888080808080808080ffffcccc80808080ffffcccc80808080ffff0000ffff0000ffff0000ffff0000ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000
  | 0, 1 => 0xffff0000f0f00000ffff0000f0f00000f0f0f0f000000000f0f0f0f000000000ccccccccc0c0c0c0ccccccccc0c0c0c0aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffa0a0a0a0ffffffff80808080ccccccccccccccccccccccccccccccccf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0ffffffff88888888ffffffff88888888
  | 0, 2 => 0xffffffff00000000ffffffff00000000cccccccc88888888cccccccc888888888888888888888888888888888888888800003333ffffffff00003333ffffffffffffffff80808080ffffffff80808080fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c033333333cccccccc33333333cccccccc
  | 0, 3 => 0xcccccccc80808080cccccccc80808080f0f0f0f0f0f0f0f0c0c0c0c080808080fffffffff0f0f0f0fffffffff0f0f0f0fff0ff00fff0ff00fff0ff00fff0ff0080808080808080808080808080808080ffffffffa0a0a0a0ffffffffa0a0a0a0ffffccccccccccccffffcccccccccccc333333337f7f7f7f333333337f7f7f7f
  | 0, 4 => 0xffff0000ffff0000ffff0000ffff0000000000000000ffffffffffffffffcccccccc00000000cccccccc000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fcccccccc88888888c8c8c8c888888888f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0cccc0000cccc0000cccc0000cccc0000ffccffccff80ff80ffccffccff80ff80
  | 0, 5 => 0xf0f0f0f080808080f0f0f0f080808080ffff0000ffff0000ffff000000000000fffff0f0fffff0f0fffff0f0fffff0f0f0f00000f0f00000f0f00000f0f000000f0f0f0ff0f0f0f00f0f0f0ff0f0f0f0ffff0000ffff00000000ffff0000fffff0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0ffffffffffffffffffff000000000000
  | 0, 6 => 0xcccccccccccc8888cccccccc8888888833333333777777773333333377777777ffffaaaa00000000ffffaaaa0000000000000000ffffffff00000000fffffffff0f0f0f00f0f0f0ff0f0f0f00f0f0f0faaaa888888888888aaaa888888888888ffccffccff00ff00ffccffccff00ff00ffffccccccccccccffffc0c0c0c0c0c0
  | 0, 7 => 0xfcfcfcfcf8f8f8f8fcfcfcfcf8f8f8f8c0c0c0c080808080c0c0c0c080808080ffffc0c0ffff8080ffffc0c0ffff80803333333333333333333333333333333300000000ffffffffffffffff00000000ffc0ffc0ff80ff80ffc0ffc0ff80ff80fffffffff0f0f0f0f0f0f0f0f0f0f0f0ffffcccc88888888ffffcccc88888888
  | 0, 8 => 0xcccccccc888888880000000000000000ffffccccffffccccffffccccffffcccc8888cccc888888888888cccc88888888ffffccccffffccccffffc0c0ffffc0c0ffff0000fafa0000ffff0000fafa0000ffffccccffff8888ffff0000ffff0000fffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000000000000
  | 0, 9 => 0xffffccccaaaa8888cccccccc88888888cccc3333cccc3333cccc3333cccc3333cccccccc88888888c0c0c0c080808080fffffffff0f0f0f0ffffffff00000000ff00ff00ff00ff00ffffffffffffffffffffffffffffffffc0c0c0c080808080ffffccccffff88880000000000000000ffffffffffffffffcccccccc88888888
  | 0, 10 => 0xf0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffffffffffffffffffffffffffff00000000ffffffff000000000000000000000000ffff0000aaaa0000ffff0000aaaa0000f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a000000000777777770000000077777777fffffffff0f0f0f00000000000000000
  | 0, 11 => 0xf0f0f0f0f0f0f0f0f0f0f0f000000000ffffffff00000000ffff000000000000ccccccccccccccccc0c0c0c0c0c0c0c0ffffffffffffffffffff0000ffff0000ffff0000ffff000000000000000000003c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3ccccccccc8c8c8c8ccccccccc8c8c8c8cffffccccffff8888cccccccc88888888
  | 0, 12 => 0xffffccccffff8888ffffccccffff8888cccc000088880000cccc0000888800000f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0cccccccccccccccc3333333333333333ffffffccff00ff00ffffffccff00ff00c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0aaaaaaaa88888888aaaaaaaa88888888
  | 0, 13 => 0xffffccccffff0000ffffccccffff0000ffffffffc0c0c0c0ffffffffc0c0c0c0f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0fcccccccc33333333cccccccc33333333ffff888888888888ffff888888888888ffffffffccccccccffffffffcccccccc3333333333333333ccccccccccccccccffff000000000000ffff000000000000
  | 0, 14 => 0x33333333ffffffff33333333fffffffffffff0f0f0f0f0f0fffff0f0f0f0f0f0f0f0f0f0f0f0a0a0f0f0f0f0a0a0a0a0fffff0f0aaaaa0a0fffff0f0aaaaa0a0ffffffffffff0000ffffffffffff0000f0f0c0c0f0f08080f0f0c0c0f0f08080ffffffff0000000000000000ffffffffffffff00ff00ff00ffffff00ff00ff00
  | 0, 15 => 0xc0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0afafafafafafafafafafafafafafafafcccccccccccc8888cccccccccccc8888ffff8888ffff88888888888888888888ffffffffaaaaaaaaffffffffaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaffff0000ffff0000ffff0000aaaa0000
  | 1, 0 => 0xff00ff00ff00ff00ffccffccffccffcc00000000555555550000000055555555ffffc0c0ffff0000ffffc0c0ffff0000bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbaaaaaaaaafafafafaaaaaaaaafafafaffffffafaaaaaaaaafffffafaaaaaaaaa44444444444444444444444444444444f8f8f8f888888888f8f8f8f888888888
  | 1, 1 => 0x55555555555555555555555555555555000f00ff000f00ff000f00ff000f00ffffffffffffffaaaaffffffffffffaaaa00000000aaaaaaaa00000000aaaaaaaaffccffccff00ff000000000000000000ffffaaaaaaaaaaaaffffaaaaaaaaaaaafafafafafafafafafafafafafafafafa0f0f0f0f0f0f0f0fffffffffffffffff
  | 1, 2 => 0xaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0ffffffffffffffffccccccccccccccccaaaaaaaaaaaaaaaa8888888888888888cccccccccccccccc0000000000000000fafafafaaaaaaaaafafafafaaaaaaaaacccccccccccc0000cccccccccccc0000ffffffffaaaaaaaaaaaaaaaaaaaaaaaaffffaaaaffffaaaaaaaaaaaaaaaaaaaa
  | 1, 3 => 0xf3f3f3f3f0f0f0f0f3f3f3f3f0f0f0f0fcfcfcfca8a8a8a8fcfcfcfca8a8a8a88f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f00000000ffffffffffffffffffffffffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3fffffffff0f0f0f0f0f0f0f0f0f0f0f0f
  | 1, 4 => 0xf0f0f0f0f0f0f0f0a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8ffffffffffffffffc0c0c0c0c0c0c0c0aaaa8888aaaa8888aaaa8888aaaa8888aaaaaaaaaaaaaaaaffffffffaaaaaaaaafafaaaaafafaaaaafafaaaaafafaaaaf0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c08c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c
  | 1, 5 => 0xaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a005050505555555550505050555555555ffffccccffffcccc0000000000000000ccccccccddddddddccccccccddddddddfffffffffafafafafffffffffafafafaffffa0a0a0a0a0a0ffffa0a0a0a0a0a055554444555544445555444455554444f0f0f0f0f0f0f0f0ffffffffffffffff
  | 1, 6 => 0x50505050505050505050505050505050e0e0e0e0a0a0a0a0e0e0e0e0a0a0a0a033333333333333333030303030303030ffff333333333333ffff333333333333ffffccccffffccccccccccccccccccccf0f0c0c0f0f0c0c0c0c0c0c0c0c0c0c0aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a055555555505050505555555550505050
  | 1, 7 => 0xffffffffffffffffffffffffaaaaaaaaffffffffffffffffaaaaaaaaaaaaaaaaffffaaaaffffaaaa0000000000000000ff00ff00ff00ff00fff0fff0fff0fff0f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f330303030303030303030303030303030ffffffffffffaaaaffffffffaaaaaaaaccccccccccccccccccccccccc0c0c0c0
  | 1, 8 => 0xb0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b00f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c00005555000055555555555555555555babababababababababababababababa03030303030303030303030303030303cccc888888888888cccc888888888888000000005f5f5f5f000000005f5f5f5fffffffff00000000aaaaaaaa00000000
  | 1, 9 => 0xffffffff50505050ffffffff50505050ccccccccccccc0c0ccccccccccccc0c0bbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaaffff0000ffff0f0fffff0000ffff0f0f000000000f0f0f0f0f0f0f0f0f0f0f0fffffffffaaaaaaaaf0f0f0f0a0a0a0a0ccccccccccccccccc8c8c8c8c8c8c8c8fffffcfc00000000fffffcfc00000000
  | 1, 10 => 0x555555555555555555555555fcfcccccfcfcccccfcfcccccfcfccccc000000ff00ff00ff000000ff00ff00ffffff000000000000fffffffffffffffff0f0f0f0f0f00000f0f0f0f0f0f00000cccccccccccccccccccccccc00000000ffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000
  | 1, 11 => 0xa0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaa3333333333333333ffffffffffffffffff00ff00ff00ff00ff55ff55ff55ff55ffffffffaaaaaaaafafafafaaaaaaaaaccccccccffffffffccccccccffffffff0000333300003333000033330000333388888888808080808888888880808080f0f0a0a0f0f0a0a0a0a0a0a0a0a0a0a0
  | 1, 12 => 0xafafafafafafafafaaaaaaaaaaaaaaaaaaaaafafaaaaafafaaaaafafaaaaafafff00ff00ff00ff00ffffff00ffffff0000000000ffffcccc00000000ffffcccc00000f0f0f0f0f0f00000f0f0f0f0f0fffff3333ffff3333ffff3333ffff3333cccccccccccccccccccccccc888888880000cccc0000cccc0000cccc0000cccc
  | 1, 13 => 0x55555555555555554444444444444444afafafafaaaaaaaaafafafafaaaaaaaaeeeeeeee00000000eeeeeeee00000000333300003333000033330000333300008a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a00000000000000003333333333333333cfcfcccccfcfcccccfcfcccccfcfccccaaaaaaaabbbbbbbbaaaaaaaabbbbbbbb
  | 1, 14 => 0xf0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffffc0c0c0c000000000000000000000000000000000ffffffffbbbbbbbbaaaaaaaabbbbbbbbaaaaaaaabbbbaaaabbbbaaaabbbbaaaabbbbaaaaffffffffa0a0a0a0a0a0a0a0a0a0a0a0aaaa8888aaaa88888888888888888888ccccccccc0c0c0c0c0c0c0c0c0c0c0c0
  | 1, 15 => 0x3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f8888888888888888aaaaaaaaaaaaaaaaa0a08080a0a08080a0a08080a0a08080ffffffffaaaaaaaacccccccc8888888800000f0f00000f0f00000f0f00000f0ff0f0f0f0a0a0a0a0a0a0a0a0a0a0a0a0eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeaaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a0
  | 2, 0 => 0x3333000033333333333333333333fcfcfcfcfcfcfcfcccccccccccccccccff00ff00ff00ff00ffffffffff00ff00ffffffff33333333ffffffff33333333333333330000000033333333000000000000ffff0000f0f00000ffff0000f0f00000333333333333000033333333333311111111555555551111111155555555
  | 2, 1 => 0xb3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3ffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000fffffffff0f0f0f0fffff0f0f0f0f0f0ffccffccff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff33ff33ff33ff33ffffaaaaffffaaaaffffaaaaffffaaaafff0ff00fff0ff000000000000000000
  | 2, 2 => 0xf0f0f0f000000000f0f0f0fa0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaaf0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0ffc0ffc0ff00ff00ffc0ffc0ff00ff00f0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f300000000000000000000ffffffffffffffffffff00000000f0f0f0f000000000eeeeeeeeaaaaaaaaaaaaaaaaaaaaaaaa
  | 2, 3 => 0xffffffff00000000fffff0f000000000aeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeffffeeee00000000ffffeeee00000000ffffffffafafafafffffffffafafafafeaeaeaeaaaaaaaaaeaeaeaeaaaaaaaaaffffffffbbbbbbbbffffffffbbbbbbbbffffffffaaaaaaaaeeeeeeeeaaaaaaaaffff0000ffff0000ffff0000ffffffff
  | 2, 4 => 0xffffeeeeaaaaaaaaffffeeeeaaaaaaaac8c8c8c888888888c8c8c8c888888888cccccccccfcfcfcfcccccccccfcfcfcfffff0f0fffff0f0fffff0f0fffff0f0f0f0f00000f0f00000f0f00000f0f0000ffffccccaaaa8888ffffccccaaaa8888fefefefeaaaaaaaafefefefeaaaaaaaa0f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c
  | 2, 5 => 0xfcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f055555555555555555050505050505050ffffffffaaaaaaaa0000000000000000ffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000ccccccccc8c8c8c8ccccccccc8c8c8c8aaaaffffaaaaaaaaaaaaffffaaaaaaaa00000000505050500000000050505050
  | 2, 6 => 0xcccccccc888888888888888888888888ffffffff00000000ffffcccc00000000aaaaa0a0a0a0a0a0aaaaa0a0a0a0a0a0ff00ff00ff00ff00ff00ffffff00ffffcccccccccccccccccfcfcfcfcfcfcfcff0f0a0a0a0a0a0a0f0f0a0a0a0a0a0a0fffff0f000000000fffff0f000000000fcfcfcfcfcfcfcfc0000000000000000
  | 2, 7 => 0xa0a0a0a0a0a0a0a08080808080808080aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbffff3333ffff33333333333333333333ffffffffeeeeeeeeffffffffeeeeeeeef0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0ccccccccccccccccccccc0c0ccccc0c0ff00ff00ff00ff00ff00ff00ffffffff88888888aaaaaaaa88888888aaaaaaaa
  | 2, 8 => 0xfafafafa00000000fafafafa00000000ffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f0f000000000f0f0f0f00000000ffffccccffff0000ffff0000ffff0000aaaa0000aaaaaaaaaaaa0000aaaaaaaa00000000cccccccc00000000ccccccccffffff00ff00ff00000000000000000000005555555555550000555555555555
  | 2, 9 => 0xffffffffaaaaaaaaffffaaaaaaaaaaaa555555554444444455555555444444440f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5fececececa0a0a0a0ececececa0a0a0a0f0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0ffffc0c0ffffc0c0ffffc0c0ffffc0c0333333333f3f3f3f333333333f3f3f3fff00ff00ff00ff00ff0fff0fff0fff0f
  | 2, 10 => 0x5555505055555050555550505555505054545454545454545454545454545454ffffffffffffaaaaaaaaaaaaaaaaaaaabfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbf00000000000000000f0f0f0f0f0f0f0f000000004444444400000000444444443333333322222222333333332222222233333333333333333f3f3f3f3f3f3f3f
  | 2, 11 => 0xa2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a200000000333333330000000033333333ccccccccccccccccffffffffffffffff0000000000000000ccccccccccccccccf0f0f0f0fffffffff0f0f0f0ffffffff00000000f0f0f0f000000000f0f0f0f00033003300ff00ff0033003300ff00ff0f0f0f0fffffffff0f0f0f0fffffffff
  | 2, 12 => 0xaaaaaaaaaaaaaaaa00000000aaaaaaaa0000ffff0000ffff0000ffff00000000fcfcfcfcf0f0f0f0f0f0f0f0f0f0f0f000000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafafababababababababababababababababffffffff00003333ffffffff000033330f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3f
  | 2, 13 => 0xcccc8888cccc88888888888888888888ffffffffffffffff33333333333333333333333333333333000000000000000040404040404040404040404040404040ffffffff44444444ffffffff44444444ffffa0a0ffffa0a0a0a0a0a0a0a0a0a0fcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0
  | 2, 14 => 0xffffffff00000000aaaabbbbaaaabbbbaaaabbbbaaaabbbb000000000000ffff000000000000fffffafafafaaaaaaaaaaaaaaaaaaaaaaaaaffff0f0f0f0f0f0fffff0f0f0f0f0f0fffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000000000033333333303030303333333330303030
  | 2, 15 => 0xffffffffffffffffcccccccc000000000000ffff000000000000ffff00000000e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0f0f0f0f0f0f0f0f0f0f00000f0f00000ccccc0c0ccccc0c0ccccc0c0ccccc0c0ffffffff888888888888888888888888f0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3ffffffff00000000ffffffffffffffff
  | 3, 0 => 0xffffffffffffffffeeeeeeeeeeeeeeeeffffffffffff0000ffffffff00000000eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaffffffffccccccccccccccccccccccccaaaaaaaaffffffffaaaaaaaafffffffff0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0ffffffffffff0000000000000000000000000000000000005555555555555555
  | 3, 1 => 0xfffffffffffffffffafafafafafafafaf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0cccccccccccccccccccc0000cccc0000fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0aaaaaaaaaaaaaaaaffffffffffffffffeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaffffffffccccccccffffffff00000000ffffffffffffffffffffaaaaffffaaaa
  | 3, 2 => 0xffffffffffffccccffffffffffffccccfcfcfcfcccccccccfcfcfcfcccccccccfffffffffffffffffffffffff0f0f0f0050505050505050505050505050505050000f0f00000f0f00000f0f00000f0f0fefefefefefefefefefefefefefefefeffffccccffffccccffff0000ffff0000eeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaa
  | 3, 3 => 0xfffffffffffffffff0f00000f0f00000ffffffff00000000cccccccc00000000cccc8888cccc8888cccc8888cccc8888ffffffffffffffffcccc0000cccc0000eeeeeeeeeeeeeeee0000000000000000fffffcfcfffffcfcfffffcfcfffffcfcf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0fffff0f0ffff0000fffff0f0ffff0000
  | 3, 4 => 0xffff0000ffff0000000000000000fffffffff0f00000fffffffff0f00000fafafafafafafafa000000000000000000005555000055550000555500005555fcfcfcfc00000000fcfcfcfc00000000fffffafafffffafafffffafafffffafaffffffffffffffffffffccccffffccccfffffffffffffffffcfcfcfcfcfcfcfc
  | 3, 5 => 0xfffffffffffffffff0f0f0f000000000ffffffffffffffffffffffffffff0000ffffeeeeffffeeeeffffeeeeffffeeeec0c0c0c000000000c0c0c0c000000000f0f0f0f0000000000000000000000000fffffffffffffffffffff0f0fffff0f011111111111111111111111111111111fafafafafafafafaaaaaaaaaaaaaaaaa
  | 3, 6 => 0xfffff0f0fffff0f00000000000000000ffffffffcccccccc0000000000000000cccccccc000000000000000000000000ffffffffcccc0000ffffffffcccc0000c0c0c0c0c0c0c0c00000000000000000fffffffffcfcfcfcfffffffffcfcfcfcffffffffffff0000ffff0000ffff0000cccccccccccccccc8888888888888888
  | 3, 7 => 0xffffffffffffffffffffffffccccccccfffff0f0fffff0f0ffff0000ffff0000c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8fffffffffffff0f0fffffffffffff0f0fafaaaaafafaaaaafafaaaaafafaaaaafffff0f0fffff0f0f0f0f0f0f0f0f0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x300c040102801800040180802005
  | 6, 0, 0 => 0x5c06020088c00c00038084421060018001701880021f0030002e03010583c0060007406020705800c000b80c38010b0018000701808021b003000341901808020060005c06020086000c000b80c04010b00180003010042a14003000260301048220060000c04010604000c00078081c0d060018000b01808140900300010070180802006
  | 6, 0, 1 => 0x5c06310085800c171800c040106001c001d018085e0a0030002e2e010042c0060005c5a021605800c0001808140c15801800070180802150030002e0200828182a60005c1e021482800c000b80c04220b00180017018a004010b30004c17010042c2760002004011289c00c001305c06020b0918001701808021f00300010030109448006
  | 6, 0, 2 => 0x5c06022085880c000b80c043f1f001800171e808021600300026030100478006000ec06020082818c000b80c74010b001800170180872160030000e03010882a006000e00e030100400c000b80c04011b801800260b80c04011b30006a03010042c0060005c06020b02400c001300c04010b0d180003010cc140c0030000e030100464006
  | 6, 0, 3 => 0x5c06020093c00c000b808024e060018001701808024d0030009803010a4140060012c2e030085800c000980c04010b0018001701058482700305c060200858940070b80c04010b00092e000380c04010b0018001701808024823b000264601808020060005c04012289c00c172200c040102801c001721808520a0030002e42010042c006
  | 6, 0, 4 => 0x5cb80200858b6c00010042c271a0018001701808185a0030002e030116448006000982e03010043ec000b80c04012c001800170115c140c003000ac0200828180060000c0416120d000c002a80c04010b1518001729808a40a003000060200894a20060006806280100414c001305c0602008598000801808022500305c06020085800507
  | 6, 0, 5 => 0x5c06023103000c000400c6201128018001701808c2160030002e03011482c0060001c06020098000c000b80c04010b1298001a01808be0a0030002603010041a006000980e03010042ac000b83c04010b001800032f00802160030001003010041a0060005c04011b09c00c0601808025d06001c001a17008020a0030002e03010d848006
  | 6, 0, 6 => 0xb97006020087c00e0001808026c060018006b0180802250030002e02008584e006001a806020087c00c000b80c04013483180017018082c240030000668010043e0060005c06020091400c000b99c04013300180003010046c340030002602008284e0060005c06023282818c000b80c0401061918001701870520a003000c607018042a006
  | 6, 0, 7 => 0x5ce8021602800c00399a004010b00180003010042c340030002e03011c82c0060001c06020a89000c0001808020a061c5800173800c02160030009803010042c006001bcd0020085400c00258982e030085982e030e094220c003800dc03010042c0060005c04010f89c00c000b80c040a061b5800172180802160030002e030107c48006
  | 6, 0, 8 => 0xb8e0060200801800173c0080216003000100301004ee0060005cec030105800c17018a004010b001c0003010043e340030002e03011d4140060005c0602008d800c000b80c04012c801800260400c040112b0000e02008544e006
  | 7, 0, 0 => 0x5c5c0200828fc0070005c8c0301054480070005c0602008286c0070005c0401051f44e0070005c0602009202c007000982e0301028120c70005c0602009f0180070005c060200828f6007001e82e5c01004145b7001e804010509c68007001a80e0301004180070005c04013c8284e0070005c06022083078407001545c0200828185470005c061c008282a0070005c0602009740a007
  | 7, 0, 1 => 0x982e0343804140c7001e8065e01004140070005c063100828fc0070005c0602050910c0070005c8c02008544e0070005c040c1e0904e0070005d0a020082818007000982e0301005083c70001c060200830780070005c0602008290600700074060207034180070005d040301004140070000c040105204680070005c06024000414007000740602070282a0070005c0602051fc18007
  | 7, 0, 2 => 0x5c061c0503048007001e82e0f01004140070005c060205024fc00700098060200828fc3470005c06022082818507002342e03010042c0070005c04010509d0c0070000cd002008942a007000982e0301004148c70005c060105030008b70005cd6030100414007000982e8a01808020a7000982e03010e4140c70005c0602448042c007002202e0301104140c7000982e03010282a247
  | 7, 0, 3 => 0xc049300828680070000c040a47890680070005c06020518048007000002e03010042c0060005c06022f828fc0070005c060200a482a0070005c060200829220070000c04010524068007001540602008291e5470005c06310084418007000982e02008282a277001d8060205030680070005c0601050311c0070012c2e0300830780070005c0412088304e007001a80602008942a007
  | 7, 0, 4 => 0x5c060200858004070000c040105254680070005c0602009742a0070005c0602110282a0070005c0602008bc140070005c06024d831340070005c060205031320070000c040114828680070005c06020503130007000982e0301004149770000c04010a8f0680070005c060200858cc0070005c062801004141570005c060200a592a947000202e0301004780070015406021c82818547
  | 7, 0, 5 => 0x5c060200829400070000c04013c828680070005c06024f830780070005cce03010042c007001e82e0301184140070005c06024f004140070000c040105210680070005cb802008291e5b7001e82e0301148140070005c0602052744800700270aa0301004140c700008020a4789c6800700074040e050304e0070005c06021c828fc0070005c0401051804e0070000c040a120d118007
  | 7, 0, 6 => 0x5c0401128544e007001e82e0301004f80070005c060200a94189470005c060200a90780070028c2e0301004140070005c060205288480070005c06025082818007000982e0205030482770000c0401051f468007001a806021283048007000980e0301004140c70b9100602009741800800008020a138d118007001e82e03010041a0070005c5a02160282a0070005c06021285448007
  | 7, 0, 7 => 0x5c060200a5818ad70005c060200ab10c00700118060200854680070000c040c1e09068007002ac2e03010042c007001a80401128304e0070005c06280102818247000202e4601808020070005c060220828fc4070005d540301004140070005c06020082952007002a02e030129c140c70005c06020529848007000002e03010043e0060005c5c02008282a0070015406020083078547
  | 7, 0, 8 => 0x5c0602008282c00700008020c1e09c680070005c060259ac8180070005c060200975620070005c06020082960007001cc2e03010042c0070005c0631008282a0070005c5a02160295e0070005c0602008295c0070005c0401052984e0070005c1e02008291e0070005c06020086c780070005c06022e830480070005c060200ab0180070001c060200829480070005cde03010042a007
  | 7, 0, 9 => 0x1e82e0301005660070005c0602050242a007000980602008282a3470005c040a3f0904e00700098101701808020a70005c04012e8304e0070000c04120883068007000202e03010042c0070005c0422050304e0070001c060200828fc0070018c0e0300828180070005c060200ad8140070005c0602008316a0070005d680301004180070005cb80200830785b70000c0401050d10c007
  | 7, 0, 10 => 0x1e8060200829800070012c2e0300828fc007002fc2e03010042c0070005c0602008297cbd7000982e035e004140c70005c0602090042c0070001c06020084418007000000e03010042a0060005c5c020503048007000982e03010042c0c70000c380105030680070005c06025d83174007002e42e030100414007001e82e1901808020070005c060200ae0180070005c060200adc78007
  | 7, 0, 11 => 0x5c0653010042c00700320060200828180070005c063105030480070005c0602008298e0070005c0602050318c0070005c06021c8282a0070005c0602008298a0070005c060200b10780070005c060208831860070005c8c0301004360070005c060200829840070005c0602008351e0070000c04010518068007000742e03010a4140070005c1e02008292e0070005c06020082982007
  | 7, 0, 12 => 0x33c2e030100414007000202e03010044a0070005c060200b38180070005c6201050304e00700098060205030483470005c060200b34780070005d980200828180070005c06020503196007000982e03010042c007001e82e4301004140070005c0602008283e00700098f41701808023c70005c060200b2814007000982e030100414a470005c1e0200830780070005c060200b2418007
  | 7, 0, 13 => 0x1e82e4601004420070005c060105031aa0070005c060249804140070005c0602008352e007003502e0301004140c70005c0602208282a4073d05c0602008294a0080005c040a048304e007000980401050304e3470005c0602420f0480070005c060269828fc0070005c8c0211084180070005c060200b482a0070005c06021f8042c00700344040105031a00070000c04011285468007
  | 7, 0, 14 => 0x5c06026e0041400700154060200828fc547001e82e0301005580070000c04016d8546800700068060200838140070000c500200828183470005c040110831b40070005c060200835b20070005c060200acd1e0070005c0602008a4140070005c060200829b0007000982e030100414b770005c060200829ae007001b8f40301004140070000c040105298680070005c06026b04418007
  | 7, 0, 15 => 0x1c0602008282a007003782e03010052c0c7001e82e03010052c9470000c040a3f09068007001e82e7001804140070005c06020082908007001e8980301004140070000c04012e830680070005c06dd00828180070000c042205030680070005c060205091180070012c4c7a0b80c020a70005c06023e8f0480070005c0401420f04e0070005d140301028480070005c3203010051e007
  | 7, 1, 0 => 0x5c0602008587c0070005c06021c829220070005c04010509d18007000982ee501804140c70000c040105031c80070007406024983814007001ccf4680100414007001e8060200828680070005c0439050304e0070005c0602009e4140070005c060205031c60070005c040a0a8904e0070005dc403010042a0070005c060200b84180070005c060200855c00070000c04010537c68007
  | 7, 1, 1 => 0x5c060200831d4947000b8040105030680070012c2e03008282a007000982e03010051e3c700098f41701808021670005c06027483048007000982e0f01004140c70005c06020525c480070005c060200abc780070005c060200829d00070005cb80200828fc5b70005c06020539c480070005c060200828fa007000b4042c050306800700008020a3f09c680070005c060200829cc007
  | 7, 1, 2 => 0x5dc40200831d80070005c060200a44780070005c0602008290c0070000c620105030680070001c060205030480070005c061c0504418007001bcd00200828180070005c0602053ac480070005c0441050304e4070005c060200ac4780070005c060200858480070005c04010525c4e0070005c06022082962407001542e03010042c0070005c060204830009470005c06020085842007
  | 7, 1, 3 => 0x5c060200acde20070012c4c1701804148f7001e82e760180814007000982e0301028fa247000982e03010041a0c70001c0401050304e0070000c040a04830680070005c060200bc0180070005c060200829de007000640e0301004180073d05c062801004140080005c1e0200828fc0070005c0602053b848007001e8060200bb4140070005c8c02008851e0070005c06024b02418947
  | 7, 1, 4 => 0x1540602008282a54700154065e01004140c70005c06027b828180070005c0602008586c0070005c060200829ec0c70000c040105031ea5470000c0401420f0680070005c060200829e80070012c2e030503048007001e82e7801004140070005c060200a591e9470005c0602148b0140070005c060200bcc780070005ce003008291e0070005c060200829e4007001a80602009e44a007
  | 7, 1, 5 => 0x5c060200834fc0070005c0668010042c007001e82e0301005c20070005c0602008293a0070005c042c05031f600700228060200828680070000c043905030680070005c060200829f40070000c040a0a890680070012c2e01050304e007000982e030100414af7000742e030117418007000202e0301028480070005c060200be42c0070005c06021c829f0007001ccd002008291e007
  | 7, 1, 6 => 0x41006020083206007000982e1901808020c70005c04010503204007000982e0301005660c7000982e030100414b170005c060200832020070005c06020082a000070005c060209031fe007001a82e03010042c0070005cb802008282a5b700008020a0a89c68007000982e030100414fe7000202e02008284e0070005c06020b030480070005c060211029fa0070005c060200829f8007
  | 7, 1, 7 => 0x5c0602090454c0070000c044105030684070005e1203010042c0070005c060105030010870005c060205290480070005ce0030083078007000982e030100414917001180e020088418007000001003010044a0060005c0602008320e0070005c060283044180070000c04010525c680070012c4c1701804183c7004142e0300828180070005c04010b0304e0070005c8c03010882a007
  | 7, 1, 8 => 0x5cec03010291e0070005c060200974180070005c0602052c8180070005c06021102818007004382f0d01004140c70005c060200855b4007001ccd0020083078007000682e0301004780070005c060200b6c2a0070005e180301028180070005c070b0082818007000004c1701808021660005c060200858780070015406020503048547001e82e03010f0480070005c070a0082818007
  | 7, 1, 9 => 0x5cb80205030485b700008140c1209c680070005c06020082a200070005c320301004fc0070005c06020082a1e007001e82e0301048220070005c1e02008282a0070005c060200accfc0070015406020082922547001540401050304e5470005c0602008597c007001e82e02008f04e007001a8060200894c00070005c0602050252a0070005c0631009e4140070005c0401052904e007
  | 7, 1, 10 => 0x74f40301038140070005c8c03010042c0070012c0601050306800700074100301004140070005c06028a8281800700099461701808020a70005c060200b1c780070005c07140082818007001e82e030e004140070005c0602052dc480070005c04010506c4e0070005c060200a04780070005c060289828180070005c1e0200834180070005c060200828191270007406028882818007
  | 7, 1, 11 => 0x5c060200a40780070b80c042c1284418008000200602008284a0070005c0602008342a0070000c040105030280070005cec0301030780070002006020082868007004682e030100414007000982e0301004fc3c70005c060200c64140070005e30020082818007000982e4601004420c70000c040e050322e007000982e0301004151670005c060200858005b70005c0401052dc4e007
  | 7, 1, 12 => 0x4702e030102848007001a8f403010044a0070005c0602008a4780070005c060200c6c1400700098e66801004140c70005c0602050241800700098341701808020a70000c04010b030680070005c060249804780070005c0602478f0480070005c8c020088548007000982e03010041416700098f4170180814247001e82e0301058480070005c1e020503048007000982e7001804140c7
  | 7, 1, 13 => 0x5c0602009e4780070005c0602008306c0070000c040105290680070005c060205032400070047c060200828180070004c060200828220070005c0602090451e0070005c060205478480070005c060200a10780070005c060200856060070005c0401478f04e0070005c8c0200884fc00700098f4170100414277001e82e02008584e0070005c060200a54780070047406020082818007
  | 7, 1, 14 => 0x1e82e0301004ba007001e82e0301088140070005c06021c828180070005c060200a58fc947001b8060200894180070005c0602448a4140070005e480205032460070005ce00300828fc0070005e440301004140070005c06870082818007000742e03010042c007000982e030100414817001e80602008f0680070012c4c1701804147e70005c06029080414007001e82e0314008020a7
  | 7, 1, 15 => 0x682e03010043e0070005ce80301004140070005c06020082a500070005c060200858680070005c0631008942a0070005c3203010042a007001ccd00200828fc0070005c06021cbc0180070005e4e0301004140070005c060200acc2a0070005c0602008584e0070005c06020082a4c0070005c060206830480070005c061c008291e0070005c060200c94180070005c0602009f478007
  | 7, 2, 0 => 0xc0401052dc68007000982e7601808140c70005c8c03010052a0070005c060200829ce0070005c060200858220070005c040a3e8904e007002fc2e0301004152d70000c040105032592b700170040105030685b70005c0401068304e0070005c060200ca818007001e82e2d010b014007001a8063100894180070005c0602008584a007000740602070291e0070005c0401054a44e007
  | 7, 2, 1 => 0x5c0401052bc4e0070005c060200858012d7000982e03010042a3c7000982e030124c020a70007662030102818007000982e03010291e2470005c060208830013070005c060297844180070005c0602008f10c0070005c06021482800407001180e03010042a007001e82e2e010041400700068aa030100414007000982e0301004149070005c0602052bc480070005c06020082a5c007
  | 7, 2, 2 => 0x5c073400828180070001c06020082818007000740602070292e0070005c32030103048007000982e02008291e2770005c061c00830780070005c320301004640070005c06025983048007001a80602008951e0070005c0602052c448007001e82e031880414007000982e0301004149570005c060200ccc180070005c060200cc814007000982e0301004520a70005c0602008a42c007
  | 7, 2, 3 => 0x5c062801004148f70005c06020082a6e0070005c060200829dc007001e82e03010281200700098f40301004143470005cec0301028fc007001e8060200858680070005cb803010042c007000982e0301004f20a70005c060205244480070005c0602009e42c0070005c060200bd078007004d8060200828180070003c040105030680070005cec030102a6a007000982e030100414847
  | 7, 2, 4 => 0x4f02e03010042c0070005c06029d828180070005c060200ce8180070005c073900828180070000c0401054e0680070005c0602208042c0070005c0602009751e0070005c0602110291e007000982e0301004147d70005c8c02008842a007002ac2e03010a414007000002e0301058480060000c0401478f06800700074060207030780070005c0401052c44e0070005c06020098078007
  | 7, 2, 5 => 0x982e460180802157000982e0301030782470005ce003008282a007001e82e03010046c0070005c060105030014170005c06020082a80007001e86a0301004140070005c0602050267e007000002e02008584e0060012c4c1701804141570005c06020082a7c0070000c04011e0d1180072600c040105094180080005c0602008327a0070005c060200858004770005c0401052444e007
  | 7, 2, 6 => 0xc040a3e89068007000982e020083078277001a8340301004140070000c04010683068007001e80602a380414007005180602050328a007001ccd002008282a00700068066801004140070005c060205280480070005e880200828180070005c06020529418407001e82e03010e4140070000c04010550c680070005c5a02160291e0070000c04016d832840070005c060200a582a947
  | 7, 2, 7 => 0x5c06024f828180070005c060200d30140070005c062801004183c70005c0602a5828180070005c06bc0082818007001e82e0301006540070005c8c0301004c00070005e940216028180070005c060200832920070005c060200a9878007000982e0301048220c70005c074800828180070005c06020085800547000982e0301004148670005c0602008590c0070005c5c02008291e007
  | 7, 2, 8 => 0x5c060200832a00070012c4c1701828182470005c0602008b02c0070000c0401052bc68007001e82e0301104144070005e9e0301004140070005c06023f0f0480070005c06020082a9c0070000c040a3f83068007000982e030e004140c70005c0631008291e0070005c060211030780070005c060200828a20070005c06020082a9a0070005c8c0210830480070005c06022097418407
  | 7, 2, 9 => 0x1ccd0020503048007000682e0301028480070005c5a0216030780070005c04013f0f04e0070001c060211028180070005c060205058480070d05cb80301004140080005c0602050251e007000980602008291e3470005c06020082aa4007000983a0301038140c70005c060200c3c78007000982e0301004146070005c060200832a20070005c06024b030489470005ce0030503048007
  | 7, 2, 10 => 0x5c0401050584e0070006406020083068007001e82e02050904e00700098060200828688c70000c040159830680070005c06020082aac0070000c0401052c4680070005c04014b0304e947001e80e0301004140070005c060209044360070005c06020082aaa0070005c060209044fc0070005cc60300828180070005c06020082aa80070012c4c1700828182770005c060205032a6407
  | 7, 2, 11 => 0x982e03010044a1570005c060200a582c0070005c060200d7c780070000c040105244680070000c040112832bc007005742e0301006b80c70000c055b05032b40070005c061c00828fc0070005c060105032b2007000682e02008284e00700074060205032b000700064060200894180070005c5c0200830780070005cec03010282a0070005c06020082aae0070b80c04250883000408
  | 7, 2, 12 => 0x5c1e0205044180070005c040105032c85b70005c06020082ac60070012cf41701804140070009a0a1701804140c700074060207028fc0070005c06310083078007004682e0301004780070005c06020082ac400700098d403010044a0c700000060200858680060005c060205204480070005c06021c8291e0070b80cd002009741800800584060200828180070005c060205032c0007
  | 7, 2, 13 => 0x5c06020082988007000982e0301004ba0c70005c0602008287c0073d05c060200828005082605c06020504418008000982e0301088140c70005c040105032cc007000002e03010046c0060005c06026b0042a0070005c0602048307800700098060200830783470005c060200894c00070005c06022e830004070005c0401052044e007000982e030100414a670005c0602b282818007
  | 7, 2, 14 => 0x5c060211029480070005c060200854ee0070005c0602008299a007000982e2d010b0140c7000982e0200828fc2770005c06024982848007001a8060200894fc0070005c060200858009470005c06020082ad40070005c0602b4844180070005c060205240480070005c0602b4028180070000c0401050d2ce0070005c0602208291e407002342e530100414007000982e0301028fc247
  | 7, 2, 15 => 0x5c0602008297d2d70000c04013f0f0680070005c060200832dd6d70005c062801004147e70005c06020082ad80070001c0602008291e0070005c060205254480070005c0602008f118007001a8060200830ee0070005d14030100478007004702e0301004140070005c06021482848007005ac2e0301004140070005c06021c8307800700118040110830680070005c06020a8f048007
  | 7, 3, 0 => 0x5c060200974fc007001e82e0301006a20070005c04010a8f04e0070005c060211028fc0070005c0602008382c0070005c060205032e5717001e8aa0301004145470012c4c0300828183470005c060200832e00070005c06020082a3c007000741e0207028180070005c060205210480070005c06020082ade0070005c0493008284e0070005c040a478904e007000982e2e01004140c7
  | 7, 3, 1 => 0x5c06020082aec0070005c06020082a52007001a0040105032ea0070005c0401052544e0070000c04010505868007001e8060205090680070005c0602090442a0070005c060230828180070005c06023c828480070000c04014b030689470005c8c0301024180070005c0401148284e007001c0060105030680070005c06020082ae80070005c060229028180070005ee6030102818007
  | 7, 3, 2 => 0x5c5a0216028fc0070012c2e03008291e0070005c06020082af40070005c0602bc828180070005c5a03010042c0070005c04010a89dc00070005c060200a5c780070005c0e03010042a0070b80c38010509418008000982e0318804140c70005c060200834180070005c0401052104e0070006806020082868007005e2ee0301004140c70049c0e030100414007
  | 8, 0, 0 => 0x982e0301004147e0040002e0301006f80a060020001701808020abd830010000b80c048905030480080005c060209004220c0040002e0301004520a060020001701808020a060025b0000b80c040105031b4008001a82e0301004148f0040002e0301005b60a060020007a0b80c040105000b70000b80c040105054004080005c060249804140c0040002e0301004140c960020007a0b918060200828010000b80cd002008291e008
  | 8, 0, 1 => 0x74060200838140c0040002e0301005f20c1e0020001701808020abf830010000b80c0401051f4180080000c04010503068004a40002e02008281827bf0020007a01808020a060d0010000b8091201050304e008000004c1701808020a47b8002e0301004148f1e0020001701808027905030010000b80c0401be828180080005c060200bb4140c004000f41701808020a0b0020001701808020a06508010000b80c04010521018008
  | 8, 0, 2 => 0x98aa1701808020a0640002e0301004140cc0002000000b80c04010524400e003985c0602008282a008000982e030100414210640002e0334008020c1e0020001701808140c12000810000b80c0401065b8780080005c0602b4804140c004002ba1701808020a060020001701808020a06590010000005c32030100418007004f02e0301004140c0040002e0301004140c7f802000000b80c04015983000e000b80c04010557018008
  | 8, 0, 3 => 0x5c8c0301004148f004000f41701808020a1a0020002d01808020a060d0010000b80c042c05044180080005c06020082818860040002e03010052c0a4a8020001701004140c13800810000b80c040105030018180005c0602008281a0c004000f41701808020a13802000260b80c04010503049000000002e03010042c006001a82e0301004183c0040002e0301004140c8b8020001d3d05c0602008280100001808020e0503068008
  | 8, 0, 4 => 0x5c060200af8183c004000aa1701808020a3f0020001701808020a109f8010000b80c04010503206008002a02e0301004140c0040002e0301007080a060020001701808020ac1830010000b80c0401050328a008001e82e030100414110040028c1701808140c12002000170180824010505401000000982e0301004183c7001e82e030100414250040002e0301004148f0016e000178480c0401060f0010000b80c0401c102818008
  | 8, 0, 5 => 0x5c060200e14140c0040002e2d01004580a060020000301224020a060d0010000b80c04015982818008000982e03010041415004000001723008022106001c00260b80c04017c828190003d05c0602008a4140080005c0602008294a0c0040004c17bb80c0401050320006a0b918060200830010003d05c060200828012d8001cc2e030102818240040002e0301004147e12002000177100c0401060f0010000b80c04011102818008
  | 8, 0, 6 => 0x5c060220804ba0c0040002e4601808020c1e002000000b9c006010503000e000b80c04930083814008001e82e5c01808020a0040004c17019a004010503200000258982e030082818e00870982e0301004140c80005c060200828195e0040002f8801808020a0600200017018c4020a12830010000005c0602009f8780070005c060200e1c140c0040030c1701808020a06002000730b808020a0609c010000b86406020082818008
  | 8, 0, 7 => 0x1180e0301004140c004002787a0b80c0401050020001701808020a4789c010000b80c0401c502818008001e82e0301104020a004000007334008020a06001c01890b80c04010503001000000682e030100414007000002e03010041416003800007a0b80c040a12001c001d0b80c04010523c01000131a82e0301004140c80005c06020083078002dc0002e0301048140c12002001780b80c040105030010000005c060200a5818947
  | 8, 0, 8 => 0x5c060200828228f0040004c1701808140c120020001701808020a063ec010000b80c040105032a60080005c0602008284a8f004000060200828183400102000260b80c040105030790001305c060200a9c140c80005c0602c6004140c0040004c178480c0401050320001701808020a478d0010000e85c0602070281800800000f4170100414270038002e0209004140c138020018b1305c060200828190001305c070d01004140c8
  | 8, 0, 9 => 0x5c06020083078ec0040002e0301004be0a06002000260b808020a0609c010000b80c04010563418008000742e03010041497004000f41701808020a001520006a0b80c0401051f8010003d05c0602008290c008000982e030100414be0640003a171680c040a060020001701808020a060015b0000b80c040105024180080005c060200828688c0040002e0334008020a3f002000000b80c04010520400e0001808020a060d1a0008
  | 8, 0, 10 => 0x5c06021c804140c004000f41701808022c050020001701808020a06638010000b80c0401060f04e0080005c06020082818005ec0002e0301004141512002000001305c060200828fce000b80c0401051f8780080005c062801004140c004000aa1701808020a0a8020001701808020a10854010003505c06020089418008000742e0301004183c0040002e0301004140c7a8020001723008020a10830010000b80c049b0503048008
  | 8, 0, 11 => 0x2e030124c020a003800001701808148f12001c0017018080225060f0010003980c04010503068008000982e0301004140c2dc0002e5c01808020a478020001701808020c1e0d0010000b80c040105032ea0080005c060200a58140c4a40004c172300c0401050320001701808140c12268010000005c060200829200070005f220301004140c0040002e0301004159006002000170180b1e0105030010000005cec030102818007
  | 8, 0, 12 => 0x2e0301004f20a003800060209004140c1a0020001701808142106090010003d05c060200a58140080005c060220804140c204000001701808020a42001c01950b80c040105030010000005c04010523c4e0070005c8c030100414a40040002e0301004140cca0020001701004140c13e4c010000005c0602008a4140070005c0602c9004140c0040002e0301104020a4780200017018080211060f0010000005c06020085478007
  | 8, 0, 13 => 0x5c8c0301004220c00400000172300c04010a801c00000b80c040c1e09000e00130742e0301004140c80005c06021c82818002a40002e020082818241380200017019a0040105054010000b97006020083078008001542e020082818270040002e0301004148f0015200017018080284060f0010000005c060200828fa0070005c060200828fc002dc0002e4601808020a3f002000003d00c0401050d000e002a85c06020503048008
  | 8, 0, 14 => 0x5c060200c44140c0040004c1701808020a060d2000170180814110600081000cb85c06020082818008002702e0301004140c0040002e0301004580a47802000170180b2c0105030010004685c060200828180080005c060220804183c0040004c1701808020a0609e0001701808020a0630c010003505c0602008282a0080009806020082818340040002e0301004140c750020001701808020a065f8010000ba2806020082818008
  | 8, 0, 15 => 0x742e0301004147e0040002f2401808140c120020001701808039905030010000b80c04f905030480080000c040105030680095c0002e0301258140906002000260b80c04010504419000000982e0301004141570005c0602008282a3c0040002f9801808020a06002000000b80c04120883000e001305c0602008284a0c8000002e03010041486003801bc1701808020a06002000000b808020c1e09c00e003d05c06020082800948
  | 8, 1, 0 => 0x602008291e34003800d41701808140c1200202e03340088201050300120000074060207028180070005c0602008281800cdc0002e0301358020a060020001701005f20a0609c010000b80c04014b0291e0080005c060200828fc270040002e0334008140c1200200017cd00c040105030010003d05c060200838140080005c06020083078002a40002e03010281824005c6000171a80c040105030010000005c061c0082818007
  | 8, 1, 1 => 0x5c06022082818002040002e0301004159d06002000260b970060200828190000b80c040a0609246008001a82e020082818270040002e030100414110d8020000001808020a1a23000e000b80c040105670180080005c060200828227e0040002e0301004580c1e0020001701808020c1e40c010000b80c040105094fc008001e82e2d01808020a0040002e0301005a60a060020001701808020a3f0d0010000b80c05470082818008
  | 8, 1, 2 => 0x982e0301004155c0640004c17018088201050320001701808022508830010000005c0602008942a007001540602008281834004001561701808020a0600200003010041421060d0010000b80c040105054005b8000004c1701808140c1238002e4601808020a0a802001460b80c040105030010000b80c040a060f0480080005c0602008281800b6c0002e0301004140c3b80202e0301004142506000b72000bc2406020503048008
  | 8, 1, 3 => 0x2e0314008020a063800f4170180912010500200017018080296060f0010000b80c05a000828180080005c060200e7c140c0040002e03010481411060020001d0b83c040105030010000b80c04010523c00948000004c1701004140c13b8002e0200828183c13802000170180814be0609001000ae8982e0301004140c800000d403010044a0c0038002f0901004140c138020000301004140c120d0010000b80c04010567818008
  | 8, 1, 4 => 0x5c06020503048002dc0002fa101808020a06002000172300c040a06090010000b80c044100828fc0080005c060200838148f004000001701808147e12001c00260b80c040105030a90000bc240602008297c008000002e0301004ba0c003800001701808440a06001c00172e00c0401051f801000469e82e0301004140080005c0401050304ee00040002e02008297c0c138020000001808020c1e0d000e000b81c06020082818008
  | 8, 1, 5 => 0x1e82e0301004183c0040002e030168c020a060020001701808020a0a89c010000bcc406020082818008001e82e030100414002040002e4601004140c138020001d0b80c040106830010001305c0602008b0140c80000c04017c82818340040002e2d01808020a47802000a81305c060200828190000e85c0602008282a0080005f440301004140c004000001716808580a06001c00000b808020a3f09c00e005f85c06020082818008
  | 8, 1, 6 => 0x2e0318804140c003800d403010041425060020001701808020a08854010000bd2806020082818008001a806020082818340040002e0301004140c006960000334008020a12830010000b80c0401050942a0080005c060200828fc002a4000066801004140c1a0020001701808020a0a8d0010000b80c040105033480080005c8c03010052c0c0040002e0301004183c00252000000b8b804010503000e002a85cb80301004140c8
  | 8, 1, 7 => 0x5c060200828ba0c0040034c1701808020a060020001d0b80c040a06090010000005c06020502418007000004c0301004140c1a3800060200828183c1a002000ab3d05c060200828010000b80c040116028fc0080005c060200828180095c000aa0301004140c001520010901808020a060d0010000b80c04014d82818008000982e03010052c0a064002f0260b80c0401050320001701808020e060f0010000b80c04010524818008
  | 8, 1, 8 => 0x5c06020503048340040002e0301048020a530020001d0b808020a0609c010000005c060200a10780070000c0401052f818340040002e0301004147d120020001701808020a0626801000399e82e0301004140080005c06020082819930040002e03010060c0a06002001040b80c0401050300100001808020a060d2b4008001542e0301004140c2a40002e0301028182413802000171680c0401060f0010000b808020a0609c01a78
  | 8, 1, 9 => 0xc055b0082818340040004c7a0b80c0401050320007a0b80c04010b030010000b80c04010523c004080005c06022080414150040002e030100415a8060020001701004140c138d0010000b80c04014b028fc008000002e8a01808020a003800001701808720a06001c001701808141106090010000005c060205054480070005c06025d804140c0040002e5c01004140c0016e000172e00c040105054010000b80c040a1283048008
  | 8, 1, 10 => 0x982e03010041c0a0640002e0301004140cd48020007a0b80ca60200828010000b80c040105031740080005c060244804183c00400006020082818340016e000173780c040105030010002300c04010503068008002fcf41701808020a0040002e0200828220c13802000000b808020a0a89c00e003d05c06020900414008000982e0301004140c4a40002e02008284a0c138020000001808020a3f0d000e000b80c040a065c848008
  | 8, 1, 11 => 0x5c060200829083c004000e61701808020a47802000172e008020a0609c010000b80c040105032b00080b80c0401160284a0c0048002faa01808020a060020001701808820a06090010001305c5a0301004140c80005c060200828fc004a40002e0301028fa0c12002000d101808020a060d0010000b9700602050304800800098f41701808020a0040002e03010041415001520001701978040105030010000005c06022082818407
  | 8, 1, 12 => 0x5c060200828196e0040021c1701808020a060020000301004140c138d0010000b80c040105030017180005e480301004140c0040003a0301004140c1a0020001701808020e051f8010000b80c040108830009480005c04410082818270040002f7701808020a060020001701808020a06003570000005c040a060904e0070005c0602008b014150040002e0301104020a588020001701808020c1e000810000001c06020082818007
  | 8, 1, 13 => 0x5c0401050304e002a40002e030100414d206002000000405c06020082800e000b80c040a060928a0080005c060200a5814150040000602008284a0c1a002000880b80c040105030010001305c060244804140c80005c0602008307800b6c0035c1701808020a06002000171680c0401051f8010000beb4060200828180080005c060209004148f004000004b0b80c020a06001c001701808020ad6030010000b80c040a0609000548
  | 8, 1, 14 => 0xc04010503258340040004c1701808020a478020007a2a85c060200828010000005c06020085818007001e82e030100414210040002e03010054e0a060020001701808020a066c0010003985c060200830780080005c060200829220c0040002e03010b0140c120020018b0b80c040105030010000b80c040105244005480005c060200ebc140c0040002e0301004140c0014200003010041411060d0010000000c04010505468007
  | 8, 1, 15 => 0x5c0602008282a004a4000005501808020a06151c00003d05c0602008f000e000b80c041200830780080000c0401050306942004000aa1717008020a060020001701808020a06002610000b80c052f00828180080005dc40301004140c0040004c1701808020a061020001701808020a06380010000bec4060200828180080005c060200828195a004000f41701808020a120020006a0b80c040105180010000180802db0503068008
  | 8, 2, 0 => 0x5c060200828fc002040004c1701808020c1e002000000b970040105030b6e000b80c0401070282a008000000401050304e340038002e0301004140c600020001701808020a060036b0000b8080296050304e0080000c0441008281834004003681701808020a06002000170180ab60105030010000000c040a06090680070005c0602008281800d9c0002e0301258140c120020005c01808020a060d001000d905c06020082818008
  | 8, 2, 1 => 0x1542e0301004148f0040002e03016e0020a060020001701808140c12001290000b80c0401050851e0080005da20301004140c0040000602008281834001520001701808020a0b030010003d05c060205030480080005cec0301004140c004000f417019a00401050020001701808020a060036f000131cc2e0301004140c80005c5a030100414150040002e0301004140c006da000000b80c0401052dc00e003d05c060200be414008
  | 8, 2, 2 => 0x1e82e0301004143c004000dc1701808020a060020000301004580a060d0010001305c060209004140c80012c4c1701804140c004000001707808020a06001c007a0bc24060200828010000b80c04010503001a780005c0401050304e004a4002081701808020c1e00200003010041583060d0010003d05c0401050304e0080005c0602008291e240040003a1701808141106002000170180802790509401000351e82e030100414008
  | 8, 2, 3 => 0x5c060200884183c004000e61734008020a06002000171680c040a06090010000b808020e050304e008001e82e030100414be004000981701808020a0600200017018097601060f001000dd05c06020082818008001cc2e0301004147e0040002e03016e4020a06002000171680c0401052bc010000b80c04014b03000948000002e03010051e3c00380000263d05c060200829c0017018081c0a0609001000001e82e03010042c007
  | 8, 2, 4 => 0xb80c04010509418002048002e0301004140cb9002000000b80c040a3e89000e000005c060200834180070005c060200829200c0040002e0301004183c5d002001bd0b80c040105030010000b80c041200828fc0080005c8c0301088140c0040003a1701808820a060020001701808020c1e0900100001808029605030680080005c5a020082818270040002fbc01808020a060020001701808020add830010002a85c06020083078008
  | 9, 0, 0 => 0xb80c041200828180083985c060200828180080b80c040105030004080b80c048900828180080b8b4060200828180080b80c040107028180080b80c040105030009483d05c060200828180080000c040105030680070b80c04014b028180080b80c040116028180080b80c040105030005480005c0401050304e0070b80c044100828180080005c060205030480070b97006020082818008
  | 9, 0, 1 => 0xb918060200828180080005c060200828fc0070b80c0401052f818008000982e0301004140c70b80c040105030780080bc24060200828180083505c060200828180080b80cd00200828180080b80c04017c828180080005c060200830780070b80c040105030480082a85c060200828180080b80c040105084180080005c0602008291e0071305c06020082818008001e82e030100414007
  | 9, 0, 2 => 0xb80c040105044180080005c0602008282a0070b80c040105094180080b80c040105030680080b80c0401050304e0080e85c060200828180080b80c040105030005b8
  | 10, 0, 0 => 0x5c06020082818007
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0x3f00fc000000000000000000000000000000000000000000380001c0000000000000000000000000000007e01f800000000000000fff00000000000fffffffc00000000000007fff8007fffc001ffc3f00003fe03f003c03fc01fe0fc1dfffffffffe000000000000000000
  | 0, 1 => 0xff007f800007e000000007e00780000000000000000003c0000fc03f38001c00e019c71c701ce5c7199c439cc1cd0da3fff0000e00fffffff000000000000007e0783e01f807e707c3839c737f00003fe0000000038001c00e019fffc0000e1ffffffe01c000c0181
  | 0, 2 => 0xfff0000000fffffff00000000000000700003801f807e00700030060400380001c00e0038003800180303fffffffffff81fe07ffffffffffffff0000000fffffff000000000007e07e07ffe7ff87fe7ffc3ff9ff3c000003c00000000038001c00e019ffff81e0f9f81fe07c1f0e0e71cd
  | 0, 3 => 0x3f00fc000000000007e00007fc00000000000000000003ffc003fe03ffffffffc01fe0fc1c0000000001fffe001ffffff07ff000000000000000000000000000007ff80007007ffffff8e0007003008003f03c1f00fc03f383e1c1ce39bfffffffffff81fe07fffffffffff
  | 0, 4 => 0xfff000fffffffffff00000003fff80000000007fffffffffffffffffc00000000000fc03f00000000000007fffe00fe07fe1fe01ff00f81f1000e00007003800e000e000600c0800000780000000007f803fc1c030003f000000000000383e1c1c00000000000001fffe1f9ffff0007ff0
  | 0, 5 => 0xfc00000000fc00f00000000000000007ff80000000000000000000003f03ffffe03f003c03ffffffffc1c00000000000000001fe00ff0000003f000ff8003ff0ffff007f83f070007ff80007ffffff80000001fffff000003803f003c0070003801805fffffffffe000000000000000000
  | 0, 6 => 0xfc0007003f00fc00e000600c0fff8ffffc7fe07f81ff8fffcff9fb8e000000038e3338800000000000001ffffffe0000001ffffffffffffc0fff007ffc00f0000ff807c0f8800700003801c00700070003006040000000003fffc3f3fffe000ffe0001f81e0f80000001c000e00700c
  | 0, 7 => 0xfc0e00fff0fff0ffcffe07fe3fc780000000000000000000000000000003ffc00000000003fffffff0001ffe07e1f07f81fe063e0f1f18e32000ffffffffffffff0000000000000000000007fff8007fffc001ffc3ffc003fe03f003c03fc01fe0fc1c001c0000e007e01f801c000c0181
  | 0, 8 => 0xe0000700000000000000000000007fff83e01f807e7fffffffc73400380001c00fc03f003800180302001fffe0f80000001ffffffff00c000e3800000000000ffe67fe80000007ff803800000007ffffffe0003fffffffffff003c03fc01fe0fc1df80001ff00000000000000000000
  | 0, 9 => 0xe38007003f00fc00e000600c0ffffe007c1fe07f81f07c383838c800380001c0000000000000000001ffe001ff01ffffffe000000000000000000000ffffffffffffffffffffffffffff8000000000000000000003ffc01c0000000000000000001fffffffffe07e01f801c000c0181
  | 0, 10 => 0x3f000007f03ff0ffff007f800f88000007fff800000000000001ffffffffffffffffffffc00000000001ffe0000000000000000000000000000e38000000000001ce60e680007e000007007e007807f803fc030080007fffe3c0000003fc7ffe7fcfdffe001ff00000000000000000000
  | 0, 11 => 0xfc0000ff80fc00f00000000000007ff80000000000000000000000000003f03c1f000000038001c00e019fffffffffe0000001fffffff8000000fff00000000000000000000007e07e007fe7ff87fe0ffc07f83f0c003f0001f00fc03f003e001c0382001ffe00e007e01f801c000c0181
  | 0, 12 => 0xfff007003f00fcfffffffc0c0800700000000000000070003000000ffffc01fff003c03fc01fe0fc1c001f81e0f9f81fe063e0f1f18e320000000000ffff0fcffff8003ff801f81ff8018007801f003f807c0f3f00003fe03f003c0070003801805c71c0000e1c7199c401c000c0181
  | 0, 13 => 0xfff000003f00fcfffffffc0007ff80078007fffffff0003801c033f00003fe000ffc3fc03fe01f03e200007e1f0607e01f83e0f1f18e32000e00007003800e000e000600c0ffffe0783e7fffffff07c3839c737ffc0fc3e0c0fc03f383e1c1ce39a0000000000000000000000000000
  | 0, 14 => 0xfffffffffffc0ff03ffffffffffffe00007fc07e007807f803fc1f83bf000003803f003c0070003801805f81c701c01f801e0039cc1cd0c02ffffff0000ffffffffffffffc000000000000000000007f803fc00003ffc00000000000003ffffffffffe0000000001fffe001ffff0007ff0
  | 0, 15 => 0xff800000000ff007f83f07700000070070006000e000700300b8ffffc39ff8fff3fc73fe39f1be6001f8000e007e01f9c1f0e0e0181000fff007003800e000e000600c0ffff1c07397ffffff8e730734368f8e38e039cb8ff33f8739839a1b46001ffe0000000000039cc1cd0000
  | 1, 0 => 0xffff0fcfffff073ffe8000e3f8c68000000718cf8cbc970003ffc00000000003fffffff0001fffc7e1fe7ff1ffc63fcf1fd8fb3e38fff0e7fe38cce21cff8e7c6f9ffc71c07397fc67f10e730734368c000703c03001c00738061c04e099f81c0000e1ff01fc001c000c0181
  | 1, 1 => 0x1c71c7f18d1c7331de319f19792e7fffffffff80007ff8000003e003ffffffc39cbffffffffffffff1b46001c701ce4000000039cc1cd0da3000000000000000000000000000071c71c073971c66710e730734368ffe38e3ffcbfe33f8bff99ffaff5e07fffe00ffffffffffffffffffff
  | 1, 2 => 0xe380000e00e38cce21c000e006017fffffffff81f807e707c3839c7378e38e039c80e0038003800180302001f81e0f8000000000000000000ff8e380e72ff8cfe21ce60e686d18007e0000001f807e707c38380003fff8e039cb8e33388739839a1b47c71ffe1ce5c7199c439cc1cd0da3
  | 1, 3 => 0xfff000ff80fc0ff03ff007f83f077e070007387ff87fe0e700730360c0ffffc01fc0ffc3fc03fe01f03e2001fffffffffffffffffffffffff03fffff07f03ff0ffe0fff07f8fe8007e0003e01f807e007c003807040ffffc01ffffffffc7ffe3ff1fe7fffffe00fe07fe1fe01ff00f81f1
  | 1, 4 => 0xfc00f00ff007f83f07700700073871c06700e700730360ffffffffffc00000038001c00e018001c7000e007001c039cc1cd0181e38e380e72fffffff1ce60e686d1f1c7ff873971c66710e7fc73e368ff00003c003f003c03fc01fe0e018001f8000f807e01f801f000e01c1
  | 1, 5 => 0xe00e380e00e000c001ce60e686010038e3f8c6803980ef18cf8cbc970003fffc1f0000000000000000000001f8fe3fa07e01f9c7f3e3ef3ddfffe38fff2fffffffffe67febfd7f00000070070006000e000700300800071fc03001c00738c67c65e099f80001ff01ffffffffffffffffff
  | 1, 6 => 0x1c0000f1801c00300e3007183906700000070070006000e000700300bffc0fc3e0ff003c007c003e01c05ffe07e1f07f81fe063e0f1f18e32000ffff07c03f00fce0f870738e68000007800000000070003801c0338e38e039cb80030007000380180438e001e30038e663bc600e30720c
  | 1, 7 => 0xfffffffffffffffff1ce60e686d1fffffffffff1c66710e730734368f8e3ffc39c80000000000000000000000000001ffffe01ffffff07ffefff03fff83fc0ff03ff07ff8ff1f7e000007c07e007800f8007c0380bfffffc39cbffffffc739839a1b46001f81e0f807e01f9c000e00700c
  | 1, 8 => 0xfc00000f80fc00f001f000f807010007ff803e01f807e007fc03e070471c003c63471ccc778c67c65e4b9ff1c701fe5ff19fc43fcc1fd0fa303f03f0003000f0030007800c018000700003801c0070007000300604003fffc7fc00000038fffc7fe7fbffe0000001c7199c400000000000
  | 1, 9 => 0xfff000f180fffffffe30071839060007e0780001f807e707c3839c033fff8fc3fcf8e33388739839a1b46001ffe00fe0000001fffffff81f1000fff007f03ff0ff00ff807c0f8ffff1c07397e007800e0007003008003f03c1f00e003838381c18e31bf800000001ffe1ff800000000000
  | 1, 10 => 0x1c7f18d1c7331de319f19792e0007e0783e01f807e7ffc3ff9c737fffffffffc0003ffc0001fff001e0000000001fffffffffffffffffffc00000000fc00f00ff007f800000007e0783e01f807e000000000000003ffffffc0000003ffffffffffe001ffe00000000001fffffff8000
  | 1, 11 => 0xe00e380e72e000c001ce60e686d1fff81f87c1ffffffffffffffffffc0000000003fffcc77ffffc65fff9fffc701ce5ff19fc439cc1cd0da3000fffffff03f00fcffffffffffffff80007c1fe07f818000000038c800000000000e0038000000000001c000001c01c00180038001c00c02
  | 1, 12 => 0xe3ffff0e7fe38cce21ce60e686d1f1ff1c073ff1ffe7f8e73073437cc0000000003fffc003fffffffffe0001fffe0f80000001ffffffff1cd03ffff007f03ff0ff00ff807c0f8ffffff87c1fe07f81fffffffe38c8003f03c1f00fc03f003800180302000001e0f807e01f8000000071cd
  | 1, 13 => 0x1c71c7f18d007001ce018701382671ff1c073971ffe7f8e730734368f8e000000038ff33f80000000000000007e000000000003e0f1f18000038e380072038c0e200e600680d080000000007e07f818f83c7c638c8003fffc1f00fc03f383ffc1fe39bc71c7e1fe7c7199c43fcf1fd8fb3
  | 1, 14 => 0xff80fc00f00ff007f83f077fffffffff800000000000000000000000000000000003ffffffffffffffc701ce5ff1ffc639cc1cd0da3e38e3f0e72e38cce21fe78fec6d1fff800070070006000e00070030080038e001c00e0038003800180302000001e0000000001c000e00700c
  | 1, 15 => 0xffffff0ffffffffff1fff8ffc7f9800700003871c66710e730734368c0000000000000000070003800001fffc701ce407e01f801c000c018103f000007f03ff0ff000000000f8fe0000070070006000e000700300b8e3fe3f9fb8ff33fbf3f9f9efbdfc700001c01c00180038001c00c02
  | 2, 0 => 0xfff0000f83fc0ff031f078f8c7197e07e07ffe01f807e707c3839c7340000000003ffffffffffe000ffe1ffe07e1f07ffffffe3e0f1f18e32fff0000000fc0ff03000000000007ff8007fc07ffffff80000001f83bffc0fc3e0ff03fc0c7c1e3e31c6438e38fe31a3806603c633e32f25c
  | 2, 1 => 0xfff03f0f83fc0ff031f078f8c7190007ff80007fffffffffffffffffc00000000000000003fffffff0001ffe001ff01f801e01fe00ff07e0e0000000000ffff000ffff8003ff800000000007ffff81ffffc7c7ffcb8e3ffc39cb8e3338bfffffff1b460000000000000000000000000000
  | 2, 2 => 0xfff007f000000000ff807c0f8f00000070071c66710e730734368f800003f8038003003fc01fe0f81c0000000001fffe001ffff0007ff0fc0000ff80fc0ff03ff07ff8ff1f00000000007ffffffffffffffffffffc0000003f003c0000000000001c71c701ce5c7199c439cc1cd0da3
  | 2, 3 => 0xfff0000000fc00f000000000000071c7fc073f71fe67f0e7f073c378f8e000000038ff33f800000000001fffffe1cffffffffe39ff1cf8df3e38e380e72e38cce21ce60e686d1ffff1f87f9fffffff8ff3c7f63ecffff8e039cb8ff33f8739839a1b46001ffe00000000001fffffffffff
  | 2, 4 => 0xe38e380e72e3fccfe1ce60e686d1800700003801c0070007000300604003fffc1fc0fc03f383ffc1fe3fa07fffe00fe07fe1fffffffff81f1000fff0000000000000ff807c00000071c003801f807e0e7307340607fe38e039cbfff3ff8739839a1b4607fffe00fe07e01f801f000e01c1
  | 2, 5 => 0xfc0000ff80fff0ffcff007f83f070e38e3f8c68e00180718038c1c833fff8e039c8000000000000000001fffffffffe0000001fffffffffff000fffffff000000000000000000000700783801f807e70703831c637fff8e039cbffffffc739839a1b46000001e3000000001c600e30720c
  | 2, 6 => 0xe00007003800e000e000600c0fff800000001f807e00000000000380000038038003000700038018040000000001fffffffffff0007fff000fc0f07c03ff0ffe0fff07f8fef00000070070006000e000700300bf000000003f003c0000000000001f81f81fff8000000000000000000
  | 2, 7 => 0xe000000e0000000000000000000071c71c07397fc7ff18ff3c7f63ecffffffc3e0ff03fc0c7c1e3e31c65fffff1fcfdffffffff9fcfcf7deffc0000ff80e000c00fc007e03e070007e0783e0000000707c3839c0300000000003fffc003ffffffffffe001c701ce407001c039cc1cd0da3
  | 2, 8 => 0xff80000000ff8cfe2000000000007fffff803ffffffff807fc03e07c40fc00000000ffc3fc00000000000001ffe00000000001fffffff8000000e380e7200000001ce60e686d18007e0783e0000000707c3839c734000000000000000000000000000038e38fe31a38e663bc633e32f25c
  | 2, 9 => 0xfffe380e72e38cce21ce60e686d18e38e078060e3998ef00c3809c1300fffffc7fc0ffc3ff8fffc7fe7fbc000001c01c7e19f838001c00c02fc0000ff800000000ff007f838060007fff80000000007fffffffc033fffffc3ffff03fc0c7ffe3ff1fe60000000001fffe1ffffff00ffff1
  | 2, 10 => 0x1c01c7f1801c00300e319f1979060e00e078c60e3818e718c38c9c933fffffc39cb8e33388739839a1b47fffffe1fffffffffe3fff1ff8ff3000000000003ff0ff00ff807c0f88000e078060000000700c3809c133ffc0e0380bf03fc0c70183821845ffe07e1f07ffffffe3fff1ff8ff3
  | 2, 11 => 0xe380380e02e00cc021c060e0861100001f87c180000000f83c7c638c8003f03c1f3fffffffffffffffffe000000000007e01f9c1f0e0e71cdfc0ffffffffc00f00fffffffffff8000007fc000000007f803fc1f83bfffffffffc0003c0c0001fff001e07fffffffe07fe1fffffffffffff
  | 2, 12 => 0xe38e380e7200000001ce60e686d1fff8007ffffffffff800000000003f00003fe03f003c03fc01fe0fc1c0000000001ffffffe00000007fffe38e380e72e3ffcff1cff8e7c6f9f1ff1f8739f1c7e718e73c73636cfffc0003e0fffffffc00000001c65fffffe1fffffffffe01ff00f8ff3
  | 2, 13 => 0xfc0007003800e000e000600c0fffffffffffe07f818f83c7c638cbffc0fc3e0c000000000000000000000001e0000000001c000e00700cfff1c0f00cfffffffe01870138267007ff870070006000e000700300bf03f03fff3f003c03fc01fe0fc1df80001ff01f801e01c000e00700c
  | 2, 14 => 0xfffffff000000000007fff1c07f9ffc7ff18e7307343ecc000003fffc00000000000000ffffff1c701ce5c7199c439cc1cd0da303ffff007f03ff0ff00ff807c0f8ffffffffff81ff87f807fc03e07c40ffffc01fc000000000000000001ffe0001f01f81fe063e001f00e02
  | 2, 15 => 0xffffffffff03f00fc000000000007ff80000007ffffff800000000003800003f8038003003f001f80f81df80001ff000000001fe00ff00000000fc0f0000000000e0f870738067fff00003801c0070007000300607ffc003fe0ff03fc0ffc01fe0fc7dffe0000001ffffffffffffffffff
  | 3, 0 => 0xffffffffffe3fccfefcfe7e7bef7ffffff80007ffffff8000000000038e38e3f9cb8e3338bf399f9afb5fffff81e0f807e01f9c1f0e0e71cde38fffffffe38cce2ffffffffffffe000078007e0078070003801c033fffffc0000000000000000000000000000000038e663bc633e32f25c
  | 3, 1 => 0xffffffffffff8cfe2ffe67febfd7fe00007fc070006000e0007003008003f03c1f0000000383e1c1c0001f81f81ff01f801e01fff0ffe7e0ee38e380e72fffffffffffffffffff1c7fc073971c66717e7f3f3c368fffff03c1f3ffffffc00000000001ffffffffffc7199c5fffffff8da3
  | 3, 2 => 0xfffffff07cfffffffffffffff8e6fe07e0783e7ff87fe707c3839c737ffffffffffffffffffc01fe0fc1c00e38e001a00e603a00330028050fc0000ff80fc00f0000000003f077fc7fc7fff7ffe7ff7fff3ffdffbc003fffc1f00000003fffffff0001c71ff1fcfdc7199c439cc1cd0da3
  | 3, 3 => 0xffffffffff0000000ff007f800007ff800000001f807e000000000000003f0001c00e0038383e1c1c0303fffffffffe0000001c1f0e0e0000e38ff8fe7e0000000000000000007e07fffffe7ff87fe7fffffffff3f80000038038003003fc01fe01805f81ffe0001f801e01fffffff8000
  | 3, 4 => 0xfff000ffff0000000000000000007ff80000007ffffffff803fc00003fe38e3ffc800000000000000000038e001e31a38e663a0000000725cfc00000000fff0ffc000000000007fc7fffff97fc67f17ffffffffebffffffffffc0fc03f3fffffffe39bffffffffffffe1ff9fff0ffe7fcf
  | 3, 5 => 0xfffffffffffc00f00000000000007fffffffffffffffffffffffe00038e3ffff9fb8ff33fbffffffffbde0000000000000000000000000000fc000000000000000000000000007ffffffffffe007807ffffffff83871c01c0604700cc040c060610421ff1c71ffe5c7199c439cc1cd0da3
  | 3, 6 => 0xfc0fffff800000000000000000007fffe0783e00000000000000000000000000000000000000000000001ffff800001fffffffc1f0e0e0000000000f0000000000000000000007fffe07ffe7fffffffffc3ff9ff3ffffffc00000000003fffffff0000001f81e0f807001c001c000c0181
  | 3, 7 => 0x3fffffffffffffffff83e1c1ce39bf81fffff000000001fffffff8000000e00f07003800e0e0e070638c6ffffffffc07fffffffffffffff83b8e38e039cb8e3338bff99ffa1b47f81fffff01f801e01fe00ff07e0e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xb6d92480486ff5fff494aa4dd0045b6c92402437fafffa4a5526e802082380049c08a0128092804882b0f6db64924b0dfebffedad56dfb48f924fff49004925a4bfffffffc0002492491253ffff8007fffc001ffc3f00927fe43f243c93fc81fe8fd1fffffffffff2494121252a9204b70
  | 0, 1 => 0x924b6d49004925a4bff6afffc0007e000040007e48792248012408020926d03c9609fc17f391a1c9ce91fc71c703ce5c7199c479cc3cd1da7fffb2c9e58fffffff7d6abefde47924fe0793e13f82fe727c3939d73ff00927fe42d241493d881ec8fd1ffffe4924f1ffffffedbd56dfb58f
  | 0, 2 => 0xfff9248048fffffff494aa4dd004124f80493c13f82fe32741938d63c82380049c08e0138093804982b0e924db6ff6f20140016d6ab645ff7fffb249258fffffff6d6ab6fda47fe4fe4fffe7ff87fe7ffc3ff9ff3c900903c84092414939081c88e91fb6cdc8e469b01f4075b65ad5d5c7
  | 0, 3 => 0x249b00925827f05fc64683271a47fe0124ffc85a482927b103d91fa3fffedb7ff63ffffffffdabffffd1fb24db6db4fffff401ffffff47ff02002001210208042024201220a43fffd964f2c7ffffffbeb55f7ef23edb7f93c9f1bfd7fffb7ebdbfeb9fb6c9fedb4fb01f407372f9b1cb70
  | 0, 4 => 0x6db000b6ffb6da5b400000003fff800000000036dafb7b6b55b7ed23c92640201209fc17f10120814401007fb6c00de06de1b601bf00b8170249f00927827d05f464e03261ac7da0124fd8836487927f903fd1d23c003f010000048012393e1c9c0000db7f256dfffffebf9ffff64e7fff
  | 0, 5 => 0xfc02009210fc90f246d2036a1a47c927ffa4802492d25edeff6ee0003f93ffffe43f6d7dbfffffffffd1f20049292009001401fe40ff4000003fb6d7fd8036f0dbb66adb7ef43c927ffa4801248292494aa480d23ff008227843f243c91f480fa8791fffffffffffb6df5b7b7bfdbbcb70
  | 0, 6 => 0x249fc0d27827f05fce4f87271ac7edb07fb6c3ec07d01cd8be6c729c3cf24900103aeb7bad252a9370000000db6ff6e00000016d6ab645ff7fc04928027fc90f24499524810bc514710093831c267116710b34561db6f64a93bffffd7f3fffe814fff16dbfc9e4f8dfebfffdbf5edff5cf
  | 0, 7 => 0xfc9f49fff8fff0ffcffe87ff3fc79201004908124829232101910d23ed93fff6c41b6d7dbffffffff691fb6c07e1b07b01f406360f1b18a300006db7fb76db5f6fdbdfeddf5bc3693495b5bffffa927fffd911ffffffedb7ff63fb6bed3fc81fe8fd1f6dbe4924f0dfebffedbd56dfb58f
  | 0, 8 => 0x249f0092780240090008000000805b6ffffdbe37fafffffffffffd73c92780249e09f417d093804986b1f6dbffff6f8dfebfffffffffff5cf924f7d49004925a4bffeefffc0005b6fffedbc25b2d6dfffffffe0403fffffffffffb6bed3fed5fe8fffff80493ff21200000124009204a00
  | 0, 9 => 0xb6df3c9a7827f05fc74ec3a71ac7a497e02241c895024727c393828c0927c0249e09b416d19280c886b1ffff6dbffb1fffffffb695dbbea0849249224a7fffff6fffffb6fffffffffffffffdb6d2da7b5abd91fffedb7fff6de009002424a552400201ffffffffff6ff4bf9edfaf6e7fff
  | 0, 10 => 0x91b249496f4a4aa90ff207fa00b84924921b5ba492d25a4a5526f7fdffffffffffffffffff6f7fb77d6f1fff2490091249412000000000000924f3c08004925a4b7deebefc0007e0124ef887e487927f903fd0f23c00036db61c0000002485524094e1fff6dbffb1249412124009204a00
  | 0, 11 => 0xfc0249ff90fc90f24db006d835047ffc9240246db7d6da4a5526e0000927f03c9f09b416d392c1c88eb9fffffffffffb6df5b7fffffffcb70924fff49000000000929549000006c4ec486f66db056c0dec06e82d00927e0249f09fc17f193e0c9c6b9f6dbfffb6f04fe0bf9edfaf6e358f
  | 0, 12 => 0xb6dfffdb786ff5ffffffffffdac7800780000000900243274193800000ff6d801bdbb6bed1b6d4da86bfe493f81e4f8948b5271325891c140fffdb6a4effffffffffffa4dfffc13b13b7909924fa93f213f917d2fff00927fe43f243c93fc81fe8fd1fc71c4024e1c7199c459c42cd1587
  | 0, 13 => 0xb6dfffc9486ff5ffffffffffd0047ffdb2792c7fffffff6b57b7fd23ff00927fe42449412e492b25794004932371b964fe0bf8a49a52a2a38b2cf2412706ba5eeb6deab6fcac3fffff2793e7fffffff6fd7b7fd73f6d80fc360ed6e95b1d9b4edc7d7f2492480000924b496929549b8000
  | 0, 14 => 0xdb66ff7fb7d80fa03bfb7dfaeffbff25b6ffc87edafb7ffb57ffffa3ff009277c43f243c93fc81fe8791ffc9e793c21fb6bedefbdd7dfbc8fffffffc948ffffffffffffffd0045a0124ed8836487927f903fd0d23fffe492012249282409080488290fb6db6c494fffff497ffff49bfff0
  | 0, 15 => 0x240249ff902490524f6207b23f47f001040f0870406101e100f10721f8ffef879ff8fbf3ecf3fe79f3bee493f81a4f04fe0bf9c9f0e4e358fb2cfff5b7023804e0b6f55b60ac3ffff9e4f3d7ffffffbef75f7ef6bf9e7ce279eb9ff37f9f3b8f9e7b5f249ffe9200924b497fffffff8000
  | 1, 0 => 0x49249224a7ffff56cffffb273fff800061b0c280000004108a0810942d93fff2401b6d7dbffffffff4011f7dc7e3fe7f71fdc67fcf3fd9fb7e38eba1e77e38cce23cf71e68efbffe79e4f397fdeff7bef75f7ef6bc104703803011c04730061804c091f91c0124e1ff21fc8dbc06dc358f
  | 1, 1 => 0x1c71c7e18d1c7331dc319e19712c136c92492c00002ff8000002e003fffffff7debffffffffffffff7b5e000c303c64000000069483441da76dbd92a4ef924a090929500025b879e79e0f3975d6f75bef75f7e769ffe39e7ffcbfe73f9bff99ffaff5e07fb6c00dedfffffedbff6dfb5ff
  | 1, 2 => 0xe38a281e50e38cce23c621e68e43ffffffffffdbfd2fe7b7ebdb9ffff8e38e079ca8e21380d3906983b4e493f81e4f8048012101208004140ff8e389e72ff9cfe67de63ee9ed7924fe0602413f82fe727c39388023fffcf279ebcf3b3c8f39879a3b4fe79ffebee5c7199c57deebed1da7
  | 1, 3 => 0xff626dff90fc9ff27ff22ffaff47fe4f844f3c7ff87fe3ef41f78f63c8ffed849fc8fbd3ec93fe49f2bee000db6ff6edb6bedffffffffffff27fff6f27f27ff5ffe4fff27faff804ec0003601b006c006c002805000ff6d801bd2dbeb6c277e13702e1fffb6d00df26de1b601bf00b8170
  | 1, 4 => 0x6c90f246d2036a1a47f047040f3871c06701e700f30761ffffffffffedb696d3dad5ec8ffff451c7034e0c7099c479cc3cd1587e38e381e72efbdfef7deebefded7f1e7df0f3971d6e759e7fcf3e769ff00927ec43f243c93fc81fe8e91e413f0024f847c09f049f024e15c7
  | 1, 5 => 0xe20e381e10e184c623ce61e68e438038e3b0c6803180cc10ce08b0942db7fffedf009002424a552408280493f87e7fa4fe0bf9cdf2e6e77dfffff7dfffafffffffffeefffffd7f925960f0874d2f35beb55f7e721c51471f843031c4c770c67865c091f80493ff21fb6bedffed5ffffe8f
  | 1, 6 => 0x1c0041e1801c10304c30061831047201044f0872486923e101f10f23f6d80fc360f602a8006c143601461b6d27e1b07b25f496b69f5bb8a30b6dffffb7c27f05fcf6fd7b73ae7da0124fd8812482927b103d91d23f8e38e079cb8a23280f2907883b4e38e28bc31038e663b8611c32e208
  | 1, 7 => 0xfffffffffffffffffffffffffffffffffffffff9e76795f7bafb57fdfcf3ffd7dca08202024a552401240924924494fffffe49ffff6d47fffff627fff93fc9ff27ff27ffaff5fec000486c06c005000d8006c02803ffffff7debffffffffffffff7b5e493f81e4f84fe0bf9c9f0e4e75cf
  | 1, 8 => 0xf802091f90f880e203f201fa0f43816edb003601b286d806fc02e050030c002823471ccc750422825c4b1f71c723fe5f719dc47fcc3fd1fa70360360003000f0030007800c018104780093811d027432741938561c00134d869c00000020a5504086e1fff2490091e79d9e410840890000
  | 1, 9 => 0xfff965e1c8fffffffcb4ae5df104124fe0792c13f82fe727c3939d23fefb8fc7fcfce3b388fb9c7da3f6f249ffe924e924b497fffffff81700004920027012504b00df805c0b87fff9e4f3d7f6d7da3ed21f50f6bc927f03c9f09f417d393c1c98eb9ffdb2490091ffebffe929549ba008
  | 1, 10 => 0xc361850c3130dc319e19712c5a4fe4fdbe37f87fe7ffc3ff9d73c9249276d6000016d000016c8001f2492480000db6bededad56dfb48ffc0249c900fc90f24ff207fa1004124fe0793e13f82fe606c30298522493ffdfedd249692ffffffffbfee000db6920000000016d6ab640000
  | 1, 11 => 0xe006181e32e080c203ca41e20ed3edb01f86c1fedffb7bfb7dffefafd249248929ffffcc37fffe825fff1fffe793cf5ffbdfecfbcc7dd3daf249fdbffff27f05fcf6fd7b73fffa490000241c8050000000000028c082280049408e013809180498290fe00492be21c1018417c40be41c87
  | 1, 12 => 0xe3ffbe1e7fe3cecf23cf71e68efbf1df1c0f3ff1e76791e730f3477dd249248929ffffe92ffffedbfffe0000db6f66800000016d6ab6455c701b492006f024a090009500000b86db7ffa6c1ec97d25fffffffe28c0927f03c9f09fc17f393e1c9ceb9e49200164f84da0b68000000075cf
  | 1, 13 => 0x1c71c7e18d147211cc219611312c71ff9e0f3d71f7e7d9e774f3e769f9e648201239ff37f92128916401124807e1200900b406360f1b18000238e301272238c4e224e61268ad380000000002402d018481424600009b7fdbc9f09fd57ff93ffc9feb9fc71c763fe7c7199c47dce3ed1fb7
  | 1, 14 => 0x2497f906c90f24ff207fa3f47ffffffffffdb6d2da694ab481ade0000000000000000009080488290ff7dc783ce5f71fdc67bcd3dd9da7f3ce3f1f72eb8dee33fe79feced3fffd964f2c79656581e100f10721e8a38e069c08e01380d3906982b0e493681e4b04da0b69c840e44748f
  | 1, 15 => 0xdbfdbf0defdb6fadb1bdf8ddc5b8104700093831c267116710b34561e80082068418203080f080788290ffffe793cf56ff4bf8e9d874e3daf01b000006f024a090000000000b87e01044f0878406101e100f10721f9e7fe3f9fb9ff37fbf3f9f9efbdfc714503ca1c51194078403c41c87
  | 2, 0 => 0x4920000483d80fa030902848c5187e4fe4fffe5bf82fe7b7c3db9ff3d249248929fffffdbffffe937fff1fff27f1b97ffffffeb69f5bbaa38db60240000d80fa030902848c00036d8005b6c5b6d2da00000001fa3d24806c360e40280004814240146030c18ec30a30064030623830c250
  | 2, 1 => 0xfb623f1f93f88fe233f279facf5bc927ffa48036dafb7fffffffed23c0000000001249692db5aadbf0001fff6dbffb1ffffffffed5ffffe8f6dbd92a4efffff090ffff8003ff82492491253ffffd01ffffc247ffc3cf3ffd7dcbaeb7baffffffff3b4fb24db6db4f2494001252a9204b70
  | 2, 2 => 0x49200270000000009500000b87001040f0870c26311e310f34721fd00927fc43b243c93fc81fe8f91eda4925494ffffea49ffff4007ff8fc0249ff90fc95f27ff22ffaff478000000000124829212100910d23fffe4920123fb6bed124009204011cf3e713cf5c7999e479cc3cd1da7
  | 2, 3 => 0xfff9248048fffffff494aa4dd00471cfdc0f3f71f667d1e7f0f3c779fdf64920123bff7ffd252a9374011ffff7d3cffffffffefbff7dfbdffe78e389e72e79cde67ce63e69ed7ffff9fcffdfffffffbff7dffefefffffcf279ebdffb7f9f3b8f9e7b5f249ffe9200924b497fffffff9487
  | 2, 4 => 0xf7df3c9e7aeffdfff7deebefded7924700493813c82f232701930d63c927f4bc9fc9fc17f393f5c9cebff27fffe92de96df5b7fffffff8170024db60000012504b00df805c0005b6f9e4d3c37fafffbef75f7ed63ffe7ce279ebfff3ff9f7b8fbe7b5e07fb6c00de06d41b001ba00a0170
  | 2, 5 => 0xfc9b49ffd8fff0ffcff687ff3f478e38e3f0c68e2918a6188b0c18963fffcf279ea492824042102001241ffffffffff24941216d6ab645ff70006db7fb70000000929549025b8124fa0793c13f82fe72743939d63fbef8e279ebdf7b7d8f39879a7b5e000082c300000000104008204200
  | 2, 6 => 0x249f00927823c04f024e01260ac3fffc9240247ffffffa4a5526e80238828a078438613188f18879a390e924924494ffffea49ffff0007fff249fc0f27c27f55ffe4faf27fae7f801040f0874407103e901f50721ff924920003f6d7dbd252a9374011f93f93fff9248012125209204b40
  | 2, 7 => 0xe002081e10a08042034201a20e43f1c71c0f3975c6f719ef34f76769f6dbffd360f603e80e6e5f3631461fffff9fcfdffffffffbfdfdffdeffc0249ff90f490d24fe207f23f47924fe0793e13f82fe727c3939d73d249248929ffffc003fffe488ffee411c303ce447009c069c834c1da7
  | 2, 8 => 0xff88208040ff9cfe6494224c90047ffedb4037fffffffa4efd26e85e00fe49001200dbc36c012a01700016dbfff929096cb5b7fffffff8000820e381e3241048423ce61e68ed3800360391a000000052582911571f6db6d8929e49280024a5400096e0186187c31a28a422904228206258
  | 2, 9 => 0xffff3c9e7afbefefb7deebefced38e38e270060e3998ee08c704b81200ff7dd87bc0dbc36e0b7f05786e1c936113cb1cfe1bf8f8d07ce3c8ffc0249ff90fc90f24ff207fa3f47db27fffd8836dafb7ffffffffd23f6d92fc369f603e80c6e5e36316e0924924494ffffe097ffff00bfff0
  | 2, 10 => 0x1c41c7e1801c3130dc319e1971040e08e0f0c60e3818e618c30c98923ffffff7debcf3b3cafbdd7da3b4ff7ff7e3ffff7dfdf67fff3ff9ff70000000000012504b004a805c000000060300200000004008200101036d80f0300b603e80c641a3231041b6c07e1b07b25f496369f1bb8a30
  | 2, 11 => 0xe302381e12e08cc223c261e28e5380000d86c180000000902848028c0927f03c9f1bfd7fffb7ebdbfeb9e00000000004b60ad8c8d064e348ffc06dbffb7fc90f24ffb57fa3fff800124bfc800000005b102d917a1e4909b56c40000280c00017eb000e07fffefffe06de1b76dffb6fdff7
  | 2, 12 => 0xe38e381e72820808034a41a20ed3b6d8005b7fdb6d2da00000001ade3f26d27ff63fb43ed3fc81fe8fd1e00000000004920a480000000348fe38e381e72e3adceb3cee9e7ced3f1f71f0f39f1c7e719e73cf3676dfffe492132fffffffd252a937547097fb6c09df26de1b601bf00b8b70
  | 2, 13 => 0x208fc0527023804e0a4f05260ac3ffffffffffed27d49cdcbe6c72dc36d80fc360e402800048142401460080081c00008202098000c006008fff9e4e04cfffffffc95ae4df0247927ffaf8870406105f5aaf90721ff27f27fff3fb43ed3fec1fe8ff9ff80493ff21f921e49fe40ff47e8f
  | 2, 14 => 0x6db5f6f494aa4dd00475d71c0f79f9c76711e730f347edc000000dadc00000000000000bfefff1c713ce5e7199c479cc3cd1da793fdb6006f4b6fadb49dfa4dc0b87fffffffffc9b786dc96fe4af2dc00ff6d801bc0928240025400002e1b6c05a1b01b01f40636051b18a00
  | 2, 15 => 0xffffffffffb7fa5fcd2dd69535bc36d80040245b6d2da000000008023900923f8439243493f081f88f91ff80493ff21b001401fe40ff44a00240fc0f21025b056ce4f87273a47ffff92493c59e527812700930561ff48927fe4ff26bc93fc81fe8fd7ffff2490091ffffffedad56dfb48f
  | 3, 0 => 0xfffffffffff7fedfefeff7f7bfffffffffe4a47ffffffedeff6ee80239e39e3f9cb9e7379bf399f9afb5fffffc9e4f96ff4bf9c9f0e4e75cfe38efb7ff7e38cce2bef75f6affbfe012079087e4879276903b51d23fffffff252249282424a5524000000000000000186261a8211412a008
  | 3, 1 => 0xffffffffffffdeff6fff77febffffe0124ffc878406105f102f917a1c927f03c9f00d8036393e1c9c8281f81f93ff21fb61ed9fff0ffe7e8fe38e381e72efbdfef7deebefded7f1c7fc2f3971d66757e7f3f3c769fffff93c9f3fffffff276b937c291fffffffffff7dfdf7fffffffdff7
  | 3, 2 => 0xfffffffb7cfffffffffffffffae7fe4fe0793e7ff87fe76fc3b79d73ffffffffffffffffffffffffffffe00e30c001a00c6032003300280506c0000b690b49052400000003f47ffcffcffff7ffe7ff7fff3ffdffbedb7fffedf12d96b6ffffffff8281cf3ff1fcfdc7999e579ecbcd5de7
  | 3, 3 => 0xffffffffffda4aa90ffb57fa25b87ffc9240245bfd2fe202410288020823f0149c08e813a393e1c9c2b0fffffffffff26d41b1edfaf6e4b70e79ff8fe7e8248090909448024b07f6ffffffe7ffafffffffffffff3fc009257c43a203883fc81fe8390ffc9fff9201fb6bedffffffffa008
  | 3, 4 => 0x6db000b6ff924a090000000025b87ffdb6e4a47ffffffffb57ffe8023fe39e7ffca48202024a112409640186001411a28a422800000006258fc99008048fff0ffc494824d10047fe7fffff97fdeff7fffffffffebffffffffffffffffffffffffffffffffffffffffff5ff9fffaffe7fff
  | 3, 5 => 0xfffffffffffedafb4db956d835bc7ffffffffffffffffffffffffade3df7ffffdfbbff7fffffffffffbde48000100004920a4880004002008fc000080009000000000000000007fffffffffffffffffffffffffffc61801c0604600c8040c060610421ff1cf3ffe5e7199c57dccbed5fa7
  | 3, 6 => 0xfe4fffff909000000929549025007ffff2793e49250484048200105009264020120090024000000000001ffffc98091fffffffdbf5edfa008240240f2100000000800040020007ffff6fffe7fffffffffd7fffff3fffffff25236dbeb6ffffffff0000493f81e4f847809e149e0a4c55c7
  | 3, 7 => 0x3fffffffffffffffffffffffffffffc9fffff21b24b497fffffffca00248e40f27027905e4e4e07263ac7ffffffffec7fffffffffffffffa3fce39e57dcbae33b8bff99ffa3b4ffc9fffff21f921e49ff6aff47e8f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 113 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 113 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 446 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 446 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 446 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 446 then wireAt i else 0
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
  | 6 => 34
  | 7 => 459
  | 8 => 476
  | 9 => 22
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xf646d690e6d455ffe1071211df666a82d3260986d2ab1080d05236c3c7339687c4dabcca91b6524a8b12401f8a9b56bb8351992f7f9ac62679c15e5f788e67616e49e4666d4991d2694e8b3a65650de95dd711415d6400473e93689237ceab2e362c13cc331bee992ab499d31bad01af177abfd514e6531a11bfa1800c0345dc09acb53606482787
  | 7, 0 => 0x2b6264c42a6cafb529e3487529c92c4f279dba6827658a05270a080326dda5a626bde4b6254d36b0231151c22273fc402220601b21833ea121811b9d214ee9ae20cdd00120a9d5a32086e9f01ebb6f221e6bce7c1e51b2561df8bd821daf3f791d1043301ceaccc41c7cdbcc1c0c404f1b436b24193520121815c0da1700d23a165ad6cc161db57d155cd01c15325baa14e9bf2213a9910b12f79db512dfbd1b120d0f3e1094c656105fae6e0fcbf12b0f6354fd0e150fb00d3721ed0ccb350e0cbe7aec0c51f0e90b9cd77b0a43a2c80988679109380fd4077c0398057cac9404c274a204bc783903460249029d95b70279389401db18260153bb1500ddacaa
  | 7, 1 => 0x536a91e2528d876d522f72ed51bceae6502950cc4fdc9dd44fd735c54e73316d4e5062214e04f6154d21f0954c76b6584b4f885c49dd75b7493c112548eba986485aadf046b7f8f446a7880d464570ed45c7f05644ea75fb446036eb444248e843f9addb436df6ca43442cca43438258422a4e4241a332174062af3140383abf3e7b3bf63da1925e3d7fd1de3caadeff3c5a234f3b7ba0d239c157c7391876fc38e8bcf2389f240237ffac0337f67cd137cc085f375409f436b2d44935e429ae347febe233153461328181fc31e4291430be633530ba657c2f9746aa2e51cea52e36586b2df7d7e62dc2b55f2d6bd8602cc663a72bef5f272be875e42bc18b0f
  | 7, 2 => 0x7ed72b9e7e1641fe7d475ee27d3698b97cc62c267c23b9497b87862a7b4e07a079a807f87918179b78d9d5af786ac26e77967ecd7746f91e770b0dd176689af475e24ff7731551ac729ec80572562a0c722e46e571e38252708c04e07016c77e6fd68da76cf2dada6cb60a406ac05b68694e8b3a6747949565148ae764c9de6563f6989a63e0daa363dee60862fa3f2962ccf2c4624e870961ba7c195ff72cc25f0aed525e0501665dd711415d2738d75ca815a85c1482955bff5dc45bd01a9c5ac5551e5a30249f59b96e7759ad5abb59a76ea1587f1ea157c5511357973c495782c530577cac4656d2ddef56c64e4356b5173b54f180ab53fe502253da855c
  | 7, 3 => 0x9c542b6c9b77801d9af7551b9ad50d409a9a9c9d9a3e723999e8769b995eda829813873797bb0c7997acbdb1975d36c296ec295d947bdc1d940676a0937bc7e4936ef88f91f0baef91a2186d913362cd9114064c90e1406c90918920905fae468ec6f8408e51afca8e2cdb3d8e0bc07a8dfc33d78de760898d5841f38c6299ca8c5bedf68c4392808b00c48f89aeb170887a3a628850a225883da61f881bae0987f8a546876543ae8724175d867a875885966c7e857a9b8085325e8684b54a5f848f919484514fa88422344c83ff06fb83d55b4e8338b34d82f8317e82be731782af60f1828287ca82483f6781e0c7fa8159c9f0806bd010800a23d07f774031
  | 7, 4 => 0xbd8f8998bc9c0c5fbb34c1dfb9042b79b8e23f5db8c3dad5b88b3d03b7dc52c9b7a1f54db78e6097b719b056b60e8ab9b5f12616b5e996d6b5e91c9cb55bb435b398956eb37188f5b2de4f3db2547671b044a1abb03607c1afab6cc1afa095e0aec2a81dad13c30aacbd1471ac3a708aac2a7b54ac004ad6abe451f8aa7af8f7aa721cdda9e43a3ca9c19100a9be5ca7a92d13a9a86b7947a76d6ab2a728727da6eefa16a66ecf14a637c91aa6076445a5b70c88a53e5d47a476667ba433f2c8a4291be7a38b0130a2d4b0bba20951b7a1a3e4ada11191f49ff356169ee672889e5a14da9e46e2ae9dbfc3e49d6834e89d2794039d1992669cda10aa9cb6e0b2
  | 7, 5 => 0xdb234179dac79d07da208f12d8c49050d7c9d0fdd6cf9d79d6711ffdd654ba97d627f433d600bbaed600ba5dd5fe0f03d4a27a0dd46a395dd40d082cd3a10dfcd39c51fed127e10ed11341d5d07a79c9cffc8818cf007eb0ce26e691ce143b7dcdf784aecd7581b5cd3d5fe9cd12eb77ccb48282cbcd89eecb66181bcb582380cadd409eca8941b5c9dbe0cfc945605bc8958e33c8677298c8299403c7ac80f8c7ac598cc6ac3bd8c62dc337c54c0438c5469705c45c655bc444f3fac412c2bac403b7dac3c9c30fc38904b7c29cc184c292d9e1c244f79fc18604b2c1609695c07bc497c03691f8bfee9e22bfd151e2bfce8249be8be309bdcde662bdb64b1e
  | 7, 6 => 0xfa6d2ca9f9fde3c6f9e36ae7f9a2ca46f94afaa9f8d54773f874c9fbf79fce03f4ffb16cf4d3bca8f3f424f1f3cf99bdf342bbfbf1e3725ff0efa983f05630cdefc495ccefac982cef18e4afeed6a05cee9f484bee936416edb5ee6dedb1d2a7ed5dcd7aecfd5002ec28540aeb5b6847ead7139aea86bbddea7e5a58ea2a57a9e8bdf12de898e48ee7cb4202e668c321e6142725e53031e4e51bf545e50ec388e4cb9d88e42b15fce3a16ab6e329c42fe24d3f82e23e7474e23a58aee1e899f6e182da1be123dac1e0c3e70de085d8abe05786c3df358e02dd777b33dd6ea5dadc9f5b07dc8abbcedc69924fdbbbd8b2db8df0b5db8b2296db89aee9db57c61a
  | 7, 7 => 0xffd52eb8fe9888c1fd9c6aa0fd5aec58fcef2995fcd4e632fb97cd91fb5e3d05fb44f4a7fb3c0fc5fa76bac0
  | 8, 0 => 0x24ebbc022406283b22e70d3a2240676921fceae320d44a15209f67771f598dcd1f3737ef1f233dd11cca14431c92f1f71c4f9d401b5837d81ac0a6871ab26ac119cec221191da05119056fde18d249fc16bebe4f168f19c1165c0719155cd01c1527ed7e13e213d413d5d671136fccfe13172ba7127e084312034bf411aa665d11337061100673930fc3b1df0f3ad1d20f0eb80d0ebc67fb0dd52f760d8df5e50c773f860c5d09e50b179fc80a944c7d0a7c280e0a1fa6d609cffd82098434f408f35af20833f08107c4f17b074f5184072f7f9a069910f80632ec64053879fc0455b239039fa6b502aad2c502364b0c01dbcf08011ae94c00ddf2a300274461
  | 8, 1 => 0x43baff4443b73dc44319324343007ac442a966054273a13c426ce2424210a9cf41bedf3841a7931141063c8740bb7374404f1c0b400668273ff68f7c3f6bf1183ef803273ea9d6383d09ae7a3caadeff3c5a87423c1a0eb13b7a38d33ac240543a93fdb639d339623958a0f3386f3fd6378e462f37839df336749073360eea82353ad8eb351f4ba5351a71ab34fd8f9434fa3e95348ca95932f7a626326090e231cd2cc2316461b0315793512f2a78582e5e87332e4d59812dbc729b2d8fa4172d8692982b7606152b6edaf12aa02e0c2a709c1529c14690299e18fb28c93b4a281f543527dc96a0276d1af326e916e92629e4ba25ece7b7254a64ef25050bbd
  | 8, 2 => 0x658d4dec64fe0ced63e0daa36379968f632cf898628e8b8f6256236e623d59bb61f8a7b861aab76f615fcb71611f4c9560e28372606bdc575fe8db155fdbcaf95f0aed525f0070025efc72495ed814615e10b92b5d9313835b642e405b03cc9f5ab1743c5a2c7f71595bcad8586cdc5d5843cc14582c6ced56dea97556d70d6f56cab36255ca6f1f54faa4b65471611c5464510053af9a6d53a138d552993f3251e8ca485148bef55146eedb4fb656414f47666b4f2eb7bd4f23b3f54ef8d9b44ddd2f934d654bd94d2c78994d1f0d0a4c3413564b8bd0864b7de2204a3e12424979bcf24881287348729a87485d3356454ab35b4518904744bce07c43cfec72
  | 8, 3 => 0x873a781286ca8c498679d8ee85f541f484a4eb0984554d6184515c6283f51b858379858d82912c5381a96b4a81825f168059a2527fd0a08c7f4e6f717f3218677e66cd0b7df89e587ddf8e827dbe67387cd1c3137c29ac4f7be224367ba151157b71e4607b4f81ea7b0689127a73dcc57a72d5957a4a86af79eac4a478ddd36878684b4e77cb53567719b25a7610422375a338447506df3b73f2d574716e180b712eded37124643070c409cc6ff842d26fdeeb236f7703606efb5b9c6e9f6f316d9071996d7021b16d0443e06c7230226be59fe46bdfc9916ba28d866a98c82a6a49ed7c69a020e9687be4eb67c383356673a3f365c297b665a9e55465a3f96a
  | 8, 4 => 0xab8d39dcab8343f3ab24231eaaf8f363aa8f5ebaaa3c91dea9a9ef92a9167427a8b166afa854886da8249728a6ccf1cda69ea38aa637c91aa595d4a4a58c2264a54897d8a4df4548a46ebd41a3bc95ada2dc573ea22ad984a1798e48a1227608a0cdf1f5a02f27bea01ea3699eb37de09e2ebeaa9d99e6009cf9dcd99c8471599b2729919af4a6149a6fb15599f353819980045f980b978697a08bf0971b78fa95cf9faa95aafc0f93ef512a92e93b1e92e0a5cc92b76c1d916cbbed90bdf752904481bd8f7d2c1b8e6174548d4cfa1f8d3fc2168cf9d90f8cf5db518c7642ed8c564a1f8bfe1f158bbd1c568a4c2110896c615488d9bf08887fc317873ff224
  | 8, 5 => 0xce092ae1cdf784aecd087d4bcbf453a8cb56f0a8cb4cccc0cacc134fcaa8a944ca247a61c9819739c749d4ecc6961c3bc666052ec5b466f5c4068671c401c7bcc3c94e1ec397ce49c2838668c25b793ec249bed2c1c961a3c1a17268c1905420c188a4c0c0b1d38bc01f313fbf932072bf203be4beaa9bedbe46a967bd29a123bbe65413bb73ec4ebaf6b536bac7e909ba6412eaba5dd02cba0fad65b8d96746b87c35b6b6ad522db63c66bbb54ee1f2b4bc9425b428e0a8b3f98d29b38e477eb36f1e86b359fd8cb3294770b270e6dfb1c03c6db1b9b89cb1b2272aafe6373aaf18598aaec60e88adb40031ada8e087ad5b52d7ad2b887fac905a35ac857047
  | 8, 6 => 0xf23707acf2301733f1551f9cf0cb414af09436ceee9ef714ee4e9137eb9a0147eb6e52dfea52f08fe955a311e9310227e6c5ad87e5b3348ae4f1973be4ee52bee48b24f7e3db6be9e39c45fae2b31bb3e2699555e1daa23be1b418c1e052c65fdff6d8e6dfdf8bdfdfdc66f4dfdbee33df632782df333469df2178c2ded08536dcdb46dbdccf8335dcae7700dbe4cf51db8df0b5dadfddefda3e4308da3bba91da117184d9ce1a0cd980a4dad8bf007fd863f1f0d7202886d70629ebd6d9413cd58cc4afd4faffb6d4f91132d4289873d4029aa7d3360f72d303e22ad2ef6187d2e7ae7fd220727dd170931fd12c9509d0a58c92cf7e006ace99f78bce791111
  | 8, 7 => 0xff4ee851fea82cddfe1aa226fdae81a5fbb805a1fba4bd59fb8c9ad2fb7f6cb6fb443382faea3f8cf9305a69f7e6fda7f7e6f7f4f7705476f6ba45b7f5d284e5f50052a3f4ea3e47f4d53b27f4d26aa8f4afca68f4a87c20f4063ffcf3f7ad9df3b5d1abf2d2750bf2a3282df2721ab8
  | 9, 0 => 0xd54d50f2b777c4cfb2f317faac004ad6a31aba409222e7707b9511f56aa6156163e0daa3586cdc5d4328eb013d421e4436c21e23343d60ba31caa44b2eaf12402a92cbe415d5932113753dcd12859ef011f2fca40542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x2a1302a98035584404c03aac22026001661101300822322018005984404c02088c8806005561101300202306298065584404c00000020020240460c5300e22324018000118304807888c900601c425494300e22322018061015404c03888c88060115611013000f3088098021194214c0308092026001e61101300c202480980001183048041cc22026005426055300053088098003984404c0000000000020a61101300
  | 6, 1 => 0x128c212a601c440495300
  | 7, 0 => 0x100098154800000002c20000611012000022a0b10000000008404000000000200000000020001407100000400488000000000004004644020000000000010000a038800000001c20200460c520000000000008000a03880000000000020000100101000000908080000048404000000c20200000121010012a4a10000000000004000a80c400000280e200000aa8090000012254800008c18a4000000000001
  | 7, 1 => 0xb08080098008800008aa284000001901200001a86a90000000000004000901c400006110120000000010808000001840400000000040045480200000000b080000000000080000000002000480a200000000000080184404800000000000000000000020022a8a10000006404800008aa284000000002101000042a9000001505880000c2202400001001220000232201000000001840400000000040000000002
  | 7, 2 => 0x308809000000004840400000000020000000001002324a10000000000004000000000200000000010000403100000000000040000000004000590120000308809000000005840400c621240000260022000000007080800d4354800000901c4000000000001000240710000000000004002a80c40000000000010000000001000000084040000000002000010010100024051000000005840000000242020061101200
  | 7, 3 => 0x100016008800000c8144000061109200001aa80900000000000000000000004006550820000328849000000000000800000000040000000001000000108080000000008000b0aa400000001610100000000010001902880000000000040061109200000000000100000058404000100c4000000000002000008008080016404800002022a4000061101200003188490000000304404000002c2020000100101
  | 7, 4 => 0x30a861000000000000000caa1840000164d4200000000000080184404800000a81c400002605520000000000008001600880000c22024000000000001000000000000000304404000a8144000006514200000000000080188404800008a81c400006508520000000000010018543080000002002020040495200000b26a1000000000840400000000020015480200000000000100000400404008a8144000061095200
  | 7, 5 => 0x80006200800006a80c40000000000010001c8090000000038404000000000000310c520000000000000010d430800008c9004000004915200000802a9000018440480000052024000000006101000a82a9000000004840400031004000000000002000044a90000000000008000b00c400000000000000188629000000000000000ca8144000035402200003088090000019450800000b00c4000000100101
  | 7, 6 => 0x1000162008000000000004000000000100000800808000a1548000007202400000000000200000800808000000000000c22024000000000001000000108080000000000000001c20200018952000021a8610000119200800000000000200000061010000003080800000184040000000004006110120000000010808000a404800004a9284000016002200000a82a9000001504880000000000040000006101
  | 7, 7 => 0xb0808001240480000c0a0840000000121010000009080800193508000000000002006250c2000003203100000162008000000000002000080e2000002c6a90000188404800000000000200000000020008003100001814208000005004400000000000200000000008000004840400c212a4000000000001000326a1000000000000800000000020003855200000000000100189430800002c0044000000002101
  | 7, 8 => 0x348090000006038800002a0aa400000640a200001a86a900000000484040000000004000000000100024809000018141080000000000020000016101000000b08080000000008006a90040000100c5200000140310000019018800000101c40000000000020032a861000000201880000c420240000100062000002c4a900000190288000000000000006050820000000608808000a00880000ca824400006510d200
  | 7, 9 => 0x100000048404000c0244000000000001000008008080000000000002002c400000000000100108429000000000000000c2202400000480220000000070808001a4048000084a10400000180e20000004031000000000000000000242020000000001000000000000000018404002018a400000280620000000010808004005880000090aa4000000000001001084290000000000000004012a4000000000002
  | 7, 10 => 0x3084a9000018831480000c00aa400000580a20000024031000000005840400caa18400000000000100308809000001804880000000000020000100101000806a9000018440480000000000000000000001000000000080184404800000b01c4000041504200000000b0800000000000800090044000042508200000000108080000000004002020840000650c52000032a0310000000000008000b0144000000000001
  | 7, 11 => 0x4000002c202000000000000000000008000a20080000c622a40000610952000002a809000018831480000051aa4000063115200000000908080000000008000900c400006550c2000000000001000c832480000071004000000000002000000000000016038800008aa024000041504200000000000080000058400000b01c4000000100101000804a9000000040040400202084000002880200
  | 7, 12 => 0x22a0110000184404800000c80c4000000000002003088090000000000000000000c202000000000200000030808000001840400c22024000003895200000000000080098154800000902c400006311520000000000008000003840400000000020061101200003004a900000000000080000000004000289520000190649000000e20080000c220240000038d520000000000008000000000800000000020000000000
  | 7, 13 => 0x246a90000000000004000000000400460d52000012a4a10000181430800004ca28400001000a200003088090000000000008000000000400000000010003203100000400388000000000002000000000200024401000018440480000c220240000460c1201000000000000000000008004c0aa400000481620000302861000009945080000200144000000000001000000708080000038404004210a4000000000002
  | 7, 14 => 0x48404000c8144000000000002000800710000000000004000000000200000000010032a809000011501880000091004000000000002
  | 8, 0 => 0x484000000000002000000000100000070808000000000800000000020000105100000000b080800002144000000218200000000000200000000010000004840000000000020000084100000000000080000018400000000000200000000010000003080000000384040000082200000000000100000000010000004840000000042020000000002000000000100000048400000000c202000000a100
  | 8, 1 => 0x8000001840400001002000000015100000000a88000000058400000000c20000000c110000000000008000000000000000000020000095100000000b0808000002840000002082000000015100000000000100000000008000020a200000000e10000000000008000043040000000000040000016100000000308000000304400000000000400000c1101000000508000000008400000018a2000000041100
  | 8, 2 => 0x8000040440000000000020000000000000000000080000404400000000000200000d4100000000000080000314400000000000000001001010000040080000000000040000000002000000000000000000008000030440000000000000000000001000000908080000038404000001c2000000000002000000000080000404400000000000400000d4100000000a8800000031440000000242020000006100
  | 8, 3 => 0x8000010040000000000020000000000000000000080000008400000000000400001051000000000001000004104000000000002000010910000000070808000004840000000000000000094100000000000080000058400000001c2000000000001000000000080000000000000000000400000411000000003080800004244000000000000000010110000000000000000004840000000000020000000001
  | 8, 4 => 0x100000000004000000c200000000a100000008088000000000008000000000200000d5100000000000100000404400000001c20200000021000000042080000001004000000004200000011510000000000008000000000000002022000000104100000004008000000018404000002420000000841000000000000800000384000000024202000001610000000848800000000000400000000020000084100
  | 8, 5 => 0x30800000000000400000000000000000001000000108080000100400000012a2000000006100000008a080000000184000000000000000000e10100000000008000020040000000142000000101100000000000080000048404000000000200000d4100000006a88000000000004000000c202000000000200000000000000003840000002022000000002100000000000100000000004000012a2000000101100
  | 8, 6 => 0x10000020040000000aa20000000c8100000000a8800000000000000000042000000002100000000000100000000008000000000200000121010000000000800000000080000004200000001610000000000008000045040000000802000000000002000000000100000008400000000000400000c8100000000000080000038400000000000200000021000000000000800004044000000000000000000e100
  | 8, 7 => 0x8a08000000000004000000c2000000101100000002a080000000484000000000002000000610000000070800000015440000000000000000006100000000108000000048404000002420000000161000000003080000000000040000000002000000a100000000b08080000200400000002c20000000000020000007080000000584000000000002000000000000000010800000001840000002022000000012100
  | 8, 8 => 0xb08000000420400000000000000000551000000000000800000584000000202200000010d100000000000080000324400000002c200000000000100000030800000015040000002022000000002101000000b08000000420400000000000200000000010000080880000000184000000000004000000000200000000008000000000800000000020000000002000004008000000200400000002c2000000054100
  | 8, 9 => 0x1002000000055100000000000100000100400000008020000000000020000040080000000584040000004202000010c100000000b080000000000040000100200000000000100000000000000000000800001022000000000002000006488000000048400000010020000000c9100000006208000000000000000002c200000000000200000000008000005840000000802000000101100
  | 8, 10 => 0x3080800000000000000014200000000000000000050800000001840000001002000000000000000000308000000420400000022a20000000000020000000000800002004000000000002000000000000000070800000000000000002182000000012100000000000080000058400000012820000000811000000000000800000000040000014200000008010000000000008000000840000000142000000016100
  | 8, 11 => 0x4288000000000004000000c20000000401000000000001000000084040000000002000009510000000000010000010040000000000040000000001000002008000000000004000021a200000000e10000000050800000004840000000000020000000002000002008000000058404000001c2020000000002000004208000000038400000001c200000000000000000000008000000000400000142000000094100
  | 8, 12 => 0x70800000000000400000142000000000001000000000080000100400000000c202000000a100000008088000000000004000010a200000000e100000000b0800000002840000000000020000000001000000000080000000004000008020000000d5100000000b08000000000004000001420000000021000000000001000000484000000000004000000000200000000010000043440000002022000000040100
  | 8, 13 => 0x6208000000454400000001c200000000000200000000010000032040000001aa200000000a10000000070800000000000400001022000000002100000000000080000028400000002c202000000e10000000050800000005840000000000000000012100000000708000000008404000000000000000121010000007080000000000000000000000000009510000000090800000002840000000000040000012100
  | 8, 14 => 0x100000048400000022a20000000c41000000003080000001004000000024200000001610100000000008000000000800000000000000101100000000908000000048400000000000000000d51000000003080000000384000000000002000005510000000050800000000840000000000020000000001000000000080000008404000022a2000000000001
  | 9, 0 => 0x800000000000000000002000000000100000000008000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_119 roots_119 9 s ws hint
  | 1 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 2 => checkCutEntry dom_111 roots_111 7 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 2 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 0 = true)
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
private theorem z6_128 : ∀ i, 128 ≤ i → i < 139 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 128 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 139 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128))))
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
private theorem z7_800 : ∀ i, 800 ≤ i → i < 815 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 800 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 815 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split z7_144 (range_split z7_160 z7_176)))) (range_split (range_split (range_split z7_192 (range_split z7_208 z7_224)) (range_split z7_240 (range_split z7_256 z7_272))) (range_split (range_split z7_288 (range_split z7_304 z7_320)) (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384))))) (range_split (range_split (range_split (range_split z7_400 (range_split z7_416 z7_432)) (range_split z7_448 (range_split z7_464 z7_480))) (range_split (range_split z7_496 (range_split z7_512 z7_528)) (range_split (range_split z7_544 z7_560) (range_split z7_576 z7_592)))) (range_split (range_split (range_split z7_608 (range_split z7_624 z7_640)) (range_split z7_656 (range_split z7_672 z7_688))) (range_split (range_split z7_704 (range_split z7_720 z7_736)) (range_split (range_split z7_752 z7_768) (range_split z7_784 z7_800))))))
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
private theorem z8 : ∀ i, 0 ≤ i → i < 592 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 (range_split z8_112 z8_128)))) (range_split (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)) (range_split (range_split z8_208 z8_224) (range_split z8_240 (range_split z8_256 z8_272))))) (range_split (range_split (range_split (range_split z8_288 z8_304) (range_split z8_320 z8_336)) (range_split (range_split z8_352 z8_368) (range_split z8_384 (range_split z8_400 z8_416)))) (range_split (range_split (range_split z8_432 z8_448) (range_split z8_464 (range_split z8_480 z8_496))) (range_split (range_split z8_512 z8_528) (range_split z8_544 (range_split z8_560 z8_576))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 39 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 7 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 39 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282362880284039005862603820338544768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [4, 11]⟩, ⟨.and, [5, 12]⟩, ⟨.or, [9, 13]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [0, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_100930__k11_aux

theorem PEqualNP.Outside.V_meta_100930__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282362880284039005862603820338544768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282362880284039005862603820338544768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_100930__k11_aux.upper, PEqualNP.Outside.V_meta_100930__k11_aux.lower⟩
