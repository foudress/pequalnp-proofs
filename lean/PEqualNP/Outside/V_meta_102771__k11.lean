import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_102771__k11_aux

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

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xffffaa00cc000000ffffaa00cc000000ffffaa00cc000000ffffaa00cc000000
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffffffccccccccccffff0000cc000000ffffffccccccccccffff0000cc000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xffffaa00ec00a000ffffaa00ec00a000ffffaa00ec00a000ffffaa00ec00a000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xfcfcfcfcfcfcfcfcec00a000ec00a000fcfcfcfcfcfcfcfcec00a000ec00a000
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xfffcfffcfcfcfcfcaa00aa00a000a000fffcfffcfcfcfcfcaa00aa00a000a000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffffccccccccccffffaa00cc000000ffffffccccccccccffffaa00cc000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffffff0f0f0f0f0ffffaa00a000a000fffffff0f0f0f0f0ffffaa00a000a000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffffcfcfcfcfcffff0000cc000000fffffffcfcfcfcfcffff0000cc000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffcfcfcfcfcffffaa00ec00a000fffffffcfcfcfcfcffffaa00ec00a000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_59
def pairsG : List (Nat × Nat) := [(9, 41), (10, 26), (11, 27), (11, 43), (16, 48), (17, 49), (18, 26), (18, 50), (19, 27), (19, 51), (24, 26), (24, 56), (25, 27), (25, 57), (32, 48), (33, 41), (33, 49), (34, 50), (35, 43), (35, 51), (40, 41), (40, 56), (42, 43), (42, 58)]
def r1sG : List Nat := [9, 10, 11, 11, 16, 17, 18, 18, 19, 19, 24, 24, 25, 25, 32, 33, 33, 34, 35, 35, 40, 40, 42, 42]
def r2sG : List Nat := [41, 26, 27, 43, 48, 49, 26, 50, 27, 51, 26, 56, 27, 57, 48, 41, 49, 50, 43, 51, 41, 56, 43, 58]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [38564698593840, 20938555469850, 38530472095785]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f00000000f0f00000f0f0000f000f000f000f00c0c0c0c0c0c0c0ca0a0a0a0a0a0a0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc000003ff0f03c0fce03ce0db32d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffeab9ab7ff6f4bd4fce17ce5db32d
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_59 == dom_59) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 6 := by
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

theorem low_59 : Lower dom_59 roots_59 goal_59 6 := S_59.noCircuit

namespace S_122
def pairsG : List (Nat × Nat) := [(2, 66), (10, 26), (10, 74), (16, 48), (18, 26), (18, 50), (18, 82), (24, 26), (24, 56), (32, 48), (34, 50), (34, 98), (40, 56), (40, 104), (42, 58), (42, 106), (64, 66), (72, 74), (72, 104), (80, 82), (80, 112), (88, 90), (88, 120), (96, 98), (96, 104), (96, 112)]
def r1sG : List Nat := [2, 10, 10, 16, 18, 18, 18, 24, 24, 32, 34, 34, 40, 40, 42, 42, 64, 72, 72, 80, 80, 88, 88, 96, 96, 96]
def r2sG : List Nat := [66, 26, 74, 48, 26, 50, 82, 26, 56, 48, 50, 98, 56, 104, 58, 106, 66, 74, 104, 82, 112, 90, 120, 98, 104, 112]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [96939026821146, 96937718198376, 26467205923354, 19973215367194]
def xsM : List Nat := roots_122.map (· &&& dom_122)
def goalM : Nat := goal_122 &&& dom_122
def NN : Nat → Nat
  | 5 => 3
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x53eefe433175902124ac2c94
  | 6, 0 => 0x53eefe43
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x14001400140014001400140014001400808080808080808080808080808080d050505000000000505050500000000a0a00000a0a00000a0a00000a0a00010101010101010101010101010101010028002800280028002800280028002d050505050505050000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x11e4163d42c6885
  | 6, 0, 0 => 0x47905
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 123 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x66f186ffcce2380fe001e007e000cc77e6439e7ff0000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x166f196d50cc23d4ff289e15fe8abccf7a6439a7ffa845
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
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

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xcccccccccccccccc0000000000000000cccccccccccccccc, 62)]]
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
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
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
  scr dom_122 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_122 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_122 roots_122 goal_122 7 := by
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

theorem low_122 : Lower dom_122 roots_122 goal_122 7 := S_122.noCircuit

theorem low_63 : Lower dom_63 roots_63 goal_63 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0f0f0f0f0f0f0, 9, 13)] (by decide +kernel) (by decide +kernel) low_59

namespace S_95
def pairsG : List (Nat × Nat) := [(2, 66), (3, 67), (4, 68), (5, 13), (5, 69), (6, 70), (7, 15), (7, 71), (9, 13), (10, 26), (10, 74), (11, 15), (11, 27), (11, 75), (12, 13), (12, 76), (14, 15), (14, 30), (14, 78), (18, 26), (18, 82), (19, 27), (19, 83), (20, 84), (21, 29), (21, 85), (22, 30), (22, 86), (23, 31), (23, 87), (24, 26), (25, 27), (25, 29), (28, 29), (28, 30), (28, 92), (64, 66), (64, 68), (65, 67), (65, 69), (72, 74), (72, 76), (73, 75), (73, 77), (80, 82), (80, 84), (81, 83), (81, 85), (88, 90), (88, 92), (89, 91), (89, 93)]
def r1sG : List Nat := [2, 3, 4, 5, 5, 6, 7, 7, 9, 10, 10, 11, 11, 11, 12, 12, 14, 14, 14, 18, 18, 19, 19, 20, 21, 21, 22, 22, 23, 23, 24, 25, 25, 28, 28, 28, 64, 64, 65, 65, 72, 72, 73, 73, 80, 80, 81, 81, 88, 88, 89, 89]
def r2sG : List Nat := [66, 67, 68, 13, 69, 70, 15, 71, 13, 26, 74, 15, 27, 75, 13, 76, 15, 30, 78, 26, 82, 27, 83, 84, 29, 85, 30, 86, 31, 87, 26, 27, 29, 29, 30, 92, 66, 68, 67, 69, 74, 76, 75, 77, 82, 84, 83, 85, 90, 92, 91, 93]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [97955790603330, 97955504538180, 12477351478338]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000ffff0000ff00ff0000000000ff00ff00f0f0f0f000000000f0f0f0f0cccccccc00000000ccccccccaaaaaaaa00000000aaaaaaaaffffffff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xff00ffff80000f0f0fc007ff000000e3f87c0fc000003c7f3ee3cccc1b36039daffff000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff00ffffa1200f0f0fd52fff48aaaaf3f87c9fc55554fc7f3ee3cccc3b36179daffff82ad4a4b7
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_95 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_95 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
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

namespace S_111
def pairsG : List (Nat × Nat) := [(2, 66), (3, 67), (4, 68), (5, 13), (5, 69), (6, 70), (7, 15), (7, 71), (9, 13), (9, 41), (10, 74), (11, 15), (11, 43), (11, 75), (12, 13), (12, 76), (14, 15), (14, 78), (33, 41), (34, 98), (35, 43), (35, 99), (36, 100), (37, 45), (37, 101), (38, 102), (39, 47), (39, 103), (40, 41), (40, 104), (42, 43), (42, 106), (44, 45), (44, 108), (46, 47), (46, 110), (64, 66), (64, 68), (65, 67), (65, 69), (72, 74), (72, 76), (72, 104), (73, 75), (73, 77), (73, 105), (96, 98), (96, 100), (96, 104), (97, 99), (97, 101), (97, 105)]
def r1sG : List Nat := [2, 3, 4, 5, 5, 6, 7, 7, 9, 9, 10, 11, 11, 11, 12, 12, 14, 14, 33, 34, 35, 35, 36, 37, 37, 38, 39, 39, 40, 40, 42, 42, 44, 44, 46, 46, 64, 64, 65, 65, 72, 72, 72, 73, 73, 73, 96, 96, 96, 97, 97, 97]
def r2sG : List Nat := [66, 67, 68, 13, 69, 70, 15, 71, 13, 41, 74, 15, 43, 75, 13, 76, 15, 78, 41, 98, 43, 99, 100, 45, 101, 102, 47, 103, 41, 104, 43, 106, 45, 108, 47, 110, 66, 68, 67, 69, 74, 76, 104, 75, 77, 105, 98, 100, 104, 99, 101, 105]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [12263761724429, 80462102741580, 106850851570280]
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
  | 0, 0 => 0xfc00ffffc000003f0ff003ff000000f0fc3c0fc0000cce3b3ce3e38c00db43bdaffff000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe40ffffc120093f0ff497ff48492af0fc3c9fc2495cce3b3ce3e38c55db57bdaffffaab6aa4b7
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

theorem low_123 : Lower dom_123 roots_123 goal_123 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 40, 41)] (by decide +kernel) (by decide +kernel) low_122

namespace S_125
def pairsG : List (Nat × Nat) := [(4, 68), (5, 13), (5, 69), (9, 13), (9, 41), (12, 13), (12, 76), (16, 48), (17, 49), (20, 52), (20, 84), (21, 29), (21, 53), (21, 85), (24, 56), (25, 29), (25, 57), (28, 29), (28, 60), (28, 92), (32, 48), (33, 41), (33, 49), (36, 52), (36, 100), (37, 45), (37, 53), (37, 101), (40, 41), (40, 56), (40, 104), (44, 45), (44, 60), (44, 108), (64, 68), (65, 69), (72, 76), (72, 104), (73, 77), (73, 105), (80, 84), (80, 112), (81, 85), (81, 113), (88, 92), (88, 120), (89, 93), (89, 121), (96, 100), (96, 104), (96, 112), (97, 101), (97, 105), (97, 113)]
def r1sG : List Nat := [4, 5, 5, 9, 9, 12, 12, 16, 17, 20, 20, 21, 21, 21, 24, 25, 25, 28, 28, 28, 32, 33, 33, 36, 36, 37, 37, 37, 40, 40, 40, 44, 44, 44, 64, 65, 72, 72, 73, 73, 80, 80, 81, 81, 88, 88, 89, 89, 96, 96, 96, 97, 97, 97]
def r2sG : List Nat := [68, 13, 69, 13, 41, 13, 76, 48, 49, 52, 84, 29, 53, 85, 56, 29, 57, 29, 60, 92, 48, 41, 49, 52, 100, 45, 53, 101, 41, 56, 104, 45, 60, 108, 68, 69, 76, 104, 77, 105, 84, 112, 85, 113, 92, 120, 93, 121, 100, 104, 112, 101, 105, 113]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [23473626366989, 48761234337833]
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
  | 0, 0 => 0xfc000fffc000000ff00000fff8003c3cfc03f01e0000038f8e3e67e333203986e47bffffc00000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfeaa8fffd54e424ff0124dfff804bc3cfc8bf21e89555f8f8ebe6fe33322798ee4fbffffe49082445
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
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

theorem low_126 : Lower dom_126 roots_126 goal_126 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x50505050505050505050505050505050, 64, 68)] (by decide +kernel) (by decide +kernel) low_122

namespace S_127
def pairsG : List (Nat × Nat) := [(2, 66), (3, 67), (4, 68), (5, 13), (5, 69), (6, 70), (7, 15), (7, 71), (9, 13), (9, 41), (10, 26), (10, 74), (11, 15), (11, 27), (11, 43), (11, 75), (12, 13), (12, 76), (14, 15), (14, 30), (14, 78), (16, 48), (17, 49), (18, 26), (18, 50), (18, 82), (19, 27), (19, 51), (19, 83), (20, 52), (20, 84), (21, 29), (21, 53), (21, 85), (22, 30), (22, 54), (22, 86), (23, 31), (23, 55), (23, 87), (24, 26), (24, 56), (25, 27), (25, 29), (25, 57), (28, 29), (28, 30), (28, 60), (28, 92), (32, 48), (33, 41), (33, 49), (34, 50), (34, 98), (35, 43), (35, 51), (35, 99), (36, 52), (36, 100), (37, 45), (37, 53), (37, 101), (38, 54), (38, 102), (39, 47), (39, 55), (39, 103), (40, 41), (40, 56), (40, 104), (42, 43), (42, 58), (42, 106), (44, 45), (44, 60), (44, 108), (46, 47), (46, 62), (46, 110), (64, 66), (64, 68), (65, 67), (65, 69), (72, 74), (72, 76), (72, 104), (73, 75), (73, 77), (73, 105), (80, 82), (80, 84), (80, 112), (81, 83), (81, 85), (81, 113), (88, 90), (88, 92), (88, 120), (89, 91), (89, 93), (89, 121), (96, 98), (96, 100), (96, 104), (96, 112), (97, 99), (97, 101), (97, 105), (97, 113)]
def r1sG : List Nat := [2, 3, 4, 5, 5, 6, 7, 7, 9, 9, 10, 10, 11, 11, 11, 11, 12, 12, 14, 14, 14, 16, 17, 18, 18, 18, 19, 19, 19, 20, 20, 21, 21, 21, 22, 22, 22, 23, 23, 23, 24, 24, 25, 25, 25, 28, 28, 28, 28, 32, 33, 33, 34, 34, 35, 35, 35, 36, 36, 37, 37, 37, 38, 38, 39, 39, 39, 40, 40, 40, 42, 42, 42, 44, 44, 44, 46, 46, 46, 64, 64, 65, 65, 72, 72, 72, 73, 73, 73, 80, 80, 80, 81, 81, 81, 88, 88, 88, 89, 89, 89, 96, 96, 96, 96, 97, 97, 97, 97]
def r2sG : List Nat := [66, 67, 68, 13, 69, 70, 15, 71, 13, 41, 26, 74, 15, 27, 43, 75, 13, 76, 15, 30, 78, 48, 49, 26, 50, 82, 27, 51, 83, 52, 84, 29, 53, 85, 30, 54, 86, 31, 55, 87, 26, 56, 27, 29, 57, 29, 30, 60, 92, 48, 41, 49, 50, 98, 43, 51, 99, 52, 100, 45, 53, 101, 54, 102, 47, 55, 103, 41, 56, 104, 43, 58, 106, 45, 60, 108, 47, 62, 110, 66, 68, 67, 69, 74, 76, 104, 75, 77, 105, 82, 84, 112, 83, 85, 113, 90, 92, 120, 91, 93, 121, 98, 100, 104, 112, 99, 101, 105, 113]
def mpG : Nat := 0x1fffffffffffffffffffffffffff
def pool6G : List Nat := [97955504538180, 98054576803113, 50677953343514, 97955790603330, 50676974301210, 12263761724429, 40772311915056, 96955063223362, 106850583134824, 97956949213722, 98055735095322, 24387010636080, 107035067357744, 97956953073933, 12477351740482, 23473626366989, 42979925105200, 97956951042317, 12195042247693]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 6 => 35
  | 7 => 513
  | 8 => 539
  | 9 => 45
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xff3698dffc8b59b2f67313e6f4b15ba1f3f4aba0f2d2219ce7cb6f04e704dad0df4548b4c405e489b96108cfb7de0f00b61d2d28b1c02771ab67c858a7b2343a8cdb9e1986a308237d5b273a796d2438789afcba6805a849605dd7ca40bddeb140649c0b38c22ed53701c371329bab852aa3186717f6bf5a0f26d4f20b94be8b0afe86b2077d83d403eb20ac
  | 7, 0 => 0x20d44a1520b904b81f951b0b1e6fda161e4bb9171cfaceec1cf51ab41cd9d5571cbc460c1caf01861c8e841f1c5e9a9f1c1b4f211baa94c31b6db82a1a609bfb19574436191b9f8b19011df917f2add5178e88c9173fb097163e723d15c9631713feeb2a13b60eb11385109f137d159a13608136134c178f1164664f0f8507840f3ec5f50e9ae28d0e7231730e1c378c0e150fb00df55ab60cd661dd0c3a54940b54e87e0b4507a70af91c830a8a9ccb0a3f68350a35e04f0983b5a90926aba6089a90f10891d3ec072f7f9a06d022140693111504d04f7504cf7e760313303702f837d302f1115b024a685701f65bcb01c8edaf01c0a2e70127e61400c659e6
  | 7, 1 => 0x3a676995395d73d237ccf3823760f95236ae23583698b3b8367e9fd2364a85543601a23235c8ed5935bd43ca34b1ebf2347ab70e33a2557d338ca3333315346132c06a06328181fc3233e70f31fa49f931d426d331b1172130c1874830833300307d7e7c30298b252f3605002f1cdf502ec860f22ea2529b2e2d98992e1b1a982dd1e7c02d4dbab22d0d35552cc663a72c46766c2ba205482b92157d2b4459db2a6e6cd029e34875293cc1c1293bf0c228f4c9af28f0bc2c28e7344628c575b728a985ec287b3a16285c4dd92829122c27f85c1027e6dd352757fe68274327e32604191425ea26432449b05c23daaaca22ee679722bed4602277646122508b89
  | 7, 2 => 0x5e3963ff5e0501665ca815a85c5e68305c5e381e5be1c1aa5bc1c96e5a25d20556f8a74456832d6154ff0d6654f92f25547a415053e2c52953be1ef952ab4345521abe455171bdfd5044b8934fdeef984edadf1c4deb8f024daf738d4d9065bf4ceeeee84cdeec904cafc42b4c0a31dc4b4d97c54af7ca634af492384a77870c49fd1e3349a7cb77497a9c3e48471d1647bfe5134776b23b472b46ac471a17ac46f854c646b47d9d46064759459b6cdd44902830446036eb43f0fb04434e2aa4428bfec1428814b94286ca784201beb64128b85840cb0ceb40b0f8cf40615e6b3e466f023d6d90453d57ec1e3d306db33c766e513c0b48e53bac22e33af7f12a
  | 7, 3 => 0x7e738c597d172f8c7d16a8c67c867c877c674eb07b6994847b4e4f277b4e07a07b3cfa317b0f8c157aa391e579f31e1879bc33b4797f6d9578c7fc7178804a33776d562d76f25705768628ac760302997516bf6673ec8ea57372886071d4fb06715faa2e713c407e708c04e0706e7105703d20ac6f61bd9c6ee49ddb6ece9a516e86f26e6e3170506e295eb96d9f73646cf2dada6cf2899a6c0254856b828e3b6b2975c86b12ba756afe209f6af397156aef6af06a8fa54c6a7750716983ba1367dfa94067a33ad967479495665459e065a3f96a64e7d4c5645fe74f63f6989a638adff9636865346275a1f861c4ca09610723526105ed17603d677f5f403758
  | 7, 4 => 0x9b7673659b0d9c679a552cae9a3e72399a1ae87b99ffa31e998ff080995eda829871d748979656a29787e5309748622596c5f82596c5a9eb96bb7341965f42d896416d52957fab2194b4569094b35c5a944781f6938751269113a2ba90864efd9031877b8fd751e68f8fbb278f4736618ee76eb08d4c72af8d32f1478d30e9e78c8f94688c4661908ac96ee18a89fb0789f3052f898c180c896d434e88db1f0e884a06e7881f9cfd880cee8687c5dd09875bae1686e9adc2868b433b85caad4c848fffeb848f9194847892e484554d6183b3d10983af9dc3834dc40282f8a7a782e6b64881fd568a8168d1ec8159c9f080b0623380761e007f6653577eeebb76
  | 7, 5 => 0xbe86551cbdd6c696bda6d551bd5d6366bd3adb21bb623642bb3418a8babbfff4b986a9a2b9279b05b8d0c4b4b89a4bd5b7ae08a2b77e0a4fb777c4cfb754e947b736e016b5a4d64fb55bb435b45b3c1bb362808cb17be717b16276e4b11e3baab11cd10caff6235baff5525cafdf39f1afaa1dc6afa095e0af24759cae999dc1ae536968adf88a58adc0bf04ad06c62fac9d4b7eac5bd2c7ac16f3faac1622fbabcaee65abbdb91cab40e85faaf7b587aad7c162aa1d5a1ca8f8dfb4a8984b13a6f7308ba6a8f0bfa5eb437ea52e01a8a5079c5ca40fe6ada3120dc9a2d4b0bba0d0ad3ba01091ea9f73db939f25729f9ef5815a9dede79d9d8b78239d39eba5
  | 7, 6 => 0xd98405e5d975849ad969bdaed82b1f97d79fc674d7547389d74b9fccd65b3f0fd61e9a62d5d00441d59440b6d44bf036d41b73c1d40d082cd3a72901d3a10dfcd3984e2ad2c8d0b7d202a09cd1b51155d1b12bfdd0e5cc5ed0563805d0298d22d02833bad01cb6e7cfc1de9bcfb91ec9cf144095cf007eb0ced644e2ce708fc6ce30afc8ce143b7dcde4a846cdd53e1bcdd1fc9ccc8f832ccc478247cbeeca11cbb81a26cb214f4fc9f7080bc963e4c0c945605bc861f688c7b683f0c7846e85c5bbbe75c5baed76c56630fac4ffd09cc47e3942c42598aac3e2fa20c3a53f24c2d8d9ffc2c13aa4c1dcdf04c19019f2c18604b2c059c81fc047c27ec033dd35
  | 7, 7 => 0xfe8e9fb3fe172c6afd3b8b21fd1ec5d8fc5978d2fb0291e7fac0a2e2faa06856f973ffa9f9573119f8d54773f4f61812f494a606f48dc47df3b2c976f2d47587f11ab34ef0b3f493ee587d50edb1d2a7ecfd6279ec84cd3debc951a7eb9028f0eb85c85feb59dbd0e9d2a346e95de944e92f0392e8a85c02e8a59ddce84f7ceae81538b7e7e1bd1ee776c717e5d3c32de4fa7372e4d7559fe4b5c37de485ba91e3d9d697e3aa4360e29b2344e25b2778e21090ece1843e2ce02ea024dfdd4bbcdf0df2f6deea97d0de1a2cf5dda7b50cdd8c6fafdd4a099fdbef145fdbb46fdbdb33a2eadb2d4183dae8fa02da7d8061da78f9f4da222d67da17b84ad9ec8cf9
  | 7, 8 => 0xfef49eac
  | 8, 0 => 0x21fceae3211ed87820d44a15209f67772073dbac1f598dcd1f233dd11d29cf891cf51ab41bfa5e071bcad3701b7a5e6c1b37b0251afe2ed51ac0a6871a69146e19adf713194af0fa19056fde18d249fc168f19c11634e8be1526407d14e4c6381472a59a13e03d4013b9b29913b0aa6913741cbf12afea60127e0843120d0f3e12034bf411aa665d1147512f10fb98ac10cf47f7105fae6e100673930fd78a7a0dcb36fc0dadfa5a0d1f0d050ca67d530c96cc030c5d09e50bfe0a830b0609310ab35a530a79ceff0a6e173a0a39349c0a332f510a1fa6d6072f7f9a05133d1404e2615e039fa6b5030b9f2e02c61e3b029f3d03011ae94c0028e6e6002734cd
  | 8, 1 => 0x39b9f0063958a0f3394fb8b4392c4c5d37db8c59379bce5137933a5537839df336c21e2336b8da2f3665029135d682b2351f28e73517af45342ef2dd3415ef493380ffa7333debc0326090e2321af59831b1172131a90883316461b0315b8c383157935130f8a76830ef0df930be63352f407caf2efa42272ed6cecf2ecb0af82ecb07db2e8161812dc2dfc42d85324f2d5eedfb2cfa0dc62c6412602c54b4db2c07c3d52b7606152b57d14a2b1fd4852adb030f2a92cbe42a4383fa2a23fcd82a134ad929cf964b2993b03c28e43b1e28d33cda27b71d74277001772629e4ba2603f20d25eb3ab6252c39f925050bbd24582c8423d66c0123c8f7f1224ab559
  | 8, 2 => 0x5df314645d220a4f5cf92bd15ccd19515c99a7b05c5f392f5c5e68305c13339a5c09abb45b104e755ab1743c5a659f515a3189ca58d9d41758afec955709eed6555817c954faa4b652f4ce4052d9dbb352c743405288adbf5287781551b693ab4fd860234fb656414f3dc68f4ef8d9b44d1f0d0a4b7de22048c49ed04881287347aa8650479eb2bf4747e7a84729fcca46a7880d467d24f3465f8381462e36a145c7f056454ab35b44e8ce4a44cc331244a1f9124328eb01431145a44273a13c4210a9cf416b83fa4129e34b40bb7374404bf1993ee651823ea9d6383e70b6583dc259163d421e443d4090303cd658e83bef7fd43b6409d33b20111c3ac24054
  | 8, 3 => 0x7680845375ae762f75a3384475799391756a51b37506df3b744b2fc673f2d57473ed845973d65445739aba4d737e3fee72f0848b716e180b7168e6707135a93b712e11c7709f29e0709007b36efb5b9c6ece9a516e9f6f316e99fac66def1a866ddf9bf86ddf391b6d7021b16ce1db266ccba2d86ca5b7746c3fb0cc6c2af9786c21c35c6b6945db6aef6af06aad1ab569c6793a69a020e96990f25067c3833566a00faf6633c4bb661c891c65a9e55465a3f96a6589e6d0657e3cb1639ff5ea62e4a8246256236e623d59bb61da8d7c61c4ca0961aab76f616e6cfb615fcb7161437d3a60de9ed75fe8db155ed814615ec4e5225e76f40d5e46c38d5e10b92b
  | 8, 4 => 0x8e158a828d8d8c8c8cf9d90f8ca426748bf9ac1f8b46ae338b44b64e8b313f378af104c38addefd28a59084f89a28962887fc3178836d17687d44ae6878f7c00873e4523873a781286b3f4e8869920c38679d8ee863e8dca85618e7784a4eb098494356b845f52cd84554d618379858d834f78638319792382912c5381fd568a81a96b4a81825f1680f8674380bf2f2980761e008059a252800a23d07eb1fcf27e439ce07e29b6107dbe67387cc55b347c5139427be7163e7be224367be06ce07b6994847b560a617b4f81ea7b34b1e67a7d51517a72d5957a4f05177a4dbe1a7a4a86af79eed83c79eac4a4789c2ad677a9b5ef7761408c775fe21d76f5200b
  | 8, 5 => 0xafb0ccd5af3dcd76ae5f719fae320383adb40031ac857047ac6a2aeaac4113c9aba938e9aba72f48ab8343f3ab5143c1aaab0016aa83b7faa90a9eb1a7b45779a7325707a69ea38aa6132c8fa5979a20a54897d8a53e5d47a51d260fa4b1058ea2dc573ea22ad984a1f93924a1893cd7a1227608a0cdf1f5a0580e3aa01ea3699fdffdca9f7083209d99e6009d5b548d9d4346a79c702a6a9a6fb1559a1ae87b99f3538199e605dd98ede31198a02c339856c76d971b78fa96bfd52d95f61702959819669579d74f9575775e95244d0693ef512a936e5d7d92e0a5cc92b76c1d924c0e4492251e76916cbbed913ca0a89089b0019016997d8f7e85b78f043918
  | 8, 6 => 0xd5a17579d57b2f68d56e1b5dd54d50f2d46d5c29d4029aa7d3261dd9d303e22ad134612bcfe6bf07cf7e006acf56029bce077de0cd75390ecd3d5fe9cb9ed109cb10881bcb0bf4d2caa8a944ca6f605dc9dc7472c963e4c0c949d226c8056c20c7d6cdfec7a1eb60c6d9260ec5c05a0ac56e85b2c4fea445c4c3a943c3a8c66bc397ce49c35c2706c1d0a481c1c7c6d9c01f313fc007f3c7be9151c1be3cff8dbdadf2e6bd919daabceb6dddbc99bf6dbc61b383bb73ec4ebaf6b536ba7e2584ba5dd02cb917cd8fb91526ddb8a6039ab7f3667ab77b7096b777c4cfb6e81122b398956eb36f1e86b359fd8cb3294770b2eae545b2b08fa7b21132e4b0def860
  | 8, 7 => 0xf2d80fa1f2806609f16dda4df1551f9cf0f93e04f0e506c5f0c94cbff0af7675ef83ac5cef463ff4ee5c5056ee4e9137ee18f3a5ed4cb68cec02065ceb9a0147eb94363ceb6e52dfe98d012ee90c618ae81538b7e7b46f4be7484ecae65117a9e60659a2e5b3348ae5439b84e4ee52bee3db6be9e39c45fae2699555e231d891e1e9a166e1b418c1e19a597ce11b01c6e02ff8c6dffc3c88dff6d8e6df7e4a35df632782df333469df3041e7deea97d0ded08536de635fcdde1a2cf5ddcd7784dd2676c2dcae7700db9cc1d4db22e5a3db1011a3d980a4dad96314cbd92f797bd90dbaecd909a4cbd8bf007fd866e599d76b586dd7575791d744e4e4d64c5e49
  | 8, 8 => 0xffdc5800ff8781e4ff42f187feda9194fea82cddfe1aa226fe02d276fdae81a5fd95197efd6648a9fcfd74c7fbd7cab9fbb7c077fa7fc083fa3b72c5fa15893bf9305a69f7705476f6ba45b7f65a6128f5e3b212f5d284e5f52ca743f50052a3f4a87c20f498f3c6f42190f3
  | 9, 0 => 0xf98822def7e6f7f4f4ea3e47f1b3c92fdec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2c2f82f95be137c31b777c4cfb398956eaa83b7faaa179779a11191f4904481bd85e9baae7be7163e6aa6156163e0daa35e7a48b84d8b8bdc4328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272a92cbe41b37b02519d9378512859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc00cc00cc00cc00cc00cc00cc00ffccffccffccffccaa88aa88aa88aa88ffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0cc33cc33cc33cc33cc33cc33cc33cc33aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffff0000000000000000
  | 0, 1 => 0xffffffffffffffffffff0000ffff0000ffffaa00ffffaa00aa00aa00aa00aa00ffff000000000000ffff000000000000ff00ff00ff000000ff00ff00ff000000aa00aa00aa00aa00aa00aa00aa00aa00ff00ff00ff00ff00ff00ff00ff00ff00ccccccccccccccccccccccccccccccccfff0fff0f0f0f0f0aaa0aaa0a0a0a0a0
  | 0, 2 => 0xfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ffffffffccccccccffffffff00000000ffff0000ffff00000000ffff0000ffffffffccccffffccccffff0000ffff0000ffffffffffffffffaa00aa00aa00aa00ffffffffffffffffff000000ff000000ff00ff00ff00ff00aa00aa00aa00aa00ff00ff0000ff00ffff00ff0000ff00ff
  | 0, 3 => 0xaaaaaaaaaa00aa00aaaaaaaaaa00aa00ffffff00ffffff00ffff0000ffff0000cccccccccccccccccc00cc00cc00cc00cccc3333cccc3333cccc3333cccc3333ffff0000cccc0000ffff0000cccc0000aaaaaa00aaaaaa00aaaaaa00aaaaaa00ffffff0000000000ffffff0000000000ff000000ff000000ff000000ff000000
  | 0, 4 => 0xffffccccccccccccffff0000cccc0000ff00ff00ff00ff00ee00aa00ee00aa00cccccccccccccccc3333333333333333ffffff00ffffff00ffffff00ffffff00ffffffffffffffffaaaaaaaaaaaaaaaaffff00000000ffffffff00000000ffffffff0000ff000000ffff0000ff000000ff00ff0000000000ff00ff0000000000
  | 0, 5 => 0xff00ff00ff00ff00ee00ee00ee00ee00cccccccccccccccc8888888888888888cccccccccccccccccccc0000cccc0000cccccccccccccccccc88cc88cc88cc88ff0000ffff0000ffff0000ffff0000ffffffffff0000000000000000ffffffffcccccccc33333333cccccccc33333333ff00ff00ff00ff0000ff00ff00ff00ff
  | 0, 6 => 0xffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000000000003333333300000000ffffffffff00ff00ff00ff000000000000000000ffffffff00000000ffffaaaa00000000ff00ff00ff00ff00ff000000ff000000ff00ff00ff00ff00ff00aa00ff00aa00f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0
  | 0, 7 => 0xff00ff00aa00aa00aa00aa00aa00aa00ffaaffaaffaaffaaffaaffaaffaaffaaffccffccccccccccffccffcccccccccc555555555555555555555555555555550000000000000000fffffffffffffffffff0fff0f0f0f0f0fff0fff0f0f0f0f03333333333333333333333333333333300ff00ff00ff00ff00ff00ff00ff00ff
  | 0, 8 => 0xffffffffffffffffffffaaaaaaaaaaaaffffffffffffffffffff000000000000aaaaaaaaafafafafaaaaaaaaafafafafffffffffffffffffff00ff00ff00ff000000ffff0000ffff0000ffff0000ffff00000000ffffffff00000000ffffffff000000000000000055555555555555550f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
  | 0, 9 => 0xffffaaaaaaaaaaaaffffaaaaaaaaaaaacccccccccccccccc0000000000000000ffffffffffffffffffaaffaaffaaffaaffffffffaa00aa00aa00aa00aa00aa000000ffff0000cccc0000ffff0000cccc11115555111155551111555511115555ffffccccccccccccffffccccccccccccfffff0f0f0f0f0f0fffff0f0f0f0f0f0
  | 0, 10 => 0xffffff00ffffff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f000f000f000f000ffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffffffffffffffffffffff00000000ffffffff000000000000000000000000fff0fff0fff0fff0aaa0aaa0aaa0aaa0ccffccffccffccff00ff00ff00ff00ffff00ff00cc00cc00ff00ff00cc00cc00
  | 0, 11 => 0xeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaffffccccffffccccffffccccffffcccccccc0000cccc0000cccc0000cccc0000aa88aa88aa88aa88aa88aa88aa88aa88ffccffccffccffccffccffccffccffccffff0000ffff00000000000000000000ffff0000ffff00ffffff0000ffff00ffaaffaaffaaffaaffaaaaaaaaaaaaaaaa
  | 0, 12 => 0xffffffffffff0000ffffffffffff0000030303030f0f0f0f030303030f0f0f0fffffffffffffffffccccccccccccccccffffff00ff00ff00ffffff00ff00ff000000ffff0000ff000000ffff0000ff00eeccaa00eeccaa00eeccaa00eeccaa00ffffffffccccccccffffffffcccccccccccccccc00000000cccccccc00000000
  | 0, 13 => 0xff00ff00ff00ffaaa0aaa0a0a0a0a0aaa0aaa0a0a0a0a0fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0aaaaaaaaaaaaaaaaaa00aa00aa00aa0055005500550055005500550055005500aaffaaffaaffaaffaaffaaffaaffaaffff00ff00f000f000ff00ff00f000f000fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
  | 0, 14 => 0xccccccccccccccccccccffffccccffff00550055005500555555555555555555555555555555555555005500550055005555555555005500555555555500550000003333000033330000ffff0000ffff0000000000000000aaaaaaaaaaaaaaaaffffffffff00ff00ffffffffff00ff00fff0fff0fff0fff0fff0fff0fff0fff0
  | 0, 15 => 0xffffffffffffffffff00ff0000000000ffffffffffffffffaaffaaffaaffaaffaaaaaaaaaaaaaaaaaaffaaffaaffaaffbbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaaffffffffffffffffeeeeaaaaeeeeaaaaeeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaa00005555000055555555555555555555ffccffccffccffccff00ff00ff00ff00
  | 1, 0 => 0xff00ff00ff00f000ff00ff00ff00f000fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f000003333000033330000333300003333f0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f500000000555555555555555555555555aa88aa88aa88aa88aa00aa00aa00aa00000000ff00ff00ff000000ff00ff00fffffffffff0f0f0f0fffffffff0f0f0f0
  | 1, 1 => 0xffff00ffffff00ff00ff00ff00ff00ffee00ee00ee00ee00aa00aa00aa00aa00ffffffffaaaaaaaaaaaaaaaaaaaaaaaa00000000000000003333333333333333aaaaaa00aaaaaa00aa00aa00aa00aa00ff00ff00fc00fc00ff00ff00fc00fc0000000f0f0f0f0f0f00000f0f0f0f0f0fee00aa00ee00aa00ee00aa00ee00aa00
  | 1, 2 => 0xf0f0f0f0f0f0f0f0f000f000f000f00000000000000000000000000ffffffffffaaffaaffaaffaaaaaaaaaaaaaaaaaaccccccccccccccccccffccffccffccffffff00ff00ff00ffffff00ff00ff00ffaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeef0f0f0f0f0f0f0f0fffffffff0f0f0f0ffffffff00000000aaaaaaaa00000000
  | 1, 3 => 0xffff0000ffff3333ffff0000ffff333333333333333333333300330033003300003300333333333300330033333333330000333333333333000033333333333333333333333333333333000033330000ccccccccccccccccffffffffccccccccaaaaaaffaaaaaaffaaaaaaffaaaaaaff11111111111111115555555555555555
  | 1, 4 => 0xfffffffffffff0f0f0f0f0f0f0f0f0fff0fff0fff0ffaaffaaaaaaffaaaaaaffaaaaaaffaaaaccffccffccffccffccffccffccffccff00cc00cc00cc00cc00cc00cc00cc00ccffffffffffffffffffffffffaaaaaaaaff00aa00aa00aa00ff00aa00aa00aa00ffffffff000000ffffffffff000000ff
  | 1, 5 => 0xfffffffff0f0f0f0aaaaaaaaa0a0a0a003030f0f03030f0f03030f0f03030f0fffffffffff00ff00aaaaaaaaaa00aa00ffccffccff00ff00ffccffccff00ff00eecceecceecceeccaa00aa00aa00aa00aaffaaffaaaaaaaaaaffaaffaaaaaaaaff00ff00ee00ee00ff00ff00ee00ee00aaafaaafaaafaaafaaafaaafaaafaaaf
  | 1, 6 => 0x55445544554455445544554455445544000000ff000000ff000000ff000000ffffffaa00aa00aa00ffffaa00aa00aa00000f000f0f0f0f0f000f000f0f0f0f0f000000000000000055ff55ff55ff55ff00330033003300330033003300330033aaaaffffaaaaffffaaaaaaaaaaaaaaaaff00ff00ffffffffff00ff00ff00ff00
  | 1, 7 => 0x3300330033003300ff00ff00ff00ffffff0000ffffffffffff0000ffff00000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a000000ff000000ff0000ffff0000ffffffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff0000000000000000ffffffffffffffffffffaaaaffffaaaa00000000ffffff0000000000ffffff00
  | 1, 8 => 0xffffffffffffffff5500550055005500ffffff00ffffff00aaaaaa00aaaaaa00aaaaaa00aa00aa00aaaaaa00aa00aa00cccccccccccccccccccc8888cccc8888ff00ff00ff00aa00ff00ff00ff00aa0000005555555555550000555555555555aaaaaaaaffffffffaaaaaaaaaaaaaaaaffffffffffffffffeeeeeeeeeeeeeeee
  | 1, 9 => 0xff00aa00ff00aa00aa00aa00aa00aa000000000000ff00ff0000000000ff00ffffff0000ffff0000aaaa0000aaaa0000f0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fc00000000333333330000000033333333ff00ff00ff00ff00cc00cc00cc00cc00aabbaabbaabbaabbaabbaabbaabbaabb000000ff000000ff00ff00ff00ff00ff
  | 1, 10 => 0xffff000000000000ffff55555500555555005555550055555500aaaaaaaaaaffaaffaaaaaaaaaaffaaff0000000000000000550055005500550000ff00ff00ff00ff55ff55ff55ff55ffffffffff00ff00ffffffffff00ff00ff00ff00ff0000000000ff00ff0000000000000000000000000000ffff0000ffff
  | 1, 11 => 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffffffffffffffffcccccccc00000000fffcfffcfffcfffcfffcfffcfffcfffc0000ffff000000000000ffff00000000ffffffffaaaaaaaaffffffffaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaafffff0f0fffff0f0fffff0f0fffff0f0ffaaaaaaffaaaaaaffaaaaaaffaaaaaa
  | 1, 12 => 0xff00ff00ff00ff00000f000f000f000f000f000f000f000fffffaaaaffffaaaaffffaaaaffffaaaa00000000555555550000000055555555f0fff0fff0fff0fff0fff0fff0fff0ff000000000f0f0f0f000000000f0f0f0fffffffccffffffccffffffccffffffccffffffffeeeeeeeeffffffffeeeeeeee
  | 1, 13 => 0xff00ff00ff00ff00ff00ff0000000000ffccccccffccccccffccccccffccccccffffffaaffffffaaffffffaaffffffaaffffffffffff0000ffffffff00000000ffffccccffffcccccccccccccccccccc0000000000000000ffffffff00000000ffffffffff000000ffffffffff000000ffffffffcccccccccccccccccccccccc
  | 1, 14 => 0xffffffffffccffccffffffffffccffccfffffffffff0fff0fffffffffff0fff033330000333300003333000033330000ffffff00ffff0000ffffff00ffff0000ffeeffeeffeeffeeffeeffeeffeeffee00000000ffff000000000000ffff000000000f0f00000f0f00000f0f00000f0f0000000000000000ffff0000ffff0000
  | 1, 15 => 0xffffffffffffccccffffffffffffccccffffffffffffaaaaffffffffffffaaaafffffffffffffffff0f0f0f0f0f0f0f003030303030303030303030303030303ff00f000ff00f000ff00f000ff00f000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00fff0f0f0fff0f0f0fff0f0f0fff0f0f0
  | 2, 0 => 0xffffffffffffffffcccc0000cccc000033333333000000003333333300000000ffffffffff00ff00ffffffff00000000ffaaffaaaaaaaaaaffaaffaaaaaaaaaafffffcfcfffffcfcfffffcfcfffffcfc0000ff000000ff000000ff000000ff0000000000ffffffff0000000000000000ee00ee00ee00ee00ee00ee00ee00ee00
  | 2, 1 => 0xff00aa00ff00aa00ff00aa00ff00aa000000cccc0000cccc0000cccc0000ccccfffffffffffffffffcfcfcfcfcfcfcfc00550055005500550055005500550055fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0ffffffffffaaffaaffffffffffaaffaa0000000000000000ccccccccccccccccff00ff00aa00aa00ff00ff00aa00aa00
  | 2, 2 => 0xffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00ffccffccffccffcccccccccccccccccc00005555000055550000555500005555eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaffffffffcc00cc00ffffffffcc00cc00ffffffffff00ff00ff00ff00ff00ff00ffffffffffffffffffffccccffffcccc
  | 2, 3 => 0xfffffffffffffffffffff0f0fffff0f011111111111111111111111111111111ffffccccffff0000ffffccccffff0000ffffffffffffffffcc00cc00cc00cc0033003300330033003300330033003300fffffff0fffffff0fffffff0fffffff0ffccff00ffccff00ffccff00ffccff000000ffff0000ffff0000000000000000
  | 2, 4 => 0xcccccccc00000000ccccccccffffffffffff0000ffff0000ffff0000fffffffffffffffffff0fff0fff0fff033333333333333330000000000000000ffffffffffffffffffffffffffff000000000000ff00ff0000000000ff00ff00ffffeeeeffffeeeeffffeeeeffffeeeeffffcc00ffffcc00ffffcc00ffffcc00
  | 2, 5 => 0xfffffffffffffffffafafafafafafafaffffffffffffffffffffffffccccccccff00cc00ff00cc00ff00cc00ff00cc00ffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0fc00fc00fc00fc00fc00fc00fc00fc00ffffffffcccc0000ffffffffcccc0000fffffffffcfcfcfcfffffffffcfcfcfc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2810061d0880180a0a01870020060286c1417008018321801824340060c86006090580180a040505c121360b01014030484d80a0a01824021560285014030484d80a040900c121160204006090080180a0f0500c120e60683006090580180a0405024100060281006070300180a040180802006
  | 6, 0, 1 => 0x288406090880180a04018bc5c0060281014031684d80a04018b022006028ac0609008018080a01824022a60202806290080180a0401824022860289c14030080180a040189812006028101403008958422001824160060289024030488d8440a01824020061088006090f80180a1e0500c12136
  | 6, 0, 2 => 0x660405024600060281064030484d80a041882460006
  | 7, 0, 0 => 0x14080a018248a0070001488030480486347000140803008e47000700014080a018b0460070001014030487c8400700014420a048048000700014080a049048000700014080a018247e00700014083e018242200700014083d0500c78007000ec0a041d02812017000143c030480470007000140803058e470007000146e03048046c007000101403048046a00700014080a0182426347
  | 7, 0, 1 => 0x1408500182416007000ec0a4f020280609700014080a018241c00700014080a01824264e7000141201200e08600700014084d0182422007000903218018240200700014080a0182498007000141403048049600700014080a01824940070001492040500c160070001414030490486007000141409118c0860070001414011c9008600700014900f0502402007000148e042302806097
  | 7, 0, 2 => 0x14083d0180470007000141403118e48600700014481804804800070005814030480486007000ec0a040500c16397000140809119007000700014085701824780070001414560480486007000140803178244600700014420a0182446007000101403049548400700150080a018247853700014080a118e48000700014080a01824a4007000144832018240200700014080304804a2007
  | 7, 0, 3 => 0xec0a0401824023870001408030497070007000141417048048600700014080a018b41600700014080a0187478007000140609118e086007000ec0a040500c0239700014080a019707200700014085b0380480007000141e0a01824785a700014b20a018240200700014360a04804800070002806091e10c840070001408030496070007000ec0a04018241638700064080a0182434007
  | 7, 0, 4 => 0x18414033000486007000140846050240240700014080a01994164e7000140832018241600700014c8040182416007000144818018244600700014140304804c6007000108803048048434700150080a018047253700014080a01988120070001408310182446007000ec0a0a048048043700184080a300048000700014080a2f8248000700014b603038048600700014bc0a0197416007
  | 7, 0, 5 => 0x14080a019a8720070281014693402402008000cc080a0182446007000101201200e084007000141403048688600700014085b0181c460070019c1a0a018241600700014360a018244600700014080a048448000700150080304804705370008414030480484007000101403049048400700014080a04804cc007000101409118c0840070001014011c900840070001408570180472007
  | 7, 0, 6 => 0xec0a0a01824464370000c12011c10c8400700014420a018243e007000140803049ac7000700184080a0198046007000140803049a87000700014080304804de34700014083a05024dc00700050140304804840070001414030484486007000141e0a01804725a7000ec0a041e8280601700014080a36824160070002806011c90c84007000141403049b08600700014080a019ac72007
  | 7, 0, 7 => 0x14080a01824ec007001c440030480486007000101403118e4840070001408460500c1223700014080a01824ea0070008414200182402007000ec0a040500c125c700014080a01824e800700014140304804e6007000141403049c88600700014360a01804004e70001408030e804700070001014560480484007001c4082004804800070001408703482402007000141e0304804705a7
  | 7, 0, 8 => 0xec080a0480480427001c40820018244600700014080a019f07200700014080a019ec1200700010b60303804840070006c14030480484007000ec0a040500ce439700014900405024160070001014170480484007000903003048048400700064080a0182478007000141403049e88600700014080a01824f20070001408780182478007000100609118e08400700014080a019dc02007
  | 7, 0, 9 => 0x140803048050200700014080a0900c122370001408030484c70007000ec14030480486427000ec0a040500c126b7000ec0a040500c126a70001014032f8248400700014740a0480486007001840a043c00c020070020008460500c1201700014080a3f80c1223700014080a0184c72007000ec0a0401824e43870001408031e0e47000700014080a01824fc00700014080a01824fa007
  | 7, 0, 10 => 0x14080a01a2012007000ec080a018244642700014083a050244600700064080a018047200700010140304844840070001408870182402007000149e0405024800070001492040500c7800700014080a4302446007000101403049b0840070001414032e8050a00700014080a420244600700014080a018250600700010140304868840070001408780182504007000ec0a040500c3a017
  | 7, 0, 11 => 0x14280a0182416007000ec0a040182478387000140803178240200700014080a0182482007000141403058e486007000101403049e88400700014080a01805184e7000ec0a040500c7839700014420a018241600700014080c018241600700014084401824163470001408570182516007000101403049c88400700014088a0182402007000640803048047000700014080a0480512007
  | 7, 0, 12 => 0xed2205020281201700014080a04a406000700014080304a3470007000140803048051e007000140609008e08600700014bc0a019747800700058080a0182416007000149204018047000700014080a018251c00700014080a01a34720070001014860480484007000141403008e48600700014080a018b478007001c40820018243e007000140609058e086007000ec0a040500c12137
  | 7, 0, 13 => 0x14360a018241600700014083d05004800070019c1a0a018247800700014084401824220070001408310182402007000101403048052c53700014080a0b8241600700014080a01a5472007000144818018241600700014080a01a5002007000152604018240200700014080a01994784e700014080a0188c7200700014c804018247800700014080304a4870007000ec32040500c12017
  | 7, 0, 14 => 0x140803168047000700014080a018053600700014084401824d8347000ec0a0a018241643700184080a0198016007000147a0a0180486007000ed34050202806017000141409119008600700014080a368247800700014080a0182532007000ec0a04018047238700014080a018253000700014080a048052e00700014080304a547000700014085b0181c160070001408030488c70007
  | 7, 0, 15 => 0x280080a018240200700014083d0500c4600700014c804018047200700014360a3400c02007000153e0a0182402007000ec0a0a0182402437000141403049708600700014bc032e804700070007814030480484007000101403058e4840070001408460500c120b700014080a018053c007000ec0a490202806017001500a040500c1213700014080a018053a00700014080a0180538007
  | 7, 1, 0 => 0x14083a22024020070019c1a0304804700070015014030480486537000100609008e0840070001408035200546007001c44220018240200700288080a0182520007000149004050247800700014080a3400cbe00700014080a0182422007000140803350e47000700014080332804704e70019c1a0a0180472007000101403008e48400700014080a5080c12007000100609058e084007
  | 7, 1, 1 => 0x141403049ac86007000141403049a886007000144818018243400700184360a019800200700014080304aa87000700014080a0e8048000700014080a0187c720070001408a9018240200700014080a018255000700014080a0182402a7700014080a530240200700014086d04804700070002812012010c8400700014080304a947000700014080a049a880007001c408200182416007
  | 7, 1, 2 => 0x2806091190c840070001490040500472007000ec080a018241642700014080a420240200700014080a048055c00700014083a0502416007000ec0a5e0500cba017000101409119008400700014080a430241600700014080a018255a0070001408ac01824160070001414030e8048600700014080a01825560070001408030487c70007000ec0a040500c5a01700014080a4202482007
  | 7, 1, 3 => 0x14140304ac486007000ec0a0401824d4387000ecce0d0500c120170001408030495470007000ec080a0182402427000101403049708400700014420a0182478007000149004048047000700014080a01874460070001408440182478347000140803049f870007000116003048048400700014080a018255e00700034140c0182402007000ec0a640200c1201700014080a0195472007
  | 7, 1, 4 => 0x58080a0182478007000156a040500c1200700010ae03048048400700014080a048056800700014080a01825660070001414030484c86007000ec0a040500c121f70001406091e0e08600700014280a0182478007000141a0a018b402007000141e0a018b4025a7000ec0a0a01824e44370001414031e0e4860070001408030380564007000ec0a04051b41201700014080a048c082007
  | 7, 1, 5 => 0x64140304804860070001014030e80484007000144818018247800700014f0030480486007000143003048056c0070003c140304804845a700014420a018047200700014080a019047200700014080a118c072007001840a140500c02007000101403049ac84007000101403049a88400700014081801824220070001408440180472347000143c0a018241600700064080a0480480007
  | 7, 1, 6 => 0x14280304804700070001408030480576ba70001406011c8e0860070001572040502460007000144812018240200700014085b0181c7800700014083d2200c0200700014360a018247800700010140304805700070001442030480470007000140803049047000700014080a018256e007000140809118c0700070001408011c90070007000ec0a48020281201700014080a0b82478007
  | 7, 1, 7 => 0x140803118e470007000ec080a01824e44270001014031e0e48400700058080304804700070001408460500c123c7002f814030480484007000140856048047000700014080a0488d7a007001840a040505c0200700014140304805780070001492040500480007000ec0a0a018247843700184080a019807800700064080a0182446007000140803048047000700014080a2b00472007
  | 7, 1, 8 => 0xec0a210500c12017000ec0a040500c12417000ec0a040500472407000140817048047000700014080a018258400700010140304b0484007000641e0a018240200700014360a018047200700014080a04844600070001014030484c8400700014140304a348600700014080a01b005c0070001006091e0e08400700014083d0500c160070001448180180472007000140803048057e007
  | 7, 1, 9 => 0x14080a01b104600700184080330004700070001408032f824700070001408c3018240200700014080a01868720070001408030481c2200700014080a1680480007000641418018240200700010f0030480484007000ec0a0a018047243700014140304a54860070001414030488c86007000ec0a040480480387001c4082001824780070001492040500c460070001436030480470007
  | 7, 1, 10 => 0x140803049b07000700014080a4302478007000141403168048600700014080a0184472007000140803048687000700150080a018241653700014080a0182592007000140803048059000700014bc0a2e8048000700014080a018258e0070001408460500c0239700014080a019b072007001c40a040182422007000ec0a03048047043700014080a018258c00700014c804018258a007
  | 7, 1, 11 => 0x2806090590c84007000141e040500c121370019c1a0a0480480007000ec0a040182446387000140844018740234700014080a019c872007000ec080a018247842700014080a018240c00700014083a050247800700014c80404804800070001408030484470007000ec0a040500c4639700014920f0500c020070001006011c8e08400700014085701824160070001408460182402387
  | 7, 1, 12 => 0x14bc0a01974460070002806090090c8400700014080a01824d4007000ec0a042d80c0e01700014085b0181cb8007000ec0a1b0500c1201700014140332804864e700014080a0187416007000140803049c87000700014080a018b446007001c40820018047200700014085b2800c0200700014080304b28160070001408093510070007000141e0a01824165a7000ec0a240c00c12017
  | 7, 1, 13 => 0x1014030488c840070001414030487c86007000ec0a040500c121a700014140304805a05a700014080a018259e00700014080a2b0740200700014c8040182446007000104003048059c007000ecc2040500cc0017000ec0a040500cbe097000140803049e87000700014146d048048600700015720a018259a0070001408cc04804700070001014033000596007000140609350e086007
  | 7, 1, 14 => 0x14c80f0182402007000101403168048400700348080304805a2007000ec08030480470427000148e040500c1200700014083a04804700070006408440182402007000143c0a018247800700014080a3682446007000ec0a040500c12117000ec080a0180472427000ec0a040500c126c7000140886048047000700010140304a548400700014083a05004720070019c1a0a0182446007
  | 7, 1, 15 => 0x100609350e084007000143c0a018047200700014080a01874d8007000149004050244600700034140304805ae00700014080a01825ac00700064080a018241600700010140332804844e7000140878018241600700014080a01825aa007000149e040182470007000149e040500c720070017814032e80484007000ece2041000c1201700014080a01825a800700014080a01825a6007
  | 7, 2, 0 => 0xec0a040521812017
  | 8, 0, 0 => 0x36c080a0182402420040000a0f02028060900802000001d814080a0182478e00028101403048f07200800014080a01b681201004000080a01824023821002000000281006011c8e000e000283c080a018241600800015b2040500c1223004000e2040500c120121002000050236014030480401000028101403048050a008001840a040500c123c004000080a018240e012100200005020341403048f00100000064080a0182402007
  | 8, 0, 1 => 0x15c2040500c12010040000a0401b7c12011c002000056c83c14030480401000388101420018240200800014080a0182402d0004000000524810140300801c00042d8280609009080100070014080a018240200800014080a01b7c02390040000a040500c12de00802000050202830030482c010000001414030482c86007001c40a040500c121f0040000a046e828060900802000040500c1201210009d0000282806090090db8008
  | 8, 0, 2 => 0x14080a0182402e40040000a040538c06090080200061028100609008e001000028f81403048048600800014080d0182402380040000a240211006090080200061028101403008e40100002810140304805c400800014080a01824160029c00076540281014030480600005020280609009040100000014080a018251a007000ec0a040500c125d00c0000a040682806011c80200005021101403048f0010000001414030480486007
  | 8, 0, 3 => 0x14083e0500c1223004001d20502028060900802000001d81408030480470e00028100609008e47000800014080a01ba012010040000ae50200c12011c0020000502029ce03048040100002810140304805cc0080000076050202806011cb8000a040500c123c0016a0000002810140304a5400e0002b94080a0180472008000000a040500c12230038000a5e0202806091e00200005022b0140304804010006c81014030480484008
  | 8, 0, 4 => 0x19c0a0a0182402430040000a4902028060900802000050202806650482c01000028108803048047000800014080a01bac120100400000052f028065d00801c003b0281014036f824030000281006091180470008000ec0aea02028060900c000c2052f010140300802000051201014030482c0100002810880a01804720080019c0a04050240240004000000502028062d00801c000502028060900aec010000281014031180472008
  | 8, 0, 5 => 0x14085b2200c12010040000a040500c02390016a00000028101403328049ce0002978080a0180472008000000a640200c12010038000a04268280609118020000502028060905800690001d814080d0500c120180001408ee0500c12010040000aed02028060900802000000202806090590800e0002810140304805960080001572040500c12010040000a2402028060900802000050202806c0048040100076014080a0182402008
  | 8, 0, 6 => 0xec0a0478028060900c000ce0502028060911802000050200c12011c000b5000028101403048f086008000000a0401824d4380038000a040500cbe0900802000052f0100609008e00100038814080a018241600800014080a7780c1201004000006706828060900801c001602810140304804010000001014030480484007001c40a210500c12010040000a040500cca0900802000050202806090382c010001d9840a040500c12018
  | 8, 0, 7 => 0x14080a0182416002740000a040500c120108802000040500c1201213c80100002810740a018240200800014080a0182416380040000a040500c1201788020000502028d0033280401000020f814030480484008001c40a040500c12010040000a040500c12601e0020003b02810140304804730000281014860182402008000ec0ae502028060900c0000a040500c123c210020000002810146d0480400e0002828d0030480486008
  | 8, 0, 8 => 0x3dc0a040500c120100400100050202806011c8020000502028060900a58010007b014080a018240200800014080a0180472f50040014405020280609118020003b02810880a01824030001d8141403048048600800014085b0500c120b0040000a040500c12011c0020000502028d0030488c010000281014680181c02008000ec0a040500c122300c0000af4020280609008020008002b64080a048040100002811e60a0182402008
  | 8, 0, 9 => 0x141e040500c123c0040000a040500c0239210020000502028060900b5c010001d814bc040500c12018000000a040500c12550038000a1402028060900802000050202806093d0040100002811f00a0182402008000000a4802028120100380100050200c12011c002000612a0101403048040100002890080a018243400800014080a0180472430040000a042d8280609008020000502118140304804010000281014200182478008
  | 8, 0, 10 => 0x14080a0900c12010040000a040508006011c8020005402810140900900010000281006a404804700080001014680182402420040000a0405024ba0120002000050211014030e8040100002810147f0182402008003e80a040500c12010040000a040506006091e002000000282806091e10c00e007c814080a01824020080001408030498002380040000a0401824023821002000670202806090090801000028100609008e086008
  | 8, 0, 11 => 0x14080a0182402fc00400076040500c1201210020000502028060900a3001000028100609008e1a2008000149e040500c1201004000000510828060900801c00000281014030490400e0000014080a0488c60007000000a040500472400038007680028101403048060000502029f60304804010000001408440182402347000141e040500c02390040000a041000c12011c002000540282806090090c01000028101403048f000538
  | 8, 0, 12 => 0xec0a040500c126000c0000a047e80c12011c00200005020283003008e4010002a014080a0182446008000000a0a0180472430038000a043802806011c802000050202806092e88c010000281014038002402008000ec0a040500c1201214001fe050202806090080200000028101201200e000e0002810ae0a0182402008003f80a040500c12010040000a04053f406011c8020003b02810140304804870000283c08030480470008
  | 8, 0, 13 => 0x1409040500c12010040000a040682812012000200000028101403118e400e0002c0c080a0182402008000002c040500c12010038000a0a01824024381002000050202806011c800a700002890080a018247800800014080a0182402b6004000080a0182402420040600005020600609008e00100002810140304b2802008000000a030480470430038000a043800c12011c002000051b8101403048040100000014280a0182402007
  | 8, 0, 14 => 0x200a8040500c12010040000a040500c023983002000000289030030480400e00028101403048f000348000000a04018244638003800760502028400304806000057281014036f82401000000101403048f084007001840a040502402400040020a0502028060900802000050200c12011c000a700002811c603048047000800014080a0182402b20040000a040500c122366802000050500dbe090090c010000281014033282478008
  | 8, 0, 15 => 0x19c0a040500c120b004000003b02810140900901c00050213414030480401000028101409008e48000800014080a01b7c12230040000a04054200609008020000002810b6030380400e0038814080a0182478008000000a1b0500c1201003800760507810140304806000610282806090090c0100040014080a340240200800014080a018260e010040000a040500c12071e002000000281014170480400e5402890080a0182402009
  | 8, 1, 0 => 0x76050500c120121b8000a040542c0609008020003b02810e00a0182403000028280609008e48600800000c2040500cc0010038000a040500c123c1c002000050203414030488c0100000014080a0197c120070001448040500c02390040000ae50500c1201218020010a02810140304804010001d814080a0182612018001c40a240200c1201004000a8040500c120121002000050200c12015d8e0010000202806092e80484008
  | 8, 1, 1 => 0x14080a8780c12010040000a040500c0239000d2000050500c120121c3801000028280609118048600800000080a0180472420038000a042d82806091e00200000028108c0a0182402e00028101403328047200800014080a8680c12010040000a240200c12011c00200005021101409009000100030814080a018244600800014080a018247800274000ce05020280609008020003b02810141801824030000281014030480618008
  | 8, 1, 2 => 0x1840a040500c02002740000a048882806090080200005078341403048040100002c40080a0182402008001c40a040500c02390040000a5e02028120120002000050200c12011c0006900002810f00a018240200800000760502028060911b8000a040500c12231c802000000200c12011c10800e00029101403048048600800014080a01824462e0040000ae502028060911802000050200cca09008e00100000014080a0182422007
  | 8, 1, 3 => 0x1500a0f02028060900c001b6050202806011c802000050202806011c8e00100002810880a018244600800014bc0a018240243004000c2050216c140300802000050202807130480401000001c4082001824020070001014036f824024200400076050202806090580200071028100609008e001000400101a0a0182402008000ec0a040539c060900c002240502028060900802000050200c1207008e00100051014080a0182402008
  | 8, 1, 4 => 0xa040521812010038000a040500c12234800200005020280609350040100002978080a0182446008000ec0a2402028060900c0000a040500e2a0900802000050216c1403008e401000028100609008e0004e800184080a0182402420040000a04018240238002ea000db028100609008e00100002878080a018240200800014080a343f412010040000a040500c1201670020000502028060900c500100000014080a01824f4007
  | 8, 1, 5 => 0x2000a0a018240243004000080a018244601210020003b0281014030481c03000028101409009008600800015b2040500c02390040000a0a018240243004620000502028a0030480401000000ec080a01824024270001409170500c1201004000080a018240239210020000002810740a0480400e007281014030480484008000ec0a040500cca0900c0022c0502028060900802000050216c0609008e00100069014080a0182402008
  | 8, 1, 6 => 0xedb60502028060900c0007605020280609008e2000050500c1201219080100002810140304c700200800014080a01824031b004000000527810140304801c00540281014030482c0100002810140304974160080001634040500c120100400008440500c120121002000050202812600090001000029781e0a018240200800015b2040182402380040000a048c8280609008020000502028120120108010001d9c40a040500c12018
  | 8, 1, 7 => 0x14080a01824031e0040000a040500c122321002000000287814030480400e0000014080a0182c7200700014080a10024024000400076050216c140304806000050216c140304970010000281014030488c8600800014080a01824026f004000080a0182402420016a0000502028d203048040100002c74080a018240200800178080a018240242004000a80502028060900802000800281014030488c010000282806093000486008
  | 8, 1, 8 => 0x14083e0500c0239004000ce050202806091e002000051b8100609008e0010000283c14030480486008000163e040500c12010040000a040500c126a1c00200000028100609008e000e001d815b2040500c12018000000a040500c02390038000a0a1000c12012180200005020286403048040100002990080a0182402008000141e040502402400040000a04051a0065d0080200000028100609058e000e000281014030498046008
  | 8, 1, 9 => 0x1014030480485220040000b2102028060900802000050781014030488c010000202806090090c8400800014e00a018240243004000c20502028060905802000800202806090090801000028107c0304804700080001640040500c12010040000a040682806090580200005053f406090090c0100002810142001824460080001408030480470360040000a040500c1201810020000502028300900900010000001414090090086007
  | 8, 1, 10 => 0x14080a0182446410040000a040500c128d008020000502494140304804010000283c080a018b40200800014080a0c00c122300400000050500c122321801c0005021c014030488c010000282806090090c0053800000760502028060905b8000a040500c120b1c802000240c8101403048040100000014083d0500c02007001840a040500c12010040000a040500c02390049200123028101403048040100000014080a0488c80007
  | 8, 1, 11 => 0x14080a3400c0239004000c2050d828060900802000040500c12012149c0100002810880a018240200800014080a3680c12010040007605020f8140304806000050202806094a8040100002890080a0480480008000164c040500c12010040000a042202806090580200067028100609008e00100002b64080a3402402008001840a04051a0060100400076050202806091e002000001d814080a0182402e0033814080a0180472008
  | 8, 1, 12 => 0x1414033282402430040000a04050240e012000200004053f406090090801000028100609008e146008004a40a040500c12010040000a043400c12011c0020000502028060905800b50000001014090090084007000000a042b80c12010038000a0422028ac0900802000051202806090090c0100002978080a018241600800014080a3282402400040001e040500c12012100200128028101403048040100000150080a0182402537
  | 8, 1, 13 => 0x1448040500c12230040000a0405030060900802000050202806c00488c0100000014080a01874020070001408440500c12011a400076050202806011c802000050500c12012180069000000141e0a01824025a7000101418018240242004000e2050202812012000200005020f4140304804010000002806090090c8400700010e00a018240242004000000502028060935801c0000028101403049a800e0002978080a0182402008
  | 8, 1, 14 => 0x14080a018240e230040000a0a01824023821802000d2028100609008e001000028100609350047000800000080a018244642003800a8050202806091e002000050202806092e8f00100002810140332824460080001490040500c12010040000a040502402401c0020003b33814080a01824030003881414030480486008000ec0a040182402380040000a04054a8060900802000050500c12070090c0100002ae4080a0182446008
  | 8, 1, 15 => 0x4ac0a040500c12010040000a040500c120b2100200005021101403049b0010000296c140304804860080000076050202806093938000a0422080060900802000000281014031e0e400e000281014030488c2200800014080a018241643004000760502028d00304806000db02b94080a0182401000028901e0a0182402008001c40a040500c12230040000a0a0182402430013a000db0282806090090c0100002810b60a0480480008
  | 8, 2, 0 => 0x1014033282402420040000ad90500c120121802000050216c14030488c010002a014080a018047200800014085b0500c0e010040000a04054b4060900802000240202806090090801000028101403048064400800014480a0c00c1201004000000502028060909801c000596010140304804010006d814080a018244600800014080a01804731b00400000050200c123c1c001c0005020280609118e0010000281014030498016008
  | 8, 2, 1 => 0xa04050800609058020008002810e00a04804010000281014035202402008000000a043c00c1201003800080a018240242000d200054028100609008e00100002810140304954020080001408030497402380040000a0438110060900802000050202a5e030488c0100097014080a0182402008
  | 9, 0, 0 => 0x28101403048047000838814080a01824020080281014030481c0200802810140304804003480001014030480484007028101403328240200802890080a018240200800014080a018244600702810140304804005380281014180182402008000141403048048600702810e00a01824020080281014fd018240200800014080a04804800070283c080a01824020080281014200182402008
  | 9, 0, 1 => 0x281014036f82402008000140803048047000700014080a01804720072a014080a0182402008028101403049740200800014080a01824780071d814080a0182402008028101468018240200833814080a0182402008028107c0a018240200800014080a018240200700014080a018241600702b64080a018240200802810b60a018240200802810140304804004e86d814080a0182402008
  | 9, 0, 2 => 0x2810140304980020080281014030480484008028101403048048600840014080a018240200802810140304804005a802978080a018240200802810880a01824020080281014030488c02008000ec0a040500c12017028101403048047200802b94080a018240200830814080a0182402008028101a0a0182402008
  | 10, 0, 0 => 0x14080a0182402007
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0x38e000000000000e7e00007e07e0001c070073807003cf0bfc00000fffffffc00000000000001ffe0000000001ffffffe0000000000003f03ff00f07ff00f807e7f81f81fc700f838000f81f3f073c38e38c000e739839c73881e7b5fffffff80000000000000000000
  | 0, 1 => 0xfffffffc0000000fffffff00000007fff000000000070000003cc0000000000000000000000000000001f80007ff80001ff000000000000e00e0000000000e0000007980007e07e1ffe00007fc00007ffc000000000e38f83e001f83f39f9c600000000007380000e3800000d8
  | 0, 2 => 0x3f03ff00f07ff00f807e7f800001fffffff800000000000003ffc00fffffffc0000003ffffe01ffe0000000001ffffffe00000fffffffc00000000e00000079807ffffffe00000007fc000000000003f03f00000000038000001e6000007e07fff8000000ffffe000ff
  | 0, 3 => 0xf0e00e000039ce60e0000007980007fffe000000007ffffff8000000000000e380000000000039f801fe001ff8e383e0e00fc1f83031c000000000000000007e0fc000000071c70000000000738e7103cc000000000fff0000000000000000001f800000000001ff0000000000
  | 0, 4 => 0x7e0fc00000007e07e00000000070000003cc0000000001c707c1ffe07c0c6063801ffff87ff80001ffffffffff00fffffffc0039ce60e71ce2079ed000007fe000000000000007ffffc03f000000000003fe000000000000000007ff80000000000000000
  | 0, 5 => 0xfc0fc38e000000e00000e7f8000000000001c070003807003c30800000000000000001f83f000000000000071c701c000e01c1cfcc2fffc003c003ffffff800000007fff80000000000007fffffffffffc03fffffe38f83e3fe07c0c6063801f81f80007fffe00ffffe000ff
  | 0, 6 => 0xfffff03c003fffffffffff0007f8001f8000000000003ffff80000003fffff00000003fffffffffffe01f81f800000000000000000000ff0000000039ce6000000000000007e07e000000007fc000000000003f03f000000003fe000001e60000000000007380000e3800000d8
  | 0, 7 => 0xe00e0000000000e0000007980787fc7f9fffce737ff8e717fff680000000ffff83e001f83f39f9c61e38e39fff8c633e31c63bf0c2500000003fffffffffffffffffff80000001fffff80783ff807c03f3fffffff1c707c1ffe07c0c60639fe07e078007fffe00ffffe000ff
  | 0, 8 => 0xfffffffc0039ce60e71ce2079ed7ffffffe00000000000000000003c3fffff000e73983fc73fc1ffb7ffffffffff80001ff00001fff00ff000ffffffffff0000000fffff807ffffe00000007fffffffffffc0000000fff18c67c638c77e184bfffffff81f801fe1f001fe0ff03
  | 0, 9 => 0xf0e38e300039ce60e71ce2079ed0000000000000000000000000003ffffffffffe739bffc738bfffb5ffc01c0000000001c000000f300ff000003fffffff0000000e7e71878e38e7ffe318cf8c0180fc30940000000e38f83e001f83f39f9c600000007e07fe01e0ffe01f00fc
  | 0, 10 => 0xffffc3ffc0000ff80000fff8000000001f80000078000007c0003c3fff8c000e739839c73881e7b5ffffffffffffffe000000000000ff0000000000000000000000000007e07e0001ce000738e0003cf63fc0fc0f000ffffc01ffffc001fe00000007ff800000000001cfc00
  | 0, 11 => 0xf0e38e300039ce60e7fcfe079ed007ff801c71f07c7fffffff3f38c00000000000000001f83f00000001c01c0000701c01ce01c00f3c200fc0fc3fffe0f8fffe0fcffff1807ff8000000000000000000000003ffc0f00000003ffffffc001ffffc7fc7800739cc1ce39c40f3da
  | 0, 12 => 0xfffff003ffffffffffffff000007ffffffe00e000387c007f83fc0ffffffffe38f83e001f83f39f9c601f81f87ff80001ff00001fff00ff000fc3fffffff0000000fff80007007000000000073f07e03cc03fc00000fffffffc01f83f39f9c6000000071c7c1f0000000000000
  | 0, 13 => 0x3ffff007ffff0007f80000000001ce000038e000003600000000ff8fffe3c1ffc03e01f9e1c71c6000000001c000000f300001c01c3ffc0000f180000f86007ff1ff1e001ffff873ffff83cffc0000000fff00003c000003e000000000007fc7fff1e0ffff9ffcff
  | 0, 14 => 0x3fffffff007e0fcfffff87803807ffe318cf8c718efc30943c71c73fff00003c600003e18001e380387ff8c633e300001f0c00ff000ffffffffff0000000fffff80000000001ce730738e7103cf6bfff03f0fffffffffe00003ffe0001f81f87ffffe01ffffe01ffffc
  | 0, 15 => 0xffffffffffc00000000000000007ffffffe001ffff873ffff83cfffc38e38c000ffffc39ffffc1e7fffffffff800739cc1ce39c40f3dafffffffc0039ce60e7fcfe079ed7871c718001ce730738e7103cf683c00073fff18c67c638c77e184a01f81f87ff80001ff00001fff00
  | 1, 0 => 0xfc0003ffc0000ff80000f800000000001f81ff80783fffe7c03f3fc003ff1c707c1c00000006063800000007ffffe33e3ffe3bf0cfd001c71cfffc6319f18e31df8612807007000000000070000003cc03fc0fc0f000ffffc01ffffc001fffe000007fffffffe0ffe01f00fc
  | 1, 1 => 0xfffff03c003ffff007ffff0007f807007000000000070000003cc03ff8e38c000e739839c73881e7b400000000e383e0fff03e063031c00e38e0000000000e000000798000000001ffe000078000007ff003fffffff03f003fc3e003fc1fe0601c01c0000000001c000000f300
  | 1, 2 => 0xfffffffc0fc00000f8000007f800000000000000007ffffffffffffc3fe3fc000e739839c73881e7b4000000071c7fffe00fffffcfcffff03f03c003ffff007ffff0007ff871c718001fe7f073fe7f03cfec0000000ffffffffc1ffc03e01f9fe00000000739cc000000000000
  | 1, 3 => 0xfffffc0000000fffffff1818e7ffffffe38e00007fc00000c0c03fffffff00007c1ffe07c0c60639fffffff8e383e0fff03e063031cfffffffc0000000ff81f030000000000001fffffff803f07e73f38fff8e38f000ffffc39c73881e7fe1e38e39fff8c633e31c63bf0c25
  | 1, 4 => 0x3fffffffffffffffffff80000001f81fffff83fffffc03ffc38ff8c000e739839ffffc1e7b5fe07e07f1c7fffe00fffffcfcff00000000003e0f8007e0fc00071fffffffffffffff8738e7103cf6803803800000000038000001e601fe00007fffffffe0000000000ff
  | 1, 5 => 0xff0000000039ce60071c000006c7ffffffe07e007f87c000183fc0ffff03f0000e739838000001e60001f81f87fffc1f1ff00001fff0000e00e0000000000e00000079807ff1c718001ffff8738e7103cf680380380fff0000038000039fe01ffc7fc7800739fe1ce39fe0f3db
  | 1, 6 => 0x1c01c3ffc6018f18e01cf8610ff80001e001ffff80000000003fc03803800000000038000001e601fffffff800001fe1f001fe0ff0300000003ffffffff1ffffff867fff81f81e0000f838000f81800073ff8e3ff000e739839c73881e7b401ffffffff80001ff00001fff00
  | 1, 7 => 0xff03f03c003ffff007ffff0007f807ffffe00000007ffffff800003fffffff0000039838003881e605fe00007fffffffe0000001ffffffffffffc003ffff007ffff0007fff81f81e00000000000000000003fffffff000e739bffffffc1e7b401ffff800000001ffffffffff00
  | 1, 8 => 0xffffffffffc0000f180000f8600007fffe000000000738e7103cc0003803800000000038000001e6000000000000701c000fc1f80f0c200fc0e03ffc0000ff8000007980078e38e7ffe318cf8c718efc3097c3fffff000e739839c73881e7b5ffffffff1c7f9fc1cff9fdcfffb
  | 1, 9 => 0xfc0e0000000000e00000079800001f81e0000000003ffff8003fc03ffc000000000039c73880000000000007e07fff1e0ffff9f00ff00fffffc0000000ff81f031818e007e07e1c700000000000073f003ff8ff8f000e7f9c39c7f8c1e7bdfe000078007fffe00ffffe000ff
  | 1, 10 => 0xffc00000000000000fffff800e38e1ffe000078c718efc3003c38ff8f000e739839ffffc1e7fe00000007ff80001e300001f0c00ff03f03fffffffff1ffffff867fff81f81ffffffff803ffff8003fffc00000000ffffc00000000000000000007ffffffe0000001fffff
  | 1, 11 => 0xf0e38e338e3fcfe0e7fcfee7ffdffffffffc71f07c000000000000003f03f0ffffffe3ffffff3ffffffe000007ffffffe000000000000ffe38e33fffffff0e71ce2079ed7871c719c71fe7f0738e7103cf6803ffc00fc0ffc03fffffffe01f9e1ff1c6000739cdffe39c40f3da
  | 1, 12 => 0x3ffc0000ff80000fff807f81f81e000007f800007f80000fc3fff8c000e739bffffffc1e7b40038e3980000001e31c63bf0c25ff03f03ff03fffff07fffff807f807ffffe000000007c007f83fc0c03ffff0ffff83e3ffffffffffc7ffc71c67ffffffe1cff9fdcfffb
  | 1, 13 => 0xfc0fc3ffc0000000000000000007e0001c71f07c7fff07e73f38fc3ffffcfffe739bffffffffffb5ffffe007ffffffe00000000000000fff0038e3e0f8007e0fce7e7180000001fffffff8000000000003fff0000fffffffffe0000000001fe0000071c7c1f000fc1f9cfce3
  | 1, 14 => 0xfffc0fc3ffffffffffe0fcffff1fffe07e1ffffffffffff807ffff003ffc0000000003fe07c0c0000001ffe007ff80001ffffffe00000f0ff8ff3ffffcfeffffcfeffffd807ff80000000007ffffff800003fc003ff03f003fc00000001fe06000000000000001ffffffe00000
  | 1, 15 => 0xfffff003ffffffffffffffe7e71ffffff19ffffffffffffff83cf6bffffffffc0ffc03c1ffc03e01f9fffffff8038000e1f000060030000fc0003f000000ff80000f80007fffffffffffffff83ff807c03f3ffffffffffffffffe00003ffe0001f80007e07fe01ffffe01f00fc
  | 2, 0 => 0xfffffffc0000000007e0fc000007f80000038e0f838000000000003fff03f0fffffffc000000000001e1c71c67fff39cc1ce39c40f3da00fff003fe3fff8fffffffffe7f800007e1ffe000000000007ffc0003fffff0000000000000000000001c01c071c000001c00001cff00
  | 2, 1 => 0xfc0e000000000ff800000798000000001c71f07c000000073f38ffffffffff8fffe3c1ffff3ff9fe1e00e018000c632001c63a0002500000003fe3ff00f07ff00ffe7e7fffc7f9ffffffffff8e717fff680000000e38f83e001f83f39f9c601c01c07ff800001c000000f300
  | 2, 2 => 0xfffffffffffe0f8fffe0fcffff1ffffffe1fffffffffffffffffc0003f03f0e38f83e001f83f39f9c61e00039fff8c6320000001f0c25f0e38e338e39ce60e71ce2e7fed7f800001fffffff800000073f003fff03f0fff00003fe00003ffe01ffffffff1c7c1f1fffffffcfce3
  | 2, 3 => 0xfffffffff03ff00ffffffff807e078e38e638e0180f8c01808c001003ffc00e38f83e3ffffffc00001ffffffff1c000000000001cfc0000fc0fc071c0000ff8000018180007fffe1fffff807fffffffffff003f03f0fff00003fff83f3ffe01fe001ff80000000000000000000
  | 2, 4 => 0x7e0fce7e71fffff80000000007ffffff800003ffffffffffffc03ffffc03ffff9fffffff80000000000000000000ffffffffffffffffffffff00000007e07e000000007fc00007ffc03c3fff8ce38ff3fbfffffff9fff601ffe0071c00001fffffffcfc00
  | 2, 5 => 0xfffffffff03ffe6fe7ffe2ff9ff7ffffffffffffff803f07e73f38c03f0000e3800003fe000039f801ffffffffff80001ffffffffff00fffff003fffffffffffffff807e00000001ff0000078000007ff003fc00000fffffffc01f83f000001fe000007fffffffe0ffff9ffcff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2402438e080202292024e7e202afe4feb6dbe2794f3c2785fefaffe49240fffffffd249252c0840111ffe002492529bffffffe82400224924abf03ff00f47ff00f88fe5513b135c704d929149d93f3f153c38e38c249e739879c7388be7b5fffffffc924a5210092521288b7
  | 0, 1 => 0xffffffff6db7bddfffffffd565be47fff0049242114f2cb5817cd2222490004924a535249252c0000089f81207ff90845ff248488660040e00e0092484221e104202f9a4227e07e1ffe42117fc92127ffd204492495e38f83e08bf83f39f9c6cdb25b55b6fbc4538f3c01753fc
  | 0, 2 => 0x336db6fff83ff90f47ff90fccffffdb6dabfffffffa4b64edc32a8e23ffc002492108a0124a40aa69133ffe4ae596d3bbfffffff8aca3fffffffedb6d6b29e596b0bfdffffffffffb6d29487fedb5a6ab2dd13f03f0b6d2108a7841082ff6908923727fff908449292520042b7
  | 0, 3 => 0xf0e20e009279ce61e30c622f9a4667fffe1b6c94a6fffffffeab0004492495e38b02c08b682d39f9c6cc493b52aaa6c9445fc1f8b271c88b6d001249294d6bfe9ff412006071c700492c6330f38e7117cd233249240fff6b5bd249252c0840001f800024900001ff2484882400
  | 0, 4 => 0x99b6d2572cb69dd6bfe9ffc5651a27e07e1efa42115f492127ffd2044924958e39365d752364e3175799ffff87ffb5adfffffffffff48fffffffedb7def69e79ef2bfdffc449237e92494a6a4924a5de67fe23f90004924a537fedb5bd0480089201207ff90844920000004200
  | 0, 5 => 0x44fc0fc3df48422be92424fffa40892492b451e078013c07853e38c4492495c30d83608bf83f315946224924af1c781e045f41e9cfce333fc003d24a5290ff924244125bffc9248124929481b4921234d520452492ae38f83e250959206823889f81f84922529b004929728800
  | 0, 6 => 0xbbfff03d24b7bddfffffff4125bc401f80000094a68036ded800000012492a00000002da4d891e6ab889f81f849200001000000128800ff924903fffffff492494b02100227e07e1b6c00007fc92126ab00113f03f0fff2108bfe49093ffe9044924955a07bc0128f3c01711fc
  | 0, 7 => 0x44f00f02db484221e104202f9a47a7fc7f9fffce737ff9e737fff6956d26d5ffff93e9aff83f39fdc61e38e39edb0c633c31c63ba0c2500000001b6dad6f7fb6d6f6bba4336c96d5fffff917ebff807d4ff3bb6db6a1c707c1f7407c0c606397607e078006f7ba00db7b6000b7
  | 0, 8 => 0xfffffffffffffffdf7dffbbfdffffffffffb6dbdeee4b6dedca22dfc39e79d249e73987bc73d8bffb7ffffffffffdad65ffb6d69fffff77000ffedb6d6b20000000bedff8036db7e00000005b6db5a7ef7fc000000049208425861843500801bb6db6a81f801fe17001fe0ee03
  | 0, 9 => 0xf8f3ce31b6fbdef5f75deb2f9ed0892492b0412048002404842228ffffffffffff7bdbffefbdbfffffffe49e05b6dad643c208405f34877000b56db6d6b20000000a6d71878c30e734c2188e080180c8209666db495ebafa7f5affa7ff9f9c755b6c957e97fe9bfaffe97f11fc
  | 0, 10 => 0xccffffc3ffc8422ffdb6b4fffa411249255f816b007a2db007c47f3e3fff8c249e739a79e7bc8be7b5fffffffffffffff92db7b72cab7ff9249024925290000000000000337e97f56dbef114f3cf105feff2ec9fc9f820def7401b6f6e1116e89681687ff90844d724049cfe40
  | 0, 11 => 0xf0e79e31967bcee3effcfe6fbed4cfff92bd75f4feffffffff3f38c0092400410481208bf83f104800a1c11c2124f09c43ce09c05f3ca55fc9fd7fffe4fafffe4fcffff5c47ff8000000000402494800000223ffc0f4924a537ffffffd0496ff7c7fc7924fbdec3cf3de45f3ff
  | 0, 12 => 0xfffff903ffffffffffffff43300665b6daa00e000385c005b82b80fffffffff3cfcbe28bfcbf3df9ef99fc9f87ffb5adfff6dadffff4877000fc2db6d6b20000000beda420724f00cb2d2351f7f27e37dd23fedb6d5fffffffdaffa7ff9fdc6220000071c7c1f0004809004000
  | 0, 13 => 0x1294d002494b0000030608610493ce110e38e00154f60cd2492aff8fffe3d1ffd23ea3f9e1c71c6124d29443ca29405f3da041c01c36d80000e182004d06007df1ff1e493ffff8f3effd97cffd1360360fff2108bf449003ea69066db6dfffc7fff1edffff9ffdff
  | 0, 14 => 0x112492579e7e4fa22fe0fcefff585803806924318cb0c718ea010943c71c73db61084386288534184a1e388386db0c633c30c21ba0c0066000da8d34962200000003a9ae00000000492c6330f1863115cd23fff93f0fffffffffedb5bfffe90cdfa5fd7ffffe45ffffe49ffffc
  | 0, 15 => 0xffffffffffed6b2c9492909655bffffffff6dbffffcf3effddfefffc38e38c249ef7bc79d77acbe7b5fdf7df71a6f3dcd3ce3dc47f3deffffffffdf7fefebeffefeffffff8f3cf3b4d3ee7b0f3ce7957efec1c00073db618c6586184374184aabf93fafffd8965ffb4969fffeb
  | 1, 0 => 0x44fc0d83ffc8422ff92424fbba41136da55fa1ffa47b7fffe7cd7f1980036a1450580800000006063844924957e97fe13ebffe1bf15fc000c30cd2482109e18e31dd0612a870470849342510f2825017cf28cc06c0f00094a400124a400016fffb6db57ffffffffaffe97f53fc
  | 1, 1 => 0xbbfff03c0037bdd806dbdb0005ba07207214d242110f0821057ed23ffcf3ccb6df7bd879c7388be7b4000000006181a0eba01a0610308c0e38e0092484221e514a02f9a4227e07e1ffe42117fc92127ffd2154926d502d002c80a002d01dc0681c81c032c908447d24848df748
  | 1, 2 => 0xddb6db540fc00b20b800b4077018000000000000001b4921234d523d3fe3fcb6de739a79c738aff7b4224924af1c7d3fa45fd3ffcfce3bb93f03d24b7bdd496dbdb0005bf8f1cf1a493fe7f0f3ee7d17cfec892492afdbffdbff5ffd2fea7f9ff249205b6fbdec104108404200
  | 1, 3 => 0x88fff4a9249294dfffffff5928e776db6d438e0b016e80b000c0c72a92d92a00006c165007c0c60238cc925b50a282c052802c003031ceedb6da86181b05dd01f031000a0892492bdf7f6ffb5ff4fff3fb8fcf8e38f249f7bd879c7388be7fe1c30c312cb04613c30c61aa0404
  | 1, 4 => 0x924842236924246bba411249255f81ffa6fa3ffa5fc47f3e38ff8c249ef7bc79f7fecbe7b5764fe4ff1c7f7fa45ff7ffcfcf71100901400360d8006c0d800051fffffffffffffffefbeffddfeffd03c03806db210897c41080be691ff24927fffffffe9249296042b7
  | 1, 5 => 0xffdb6daadb7def69c79e42ba9fe6ec925aa05e005b848000183280ffff93f0b6df7bda78c318aff690abf81f87fffc9f5ff6c8d9fff4851e49e569a6c4b21e584b0afdf5fdf1e718493ffff8f3aef597cf6913d03d0fff21089fe49093bfe91f3c7bc6924f39fe3ce39f65f3db
  | 1, 6 => 0x51c11c76d86018e18e01cd06109980001e001294800000000002df23c93806db6b5bd7cd35acbe691324da4a800001ba05001fe0ac0300000001249294d61a694f402005501b0140000d828000d81800053df8e3ffb6df7bd879c738aff7fe89fb7fffff90845ffb6d69fffff
  | 1, 7 => 0xaa0360280013b4d0025b4b0000a447ffb7e92494a6fffffffeab2df76db6d502d003d828003c81d4066600007924dad640000000553fffffffffe4937bdd806dbdb9445bdd81f81e001294800249480002dfffffffffffffffffffffffffffe00db6d8000000016db6d69fbd48
  | 1, 8 => 0xffffffff6da5290e1cb294d465be67fffe16dac6334f3cf795fed2303883802496319878c3188be690224924af1c7c1f045fc1f9cfce344fc0f03ffc8422ff924246fba4038618e72482108504510a683097c3befbf249e739a79e7bcaff7ffffffffffbeffdfd7dffdfdfffff
  | 1, 9 => 0x40fc0e0092484229e104202f9a40000d81e000000000249480002de23ffc000004211279e7bc8040006693697fe07ffb1e8fffb1f11ff004924a8000000094016001808e227e07e1e78401051490127bf103eb8fb8e249e7f9c79c7f8cbe7bc66000078006f7ba0049296000b7
  | 1, 10 => 0x6fc00000000000000bccff860e38e1b6c1084f0c718ee83003c38ef8f249e739879e7bc8be7fe000000024900000c30400880400bb03f03d24b7bdd61efbdf4025bffc9fc9ffffffffa4b6ded810adeec09000000def74009252c00000000000012490844000000055348
  | 1, 11 => 0xf1e79e779e7fcfe3effcfeefffdffffffffe79f97c403696c4b22dddff6fffffffffebffffff3ffffeee001205b6dad64000000004200fff3cf33fffffff5f75deb2f9ed78f1c719cf3fe7f0f3ae7517cf6aabffd2afd2ffd37fffffffe6bf9e1ff1c636df39cdffe79ccdf7da
  | 1, 12 => 0x1b6c84227f924246bba44c81680a000006e800006d80000fe3fff8c6dbef7bfffffffdbefb40018619800000014114429a0c25bb4bf4bff03ffddf47ffdbf88ff8012492a0000000014005a02b00f77ffff5ffffb7ffffffffffffd7ffefbeefffffffeffffbffdfffb
  | 1, 13 => 0x44fc0fc3ffc8422c9000009650008fe492bd75f07c7fff27e73f38ff3ffffcfffef7bfffffffffffb5fffff207fffffff92db7b60420099fff2578e3e0f8a2ff2fce7e7180000000db6d6b7a4924a5810803fff9240fffffffffedb5bd0cc01ff6db6af9e7e5f045fc1f9cfce3
  | 1, 14 => 0xfffedfd7ffffffffffedffffff5ffffb7f5ffffffffffffb7fffff2236d800082024177407c0c0000199fff207ffb5adfffffffe86600f5ff9ff7ffffcfeffffcfeffffd8036d80000000005b6db5a20900154002d502d002c800000001940600000002492529aff6dade82400
  | 1, 15 => 0xfffffb57ffffffffffffffe7f71ffffff99ffffffffffffffb7df6bffffffffe4ffe43d1ffe43f33ff99249200038000e12000060020000fc0483f488400ff92424f9aa47fffffffffffffffebffedff6fffffffffffffffffffffffffffffe45fa4957e97fe01ffffe49f35fc
  | 2, 0 => 0xffffffff4d372d8a2ff2fcd565bf749248038e0f83a480481800803fff93f0ffffffff249252e59401e9e71e67fff39ccbee39c45f3dabbfff6fffebfffdfffffffffeffa20007e16da421100000005f6d2001b6dbf000000020124a425116e81c81c873c908447d24849dff48
  | 2, 1 => 0x40fc0e01b6c8422ff924246fba40880012b4516058000000053638ffffffffffcfffe3dbffff3ffbfe1600e018000c632001863200025226d26ebfe3ff20f6fff24ffefe7fffe7f9ffffffffffbef7ffff680000000618681a08ad81b18e88089e01e07ff90844be208405f348
  | 2, 2 => 0xffffffffffff6faffff6fcfffffffffffe1fffffffffffffffffd2157f27f5f3cf83e28bf83f3df9c60e00039c9208420000000120825f0e78e739e79ce63ef3ce6effed7fdb25a1fffffffb5db4b7f3f903fff93f0fffb5acbfe49093ffe91ffffffffdf7f7fbfffffffefcf7
  | 2, 3 => 0xfffffffffdbffddffffffffdeff870c30c430c0180e08018088001267ffc00ebafa7f7ffffffd0c801ffffffff9e5a56145b6569efcf744d80d8071c0402dd0040018184777ffff5fffffb7ffffffffffff113f27f0fff691abfff93f3ffe90ee001ffc924a5200000001288b7
  | 2, 4 => 0x249254000000022da0b4e5e71fffffc81b6dbdeefffffffa09003ffffffffffffecbffffed3fffffddb6db508202401000240020014ffffffffffffffffffffffd775b8036036000000005b492127ef523e7fff9defbff7fffffffffbfff711ffe4875d352dbfffffffcfc40
  | 2, 5 => 0xfffffffffb7fff6fe7fff2ffdffffffffffffffffff5ffdfffbfbdc03f0090eba20083fe490939f881ffffffffffffffffffffffffffffffffdabfffffffffffffffbbfe00360361ff042107b492127ff523fedb640fffffffdaffa7fd0cc01fffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 109 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 109 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 304 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 304 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 304 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 304 then wireAt i else 0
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
  | 7 => 456
  | 8 => 548
  | 9 => 14
  | _ => 0
def CH : Nat → Nat → Nat
  | 7, 0 => 0x220f1c9b2133f628211d4ebc20e5525020cdd001206c5824205b4efb2014f6c6200418631ef403fe1ec9a6f71c9b82401c71e4881c2ddfdb1bf5e1041bcad3701b61e0a31b37b0251af6cb6c19f6988818c949bb1874ded017e67a6017bbf6e516d9da46166030cc165ad6cc146ac20b13b0aa6912dfbd1b12a578e8124f981e12378f8012373fbc12344f2212244500120d0f3e11bc74d3105fae6e101631ce0eda3acc0e657e930e18e35e0ca67d530c51f0e90c110c300ac65b250a6e173a0a448bfe09380fd40798688406702c4b057fc9850508f76c04f27c6e04c274a20488472a02d6b59702af43b60285c8da01520e14010c7b6f00e34541002734cd
  | 7, 1 => 0x45553f88449cab7f43c44e01426a4032406ff8b64062af31405f465d3f0ca2f23e64f3fa3e2400eb3da1925e3c1464d73b6da7023b4aeb913a98b8af39c351b339b58883399419c338b4604b37ffac033798d13937754f5e36e9b4de35179ab5347febe2342ef2dd33a87e5b337f6b0e3347b6d530f8a76830e893b330e2d04930dca34430be63352f547a8d2f3b37e52f2ce4cc2e36586b2df7d7e62dc2dfc42d81fb0b2d5eedfb2d3c4e342d121e5d2d054bb12ba14e5f2b57d14a2a9d14172a52b62929a144a828bfbbf22879f2b528727a44285584aa27b71d742795f4ba26bde4b6268b581725dd4c87252081eb249f76b323d66c012395874823126617
  | 7, 2 => 0x69c6793a683716da6810395f679e9220679d2e7c65cb6ba365b647216501cb2c64e4a61b63e67dd563e0daa3639ff5ea62369c916200f1185fe8db155f57bf115e7a48b85e5e75555e21f32a5d448e255c5f392f5c13339a5c09abb45b5bdba75aa9b1995a82492a5a659f5159a76ea1596e5c3758e63e39577cac4656d087e556b5173b56a319c95683d8eb564a253055e5f96d556012295542dcad54ab2a7e5476faa3536a91e252e892b351fa356a508cb8124f794c924f3dc68f4e924c5f4d3e1ed84d21f0954ce7ac624ce3b64c4c30b8a94acb698b49dd75b74935f30748eba98648d1af4748a7e7ea483e998a46ca122446a7880d45d30e8d45c7f056
  | 7, 3 => 0x86d476138698f625861c2e0f85ab3a8685325e86852758b68494356b846c584a846045eb83e6ada883bdb7d78395fa12837e504a82f8317e82649a20817ed132803e2e71800a23d0800163fe7ff077797f22958b7f16c98d7ed72b9e7ebd748f7e36f1407e1a41d17e0913087d0d2faf7c4cb60f7c14b8b77bf5e21c7b2cdee67a7d51517a4dbe1a79f6d08478c3b678774daf85770b5dba763e52c075b65fd375ae762f759330d2744b2fc673ed845973b93c3b73a11958737a60f97318b35072562a0c721be5d971e3825271b922287199e6aa7168e67070ff8aad709007b37047e4446e0f47026df680d76def1a866d33b51a6c6df3a36b7f01cc6a5d6d8d
  | 7, 4 => 0xb5179399b3dc40a1b398956eb357b0b5b30c7f63b30ac071b2df2d80b2de4f3db2d23b4ab28fc41bb21132e4b0040d53affadb47ae5f719fae320383ac65e7a8ac52b293a74ba7daa5b70c88a53e5d47a4e4364da4cde5cda4b7ded9a46037bda2b7fc6fa11191f4a05b11ed9f6208409ef1b5419ee8402f9e54c8589e2fbb699d693aad9d46d0fb9d1992669cc9803f9a018e79996a544a993a630598ede31197b27a7e96d51fb79667385795981966929de29c913362cd90faa97290f27a009066cae39064906e9021a2cd8ff1716e8fe4f7088f58542e8f0439188da333cb8da15e9c8c5bedf68b313f3789a81592896c9c9e87ef607b879cb8be8739ef87
  | 7, 5 => 0xd63069a2d5c22955d5669d3bd4a27a0dd46a395dd3c8e790d39c51fed322fe80d1d9204fd130158dd0f9b3c2cf8fac33cd679067cd3d5fe9cd221a8cccfc7b30ca0578e5c9a54825c97b1a82c8e4c00ac8bc96b5c7d6cdfec76e04fac71ad989c61e73d1c5f7f547c5c6048cc5c05a0ac56fb8e0c522a6e1c47709d4c45af3f8c43be9b6c412c2bac3a8c66bc3376a2fc2931cfdc244f79fc1ef4465c1e6d52bc16ce0f6c1609695c120a13bc11c134cc07bc497c03e47a5c03691f8be8be309bd816734bd0f724abc21c0afbbb0548ebae5d9d9bace1b3bba7e2584b9a197a3b97e3405b7a1f54db7599c14b7551651b6316716b5f12616b5c72fceb5a40fa5
  | 7, 6 => 0xfb7b65c8fb762a92fa76bac0fa3c768df9b23920f926833ff860be5ef85763bff8534844f827f406f7aedcd5f78595cbf72cb833f6819ca5f5e3b212f5aa601df55246cef4d3bca8f4a87c20f47418e3f4737d4cf3f424f1f2c921e4f264f621f0f93e04f0efa983f0c94cbff0af8180f0759afdef189e53ed10be9eeb5b6847eab87239ea86bbdde668c321e5fd3d0de54fd431e519b546e2269ec9e11b01c6e08e32fbe01c9ac7dfcc4edcdf7e4a35debbf3e3de635fcdddbaeedddd777b33dd3d3700dd0386cadc9f5b07db8b9fa6db8b2296db4e918ddb126aabdac56bb6da208f12d92f797bd9245769d90dbaecd8c02ba6d72631afd64c5e49d633f60a
  | 7, 7 => 0xfef5b678feda9194fed01455fd9c6aa0fd5d2f32fcead502fc792c06fbb3eaef
  | 8, 0 => 0x1795e897165c071915ecdf7b15d5932115c9f8f415837862143b447a13ed5e2f13d5d67113a6229013753dcd136e7e0313172ba712859ef011f56dd811f2fca411a74fbc1134d98b113370610fc3b1df0f3fa5900f0eb80d0ebf39420ebc67fb0e0815b50dd52f760c8c6ab90c773f860c51f0e90c0d30c80a944c7d0a7c280e0a7b81a909d68ccf09b19a350958a75709362f25090539cd08f35af2089092cb0833f08107db97c807c4f17b074f616d06eb5efe069910f8068a022605dedabf0542e9eb053879fc04d926380455b2390449746d03b7b6530335e21d02aad2c502364b0c022591170207384501dbcf0801203cb500e34df100ddf2a300274461
  | 8, 1 => 0x3c5a87423ab903833a5d6d8d3a4ff25939b5888338e1339038b59803386f3fd6378e462f375cae673758d8c136703f89360b263135758c3a353ad8eb34f24128343d60ba340a2dc332ebe77731e4c1ee31caa44b2ee480802eaf12402e5ad0f42e4d59812de250752dbc729b2b6edaf12b61d0852a709c1529c14690299e18fb298a64c9294880552946da27292cd5a028c93b4a281f54352795f4ba2651bd62254a64ef24ebbc022406283b2337f35b22a83ace227957f720e98c7920e76f1520d53b2f20413c611f6c42e51dedaf2f1d6cc1251d12c60c1cca14431c4f9d401b23c1681aea0a4d1a8a871e19d9378519cec221191da05117beeb92179e9253
  | 8, 2 => 0x547a381d53f686ff53af9a6d53a138d5536d36bc5259d3f651e8ca485169f3c25146eedb4f47666b4f23b3f54d8b8bdc4d654bd94ca88dbe4c976bcf4c197ce34beff0934b8bd0864b68370a4982a83a4979bcf2493fdda948729a87485d335648262bfc4824f9f1479b573f475dbbe84732c7a14719203d46710d20460f7327455186bb451c491b451890474506208844fac76444bce07c4464ac9d43007ac442a96605426ce24241f729fd41bedf3841a5e61041579f7d4127055141082a1641063c8740fbaa51404f1c0b3ff68f7c3f3c68383f2081f13ef803273edf9d383e95daab3e8e344a3dd5d1c13d5b38783d4653de3cecc7523ceb48163c82caf5
  | 8, 3 => 0x723112c2722f1a60712eded37124643070c409cc701cc08b6ffb47d66ff842d26fe334a96f7703606dc9ac696db13d6a6c7230226be756ea6be59fe46bdfc9916ba28d866aa615616a49ed7c6a43e0666992b6f7698745fb696c7d4d6905f1de68cac957687be4eb686b79bd67fd978d679d2e7c67226952670c27f9668492776673a3f3658d4dec653f8376650d0185642c250c640b0b2163e72fb763e0daa3632cf89861ea5a3f619d587e611f4c9560e283725ffebdc45faa0f485f0070025e7a48b85dfdfb1f5d9313835cd9d4965c4f4d0e5b642e405abc8ed05a718fc2586cdc5d5843cc1457273c3757071c3856f6dacc56cab36256bc14ea55ca6f1f
  | 8, 4 => 0x8fd5b8278ed83cbc8ebfc4d98e6174548dbb17a38d7050208cf5db518ca08ee28c7642ed8c564a1f8bfe1f158bd5dd3d8abc432d8a80765f8a31c075896c9c9e891d8b73890870db879cb8be878bfb77873abcfc86ca8c4985e9baae85096e75848e7339847d64f584515c6283f51b858335bccb8245fc6c808328c3805cdfa1800163fe7fd0a08c7f4e6f717f3218677e66cd0b7e1a41d17df89e587d7af2fe7cd1c3137c493b477bf5a68f7b9511f57b71e4607b0689127b0410d47a915ed17a73dcc5796de2c778bbf1df78684b4e781bbe8877039448769239d87656ba3b76104223758352767546e97a74b531aa7433b9e77432ac4a73f5bfea73c806ee
  | 8, 5 => 0xb3a73663b30751c1b2f317fab270e6dfb1c03c6db1b9b89cb1835a13b12b8a76b0ba412eb07988ffafe6373aaf18598aaec60e88ae13f666adeac070ad2b887fac905a35ac0707d9ac03c689aa8f5ebaaa179779a9dcb0daa9167427a87d0737a854886da8249728a7d86a90a7d6ccb2a787170ba7451c10a729c84aa6c36e48a4df4548a4bc5e18a3bc95ada390573ea31aba40a2856c09a11191f49f665d639e7fde839e6b37349e2ebeaa9d88b8ae9d7dd3be9d74f3089d31aa1e9c2db8489b2729919af4a6149a24df7599563c299953801d980b9786973ed5bb971576b396d0746a96207c3895cf9faa95a5e40293ed392e9222e77090bdf752904481bd
  | 8, 6 => 0xcd2c68a3cd221a8ccd087d4bccaea0ebcbf8a2e1cbc2a3a1cb644391cb4cccc0cad798a1cacc134fcaada87dca247a61c9d63b18c9a9074bc93813c2c88e04d1c7b2b977c78ef939c74fc98cc749d4ecc6ac745fc6961c3bc665ab70c65c11b6c6160ec4c5abd254c57106b6c401c7bcc3c94e1ec31a71ffc2f82f95c28895cfc2838668c25b793ec24a4dcbc23db30dc2054b3fc1c961a3c1a17268c1905420c0b1d38bc0847af0bf932072bf203be4bf043721beaa9bedbe46a967be137c31bd29a123bca76cc7bc493651bbec2fc5bbe65413bac7e909ba6412eab94a71c2b8d96746b8acea46b87c35b6b7304f88b6b87180b5f3d32ab54ee1f2b4005fd8
  | 8, 7 => 0xef56e089ee43f5cfed407379ec4d3744ec49cb77eb937f53e9c11186e9b49d18e9b0e5b2e955a311e92179cde7a23e5ee7919837e6c9add1e6b6c017e682d354e646e807e605e7c2e5b9d19ce548998ee4f1973be48b24f7e3e7eb29e2b31bb3e1daa23be052c65fdfdc66f4df752a01df2178c2dec9a6b6de2301cddd4e61d9dcdb46dbdbced63cda67937eda3e4308da3bba91da1a38e2d9d02d79d9ce1a0cd98aad38d8a178c2d8a058a1d85ec19bd70629ebd6d9413cd4950c5cd3803890d33ae6d7d2ef6187d2ef3c3dd2e7ae7fd2cc32a8d292fa8ed220727dd170931fd1300d07d12c9509d0a58c92d0a04b2ccf2bfc21cee4c0d7ce88a557cdfdc547
  | 8, 8 => 0xff4ee851feb4916afdcbb131fc519ce6fc481500fbb07c3ffb8c9ad2fb7f6cb6fb7dff07fb692170fb443382faea3f8cfa8ae9a3f9cf5244f98822def8213c27f7e6f7f4f6b1a46cf6775773f649ea54f60d202bf5fca222f589f083f4ea3e47f4d53b27f3f7ad9df3b5d1abf3481209f2d2750bf2721ab8f1b3c92ff1585dc2f110d2ecf0cb414af0ca0198f09436ce
  | 9, 0 => 0xfbb07c3fb2f317faac905a35a31aba409222e7707b9511f56992b6f75c4f4d0e586cdc5d475dbbe82eaf1240227957f715d5932113753dcd
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x21068010641102061020210412106021020a10416106000040e1040e1060000500003121040e10200006161020a1021210215106000020a1060000706104000010610600000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 7, 0 => 0x240cb7b9ef701ac5904a4a001388c51106200020
  | 7, 1 => 0x2dc633e93049e203a0e399cf5b40e145e503c0e
  | 7, 2 => 0x142abea213c4b20909319cf90846ac9e73084e
  | 7, 3 => 0x19ee7a8f1709017084b301cf610c66084033ed2
  | 7, 4 => 0x7dc48b0a4f03e8b1098203c0f009ee5284f03d6f
  | 7, 5 => 0x139eb581cb808c2938b03189479c2910dcf10aa4
  | 7, 6 => 0x10852ab9409c84f78010781e2889ef69c0812def
  | 7, 7 => 0x9380e639cb30a565bdc423cc2788c459ace00a29
  | 7, 8 => 0x33c6e736e07b80203eca139e95bc4e60806310cf
  | 7, 9 => 0xa0042049a89492e33aa04114f749e2599cf71a42
  | 7, 10 => 0x218ee03cb759442a80cf0988713a0b114cb73042
  | 7, 11 => 0x7b1c87c5ee7b8879b8ce1024e1284e0186020009
  | 7, 12 => 0x131ee13a42038cf11a4f024ad798ce55aaf0cc04
  | 7, 13 => 0x599e05bdc01be8e12cc24bd3743d5351aa901006
  | 7, 14 => 0x30aef101cb
  | 8, 0 => 0xa2c12000c212cc29312b0184f5add51180f01b05
  | 8, 1 => 0x12e6671ad97c8d293c4b238461316259a4a589ef
  | 8, 2 => 0x36971798cf41b025ace07480b768ca599c07be0e
  | 8, 3 => 0x3396036c8611896998cb138cf7496b338cf7218f
  | 8, 4 => 0x590c2599cb33f4f03c4632d8b788c25b8cb10a4b
  | 8, 5 => 0x4bde6781eb6164b78a12960323090e749cb12c52
  | 8, 6 => 0x354d3d2ce6a880c30368338c03620633d625bdc6
  | 8, 7 => 0x99ef318085bd6e7897b798c25ad207996b58132
  | 8, 8 => 0x3200a098cb5380679a4e5d80f2484e299c292c4b
  | 8, 9 => 0x9e6101e0799f393dc692cc22196bd98c271640
  | 8, 10 => 0x7ade2338cb72cc2b00027156e74dc1338c211aae
  | 8, 11 => 0x1cc03380b9ac6632c865dd2f141ee554c65835b
  | 8, 12 => 0x33c827298f7884659b062816fc11615984b5adee
  | 8, 13 => 0x3184b118d5319cf101d612c0f91806234cc5c9eb
  | 8, 14 => 0x80818208e6318ab319c231a6f1180f72e0b48000
  | 8, 15 => 0xb385200b6e7c9c42000291d2e52dc8aa0067bc02
  | 8, 16 => 0xaeca318cf10840025da12e0f318c2a996032dcf
  | 8, 17 => 0x11c27
  | 9, 0 => 0x166598c65c8cb5acc6
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_95 roots_95 7 s ws hint
  | 1 => checkCutEntry dom_125 roots_125 7 s ws hint
  | 2 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 3 => checkCutEntry dom_63 roots_63 7 s ws hint
  | 4 => checkCutEntry dom_122 roots_122 7 s ws hint
  | 5 => checkCutEntry dom_111 roots_111 7 s ws hint
  | 6 => checkCutEntry dom_123 roots_123 8 s ws hint
  | 7 => checkCutEntry dom_59 roots_59 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 35 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 32 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 35 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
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
private theorem z7_512 : ∀ i, 512 ≤ i → i < 513 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 512 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 513 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 z7_240)))) (range_split (range_split (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304)) (range_split (range_split z7_320 z7_336) (range_split z7_352 z7_368))) (range_split (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432)) (range_split (range_split z7_448 z7_464) (range_split z7_480 (range_split z7_496 z7_512))))))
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
private theorem z8_528 : ∀ i, 528 ≤ i → i < 539 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 11 528 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 539 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112))) (range_split (range_split (range_split z8_128 z8_144) (range_split z8_160 z8_176)) (range_split (range_split z8_192 z8_208) (range_split z8_224 (range_split z8_240 z8_256))))) (range_split (range_split (range_split (range_split z8_272 z8_288) (range_split z8_304 z8_320)) (range_split (range_split z8_336 z8_352) (range_split z8_368 z8_384))) (range_split (range_split (range_split z8_400 z8_416) (range_split z8_432 z8_448)) (range_split (range_split z8_464 z8_480) (range_split z8_496 (range_split z8_512 z8_528))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 45 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 13 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 45 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282366682321879891218940173333078016 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 1]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [3, 9]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [11, 10]⟩, ⟨.and, [12, 4]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [15, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_102771__k11_aux

theorem PEqualNP.Outside.V_meta_102771__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366682321879891218940173333078016 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366682321879891218940173333078016 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_102771__k11_aux.upper, PEqualNP.Outside.V_meta_102771__k11_aux.lower⟩
