import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129567__k11_aux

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

def dom_19 : Nat := 0xf000f
def goal_19 : Nat := 0x7777333377773333777733337777333377773333777733337777333377773333
def roots_19 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0]

def dom_26 : Nat := 0x5050505
def goal_26 : Nat := 0xccff0033ccff0033ccff0033ccff0033ccff0033ccff0033ccff0033ccff0033
def roots_26 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_50 : Nat := 0x5000500050005
def goal_50 : Nat := 0x33333333ffff333333333333ffff333333333333ffff333333333333ffff3333
def roots_50 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0xcc770033cc770033cc770033cc770033cc770033cc770033cc770033cc770033
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0xbbbbbbbb77773333bbbbbbbb77773333bbbbbbbb77773333bbbbbbbb77773333
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0xcc330033ccff0033cc330033ccff0033cc330033ccff0033cc330033ccff0033
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xeebbaabbcc770033eebbaabbcc770033eebbaabbcc770033eebbaabbcc770033
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xeebbaabbecf7a0b3eebbaabbecf7a0b3eebbaabbecf7a0b3eebbaabbecf7a0b3
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_19
def pairsG : List (Nat × Nat) := [(2, 0), (3, 1), (2, 18), (19, 17), (19, 18)]
def r1sG : List Nat := [2, 3, 2, 19, 19]
def r2sG : List Nat := [0, 1, 18, 17, 18]
def mpG : Nat := 0x1f
def pool6G : List Nat := [20972644073472]
def xsM : List Nat := roots_19.map (· &&& dom_19)
def goalM : Nat := goal_19 &&& dom_19
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x2468194f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0000c000ca000a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 20 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x63fa
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x728a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 5 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 5 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_19 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_19 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_19 goalM u ys) : RunD dom_19 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_19 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_19 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_19 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_19 roots_19 goal_19 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_19 goal_19 := by
    have h0 : isConstB dom_19 goal_19 = false := by decide +kernel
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

end S_19

theorem low_19 : Lower dom_19 roots_19 goal_19 4 := S_19.noCircuit

namespace S_26
def pairsG : List (Nat × Nat) := [(2, 0), (8, 0), (2, 18), (10, 26), (24, 16), (24, 26)]
def r1sG : List Nat := [2, 8, 2, 10, 24, 24]
def r2sG : List Nat := [0, 0, 18, 26, 16, 26]
def mpG : Nat := 0x3f
def pool6G : List Nat := [11038233722880]
def xsM : List Nat := roots_26.map (· &&& dom_26)
def goalM : Nat := goal_26 &&& dom_26
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x78668e32
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x141400028002804040404
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 27 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x30e8d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3ca2c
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_26 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_26 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_26 goalM u ys) : RunD dom_26 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_26 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_26 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_26 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_26 roots_26 goal_26 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_26 goal_26 := by
    have h0 : isConstB dom_26 goal_26 = false := by decide +kernel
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

end S_26

theorem low_26 : Lower dom_26 roots_26 goal_26 4 := S_26.noCircuit

def isoMv_50 : List (Nat × Nat) := [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_50 : Lower dom_50 roots_50 goal_50 4 :=
  lower_iso isoMv_50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_19

namespace S_27
def pairsG : List (Nat × Nat) := [(2, 0), (8, 0), (3, 1), (9, 1), (2, 18), (10, 26), (11, 27), (24, 16), (19, 17), (25, 17), (19, 18), (19, 27), (24, 26), (25, 27)]
def r1sG : List Nat := [2, 8, 3, 9, 2, 10, 11, 24, 19, 25, 19, 19, 24, 25]
def r2sG : List Nat := [0, 0, 1, 1, 18, 26, 27, 16, 17, 17, 18, 27, 26, 27]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [12142057095168]
def xsM : List Nat := roots_27.map (· &&& dom_27)
def goalM : Nat := goal_27 &&& dom_27
def NN : Nat → Nat
  | 3 => 1
  | 4 => 43
  | 5 => 18
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x53255710
  | 4, 0 => 0xfe59022bf72357e0f68cf4d7f27bfa63d8d7dd0cd8a4eab8d4409171d2860935cb9141e8cb44a916c1bc9e2ac00215ee9ff375079ad1e5af99175d7398f93267989f25a88debeb8486753f20837fed89816226187ccc59d67b11d19a68c3aab465f1de715fe239775d2c8f4b5b72070f5854dc5a503b04bf4f91bb574184facc3c2c073439a0613537e5d8f921e5304121a3d5421ae1bc3608adecb606d8a0f2051e18b604ffedaa04c059f7
  | 5, 0 => 0xfe59022be0c836d4e0537652dfc18511de06fcd5c60a764cc0b3abc79dfa85c59d824dfa9d277db16a5fbd6e551e2d1139a0613537e5d8f937c7aded256ff9442543baa61a9db4f6
  | 6, 0 => 0x9d277db1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a000000f000ff0f0303f000f00a0a0a0af0f0000f040f04c0c0c0c
  | 0, 1 => 0xa0a0f0f8080808303030350500000000c0cc080c080000f0fc0c0000
  | 0, 2 => 0xf0a0f00f0a00003030f0ff080f08b0b0b0bf0c0f0c8080000f0a0f0a
  | 0, 3 => 0xe0e0e0ef0f0f004040404f0c00000050005e0e0000f0f0c0c5050505
  | 0, 4 => 0xf0f0a0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x20403
  | 4, 0, 0 => 0x10020e40844cd44842034100211409010d408400f41000c94100203408438d408400c41000cb408400a400318940080c640801c641440034
  | 4, 0, 1 => 0x100218411a003410334941080cd40841cd46442034080386408460d409710040961004404009440400841000d541440cd409410041003894
  | 4, 0, 2 => 0x840cd4084013408401d4080606470400341003c941001c941002074083346408401b41006094
  | 5, 0, 0 => 0x240401021000c950840080d4211f003500210039021000cd56421000d40084003400200319024840035004003250010020340021001d024040035002100611e0840035
  | 5, 0, 1 => 0x210335200840035
  | 6, 0, 0 => 0x840034
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 28 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xbc00d15fe2b2eabd33f80cbecd75
  | 0, 1 => 0xbdfcd44ca2908001d4d6401fcd00
  | 0, 2 => 0xffabf80cbfffeeff3bfff3403fee
  | 0, 3 => 0xbdf7fea00c7f800046f00ffd50b3
  | 0, 4 => 0x3fcc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xad0079fffff860ad33ff0f1c3c70
  | 0, 1 => 0xad3e8400e3d4b00003860003fc70
  | 0, 2 => 0xed83b600e3f860af3fc70a103b6c
  | 0, 3 => 0xfdf3ff050c3c70124ff70ffc14b3
  | 0, 4 => 0x3ffc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 33 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 33 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 33 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 33 then wireAt i else 0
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
  | 4 => 20
  | 5 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf2e14f91e0537652d5474334ce694567c4171feec0b3abc7b4d3600fad8bb60f9d277db16a5fbd6e53f91fdd5128d93e49f520c837c7aded3734731c2543baa621b3afde1b9f7aa40d9cccbc01e5031e
  | 5, 0 => 0x7ce430df7ca810b76a603d985ca6efbe4dec47600650cdc405d02eb9
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x51608
  | 5, 0 => 0x2c
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_26 roots_26 4 s ws hint
  | 1 => checkCutEntry dom_19 roots_19 4 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_19 _ hc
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
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 43 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 11 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 43 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 18 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 18 → Z 5 i = true := (range_split z5_0 z5_16)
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
  scr dom_27 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_27 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_27 roots_27 goal_27 7 := by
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

theorem low_27 : Lower dom_27 roots_27 goal_27 7 := S_27.noCircuit

namespace S_51
def pairsG : List (Nat × Nat) := [(2, 0), (3, 1), (2, 18), (3, 35), (19, 17), (19, 18), (50, 18), (19, 51), (34, 32), (34, 35), (50, 48), (50, 51)]
def r1sG : List Nat := [2, 3, 2, 3, 19, 19, 50, 19, 34, 34, 50, 50]
def r2sG : List Nat := [0, 1, 18, 35, 17, 18, 18, 51, 32, 35, 48, 51]
def mpG : Nat := 0xfff
def pool6G : List Nat := [20972644073472]
def xsM : List Nat := roots_51.map (· &&& dom_51)
def goalM : Nat := goal_51 &&& dom_51
def NN : Nat → Nat
  | 3 => 3
  | 4 => 32
  | 5 => 14
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf4ee7a8c29c84e020b5ed36e
  | 4, 0 => 0xdada81c5d9ab9915c5df4773bc9cac43b6e75c009e9958d19bf89883979fbf147f495d5279940d0f74a8eeb75ae88119574cc84f502bafba4de376ad4d92d9074a62c44e47c8ff9c45710c834213af59416b76d541107ce140fb48ae3cc60ec63bb626922724ebdc22cc126d1f36c275109027bc103f8a160a6bcbba07ae7742
  | 5, 0 => 0x9e9958d17edf20c8614609e04b5405dd4ae3d7b647c8ff9c4758d175459eb59a4213af592e5ade2929c5ac2a26366b082368236309277e36
  | 6, 0 => 0x29c5ac2a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f00030003f0000000f0000b000b000b000bf000f000000005000500050000f000f00000005c000c000c000ca000a000a000a
  | 0, 1 => 0xf0000000ff0003000f0003f0000000c00008000800080008c000c00000000f000a000f000af000a00000000a000f000a000f
  | 0, 2 => 0xfc0008000c0008c0000000c0000300030003000300000000f000ff000f000f000000000000c000c5000500050005
  | 0, 3 => 0xf000f000a000ae000e000e000e0000c0000000cf000c000f000cf000f000f000a3000f0003000ff000f000c0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x7314c811988203
  | 4, 0, 0 => 0x204174206a04206c042040f4206b043029349103043041142060f43982042382042342043056c4505604524204205004
  | 4, 0, 1 => 0x2041c426ea043061342541442028f42181443981442381440aea040ac0f4d10204305704204194c10204219944228144
  | 5, 0, 0 => 0x430289e2182050182b0210c1a816443040a0206a04048810210c103d404081e84374205010c1021366081404306084304145
  | 6, 0, 0 => 0x218204
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 52 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf40cf00baf40f40f45fff0ba
  | 0, 1 => 0x30fcf0cf00baf40cfac403bf
  | 0, 2 => 0xfcfacf00000bfff00bff45
  | 0, 3 => 0xffafff30ffffffa30fff0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf9bcf4f9bf88564f89aeca9a
  | 0, 1 => 0x30bdf7ce4a88a88efee88b9b
  | 0, 2 => 0x3aec8e4513077ffc064565
  | 0, 3 => 0xf9aafe208efcffe71bfec
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 31 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 31 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 31 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 31 then wireAt i else 0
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
  | 4 => 15
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd261a399b2508c7e7ed92f2b7c7151f177be232f7316d6a061cab86f614609e059bdf02d587818bd4758d1754508472e29c5ac2a236823630d0f8b7c
  | 5, 0 => 0x77ee626857b2db9418e3986409463f30
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x10b1
  | 5, 0 => 0x9
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_50 roots_50 4 s ws hint
  | 1 => checkCutEntry dom_19 roots_19 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_51 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_50 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_19 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_51 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_51 == dom_51) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_51 goalM u ys) : RunD dom_51 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_51 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 32 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 14 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 0 = true)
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
  scr dom_51 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_51 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_51 roots_51 goal_51 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_51 goal_51 := by
    have h0 : isConstB dom_51 goal_51 = false := by decide +kernel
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

end S_51

theorem low_51 : Lower dom_51 roots_51 goal_51 7 := S_51.noCircuit

def isoMv_58 : List (Nat × Nat) := [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_58 : Lower dom_58 roots_58 goal_58 7 :=
  lower_iso isoMv_58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27

namespace S_59
def pairsG : List (Nat × Nat) := [(2, 0), (8, 0), (3, 1), (9, 1), (2, 18), (3, 35), (9, 41), (10, 26), (11, 27), (11, 43), (24, 16), (19, 17), (25, 17), (19, 18), (50, 18), (19, 27), (19, 51), (24, 26), (25, 27), (25, 57), (34, 32), (40, 32), (34, 35), (40, 41), (42, 43), (42, 58), (50, 48), (56, 48), (50, 51), (50, 58), (56, 57), (56, 58)]
def r1sG : List Nat := [2, 8, 3, 9, 2, 3, 9, 10, 11, 11, 24, 19, 25, 19, 50, 19, 19, 24, 25, 25, 34, 40, 34, 40, 42, 42, 50, 56, 50, 50, 56, 56]
def r2sG : List Nat := [0, 0, 1, 1, 18, 35, 41, 26, 27, 43, 16, 17, 17, 18, 18, 27, 51, 26, 27, 57, 32, 32, 35, 41, 43, 58, 48, 48, 51, 58, 57, 58]
def mpG : Nat := 0xffffffff
def pool6G : List Nat := [12142057095168]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 4 => 17
  | 5 => 369
  | 6 => 721
  | 7 => 201
  | 8 => 16
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfd9d64bef1a6abe5ec365175d7c05570d4bd9e05b6f4b757b34f051b9106ce1b8489db3c83a0aedb6d1127cc59d1d9f94bff9efe4505c0903789a2f9313d809204d76592
  | 5, 0 => 0x22f158b2228cd0dd2119fe4120be47dd208fd5e4206d535020166b9b1f8375681f5cdaa91e185e3c1dc255bd1daaba6b1bf534511a338dbc19dcb7bb18e0911717f1411c17a04cb8171d3b6e16dc9bfd16c9e41215c7fb38156f71c9154d787c14e1df9314dac1cf14c0efb5149228de14684ad813f237fd13cf68a61382dfff12e3f6691242dad012099f5911d7b01e118ddd931145c8b1111d4a0f0f5b74760db1ecb50da246260d79f72c0d0d1d4c0c7696fc0c18a5c70bd12d890b56293f0b335f430b1569ff0a1afcc9086ab43e06ada57b067b4133061686e205bb7c080521ffb40485ebad03e4b47902fdbb1f023a1f44023176c5014c4921004499dd
  | 5, 1 => 0x3f2eac673e3e80853def1dab3c4ec2203c394e2c3c00c4b43b14195c3b128e3039ffd8cf3948ed3038d0dab338c12e9c3836764337a5e6ef3795af7c36ba266d3670acf6365b57d5360bf4fb35fb106e35f4eb3035695bdd351f4a3a3509218b34ec87a53471700f33643962330e1c3b320953c3313d809230c6bc2230be6dec2ebb0ad02e57ed0d2e1ef0052d86332d2cc75fe12ca16a792bfc92ce2bddea262bda4c3a2b1cdd962ab26d952a1ad12c29e5e5c929cdbe7428cb4ddc28a1708d2825358e277d0b0e2740035926b1b22826a30e7526a12ce126865b4c26779310265b8b7b260d891125fb86ec25ec4c28252d3202240bc887239063832347f0ec
  | 5, 2 => 0x5c6a35175be256ea5bdbcbc75b794efd5b2d65085ac4fd735aa3d4d45a621e0b5a323cd058a89c715864abc358542bfb581842db57d4b19057cb46ff570c8b4756cefdd3565ba1e75522a63154d19328544c65c65421fa32535af14d5344ca5c52c3d2b451fe85d651ed40ca512e6d7e50fa3ad5502789f8501527b04fce6a2d4f7e2dc24f15a39d4f07abd44e44c9ce4e2e8fe74de2e62d4d5160114d2f656a4b8f39824b18bfc54b1344044aed68e94a07128349d8770b48855d94475755af4602ee5e451bb423440998064395690642e31ba142d055c04281d5cb4216d747420b889441f9821f41b5917141a511a94176bd7740c856b8404e2a8a402ed3c5
  | 5, 3 => 0x8cdc1f978b527f388a975eb088bf2a0488280b6b8809784087cd00918751798186dd499085515b428489db3c83f212c8832c2ec4831a83b582d3ff4c81e849b47f2a44d07e8912367dae8f107bdf44077b28b1e679b3d8cc79853d54795292f6786b2f6077f72aea7719ca28759148c17531673774ed768974e63f4c748e979573505a47731eab407231520c7225a9bf6e64d0836e41ec816d0a4dd96c5941e36bae22d66b80ad7a6b5f49256ab1241c6a6fa18f6a6bce526997fb1668c04462670125ba66653def663ed16c66305113658be7aa6495e162640e23ee63108db862ea6be462d8795261fac44e60784b95604b67215ffc89cf5df314835cb208b0
  | 5, 4 => 0xbf938d20bf0d289dbede9ddebeaf9896bb6497cdbaa804e9b966cb47b9068db5b8f089dfb83ef93fb818214ab72a66a6b49efd4fb323478fb153fc86b1432d34b007e7aeaf081fa3ae95ac6dad259767ac143977aa51af40a9b868dfa8a79080a68fbc98a62431eea620cf2ca6128105a605767ca5f5ff83a3124aaea20ca314a1366c63a07b4c549f122f0f9e9636349e76f4dc9db86b349d2649df9b8ac0079aa4e2349a34eed999db491699c99e079997c5d39980fe9298680ecd97d97fc196ec465894dd13df94a7f9f794320cd89401def3938d1a8393574d3a9341e86c928925b691ca995691af960f8fc656c28f5284d98dc8e47a8d4a75628d14c5ec
  | 5, 5 => 0xff18e0e6fe0663f2fe014858fa543f65f8aa3786f875dda5f6fefb12f366d7d6f2f75e9bf057d978ede3b835ed881288ec365175ebf999f9eb281d7de9d395b1e7522e06e6d6bb09e55b0549e4fac21be38bba40e289d01ee0ff092fdd8ad386dd6f3deadbe8f2cddb4acbd3da76304cd7ffcb0ad7c05570d744aa82d642a772d260bf04d215ab45d0fd6e99cfd97a96cf9a09becddcc74ccc8f1d24cc3555cecba2d4e1c813a3e3c5b941a3c44223e3c3c715fac325c536c1cdaa36c093b47ec000a234
  | 6, 0 => 0xdb4d2390d9ff5990d84f0fe0d4100500cfc85b70cc76e6e0cb713c80c11a2fc0bfe31b40bfe14e00be632450bb75ff10badf34e0bad5cdd0b8ddc340a91ce750a85181f0a7de0e20a7c10cf0a4f965b0a4de4470a23bc7e0a21b20109477832092c728a092765230862f28508553bcd08255a9207e169e407a47fc5075baca8070872350704cf4f06eb672106eae77706ada57b0657c985063a50e90623e2d3061686e205d4d86f05bb7c08053ff4f804ef471004d4520b04c21b9504ac6056046910f604618c3e0427d895032dbbde03211e5b02ff500a02e1fae2026b4288023176c5021f64a401bbb1ff01719af3013b9c6800b1c99a00821998005be59c
  | 6, 1 => 0x2040f09e1fe9cd101fd327d51fc17fe51f99cfba1f9593821f6dcaef1f6806501f30f4751ee6df281e64adca1e2d61cf1d70b7a61d5f1f0b1d5c6bec1d3543331cea1f711cb830d21c7034d71c3839ed1c0ebc0c1bfaf8f51b9345891b74ee211a9f51f919de084b18a3deac18674ff3182f5a9a179be0b11769432916f75cbe161b51c115c7fb381524e27914dac1cf147d4920142d891e1370a182134e83c4133e03fc12d8e15b12d3930312bba979124ef9f6124e5c6612184d6e1145c8b11113eb5810a8cc56109eff39107a30de106e93b7106864cc0f92c8ef0f6186a10f3661320f246cdd0f132cf10ea70e9e0e8626160e572a460e1569fa0def8362
  | 6, 2 => 0x343b3598342039123409ff2033c8943e33a1ddbe332a7f1f330c6d7e32ed33b332ddc31b329adeda31ebfe9b31a80ded313a0ded311e2165307b20c230146a7a2f8859322dec53182cf0728d2c9b4f842c8c682f2c4877812b49df182adffb522aa15e862a91b36c2985507d28fd76b828e86c7328402ab7281d0f6f27fdf77a27882bf8273e44c226cbce7f26ac8744269efcc726506c52262518a425ea48ac25d214ba25a8b45b25a2aa052529cf2d2518b74924ea266f24ba301024a5054e248bbf1a2431a96223c5c6802367cd80235c0748230c80ae22e0944b22bd7f9b2228958c21e3a7d721b53aa621770e50211f33e120f0d5e6207e6375206cfb8b
  | 6, 3 => 0x4446ecc043ea5ecd43b04213434decc542fab7374281d5cb41b59171414b5a0a4125d824411f3e6f4111959440f7eb374094444240677a1a4021edfe401483203fdbfbbe3f95b07a3f5ec7e63f36f9fb3ec76f313e7290d13df499f43def1dab3db768393d8a7e9e3d63839a3d223f5f3d1fc4d43ce8ec653cb40ec83c55fb053c2bb8c83c19786f3b9773ac3b9172373b303f923b07e3ae3af034e43aaee20a3aa6cec33a65af693a3a9d8c3a0b219a3a083b2739e3e82b39ce784a390afa3c38d93d4538c570de38a7345e388f873f388f78ec380a1c4337aaffe93779f31f374c325e36ca6731363d7ee1354fe8a0353b3e69353afde234d5a154346ee1de
  | 6, 4 => 0x57ef2af0579cdeaa5693ec6056836c98567467445619b8915601af4f55ef288255de4e6454dabbbe54d1932854b37608549886845420ea9a535478315305155752e79cbb52d4f05d52c357c2526c8c0051a864c75147e6404f71fcbc4f2b120a4eb0c3b04e5bd0ba4e2d804f4dad310a4d85fc1d4cb149c04ca9105a4c6505174c2c72734c0a56644ab779ef4a78d4c14a48afcf49eb5deb49dac6744950397d489276a14877b35f4821357a481fe2304812293a47b56ecb47af29d54770a3144766bdaa4763a759472c5938471dcf6b46f1be1046d06b6c46bddf75469a2b4b46899e38465781a3464470a645b621934586417e458493dc4557e38344cf8298
  | 6, 5 => 0x682089b767e357fc67aab76d670125ba66788788667079e86621170e6610328165b1c52f6578a331653d6e5b64b659f16457d326637386fd6354873a63508bcf63141d7a626757bd624e795c6233790d61fd745261ca7c3661a18f4e6186d2716163c51761423f3f60784b956070df0a5ffc89cf5ff87fd45fb324ef5f5524415ef9c9125ed4fa5a5e61af6f5e4ca52a5dc0a5215db64ba35d9b55405d404ae25c97c29a5c503d555c10f2625be3ad045bc632985bafac8c5b97805e5b794efd5b361aaa5b31ffa95b08402e5af908cd5a82bf615a7ab85e5a3a40425a2ff33f5a0daeff5a0a914f5a093e0559e2e08758e06fef5864abc3583b280658040f3c
  | 6, 6 => 0x7d4da3c37ccaf6617c03ec477bf4df697ba45b957b3c0d3e7b32f6e17a97b8bc7a9628b9799dbe5f797a8d97795292f679202cf978ff94217826856477ebcc41779fb16b7788b5fc774eaa587719ca2876c942d8765ed560760343f4756a7b13753a7abb75205e6474ed768974a364e673f2fc8a736164157358d2ab732b751b7317d14d725fdccb724669b072143ea771f0fc1171d16ef071ba33bc719455f5711590ac71053fa570f8fab070f75e9b70bcc951707312527061ce1b702702116f8de01d6f43ce7a6e59f5ed6d1a475d6d0a4dd96d00465f6c1637726c14712e6c131de46bab88036b80ad7a6b3615e26adaada1691740376872a02168516c6a
  | 6, 7 => 0x9560084d9553a0069524ff3194b96a7594b85f899462ba9d944cfcf7935f27f79338f29291b3484891715b769141bdd1912c7f739029a7e9901295a08fb963ce8f6d99ee8f58c91d8f5284d98f3675dc8ee2ce048e50cb228dcc74658dc8e47a8d4594178d30c6878cb380168c4a65998c11c50a8b8e71108b42871b8aa4b7b38a975eb089f2ee6d89bac38e89b757988970b1b188694e0e88097840875c2ddc8753e9aa8720c215867c16e2863ce2258613e05785626b678537c84485342ff18469bcaa83cadfd1835a326e832554d182a9e1d48254bf98823c0f118221c22b81ecc77b80dd4bb9803f422b7ff6c7217fe956937f60166a7df808407d8067f4
  | 6, 8 => 0xb3b99276b3785050b2a5bd99b27768c3b2338202b1c33376b1591820b153fc86b1538eb6b0bd2598b06f23d7b04ff5d1aefed914ae59fc0aae341e43ad845ad2ad107d17acb272afac4ac59cac048e53abf4661aab8a8bc5aa7d7eafaa51af40a9d88a6fa9bb8dcda7a6549fa6db7267a6bbcd35a6bafad1a61cb440a56d8bd1a4f218d4a4c1b390a2f7268fa178a9e5a13a02f7a1366c63a07b4c549ff5868a9f4be43c9e9636349e49b3ec9d99be469d0ef0249cc1da389c5794769c1f488e9c1bdd469bf6a3479be46bea9bd6d5f79b1bb5e89b0cde449a6feb619a5a7cdc99b9cfe0997d750698739ed097d81cca9761ad0996ad774d95f9bb0a959f0c57
  | 6, 9 => 0xd221c527d1bbcd2dd1b761f8d13273e0d0fd6e99d0e31106d0bfaa1cd0b1d339cf2e885fcecf0dfdce600c02cdf20627cd56a813cc0d623ccb9dd82dcb686079cb5c2bd0caf02a97ca4a10ecca1c9840c9ace7e6c71780ffc6e17c44c627d969c5a11094c4f235f2c4bd01d4c4787c3cc45c9427c4472eebc3c715fac3b9024cc3b503d9c3a23c96c3768eaac2a57f06c1dfbb69c150b0b8c00159a9bfec4820bf938d20befe0d53bec18a79be677f8ebe4f10b3bdfaae7bbde482a3bdaedf40bcf141aabc1dcfc6bbf11a4cbaef0d8dba33f6b4ba02d736b9cdf561b8ef7a47b8388023b7e91d49b7d6ff2fb6d78843b61a55e5b559a743b49efd4fb42f5df8
  | 6, 10 => 0xf1a5d6e4f16eff62efb47e92efa8af33eef9715feee77627ee65425eede74ec9ed881288ed61a48aed369c59ec5dae6aeb7e8e9ceb4889e1ea20db03e9f01ca9e9703373e94dc49ce905abf2e8c92918e8a3ef19e8667c4ae8287c1ce8200fe9e7ced2a5e660c62de62ac0d8e6256e65e48cc21be3ee2e30e2cb21e3e2706806e1f67641e0ff092fe0d8e75bdfe1b766deaace80de57fc56ddd9cb45dd0a8d56dc9f8dc0dc6cbdeedc502ae6dc1ae5c0dc0fe5bddb9f72c3db7950efdb4acbd3da6c60ccda6b8893da617257d89b3b3dd8966b95d87c835bd83bbce2d6ad6a45d6920a4cd642a772d635f13fd60c2cf2d4b0696dd471e80fd45d1269d33c813e
  | 6, 11 => 0xffe05e8cfdc4daeefcfd41a3fca1abb7fb64177ffab971d8f904e20ff8d8f5acf76e710ff61500dbf6048113f5dea34cf508459ff4ddc75ff43d9c01f322e73cf1bdb5b0
  | 7, 0 => 0x34996d143483af6e31a80ded31591f8f2f4793972efef5dc2dd9fd012db806ed2c72e1272c4877812b7939922adb6a2a299f5f7028402ab727797ab825f3c55f25991dde245bffc0235c074822e0944b20ac4b222094c343205d0207203987721f67255c1f65d2121dfc70dc1c69f4651c2b91e01bc5544f1bad76361afd6b9b1a901e091a053ebc17d2f667163fe2eb15ba0beb15a12d8a15862d3b15502880134e83c41227ae881041971e0fd568ce0fa2f1830e6d1e690e5af45c0deeed580d4100500cc750e90bd6e5ff0bbf8ee70bb75ff10a435b17093102920921fd8007e169e406a72c5f0657c985058c315d0489176f029e0a340259b6e900591830
  | 7, 1 => 0x7a007ffe795292f6754cefe073f2fc8a734caeea6ded187e6d558b646bac95bf6993399b696d0a1367821226670c46a4640fd9c6640d73a762227bba61acb0385f5742815edd3ff35e119dbf5dd032dd5d0e41fb5cf4d2525bafac8c5af908cd5a1c091959f7ac1557aeab8f5599726154a8fd255366037952e18de0519c681a518fca97505612b14faa48a44ee5a14d4e066d0d4bbcd9454a002b7b49860ae1480b13b7467770444505fc7644c40fa444a0950f4442ab3142e8a51642ab7d4b42a5390741b5917141a37f504117d9d8400634443fa6660a3f6479383e9b48293d5622633d45a29b3c55fb053bc27ef03aa69dd83a63065a385ec8e537b9a1d8
  | 7, 2 => 0xe7ec2142e6f491ece4fac21be444800be3c07e07e194fb80e021f484df9b2bafddc13115dc502ae6dc3b20a1d7bb76b2d6f0947ad471e80fd0c36bd4d0b1d339cf1251a3cb523ccdca6f9eefc1c86a5bc1a9de74c0b515ecc093b47ebf67a6ecbc4a4808bb341e12ba1a343fb5495204ad958a07a967b509a30732c0a25b8bc3a15648f7a10c80aea0379c479e27559d9d42d0d79d1f6fec9c1bdd469bc0aa1697e33a6b961dd6119552906e92590b0991784a87912c7f738fe0d38a8d65df398be91fc38bcce9078b8e71108a001e73895ee1208747e9818715e09a868989578616d16285db9c4f84125e4a82fcbece807c05e37f60166a7ebb14a77eb2c7de
  | 7, 3 => 0xfab971d8f87a1212f61500dbf508459fefa8af33eee77627ee6432c6e987dfbbe8c92918
  | 8, 0 => 0xebb17d13e4fac21bdf9b2bafc093b47ebb341e12b5f0be62a967b5099374a8b29113e5437407ca1a6ecbae435bafac8c3d562263104786800f0260ba0d6ebd47
  | 9, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0ff0f0f0f00000000a0a0a0a0a0a0a0a3030c0c03030c0cf0f0f0f00030003f000f000f000f00c0c00000c0c0000a0b0a0b0a0b0a0b
  | 0, 1 => 0xc0f00030c0f0003c0c00030c0c000300f0003000f000300f000f000f000f3030f0f03030f0ff000f0c0f000f0c505050505050505c0c03030c0c0303
  | 0, 2 => 0xf0f00000f0f0000303030303030303f0f03030f0f03033030000030300003030f0c03030f0cf030f0f0f030f0f3000f0c03000f0cf030f030f030f03
  | 0, 3 => 0x505050505050000f0f01010f0f0101a0a0a0a0a080a00f0f0a0a000000000000f0f00000f0ff0f00030f0f0003c0c0c0c0c0c0c0ca0a0a0a0a080a08
  | 0, 4 => 0xc0c00000c0cf000f000f000f0cf0e0c0c0f0e0c0cf0c0f0c00000000e0e0e0e00000000e0e00000e0e0000f0f0f0f00000505a0a0a0a08080808
  | 0, 5 => 0xe0e0a0a000000005040504050405040000f0f03030f0ff000f000f040f04f0c0f0c0f0c0f0cf0f0f0c00000000f0f03030f0f0202a080a080a080a08
  | 0, 6 => 0xc0c0f0f0c0c0f0fa0a0a0a0b0b0b0bf000f000f000300f0e00000f0e0000a0a0a080a0a0a08f0c00000f0c000000000000e0e0e0ef0a0f0a0f0a0f0a
  | 0, 7 => 0x30003000300030030f0f00030f0f000030300000303f0f0c0c0e0e0c0c5050505050504040000f0f00000c0ca0a0a0a0b0b0f0fc0c0c0c00000c0c
  | 0, 8 => 0xf0f0f0f00000f0fa0a0a0a0a0a0000f000f000b000b00505050504040000f0f00000e0e000000000000f0c0f0ca0a0a0a0a0a0a00f0003000f000300
  | 0, 9 => 0x300000003f0f0f0c0f0f0f0c303020203030202f0f00000f0c0000f0f0b0b00000000f0f0f0f01010101a0a0a0a08080000a0b0a0a0a0b0a0a
  | 0, 10 => 0xf0e0a0a00000000f0f0e0e00000000f0f00000f0f0303b0b0b0b0b0b0b0b00000000f0f0a0af0f0f0f0c0c0000f0f00000f000000f0f0c0c0f0f0c0c
  | 0, 11 => 0xf0f03030c0c0000c0c0c0c0c0c0000f0f0f0f00010001a0a0a0a0b0b0a0ad0d01010d0d01010000f0c00000f0cc000c0c0c000c0c505050505050500
  | 0, 12 => 0xf0f03020f0f03020000f0f00030f0f00000000f0e0f0e3030f0f00000c0cf0f0a0a0f0f0a0af0e0f0e00000000f0f00000c0c0000a0a0a0a0a0a0808
  | 0, 13 => 0x303030003030300f0f0b0b0f0f0b0be0e0a0a0e0e0a0ac0800000c080000a080a0a0a080a0af0c03000f0c03005050504050505040000e0e00000e0e
  | 0, 14 => 0xf0f0f030f0f0f03f000f030f000f03000000c0000000cf000f0f0f000f0fe0e02020e0e0202f0f00000f0f0101c0c0c000c0c0c001010f0f01010f0f
  | 0, 15 => 0xa0a0a0a0a0a0b0b0000f0f01010f0fe0e0f0f0000000000000000e0e0a0af0f0f0f030303030000f0f00000e0ef0c0f000f0c0f00a0a0a0a0a0a0a0f
  | 1, 0 => 0xf0ff0f0f0f0f0f0f00f0f0f0f0c0c0c0cf0f00000f0e0000f0f00010f0f00010000f0f00000f0ca0a0a0b0a0a0a0bf0f0f0f00000404
  | 1, 1 => 0x303030303030f0f101010101010101f0f0f0f0f000f00004000400040004505050504040404f0f0f0f0f0f0000f0f0f0f0f0c0f0ce0e0e0e0e0e0e0e
  | 1, 2 => 0x101050501010505f0a00000f0a0000f0f00000a0a0000f0f0f000f0f0f00000050500000505f0f0f0f0a0a0a0aa0a0f0f0a0a0f0ff0f0f0f00000c0c
  | 1, 3 => 0xf0f0f0f0000000ff0f0f0f0f0f0a0af0c0f0f0f0c0f0ff0e0f000f0e0f00e0e0e000e0e0e00c0c08080c0c0808b0b0a0a0b0b0a0af0e0a0a0f0e0a0a
  | 1, 4 => 0xf0f0f0f0e0e0000f0f0f0f0f0f0c0cf0f0c0c0f0c0c0cf0e0f0e0f0e0f0ef000f050f000f05f0f0e0e0f0f0e0e302030203020302000000000000303
  | 1, 5 => 0x3030303f0f0a0a0c0c0808000000005050505f0f0f0f0f0c0f00c0c0c0c0c080c08f0f0f0a0f0f0f0af030f000f030f00f0f0f0f0e0e0e0e
  | 1, 6 => 0xf0f0f0f0e0e0a0a0000f0f00000f00c0c00000808000000000000000000fa0a0a0a0a0a0f0f000000000000c0cf0300000f030000f0f0f0f0f030f03
  | 1, 7 => 0x10001000100010000000000f000ff0c0f0c0f0c0f000000000000f0000005000500050005f0f0f0f03030f0fc0c0c0c0c0c0c00000000f0000000f
  | 1, 8 => 0x101000001010000000000000000505003000000030000f0f0f0f0c080c08c0c00000c000000f0f0f0f0f0c0000003000f0003000ff0f0f0f0f0f0f0a
  | 1, 9 => 0xf0f0f0f0c0c0f0fc0c0c0c0c0c0808c080c080c080c08f010f010f010f01f0f0f0a00000000f0f0c0c0f0f0808303030f0303030fb0b00000b0b0000
  | 1, 10 => 0xc0c0d0d0c0c0d0df0f00000f0a0000f0f0f0f0c0c0c00f0f0f0f0f0a0f0af0f0f0f0f000f0fb0b0f0f0b0b0f0fc0c0c0c08080808f0c0f0c0f0c0000
  | 1, 11 => 0xf0f0c0c0f0f0c00f0f0f0f0f0e0f0ec0c0c0f0c0c0c0ff0f0f000f0a0f00a0a0b0b0a0a0b0b000000000050005f0f0f0f0c0c0808a0a0e0e0a0a0e0e
  | 1, 12 => 0xf0f00000a0af0f0f0e0f0f0f0e000000001010101f0f0f0f0a0a0f0ff0f0f0f0f0a0000000000004040404f0f0f0f0f0f0e0ef0f0f0f0b0b0b0b
  | 1, 13 => 0x303030302020202f0c0f0c0f080f08000000005050000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x61205114060a050b406020805406050b0d406100f0540605040c4020504074060a0105406020e0540601050d40608050c40a050b074060a01094020805074060205044030201004
  | 4, 0, 1 => 0x60205134
  | 5, 0, 0 => 0x240219091b51724021900519050b0c075232219050c521170219055061720160c5061702191f5061e021905517021900075060219011d51c0205161b5061a0219095060219011850615020916506170a0516515020514075
  | 5, 0, 1 => 0x60219050451c3202190550219010531530022f19015060219012e5060219052d50a19052707506172c19055062b12050b5060201281652a170205165061a020105506290205165060219282750617261905506250201055
  | 5, 0, 2 => 0x619050c3a5100201050750602190139506023801055062205160c506023705275032b0201055150219090751c1901050c5061702193650615350516534022319055170a19050751c1502051650602190133505160c1b075
  | 5, 0, 3 => 0x6340205165061505140c51540051607502190128075320219054250617024116506154005145061002050b5150201050750201053f07506150219205060205163e5060201093d5063c0201055061702193b506020916275
  | 5, 0, 4 => 0x61502054d5064c0219095061502050b5240219012854b150219055060219181b54a0219010550602014916506170219485470219461b50602050b3f50617450516506170219445240201053f51505160c075064319050c5
  | 5, 0, 5 => 0x61735051651702235416506020f19055020109160750219010553552510219055021909270750617020504506020f053f52a500201055061746160c5060201054f52219050c075064e0201335061001053f5060219280b5
  | 5, 0, 6 => 0x219051b3154e02010507502010527075060201201650602192e1b50602090b1650615401909557320219055031702190050602192027556021901055022f19051b5060228161b5000602050440219053e07506550219095
  | 5, 0, 7 => 0x6154001055064e02050b50602050b2754e240201055170205164253424021905517400516075060205165a5060219202d51c19050c1b5062b59051b506170219585060219331b52a2b0201055061519090c5240219053e5
  | 5, 0, 8 => 0x615025e0550602050b0451e022319055060259050b5061a02192855d170219055061a021905506150228165061702195c50615021946506150205165061501050c5060219490b55002050b07506025b1905506401901055
  | 5, 0, 9 => 0x661021936506634005165623202190550619090c2750219055a075030201053f52b02050b07506320209165501c0201055240219281b5060a19091b54a0219051b506610219285066102196050219090b075065f0205165
  | 5, 0, 10 => 0x6610209165060219093a5060a01051b515021905075060208053d5240219055a5211702051652b2402050b50617021f165060219056450209161b0750219051b535060219200b50302190105547170219465060109160c5
  | 5, 0, 11 => 0x602190566506170260165061901490c5060201053d55001050c07515240219055060a02050b5060220161b50602014616506021946275060205162750601050c2751c2b020105517021905655560219051b562022219055
  | 5, 0, 12 => 0x64c02190552b02010542524320219095060a190105506170219395064019051b5066702051650650050b0c51901090c07506172b59055150209160751702190531532021909075061702192e5060205162d506025e05275
  | 5, 0, 13 => 0x4b1502051650619050d1b5066e40190550650020805506026d196c50602196b1b502010516075066a02190554a1e021905502190527075061901200c51762020516506150220165061702196950223190568506320219205
  | 5, 0, 14 => 0x6170a01055060238050b506020105115060a0105275061502056f5065002012850650020160506500201055062b020511506020516685061519050c502370527075060219460b50602050b16506170249165030219051b5
  | 5, 0, 15 => 0x640010516506401905275060a19051b5211719050c50617191f0c50219050b075061e19050c519090c1b075067202190550602190141500060a0105406020801055061519050d5061502710550219057007517240209165
  | 5, 1, 0 => 0x61719360c5622b0201055060a37051b506760201055060a19055a5060201057550619050c2d50632021933506500201495062b7401055060273190550619200c1b5060105160c50619050c2754b17020516506320228165
  | 5, 1, 1 => 0x643021905506150205145062b0201495031702190550679100105502050b27075061719050d50617021978506150a19055067702010550619050d275060271052755002010907502221905315060a01050b50637050c275
  | 5, 1, 2 => 0x17021909425060219057e5062b0201205170205163152b2402010950619050b0c5060219411b5064c0219185027d19051b5243202192852b020109075021901057c5062b12010557b170219205060219057a506500201205
  | 5, 1, 3 => 0x615020105506610220165066e400516506170a37055060a37052758017021905506021908055066a0205165060201055a521021901055061702197f50602051427506170a1905506021905115060a1905275064005161b5
  | 5, 1, 4 => 0x31a0219055060219053e5061505160d503320219055060a19050b506830219055060219058250650020504506153519055172402192e506170219815061505160c50602050b3d5172402281650602190105506050b0c275
  | 5, 1, 5 => 0x6170a050b50602050b115060219051b5060a050b2751719050c315065002050b50601050c3d50602010504506020159055061740051650605160c2750640051627500060208054060a05161b50602010527506170208055
  | 5, 1, 6 => 0x1709160c075060a0516275067419055a506020f01055060237055a506050b160c5062b020f055060a0201055062b100105506430205165062b02050b500060a050b42b24020128506840219055061705160d506150a05165
  | 5, 1, 7 => 0x6150237055
  | 6, 0, 0 => 0x8a471702190568906170219096061e028819056060219010587600061901090c506172b022816606172b021946686060219051b60006150209165061702195e0960617021936056065019050c1b6631c02190105685066102192060006320219095061e170219056
  | 6, 0, 1 => 0x64e17021928606170219058f606172b025e05606172b02192e6002117021905506170219052767b060219010568a066319050c600061702191f5170219058e07600061e0219055000219091b0758d060219050b606170219058c6061761021909685061702198b6
  | 6, 0, 2 => 0x52060219050b6520617021949606940219091b6061719050c93692062b02010560602881905276000661021909517022f190105606172b021933606171991050c6900602190527606170219201b60617021901466061702010516685065002010568a061702191f6
  | 6, 0, 3 => 0x60219201b5061719050c3d6000602190146500060201051658a060219052760602190105976069602190105606179519050c64a170219058e6061702195905606170219052d6000602190527590061702190560602880105166857b17021905606100205161b6
  | 6, 0, 4 => 0x65017029a0568a0617021928606320219051b68a06170219606300219010507606170237052761c17021905166850602190109606170219990565017240219056069832021905600022f19010558a060201051668d060205161b61762300219056064c2b0219056
  | 6, 0, 5 => 0x172b02192807600060237052757b06170219096000617021936506179c021905685062b0201056061702199193606021905161b6061901050c1b60617029b190560630026d19016850617022016606171954050c606150205161b6061702190987600060219052d5
  | 6, 0, 6 => 0x6021938051b606a202190105617620288190565650170219056172b2402192860617020516a160617021905a060650021901096061510020516689060219051b606022219051b69f061702190569e061719050c60602195e051b606179d02190560677170205166
  | 6, 0, 7 => 0x6502b0201056066e15020516606740219091b6060a021905276a606170219606060219050b27606a517021905606320219053f6171905160c0768d063019010568d0615020516606171905140c68a0617020916606023705161b617a46202190560617a30219056
  | 6, 0, 8 => 0x61779021909685060219053a606170219054d67b061705160c6061502190516606170a021905606170219050b6a706170219056061719090c1b6061a0219053f602882319051b60602881905706060201050b1661724021901056941702051607606172b1019056
  | 6, 0, 9 => 0x619090c1b54706170205166ac0602190105606028819050b606170219ab056002402190105506aa02190105606170219056862a941702190569206430219056631c0219051b60617a90205166a8061719050c652061901050c68d060222190568506610205166
  | 6, 0, 10 => 0x8506430219056001c170205165b0061702190560617028805af606170219461b606170205161b6000602190568506ae1702190567b060219051b61c1702199a0568a060219050b6060205161b2760617020516ad600060219050b5061719058e0c6062b021901096
  | 6, 0, 11 => 0x21901050b07606021901b505606026d19051b685060219091b6062b3202051660617021905b4606170219b30568a060205161b60617021905b26470619050c1b600060219461b500060205161b50617b1020516606960219051b6023719051b07606028805161b6
  | 6, 0, 12 => 0x602190105bb606941702194160602190191056061702050b2760617021920af6ba06170219056064e320219056065017027105606170219b90560617741905b86b706170219056060219051bb66a8064302190560017240219095300219051b0760650170201096
  | 6, 0, 13 => 0x85061788050c60219051b27076064e94020105606950219010560617020516be6061732021928606740219010567b061502190560617bd021905606170219548e60617021905bc6060219051627606790219051b6066e17020516600065002010950615020516276
  | 6, 0, 14 => 0x6500219091b6c00617021905606a432021905606170219710960617021905bf606320288190565206170205166000602050b2750617021928166001705160c075a21c170219056061a17021905606021901053d6850617025405617025405160760615170205166
  | 6, 0, 15 => 0x89061702192868a061901050c68d064c02190568d063019051b68a0615020516600061a021905500061502051658a0632021905606021901c305606a20219051b606881901050c606172b0201096c206170219056000632021928506150288051660617021905c16
  | 6, 1, 0 => 0x61702370516606a40222190560617021905c760617021905c660617021938056aa1c1702190562b320219050760617021905c5606610219052d600062b0201095941c1702190565206026d190560602050b161b603172b021905617240219051b6c406170219056
  | 6, 1, 1 => 0x6631705160c606170219093d600240219051b50661021905af6063c17021905606500201051b606177402190968a06022219056170205161407606170219c8056a60617021920685061719200c6066102881905617100219050769e060219010568a06170219b36
  | 6, 1, 2 => 0x7b060201051668a061719090c6063719050c1b60617021905c9606021901091b6ba060219050b61517021905076061202190105602190105160764706630219056170219053f0760602190105146069c0222190562b2432021905617a4022319056062b0219091b6
  | 6, 1, 3 => 0x6ca17021905606021901058e6060219050b166061901050b0c6062b0201051b606170201053d68d0650020105606947419051b650170205160760650170205146001502190507506021971051b6a80602190105617240219053f6064e1702051660617020516276
  | 6, 1, 4 => 0x6170219059762a501702190560617a40205166065002190105617023719050761c17021905936aacb17021905606170219054f60694150219056a60661021905685066119050c6064e17021933606171019053f60006020516275857b1702051664706021991056
  | 6, 1, 5 => 0x8a0602199a056061702cd051660619050c1b276061719050cad60617cc0219056026d2f1901056170219091607606021905bb1b6061702190914606026d010516600061702281650617029905166a7060222190560006170205165520650020105600060201053d5
  | 6, 1, 6 => 0xcb63170219056172b020516076067902010516692061705160c6061702d1051668a0696021905606174c0219056060219051b3d606172b0205146061730026d19600170219053150617d0021905600061702192e506950219051b6cf060219051b606170219ce056
  | 6, 1, 7 => 0x52062b0201056062b021901286170201051607600064c0219055060219051b3a64e1702190507617021905270760617021920166d3060219051b6068819050c1b6062b0201053f68a06026d1905606021901d205606631502190565206021901096001c1719050c5
  | 6, 1, 8 => 0x61702050b1660615174019056063202190516606172b1005166000201051607506176102192069e060219051b6a60617020516685061705160c685060288010560002190527075d50617021905606170516140c60617510205166d4061702051668a0619050c1b6
  | 6, 1, 9 => 0x21905161b0760006610219205069402010516606021905141b6170219cd050760617d6021905606151719050c606150219053d60655021905af647060219091b606190105160c6064e500201056069402190527606170205164d6a60617025e0560617301905be6
  | 6, 1, 10 => 0x85060219012060617020516b867b060205161b600061519050c506170219056f6060222190516603061702190567902190105076ac061702190560017240219285000602050b165000615401905506501702010564a1702881905652061719050c61724028819056
  | 6, 1, 11 => 0x6790219050b606173719050c6060219058e1b60017020916075501c170219056d906170219056060219d8051b68a06500201056061702d719056b006170205166920615021905600065002010558606170205166a8060219051b606501705160c6062b0219053e6
  | 6, 1, 12 => 0x6170220165060219910527685061502190561502190516076170219050b0768a060219010960617021905da60615021905146060a19051b27606172b020128656170288190560694177419056211702190593606500219051b603170219053f6064e2b0201056
  | 6, 1, 13 => 0x60a19051b506170105160c6cf06170219056a60650020105606500237051b6061719050c276000219050b0757b0615020516606173202051668a062b020105606170219db05600062b02012850674021905276940219010507606170a19051b606a42b0201056
  | 6, 1, 14 => 0x650150219056061702220516600060105160c506dc1702190568a060219059360617025e051660602190105ad6000619050c27506940219050b606500201050b60006320205165062b0219281b6170205161b07606170219053d6501719050c07617021905b8076
  | 6, 1, 15 => 0x61905160c1b6062b0219055a6061702c805166064e1702710560006022205165171002051607694170219090760617100205146de061702190569206020105166000205161b075061702dd1905606021901051b6920602190527685060288051b6d306170219056
  | 6, 2, 0 => 0x61702190514606152b021905689064c021905606174302190560615170205146470617021909617320219050760602010516146062b0201050b606100219010568506610219096062b7419051b6061719d1050c606940205161b6062b0237051b606170237053d6
  | 6, 2, 1 => 0x61719050b0c6e0061702190560615401905166a6061719050c606150219010560006430219055000615020514506021901053f606df170219056000317021905506170205168760617120219056171901050c0760694170219206631c1702051661517020516076
  | 6, 2, 2 => 0x69402221905692060219050b6060237190105606740205161b606170a190527617300205160768506170209166000619050b0c5e10617021905606029105161b60650020105166060201051b2768a060219091b60694150205166065002190527606151905160c6
  | 6, 2, 3 => 0x605160c1b50650170237056062b0219052760617100201056060219051bad65206170219096001719090c07500060a1905275e30617021905606177902051668d0617021941606771502190560617021909be6061705160c1b6060205161b3d60617021905e26
  | 6, 2, 4 => 0x617401905166e4060219051b60615174005166179602190507606151702010568d0617300516600061719200c506170201053f6064e0219010560602190105276000610020105506120219050b692060205161b6060219050b1460006170a19055062b020105166
  | 6, 2, 5 => 0x617195e050c6061702190575606170205166f606500219050b606172b7419056000615400516506172b023705606a40219010560006150201055060219051b5a606020516141b606151705160c600060201053f506e617021905606100219051b60617021905e56
  | 6, 2, 6 => 0x60219051be76a217021905076067717021905600062219050c5501702190907692061901050c6060219d101056920615020516606150219051b617622b021905606172219050c69206320219056060219053f1b6061776021905600061505160c506021901cd056
  | 6, 2, 7 => 0x650170219206631c1719050c68d06150219056064e17020105600060219053e506170201052768a0663020516606023719051b6062b0219050b6061502051614606507902010560615100219056d40602190105606500205161b606170219053e60617027105166
  | 6, 2, 8 => 0x617e9021905606503202190568a470219051b60617021905e86062b0205161b60617a9021905606170205163d6061795020516600064e02010550006020105275172b0219090760617740205166063402881905606021901050b6aa17021905076066e150219056
  | 6, 2, 9 => 0x6021959051b600065002050b5000219010907585061719090c606172b0219206069450020105606020105161b606501901050c6064e0219051b60602190105b86060219051b2760650150205166a80602221905606501702050b617021901090760006174005165
  | 6, 2, 10 => 0x61a2b0219056000602190120506170219055a6061702051614606152b02051668d0602190527606172b02050b6060219cd051b6b706021901056060237051b2760610020105166e4061702190560617b1021905606170219012069e061702051660650022219056
  | 6, 2, 11 => 0x602190105c16e006170205166a8061702051660615170219056062b022219056060219010516600060219055a5061502010516600062b02050b5069d0219051b6066e1702190560615021905276920619050c1b6060219d1051b6060201050b2768d06020105166
  | 6, 2, 12 => 0x9206500201056067715020516606320219053e600065001050c50617023719056060a0219051b6060219050b1b60602371905276065017020516606501701050c606500201053d600061502190550617020516ea67b061702540568506028822056d4060219051b6
  | 6, 2, 13 => 0x170219091b076
  | 7, 0, 0 => 0x60201051650617a4028819057d406173002190578506631702190570000060219052750617026d1901057005017021905076868d0617021905700061702010516600064e17021905600061702190527606a2501702190579e06631702190570006172b02051668506941702190578a0617300219057
  | 7, 0, 1 => 0x9e92061702190578d061702190516706506317021905706171002190516700172b0219050760006790219010560092061719050c60006170219d10560006021905161b60006170219cd056061779021901057000617021905af60006026d1901056069450170219057000617a402190560617021905161b7
  | 7, 0, 2 => 0x6940219010560663172b02190570006150219051660006170219050b6a68a06170219057898d0617021905700000219010507506941702190105700a6061702190560085061719050c606151702190516700061751021905600000617020916500d40617021905600172b240219056001702190105076
  | 7, 0, 3 => 0x6171002051660006941702190960000060205161b5a88506170219057000017021909075000663021901056920650170219057868a061702190570086061702190560006170205161b60006501719050c6000617021905b860663170219010570000060219050b5a892061702190570650170219053d7
  | 7, 0, 4 => 0x61901050c500000615020516500061702195e05606170288221905700000632021905592061702190105700170219051b0768a06170219051670006170219051660006171901050c60006151702051660617028819051670006173202190569206172b0219057008d06170205166850650170219057
  | 7, 0, 5 => 0x61719090c50650172b021905700631c1702190560085060219010560663170219051b70017028823190560006940219051b685061702190105700000602221905500060288221905600920602190105600000219051b0750694170219051b78506172b02190578a061702195e057000617022219056
  | 7, 0, 6 => 0x6740219051b6001730021905076000617026d190560085061702190960006021991051b6008a061702051660000061702051650006500219010560006170288051660617740219051b70617021991051b7065017021901057007b061702190560006630219051b68a0617021905877000617021905876
  | 7, 0, 7 => 0x650170219051b70000065002010558a06941702190570006501702010560085060219051b68506170219051b7008d06173019056064e9417021905706a2170288190570092060219051b600062b02190105600000619050c1b50006177902190569206170219051b706172b02190105700061719050c1b6
  | 7, 0, 8 => 0x62b0219051b60617021901051b70006170219053d6000617950219056000617740219056000617021905bb600061702199105606172b0219051b78d06501702190570000062b0201055008a066302190567b06170219051670006172b02010560006500219051b60006170219710568a0663170219057
  | 7, 0, 9 => 0x7b06170205166064e50170219057d49206170219057850617021905af7008d060219010560017021905160760006170219051468506170288190578d0617021901057009e0617021905606172b0219053f7008a061719050c68606941702190570006021901051b6069417021905b87850617300219057
  | 7, 0, 10 => 0x617021901050b70617023719051b7061702190516147920617021905167008d060219051b60006941702051660000060219010550006171905160c68d06170219051b70006170219010560085061702880560617a42b0219057064e172b021905700065017021905600a806170219056069417021905167
  | 7, 0, 11 => 0x61710021905600062b3202190560000060219051b506172b02190516706941702197105706172b3202190570092061702051660006170219051b60000061705160c500060219051b276000617021905ad606501702190516706170219051b2770006021901050b6008a061702190960006023719051b6
  | 7, 0, 12 => 0x6170237190569206941702190570006501702051660000061502190550006151702190560006021901051660006170219053f6061702190105167000617020516146
  | 8, 0, 0 => 0x8d0617021905600060219051b506170219051b60006021901055061702190105606172b02190560650170219056920617021905600061719050c506941702190560017021905075000617020516506170219051668a0617021905600061702190550617028819056
  | 9, 0, 0 => 0x6170219055
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 60
  | 8 => 52
  | 9 => 44
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfbffffff04000000dbb6ccb5e17b5fff04000cbae17ca3401e800000dbb6c
  | 0, 1 => 0x3401e8003401e8003401e8003451e835cbfe17ffcbfe17fffff2449334a1e84a
  | 0, 2 => 0xfc0ffc00c8ae144afcaffc4ac80e1400cbfe17ffcbfe17ffcbfe17ffcbae17ca
  | 0, 3 => 0xfff24400fcaffc02000dbb48fc00400003f003fffc0ffc003751ebb5000dbb6c
  | 0, 4 => 0x35003b5cbae17ffff5fffb5fff0400037504000340df800fff040930001ab24
  | 0, 5 => 0x34004000fff2449303fe17ffcbae17dbfffffffffff04000fcaffc48000dbb6c
  | 0, 6 => 0x37f1ebff000fbf6ecbae144afc0ffc00000dbb6cfc0ffc00000dbbfdcbafbfee
  | 0, 7 => 0x3f003ff00a0004aff5dfbb5fff2449103f003b5000fbfff375043b5
  | 0, 8 => 0xfff043ff000db800cbae174afff04000fc0df800000fbfff000dbb48c8ae144a
  | 0, 9 => 0xffffffffc80e1448fc0ffc00fca04000fff244020001a800000dbb6c
  | 0, 10 => 0xfc004000ff504000fc0ffc4ac8afbf6e000fbf6cfff1e800fc0e5400ff5fffb5
  | 0, 11 => 0xfca1e8003751e800fff04000000fbf6cfca3ec0203f003ff035003b5fff24482
  | 0, 12 => 0xfcaffc4a03f003ff000fbfffcbf003b5fc0fff6cfff04000fc01e800000dbb24
  | 0, 13 => 0xc8ae144afcafff6e340dfb6c0001a800000dbb6cfcaffc4afff24493035003fd
  | 0, 14 => 0xffafffcacbae17ca00500035cbfe17ff340df848fc0ffc023701eb80cbf207ff
  | 0, 15 => 0xdbb6e03f207ff37f04000000dbb6cfffe544a03f003fdffafffca000dbb7d
  | 1, 0 => 0x3ffffffffcafff1ebb5fc0ffc00fc0ffc0003f003ff000dbb6cfff04091
  | 1, 1 => 0xc8ae17ffc8a20402fffe57ca34504011fff04091fffffc00ffffffff375dfbfd
  | 1, 2 => 0xcbf20493c80fbc00fc0df800ffafffca03f00093fffdfb6c03fdbbfffff043b5
  | 1, 3 => 0xfff04035ffffff6cffffffffffafffca370dfbc83401eb24c80fbf6cfc0fff6c
  | 1, 4 => 0xfffdf800ffffffb5ff5fffb5ffffffffcbfe17dbff5ffffdc8ae144a0000004a
  | 1, 5 => 0xe144afc01eb2400020493ffffffca3751eba4ffafffeecbae17cafffdfbfd
  | 1, 6 => 0xfffdfb6c03f003ca3401e80000000035000dbbff000003b5c80e1400fffe57ca
  | 1, 7 => 0x1a835ffffffca0001a80034504011fffe57ff3751eb8000500035
  | 1, 8 => 0xc80204000000009300000000fff1eba434004000fffffc0000500035ffffffee
  | 1, 9 => 0xfff1ebff3751eb240301aba4cbae17caffa04000ff5fff24c8fe147fc80fbc00
  | 1, 10 => 0x37f1ebb7fc0ffc00fff1eb80ffffffeefffe57ffcbffbfff3751eb24fffffc00
  | 1, 11 => 0xff5fff80ffffffff3751ebb5ffafffca00adbb6e00000011fff1eb24035dbbfd
  | 1, 12 => 0x3f0036cffffffff00020402fffdfbfffffffc0000000091fffffffdffffff6e
  | 1, 13 => 0xc8ac1048ffffffee00020400
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6fd9ffff9026051cd9b6c4d481e20fff91e6fe38e83c0b207e1905dfd9f6f
  | 0, 1 => 0xbe37fd9fb237e19f1c317c1f1c717c3f4df81e6fe3ce83e0ae326493b2b7e1df
  | 0, 2 => 0xfe0ffd904cb81c4ffebffddf4c081c004dc81e60effe9fef41c80260efbe9fcf
  | 0, 3 => 0xae326490fe3ffd9351cd8360ffc9026001f0026ffe3ffd9fb347e3b051cd8360
  | 0, 4 => 0x1400220e38e83c0f34ffbb0f3c90260f3c90260f20ff990fff9026351cd8360
  | 0, 5 => 0xf3c90260a202609001f01e6fe38ee3d0f3cfe3f0ffc90260febffddc51cd8360
  | 0, 6 => 0xb3f7e3ff51cd9f6fe38e83c0f20ff99051cd9b60f20fe1900006f99cf3cf9bec
  | 0, 7 => 0xc301c0f0df01e6f00b0004fff4ffbb0ae32649001f0026051cd9f6fb3410220
  | 0, 8 => 0xfff9026f51cd9b60e38c8340ae326090fe0ff9900006e19051cd9b60e28e81c0
  | 0, 9 => 0x30000fffcffff04c881c4cfe0fe190fff90260fff9066351cd83605dcd9f6c
  | 0, 10 => 0xf3c90260ffc90260fe0ffd9f5dfd9f6f0006fd9cffffe3f0fe0f8180ff4fffb0
  | 0, 11 => 0xfebfe1d0b347e3b0fff9066351cd9f6cbe37e59301c00260a34683a0ae326490
  | 0, 12 => 0xfe8ffddc01f01e6f0006f99c4df80260ffcffffcf3c90260fe0fe19051cd9b60
  | 0, 13 => 0x4c881c40fffffffff3cffbfcb207818051cd836cf28fe1d0ae02649001c0026c
  | 0, 14 => 0xffbfffdfe3be83cf00400020e3fe83eff28ff9dcfe0ffd93b307e3900df0066f
  | 0, 15 => 0x51cd9b6f01f0066ff3f902600006f99cfff91e6f01f0026cf38fe3d051cd9b6f
  | 1, 0 => 0xffffffff0ffffe3f0fe0ff990fe3ffd9301f0026051fd9b6ffff90260
  | 1, 1 => 0x4cb81c4f0c300403ffff83e000006010ae326090fffffff0ffffe3f0f3cffbfc
  | 1, 2 => 0xc300403f20f9980fe0d9900ff8fffd000300003fffd9b6c51fd9b6ffff90260
  | 1, 3 => 0xfff9026ffffffffcf3ffe3fff38ffbd0f38ffbd0b347e3b05dcd9f6cf3cffbfc
  | 1, 4 => 0xfffffbf0fffffff0ff4fe3b0f3cffbfce3be83c3ffcffffc4088184c0000000f
  | 1, 5 => 0x1c0fffcfe3f000026493ffffe3f0b34783a0ffcffffcef8e9fc0fffffbfc
  | 1, 6 => 0xfffffbfc01f00260b20581000000000f51cd9b6f00000000ee0e9d80ffff9fef
  | 1, 7 => 0xc30040300007c1ff3cfe3f000007c100c306413fff91e6fb347e3b00070002f
  | 1, 8 => 0xc000400000000030c001c00ffff83e0b2078180ffffe3f00c701c2ffffffffc
  | 1, 9 => 0xffffe3ffb347e3b0b34783a0efbe87c3ffc90260ff4fffb04cf81c6f5c0d9d00
  | 1, 10 => 0xb377e3b3fe0f9980ffffe3f0ffff9becffff83ef5dfd9f6fb3458320f3cfe3f0
  | 1, 11 => 0xff4fffb0fffffbfcb377e3bfff8f9bc051fd9b6f00006413ffffe3f051cd9b6c
  | 1, 12 => 0x1f0026cffcffffc00000403fffd9b6fffff9be000026090fffffffcfffd9f6f
  | 1, 13 => 0x4cb8184cf3cf83e000026490
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 32 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 32 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 235 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 235 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 235 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 235 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 8 0) :: stateWiresD n (ids >>> 8)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 8 0) :: stateWiresS n (ids >>> 8)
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
  | 4 => 2
  | 5 => 496
  | 6 => 1015
  | 7 => 242
  | 8 => 8
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xc5b4f18c4ff93d59
  | 5, 0 => 0x125465ef11c15a3e118ede051140961f10b098a810931e260f63a6900f4b90140f3b9f5f0f037e690f0260ba0ec5049f0ebaca1e0e8c41b80e5d8c520e50c9fe0d84f0fe0d4100500cdae8f60cb28d4b0caeed630c8b2e390c7bcb490bb75ff10b92dfae0b424bcb0b3a24b70ae2cbbc0a21b2010a06271309d22e500970e87a089081b1086a3695084e66ae08432027073fdd2d06f7557b06c183df06bf23000613ab5205ee1f9905bfcf600586cd5004fcffde047ce927040cb0da04054e0103f3e90603e46a2703245fee027b31c6026857cb02628d76022503db01c607180185d00e014d67be00ffb9ec008f80b2008219980069f5180051545c003c66b9
  | 5, 1 => 0x29de22a22938a51228fc391628402ab7282aec0627d470a126ec6f4626807f2726506c52262d14b52520032624dcddc024d4cd322439283e23cc7123238e7792235ba3d022ba67a322343ce622189dec220f3926220ab23d21f79d2b21e10656219f1af620f430e920a7babd20a6d6ba205d02071febdba01f811bed1ecfcffb1ecc1d371e651e201deeb0961d4cd6dd1cc5317f1c6bc0d61c2b91e01c2adef21c23deaf1be273391ae01d091a08358f199742ea1953dea5193fbc4818a103a5188cf6231856f16817cbe5631714e1b316c6c5971651fcea15d88ae514be11a614a62240142658f214085f82138001981332870713154ef812ce534112a3dedc
  | 5, 2 => 0x3f25f0563f173b983ea24c2b3e7cefe43e10334d3dbeee2e3d8d4ac33d721ea33d109c1d3cf05d8b3c3922d03c24f7d73bb8bedf3bb1f1713a74bc0439e883b839ce784a39a9873b399394c7392b30ec38fc957438c9eb1638958c27388898a537c8295637bc70d8371b71c036ea08c536c578a636bb738c367724b6366ef6a6362b05f8357eea4d3570ecdc34ea6a5b349f5fa3348018bf33f3bc0d33e93c5d33c76f5033395ece3304a6ad330366b132db552632d0729f31a80ded31280775311afbc1310f34bb30ec29b02ff9ed4b2fd40aad2f9b1bd42f4793972ee686382e9ece632d7b02132b809ebf2b5aa8b42b56361e2b49df182a7ab8ef29f49a66
  | 5, 3 => 0x58559169576debf856fff24956e65aa255d2b1ad553444dd534c405e530ef32253062a0152f497e952b7b59d5268c7da51cff98d518fca97512154a44fef1b1a4f6c6e464f44c69f4f1965554e1d5a844dbb2a1f4db1c28e4c5d105c49c3002d49a48582498a91a9497b640c49644dc84943eb5d49171225486c598d480cc55e480b13b747bc9ced47424cac46dc9ee646d9eb9846d51509468324ff465781a345f756dd45afcb9f458ff2f24547291e452dd24844e7bba844c40fa444ba3eae449fd8164452e93d4425f17b43c39b9f437de8e9430aad2e43067edd42df4d5042a5390742625bf641c760de41955140409d29904060953c400634443ffaa3af
  | 5, 4 => 0x741fa751741de15273accfd27386c2b9734b89fc730a829272774cdc719d86e3710f163a70c523d57076c6e7705c544c6f9997116eecf4856d7e1fc26caa18aa6c7d0ef56c73d2fb6c4c02de6c4030e56bc6ebaf6b8f3eaf6a502ec9698a83ac693a3603688cff18685d44d368504694680867e067b66e6167ad0bcc6779bd42676d8c7a670c46a466cf931966c675e86669d800656aa02e641c84cb63ddd7e863c22d8563bd368f63ba770c639fd24e630befc562dc5f6d6268d3a761ca952961880da1613cff7d609149905d6f820e5c32ad615bf39d3a5bcd117b5bc7c98c5bafac8c5b862c825b4995325b1b30a65ade32535a79adde58e196d558a38ed5
  | 5, 5 => 0x9bc492b09b2426be9a0a12f49968de43990a52e79904bdf49886b4ee98498b209711f81a96bff23494b85f8994a4f7dd93bc22ed935d577b934fb56f92f881f592d3da9291715b76916dcc4490c8b01690c5dde28f84a6628f2f219d8ef4b8538e9d80018d06e75b8cb380168ad0e59d8abd7f1f89a7702b8719d219863ce225863a4c0085db9c4f856fb48f84e5d0f283b025298363d7d483461b0d8309d61782f00db082ef4b378197b62d814890ae7fe004317fb0b2837f8b279b7f7dbe717e7d0efc7e6ddb377d70fe157d3af95a7c81567f7c0d78397b8f87517b5754f37ad1f9527a7055dc798d3cab77b34dfb772b9995768b6e747594a09a74a364e6
  | 5, 6 => 0xcd16f90fccdc8773ccbddd8ecb15fb55ca1c9840c9f07c81c7d1e89cc637615cc52bc55dc4be3c1ac4935a54c333ecf0c26b2012c1b0550ec150b0b8c12df130c0a7615dc08c5fb4bff8d5cebe94fff9be687129be4f10b3be359676bdee83efbd716084bb023c3eb8ed7cb7b7f232bfb7d6ff2fb7c46518b74c826bb70358fbb6fbeee4b519c647b41e5804b3b99276b3590055b22d35e8b150a34cb1236770b06270abb06055baafbfde10aca8a3daaba9af9faad7242eaa971917aa4a7803a9f99f7aa88a1e62a85b82eaa81732c6a7c87c78a7633ad9a6960bada5f4cad7a44f5d86a4415de9a1d80bb2a1a206f79f3cfeb49dd980d69c7eeb7b9bf21271
  | 5, 7 => 0xfb64177ff9a769dbf9027fcdf731e2edf508459ff1eaef4df18c7c26f142a6f3ef823aa4ee65425eebc5c46ceb438206ea79b628ea3b3e13e94dc49ce847dfc6e82edeede808646ae778ff23e72b3494e67bbe1fe5850fd1e2d8cf90e20dbefee1cc03b7df6949dbdf41e989dde86066ddc13115dd52bb22dcf879dddc31f234dc131073dc023171da917609d93f0056d7bdd2dbd6920a4cd67bc093d5405c3ed2fbe34ad2e797d2d1b4c749d178a90ad0fd7416d0352c58cdb2734dcd7ee408
  | 6, 0 => 0xabdb1d80a8790290a8323c70a2989320a18841b0a073c3409e660a40970e87a0962b60b09596e0a093102920911589f090c8210088edb000886f90b07ed20d807cc46dc06f82c2706f3559806e2dcbd06d6ed4206c47dde06b4a15706a72c5f0690e2a60667e4bd0658de2f063ff7590620e99a05e0ba460581e1ca056f5755056cd5c0055960d8046f30c003f3e90603ecae3503c3959a0398c42d038e11e8038420d20327629f032722fd0311055d02d0804902ba013b02b80fdd02a1ef6f029e0a3402971811028d8a6c020147a001f87b6101f3c40f01d6dedd01a76ad5015c6f61011f9680010a35cf00d3cb8b00cc993000957d0700831755004a4e6b
  | 6, 1 => 0x13efdd5113e1e8cd13b469a71365a85b1321b54412edf1a312ae272a128d66fb126d3776125ffa72125459151232a680121d571611fcc6d2114ebebd112245b210dc09ef10d5757e10d3625710975659108ff8aa1052a7da104e4223104a5b171047868010262df8101fc5600ff52ea70fe5cde80fa2f1830f6570cf0f5d2df70f444f960f350b180f0ae3030f0260ba0efe60e70ef615730ec24c770ebc3a320ea8fe420e97f95e0e5af45c0e3670bb0dfd82790dfaa44c0d874cda0d6fd6e10d6ebd470d6cd2af0d595f530d3706ed0d2e41ec0caa99c80ca80ba20ca777590c3ed3940c3d95280c3d23900c38be990bf6aff00b7065a90b1418d30b0ae273
  | 6, 2 => 0x1e8d83131e44300c1e3e24361e0400431e03d84a1de8f2771d6bafb61cf4ffd41cf39efd1cd9d41d1cb5509d1c311d641c2b91e01bf81fe71ba1a5581b7f1ecc1afd6b9b1acb355c1acaa00b1abd542f1aa538101a9cc4fc1a97ee6d1a66f0bd1a39e7a419e381c819d4347c19c45e54197dccbb197221b9196db55719692a42194266c418d0f23418bf329f18a804a71870bb011860a1c117d6092417d2cf8b17c6a94917780f81174500a116da5d0816b31c4f169419ea167b2a36163b502e15ccc0cc15a12d8a15718516156358d615509842151cd5a21519e3aa150e745714f78c5e14dd986c14dc6b7014d5c95d146df2b714691c28146641a113f84ed5
  | 6, 3 => 0x2a35bb5529e8ef6729dfe90329de22a229d664f229d1e1d829769f1128db7cc628bde8e728aa4f6628a459e92838f37a282aa33727ce02882794c97b274abf1726b4dbd126b43f0926af687a2699a8ff2654e9062601d22825a358ed25991dde2551b650253c66e6253958cd24f316ae24ee49e124dac6a924d36d48247e8c362476f5f623b7490b23af95f123af087a23ad893823899f8023863ea52371092e235eb838233a1b872313ceb7230eb0972229f402222715d5222487af21a227cd21732bfd2148cd0b20f7e7ef205d02071ff4b54a1ff21fe41fc69b7f1fc687291f892b981f67255c1f5455601f4e1a511f3c3fea1ecceecb1eb258871e9259a2
  | 6, 4 => 0x34996d14345c3c44341676583396f5bd338667e633665c0c333d4862333871d33303f00d32ff06fb32a5555032a52d4f3270d035324a52393234995932160f3631a170a231477bcc30f994eb30c6c19f30a0816f308cb95d30853c2c306826793060454f304c686b2ff901a02ff754ac2fde02f32fd9cc532fbe34172fb3d8592f8ded842f444de32f0479462efef5dc2eee9dc62eed953e2eea31642e4275ee2e3ee6f02e26d17a2e2551c32dfe9ca52dd170b82db8c6b32db3f0242d486a4a2cf5e89d2cc19fda2c72e1272c3ea0e82c18e5692beaba152be4dfc32bb463682ba2c2622b7939922b3318932ab476292a971f512a827dde2a4967b92a3a5d15
  | 6, 5 => 0x3ef06dd13ea163cb3e70bac73e6bd1043e48b9c53e33a7ab3e10334d3df77bf03db6d7b23d89bbb03d8976753d7269a33d5622633d45a29b3cd72ca83cce54dc3c433d163c0e5f793c046e2a3b5d1b423b508b293b3b2f843b117e983aeb8cb53adf63a63abd998f3aa69dd83a93e80e3a5a46793a586abd3a384ab739e1dfc4399cf32a3983e33f38f3410c38c268bd38b09ce1389c7a31388a1b9f386aadb2386388c1385ec8e53858689d3801582137df71ca378b29c13775852f373ea58c373647a336ba2bea36b68c0236592b57364bf4e43628cd6535f9b5be3599faa5355a5d863545f5b93543178c353c831b351221f1350faa3434c5507734b54fc0
  | 6, 6 => 0x4a002b7b49e0933549df58bc49b84f32499166c3495a244b493e937a48f1e29248b9f72648a34793486d7fa7484f567a480b13b7480134c747e1077647c3ced547affa754782cf6d4677704446303f48458662524505fc7644c40fa444c080724490b63d448e439e44775b99445d67a74449c24c4402fc7843dbd31b43bb62fd43a7882543a34d8743986bba42edbb3a42c99c0642c69a7542ab7d4b42a53907428e2cdb424f0913420a9c894208fff341a37f50418fe6e0416347be41454b464141537a40cba1244080fc2a40599b894011cba0400634443feb420d3fe170503fccda6c3fcc3d4b3f68b5743f6479383f60ea063f3a0b3e3f18a07c3efc214a
  | 6, 7 => 0x5b398edf5b1a7daf5ade58fd5ab9b0615a6fc5185a5ff9c75a1c09195a105a91593ff35e58f63c655868ac1b576afdaa5734dbfb570fab4e570c62ed5699bb655691195d564f04d6563736fb55e29c2c55af57c255909e60556fbc0e55269e40551ad0d854fbc0e454a8fd25549ae53f5482578e540bd8c653c3c797536603795361ed2952ce356c52c3d8de514e6cb350b95ac15067279d50460fff50398716501b7105500970c75000fdb34ffc27244f674d0d4f1f05124ee98b7b4ee5a14d4e95a27e4db72e954db527d74da4025b4d0b67864c8d6c244c5475b54c2eb4744c1250dc4c052eea4be8cbfe4bb1ccb44aeaf2734a9186e64a7c03c74a0f3759
  | 6, 8 => 0x696d0a136906167568de693668daa62868c4754468b6b4d468a4bde0685a7c9d678212266778812e67355130670c46a466ab59c6668c46c96687703a667211096671aa2665089715649e736e646c32f364353db1643392ba640fd9c6638b81de6365cc79634527746316c4f86312923e630bb27962d2dea1628ab8a862834ec4623e14e261ca217461acb038619061806125343260c3055160509b4a604081156028f4895fa23d215f968c355f7686005f57873f5f5742815f4f60e55f4ab62b5efaf5ab5ef70eff5eb789f95eb3f0765e119dbf5dc63d755db2fbd25d18eb0a5d0e41fb5d09c6f05cf4d2525c82b4a05bf8aba95bcde4b55b6b58315b3b780c
  | 6, 9 => 0x773c8f8d772fc9b07713062577015f0876d80edb767f2daa765aa43776043e5475b96b5375b76a4975a629517551a5bb754f7ac4751af3967519760974cfd07d74c6618e744fa8587407ca1a73f80ae973c8055c7361c2ea734caeea731dd25572f46f6371f2a8e071c6c12271665a55714aacda7132e48d71212b827075b74f70711bd6706ecaff7016c2216fafc0a56fa537556f80445a6f267e8c6efe234c6eecf4856ecbae436e9211f76e5a87dc6e5160eb6e01f4576dfa5ab46df08a026de87f5a6dbcc28b6dad31466c6578936b7825c16b62c8656aaf4e376a974ce56a963e496a3d68ca6a18fb886a01ab7769fda5cb69edcb0869d19ade698d5e19
  | 6, 10 => 0x88326e2387e87b5687b2e2e4877dd2958772b8bd8715e09a870dfbf486cef43186ae57a2865edaf786312f11861a5b4085db9c4f858c41cf84e5d0f284c0d86c84af8ebd84a1fbd982e55014828ee54e828ec7da81aed30381729c4980e9ba7380dc27f6807c05e38069ad3d804dd5597fe53b5d7faea7fd7fa15c217f80ccee7f7ebe5b7f7bf65f7f416f007ebb14a77e6f68e67e6600e87e5b860f7d2f316e7cd4aff07cc94bdb7c362a857b9be9987b8ea1d87b0a16d17ace2b7d7a9e44987a6872bf7a59ca247a230fa47a1f27ef79f7abfd79dc0d6e79db94507990861f796eebac78f12a1a78ebecba7861af3a7821e77177de6bd977bf2040778fc61d
  | 6, 11 => 0x987ac0ab984ba6019811d81597cb907497b2b21397583902972e5a2b97269fa69713667296e4b52c96ca3453968ffe7b967b719a963eb295961dd6119607701d95bac1229513ad5094e0bec1948f556894393311942a331093d5ee8893a9ea459374a8b29360d9a1933760fb92949db792704674922ef417913cefcf9113e54390a56f5090a4daa5907b02ff907948c5906c78e59050d022904291b48f97c61e8efc54e58ef735508ee38c028eb811448e9d80018e73d1928df1ef068d84a4218c8aed638c4a670b8be91fc38ba96d1c8b7db0f18b45d8e48abb47478a96d33e8a206ed88980ea2f895ee12088c625e088b8b0e8889c4b4e886da7728850daf3
  | 6, 12 => 0xac7db6acac4f88f3ab750991ab6a3a31ab26e32eab1126b5aa34b626a9c636dca98bdf25a967b509a95c43a0a927e609a8652b32a8307b8da816d9afa7b20501a7aaa267a7352c74a6f5d577a6aee591a6953519a5a38837a59f1bd5a50b9da4a4a5e337a415b59aa40869bea3e7da8ba3e303fca3aef473a34cb811a316b356a30732c0a2e7a5bda2e482cda26d7e67a1963f0ba15e443ba15648f7a022b85d9fee395e9f3444fe9f150c9a9ee61ae09e7b78ee9e3ededf9e2eedd19dff4cd39dda57179dd6d8d89daac0cd9d42d0d79d1f6fec9cc8bcd79c9434db9c598d219b96d74d9b9696a99b686ca59ac321f19a68428199e31cfe99b8b3589905c1eb
  | 6, 13 => 0xc1a9de74c16d33b7c1119527c0c09abec0b515ecc0a0f7aec093b47ebffb0bf5bfc260efbfb7ce64bfa461abbf8a3ea2bf67a6ecbf0ca3f1befe2673bde3ad34bd4cb40dbd230321bd1a847bbccff323bcb82261bc9f6534bc5d0c77bb7e93f7bb341e12baadaf4abaa53888ba704d6eba5837f8b88d9d2eb845f51bb6d6d500b6c6d4c5b6aaf19db5f0be62b4e370a9b3627d21b334bc0cb32bc2a1b2a23ef6b26c6766b249d523b17fd96db112bc66b0c9d09db05f4622b01bb922afdcf8fbaf93e06eaf2254e4af13bb27aed38f28aecdedbeaea3e454ae877c75ae8465b0ae1c2f2fadd5ea84ad6f30f1ad335e6cad2358f7ad119b6daceceeb3acd6405b
  | 6, 14 => 0xe168c70ae1633861e14c3756e097b3f8e021f484e0099d8fdf9b2bafde52f39eddd2f7ceddc13115dd5835e3dd26bd80dcad02b8dae9155bda078fffd987c912d8262176d76f9659d6e04b7ad6572792d62eb4ccd5d31d93d57ca830d579ca03d5122792d5025cf2d49ca870d3c0077ed2cc874cd21ed165d19a6c09d180159dd0faf1a8d0e99b1fcfbe7504cdbeae1acc7d5bafcc148e31cc11b004cbdfaa51cbc142decba9a596cb8ce895ca5ede98c9d5535ec9d52bb8c97e0056c91f74fac90077ffc8a23fbbc7ae84afc6d05b76c6ab376ec63dd1f1c62d5229c59958f9c54dfa2ec3e14e01c3c051f7c372798ec2b28ebdc266b725c21976b4c217b8cd
  | 6, 15 => 0xff5135bfff12f2affdc00838fd0b0360fca1b134fc80537efc412c40fc3667d9fb8047a9fb5f798cfb051340fa95c269f996c049f8d91680f818eb56f77cca8af70d464ef6cf1cf7f5ffe320f563ca6ff43cd10ff3fa0dfcf225bbb7f1532f09f0fc4b39f0bc8370edec41baec41e588ec37f19cec2b507eebb17d13eb175e51eafe6332eae105afe99396afe885c85ce80754d2e7ec2142e778ff23e6f491ece62d59e1e6215e4fe5874d87e4fac21be47341e0e4337a17e4296e8ce3a7bd77e3374a6fe310e845e2f6bc8be2d4445de2c3367fe1cc03b7e1b3c1aa
  | 7, 0 => 0x29dfe903292b7fe528a459e9274abf17271756642654ccfc2522e772249d6108240f300f2344c37d2329e70522e7d85c21eb28ab21c695812169762d21649f9e213b338821116d4c207b194c1fdf87c21e44300c1e0163cd1c311d641c2d5a561af627c21a7060ed19c45e5418e499a017fbc88f16d186f8151cd5a2148863f31464c7e813a139f013567e6911785a74104786801036f8d60fbd3f360fb6f6d10f63a6900f0260ba0e72666b0e6d31dd0e310d2b0e1c23b80d6ebd470bbb60490b865eda0a79df860a625f7c0911589f090c82100874fc73074316e90718309706b4a1570620e99a0564f2f40387678202ba013b0239403801dfea1000c68e68
  | 7, 1 => 0x55a0467353f08e0653de039153c2227e539d138e52825055523241d650fd74fb50d7a08f50b6e673501b71054ee98b7b4d0b67864c2eb4744c2c264e4b9dde8f4b7aca9c4b3751b44abbda994ab5f99c49ce25c84989f50f495a244b48d48d6a47abd11a46fc9e734638bc03451122b944a5189043fa8ddf43cbfcf34370c8e1423859804238069140d654c540d17e36403a9e373f6af7753e7591563e70bac73dffed743de9876c3b3b2f843a9ef4f83983e33f396d0f6e38c9eb16380242eb37bc70d8378eeb79364a4db335db991834c5507734244cd333dd8ea3309839682dd52a4b2d2ec19c2cc19fda2bb463682b11d46e2acf4e2b2aca779c2a827dde
  | 7, 2 => 0x92cc13e3929fdabb91df43879113e543907948c58dd355718cda7d408aef018689a9dbc08902944a8749fe0e83f3b09a81729c498114018c80ae66f57db7c2577bd9fea57b68356a7a230fa47a0369e278f12a1a78582beb77597b317713062575b96b53748c7dac7407ca1a7361c2ea730a8292721fbe9c7023c50b6fe1fc7f6ecbae436df8020e6df08a026dc3019c6daaec266d7f33c86b848a006b1f38d5698729596902bbca6890f3966658f8196486d202641c84cb638b81de634d93e66319122061a4e52960ad68995fa23d215f4ab62b5f4421ba5ebcee5f5e63dae35bf39d3a5a42a6b558f63c6558f1d00356d22bfd56c9611c56c48a8d563736fb
  | 7, 3 => 0xff8168a2fe95579cfd5a6acffba20aa8fb854e1df6194ea3eeaf4520ebb17d13eac8395de17805f1e0842ea5df287904de77c2f7dc3084fbdc186f85dbc30ec3d6572792d57ca830d579ca03d0fd7416d01a3397ce10085dcdeaa29bc83e44ebc6d05b76c5700b44c3c051f7bda93293bad0695abacb92cbb7fd9d69b5f0be62b4a3fd61b2a3e9edb112bc66af93e06eabb325faa8d16653a876d14da66fc64aa5a38837a566c7cea4a5e337a3ff4a9ca332f468a0863de999e6bcf199c27078949eeb849374a8b2
  | 8, 0 => 0xff8168a289a9dbc07a230fa478f12a1a77130625638b81de4638bc0343cbfcf3
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x2005100000c00188080062988404000340a2000000c0110000100134800000501c4020003480200002084690080081310808002090840200244062010000000000000000000080000014200000000000500082031010008d018800000000000800100842010011a4210080084018804000200c404000440e20200218029010000c02880000420044020010480200000244010000050028804aa0801c6001134406301
  | 1 => 0xc071010000000000c004801a40000100c4202000984210080010134804004000c400002404120000210069000008c2008000003004402000080e20000218209008008c0088000042908402003440a2000001407100000c0310808006200c404002100e20100098051008004d028800006880c4040034080200000a007101000910088000062014404003040e202001880110100090104804002000c4020000006101
  | 2 => 0x1202690080108314800000909a400000180a2010010a621010010c214804008010a40200230062000011842900000000384080028004402000400e200001a2031008000603880400628044000034041200000204690080002028800000000c20400044c42020011a0110000040028808004690040000304c42020002462101000020188000060004400002048020000190051000010d2108040009108402000180e200
  | 3 => 0x140710100085038808006010040000414c8200002184090080100314804002600c4020032081200000220310100000000004004001c400002400e200000206210100100214808000918a400001040a202002004690080040130804008610a400000180a200001800710100005310808008690040000130022020010a01101000d0104808002001c402003440220000020629010004c0288080040004400000000a101
  | 4 => 0xa260100000c8008800000701440200000021000018a40100000c1018808004800440000420c120000020421008000a008808000810a404003000a2026a82440980d408d008c04002801c40200134022000008007101000020188080060900400000200e20000082621010010d1208000020014402002048420100210629008000a008800002018a404000240a202001904010000101210804006000c4000003041200
  | 5 => 0x2688080000210404000010a20200010c42020001c0310080100314800004800c40200304842010009a4010000084028804000600440000320062000001842901000850188080068900400004304920000010011000004c00880400608144040003406200000180310000002038808008018a404003140a2000001003100000c00288000068004404004004d201000a2051008004d210804000101c4020034085202
  | 6 => 0x108080000320400000011a20200000c1102000002608080006028808000011a200002140a2000009a01100800c9018808000009a20000000c110100000460800000e008808004881c404001448020000000600800000010440000001922040020406202000000308000000314408000001c2000000002102002126090080000200400000500440200000051020000007080800003104080000082202000000a102
  | 7 => 0x8201100000d0018808006808240200000c5101000002008080081018804004281c402000008510000102051008008d0288040040814400003440a2010000020080000002044080000102200000004110200000048810008d008804002681440200044062010010005100000000344000000102202000008c1020010a0310080000324404004681440000018022020000024080000c1018804000010a204001440e202
  | 8 => 0x2102690000012234804004081c400002140a201000220510080000034408006081440200000041010000006081000c5028808000010820400000c8101001920110100000304400006498840400000041020001a0110000051008800004091a40200000c4101000006488000000314400006280c4040010406201
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x200
  | 5, 0 => 0xf878181d0e06c34190c05c2c030a8502612088401e0e06830160a048200e06028100602
  | 5, 1 => 0x1c8e06e361a8d0263319074260a150c4602f170b4582b150a450270c0984a24118884220
  | 5, 2 => 0x289409e382092c9c4d04130384b2512490472311488261110c8441200fc7c221e8f0763a
  | 5, 3 => 0x30090be472f0ec7a5d1d970b65b2d164b0052b9584a1f010bcaa2c23950a608168e4a429
  | 5, 4 => 0x1f89cc812351a4146833904cc13230487e6509990501c1311c5e6318834c4281607c3861
  | 5, 5 => 0x9904ee4430150ec023a8500414091d0140a2205ce67231848e2703784cdc4a369b0c26b
  | 5, 6 => 0x187c68023e9f43e0520050f87b3d04c7e4c2c1b0ea493c8141844051e03c52090288205
  | 5, 7 => 0x1121508732118506412904c6226071180a82070501a1340a00606d119fc14313f0f00861
  | 5, 8 => 0x4497110481e16c2654130bc247d019ccc82c3b8eca6310104c28302721c5864431143a31
  | 5, 9 => 0x41a4ce492091d8609123a340490208451e4107938e614471fd1a46290bc248c458b11476
  | 5, 10 => 0x3b029209c4da40e64406009343e062647a294c25c727d131c0cc961c254b6434a1700a14
  | 5, 11 => 0x5228c52a23094c8613090e0c23d188294241140fcc2a04f9d828743b278148f2e2748204
  | 5, 12 => 0x5684c885c560901e772480814ab1c08cc80d5525552a83229c7a08501d8d8a6528646014
  | 5, 13 => 0x259d940041c8dc28263b0e028b55a2cc283e0210164265882960af27028280a051715c14
  | 5, 14 => 0x3000938412402830761017068315d82974b956260d476010c570b72d850e6b63b0c40426
  | 5, 15 => 0x188a8ec6e14a0c40a1248083e531410578b7
  | 6, 0 => 0x2926858116428824c7233198a126218186c2103097cbe11b047ac05f934ac605f0d008bd
  | 6, 1 => 0x270297ccd093318c202b32d949c4e2f98cbe093198c9c0696d92bd3b0998613092fd8cc6
  | 6, 2 => 0x5f04cec13168c4acce301119c383b1818abd099d99cd1668d4ce116833d38cf6418180ce
  | 6, 3 => 0x300447cd52084dae766184d7cc64e09592c6160e5acc56a9598cd40934c408813319a4c3
  | 6, 4 => 0x3b31882bf4436c7a126f33dba7602b707cc64e2f9aa606db0826cb6d32c22d9361b0ecd8
  | 6, 5 => 0x632f8ec9c093902611068f97c564e04dc6be6109840e21fa71381170b11c011098d5be56
  | 6, 6 => 0x9ba89ad5089497c7674b4cece873970fcc22b04dccc26131942114e3297c765f39422c6
  | 6, 7 => 0x984538600889804ef7704d7c137684cacc6761108852611fc26be6327192eb093013860
  | 6, 8 => 0x1f3701ac62e3ccc0f26fb7c40766ab259238301d9ba2909b098cbe78af5e07667b0826c0
  | 6, 9 => 0x103dc26cb6fbd8080430bd458c96fb6828cf6304da6c33db217cf409af824c6090342813
  | 6, 10 => 0x2695992133035444fc7d88192121f3e840126236c26d31484c8022613e4326c3b3e02611
  | 6, 11 => 0x3b1d996c6083b8c0764e04d381326af97c0d0913592136cb1840137eab57cc22b0f99612
  | 6, 12 => 0x3b981d2273b0818cbe651d8c21361284267661b543ede642f89afe18bedd256630419414
  | 6, 13 => 0x30040ac141484600ff089d9e220633d026cb6d1118cbe5cb18acc6323645ac651af82460
  | 6, 14 => 0x7240424f84e08c5220301fd96cb2e04cacc20904826cb301c984206484d7eeb6130dbc9c
  | 6, 15 => 0x1c135380d3b04d38f3091d88c4e050803303813717cc309adda8756f9d89a03098106011
  | 6, 16 => 0x98b4c0765f2f9be270a045ba47081817ec32b0a484bd631997c140880c9a4d4e04586cb
  | 6, 17 => 0x8af87e34089d990dc5f098046009a71382027414ecd25f2f97d042b3218cbe090457c19
  | 6, 18 => 0xeaf83e265f101941f0884826cb3b33d92c64e38dc2d467af57a60721220cc9101d86211
  | 6, 19 => 0x500b4ecc6010997c1209c244e0a6031a103861b74ec610104cac0478ba53820839598c20
  | 6, 20 => 0x5f318ccbe1eb1826be6311c8e5c7784c82b6091d9e6be150d44a762e048520a4e0809ac2
  | 6, 21 => 0x87185381186844630c7887c7ee45f18138c61042cc03e5f36538c6612f8270a092f970c6
  | 6, 22 => 0x5f43dba9c6090596121000cc0be3b34804bd0c908c014162f98c9c63034c0965e9805876
  | 6, 23 => 0x63180acc35f2844a763b1d8ec124e0a5b24e0faf992a0881d8269c099059cc94e11cec76
  | 6, 24 => 0x8500c14c6300809ac279b0c26568610184766335138be26970ccbe1fb2c22c250b74b813
  | 6, 25 => 0x3013a289c5f3ea2614813287211180f97cbe5f448c0ac7808040be3b182221108b8596cf
  | 6, 26 => 0x61880ecf01127044be6e1d97cbe4e08044c83b0442ef86a84822dd220118cbe602f8c014
  | 6, 27 => 0x30135a6601004d84cb630822e131045884411c880f7155f04c4c96610e00820103284646
  | 6, 28 => 0x6c0c2675631d8c0cb7533d7c136584cec9c1f2f47c20348817ccd1f354402063184acbe
  | 6, 29 => 0x300c440be4e110acb6850802276692f8ec9c4e440ec9c0c048ec60092f8241363408c0be
  | 6, 30 => 0x52f99cbe66af97cd51008d7cbe30080409c5f3517c142b0c5e2115f0402876852f8406c
  | 6, 31 => 0x817c0a3b2f99220011d98c760e324ec606a0f8c0c61f318882f
  | 7, 0 => 0x89d994bd0904984cb0984c7c120984c26cb4e384ec9c4e2fc24bd640497e763003426dd
  | 7, 1 => 0x4e3357cc66e2f9841378af9e01263049f0f8099d9aae15f1d8acc93b04822be7515984bd
  | 7, 2 => 0x9be02613091d996cb0984d8cdf2b320247609b7de4c60995826ce1037cecbe0904c26c2
  | 7, 3 => 0x904c267679350ec135f1d8c05630080241309034c0ea0995822133004c24d9780442612
  | 7, 4 => 0x93758c763b04dd4c16ebc98cd53b04c24ce4e04c7c1161b2c267609844ec763b3c5e2be
  | 7, 5 => 0x99d89a764e2fc26d90984840d44e30daadd09b74ec12093741a7609934ec133b27024bd
  | 7, 6 => 0x301d8c0760984c40131036426134e1d9b8765f1d97cf8101d840203b04d9cca5e8f8ec13
  | 7, 7 => 0xecd4301d9a8767c1d8ec765f9d9b2763b1d93876
  | 8, 0 => 0x3b04cec123b0482413
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_58 roots_58 7 s ws hint
  | 1 => checkCutEntry dom_51 roots_51 7 s ws hint
  | 2 => checkCutEntry dom_27 roots_27 7 s ws hint
  | 3 => checkCutEntry dom_26 roots_26 4 s ws hint
  | 4 => checkCutEntry dom_50 roots_50 4 s ws hint
  | 5 => checkCutEntry dom_19 roots_19 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_50 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_19 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_59 == dom_59) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 17 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 17 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5_128 : ∀ i, 128 ≤ i → i < 144 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_144 : ∀ i, 144 ≤ i → i < 160 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_160 : ∀ i, 160 ≤ i → i < 176 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_176 : ∀ i, 176 ≤ i → i < 192 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_192 : ∀ i, 192 ≤ i → i < 208 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_208 : ∀ i, 208 ≤ i → i < 224 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_224 : ∀ i, 224 ≤ i → i < 240 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_240 : ∀ i, 240 ≤ i → i < 256 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_256 : ∀ i, 256 ≤ i → i < 272 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_272 : ∀ i, 272 ≤ i → i < 288 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_288 : ∀ i, 288 ≤ i → i < 304 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_304 : ∀ i, 304 ≤ i → i < 320 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_320 : ∀ i, 320 ≤ i → i < 336 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_336 : ∀ i, 336 ≤ i → i < 352 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_352 : ∀ i, 352 ≤ i → i < 368 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_368 : ∀ i, 368 ≤ i → i < 369 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 368 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 369 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split z5_144 (range_split z5_160 z5_176)))) (range_split (range_split (range_split z5_192 (range_split z5_208 z5_224)) (range_split z5_240 (range_split z5_256 z5_272))) (range_split (range_split z5_288 (range_split z5_304 z5_320)) (range_split z5_336 (range_split z5_352 z5_368)))))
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_672 : ∀ i, 672 ≤ i → i < 688 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_688 : ∀ i, 688 ≤ i → i < 704 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_704 : ∀ i, 704 ≤ i → i < 720 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_720 : ∀ i, 720 ≤ i → i < 721 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 720 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 721 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160)))) (range_split (range_split (range_split z6_176 (range_split z6_192 z6_208)) (range_split z6_224 (range_split z6_240 z6_256))) (range_split (range_split z6_272 (range_split z6_288 z6_304)) (range_split z6_320 (range_split z6_336 z6_352))))) (range_split (range_split (range_split (range_split z6_368 z6_384) (range_split z6_400 (range_split z6_416 z6_432))) (range_split (range_split z6_448 (range_split z6_464 z6_480)) (range_split z6_496 (range_split z6_512 z6_528)))) (range_split (range_split (range_split z6_544 (range_split z6_560 z6_576)) (range_split z6_592 (range_split z6_608 z6_624))) (range_split (range_split z6_640 (range_split z6_656 z6_672)) (range_split z6_688 (range_split z6_704 z6_720))))))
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
private theorem z7_192 : ∀ i, 192 ≤ i → i < 201 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 9 192 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 201 → Z 7 i = true := (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 9) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) : Bool :=
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 10 := by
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

theorem low_59 : Lower dom_59 roots_59 goal_59 10 := S_59.noCircuit

theorem low_63 : Lower dom_63 roots_63 goal_63 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0f0f0f0f0f0f0, 3, 7)] (by decide +kernel) (by decide +kernel) low_59

def target (x : Fin 6 → Bool) : Bool := (17202530925782999219 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 1]⟩, ⟨.or, [0, 5]⟩, ⟨.not, [7]⟩, ⟨.not, [6]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [11, 0]⟩, ⟨.and, [4, 1]⟩, ⟨.and, [13, 10]⟩, ⟨.or, [14, 9]⟩, ⟨.or, [15, 12]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_129567__k11_aux

theorem PEqualNP.Outside.V_meta_129567__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17202530925782999219 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17202530925782999219 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129567__k11_aux.upper, PEqualNP.Outside.V_meta_129567__k11_aux.lower⟩
