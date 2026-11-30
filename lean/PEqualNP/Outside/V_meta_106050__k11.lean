import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_106050__k11_aux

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
def goal_120 : Nat := 0xffffffffffff0000ff00000000000000ffffffffffff0000ff00000000000000
def roots_120 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xff00c000c0000000ff00c000c0000000ff00c000c0000000ff00c000c0000000
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_94 : Nat := 0x555555550000000055555555
def goal_94 : Nat := 0xfffff0f0fffff0f0c0000000c0000000fffff0f0fffff0f0c0000000c0000000
def roots_94 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfffffffffffff0f0ff00000000000000fffffffffffff0f0ff00000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_109 : Nat := 0x3333000033330000333300003333
def goal_109 : Nat := 0xfffffffff0f0f0f0a000a00000000000fffffffff0f0f0f0a000a00000000000
def roots_109 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_110 : Nat := 0x5555000055550000555500005555
def goal_110 : Nat := 0xfffffffff0f0f0f0c000c00000000000fffffffff0f0f0f0c000c00000000000
def roots_110 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xff00e000c0000000ff00e000c0000000ff00e000c0000000ff00e000c0000000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xfffffffff0f0f0f0e000e00000000000fffffffff0f0f0f0e000e00000000000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffffffffffff0f0ff00a00000000000fffffffffffff0f0ff00a00000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffffffffff0f0ff00c000c0000000fffffffffffff0f0ff00c000c0000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffffffff0f0ff00e000c0000000fffffffffffff0f0ff00e000c0000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_120
def pairsG : List (Nat × Nat) := [(16, 80), (24, 56), (24, 88), (32, 96), (40, 56), (40, 104), (48, 56), (48, 112), (64, 80), (64, 96), (72, 88), (72, 104)]
def r1sG : List Nat := [16, 24, 24, 32, 40, 40, 48, 48, 64, 64, 72, 72]
def r2sG : List Nat := [80, 56, 88, 96, 56, 104, 56, 112, 80, 96, 88, 104]
def mpG : Nat := 0xfff
def pool6G : List Nat := [79268591198288, 79337042235488]
def xsM : List Nat := roots_120.map (· &&& dom_120)
def goalM : Nat := goal_120 &&& dom_120
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x3ba6780b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8080808000000000808080800000004040000040400000404000004040002000200020002000200020002000201010101010101010000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 121 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf80c7c36f00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xafa5d7c76fad
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_120 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_120 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_120 == dom_120) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_120 goalM u ys) : RunD dom_120 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_120 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

namespace S_62
def pairsG : List (Nat × Nat) := [(14, 30), (14, 46), (22, 30), (24, 56), (26, 30), (26, 58), (28, 30), (28, 60), (38, 46), (40, 56), (42, 46), (42, 58), (44, 46), (44, 60), (48, 56), (50, 58), (52, 60), (54, 62)]
def r1sG : List Nat := [14, 14, 22, 24, 26, 26, 28, 28, 38, 40, 42, 42, 44, 44, 48, 50, 52, 54]
def r2sG : List Nat := [30, 46, 30, 56, 30, 58, 30, 60, 46, 56, 46, 58, 46, 60, 56, 58, 60, 62]
def mpG : Nat := 0x3ffff
def pool6G : List Nat := [46291395419704]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x6c827880
  | 5, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x28282828282828284444444444444444aaaaaaaa000000015554000155540002a802a802a802a804040404040404040
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x346c5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xcc71e8d37ffc03c0fc0fbee0107
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xcd75e9d77ffeabeafdffffe1557
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 18 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 18 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_62 == dom_62) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_62 goal_62 := by
    have h0 : isConstB dom_62 goal_62 = false := by decide +kernel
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

end S_62

theorem low_62 : Lower dom_62 roots_62 goal_62 6 := S_62.noCircuit

namespace S_94
def pairsG : List (Nat × Nat) := [(4, 68), (6, 70), (12, 76), (14, 30), (14, 78), (16, 80), (18, 82), (20, 84), (22, 30), (22, 86), (24, 88), (26, 30), (26, 90), (28, 30), (28, 92), (64, 68), (64, 80), (66, 70), (66, 82), (72, 76), (72, 88), (74, 78), (74, 90)]
def r1sG : List Nat := [4, 6, 12, 14, 14, 16, 18, 20, 22, 22, 24, 26, 26, 28, 28, 64, 64, 66, 66, 72, 72, 74, 74]
def r2sG : List Nat := [68, 70, 76, 30, 78, 80, 82, 84, 30, 86, 88, 30, 90, 30, 92, 68, 80, 70, 82, 76, 88, 78, 90]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [81424428191812, 81458586600528]
def xsM : List Nat := roots_94.map (· &&& dom_94)
def goalM : Nat := goal_94 &&& dom_94
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x63248da3
  | 5, 0 => 0x7b1311cf
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x2a802a80000000002a802a80444444440000000044444444aaaa000000000000aaaa000141414140000000014141414220022000000000022002200555555550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x3aa05
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 95 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3c3e0e661b5a00ffc0018e7f00c0c7f8000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3c3e8e663b5aaaffd0abae7f01c8c7fd6f7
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_94 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_94 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_94 == dom_94) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_94 goalM u ys) : RunD dom_94 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_94 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_94 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_94 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_94 roots_94 goal_94 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_94 goal_94 := by
    have h0 : isConstB dom_94 goal_94 = false := by decide +kernel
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

end S_94

theorem low_94 : Lower dom_94 roots_94 goal_94 6 := S_94.noCircuit

theorem low_124 : Lower dom_124 roots_124 goal_124 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x10101010101010101010101010101010, 64, 68)] (by decide +kernel) (by decide +kernel) low_120

def isoMv_109 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_109 : Lower dom_109 roots_109 goal_109 6 :=
  lower_iso isoMv_109 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94

def isoMv_110 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]
theorem low_110 : Lower dom_110 roots_110 goal_110 6 :=
  lower_iso isoMv_110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94

namespace S_63
def pairsG : List (Nat × Nat) := [(13, 45), (14, 30), (14, 46), (15, 31), (15, 47), (22, 30), (23, 31), (24, 56), (25, 57), (26, 30), (26, 58), (27, 31), (27, 59), (28, 30), (28, 60), (29, 31), (29, 61), (37, 45), (38, 46), (39, 47), (40, 56), (41, 45), (41, 57), (42, 46), (42, 58), (43, 47), (43, 59), (44, 45), (44, 46), (44, 60), (48, 56), (49, 57), (50, 58), (51, 59), (52, 60), (53, 61), (54, 62), (55, 63)]
def r1sG : List Nat := [13, 14, 14, 15, 15, 22, 23, 24, 25, 26, 26, 27, 27, 28, 28, 29, 29, 37, 38, 39, 40, 41, 41, 42, 42, 43, 43, 44, 44, 44, 48, 49, 50, 51, 52, 53, 54, 55]
def r2sG : List Nat := [45, 30, 46, 31, 47, 30, 31, 56, 57, 30, 58, 31, 59, 30, 60, 31, 61, 45, 46, 47, 56, 45, 57, 46, 58, 47, 59, 45, 46, 60, 56, 57, 58, 59, 60, 61, 62, 63]
def mpG : Nat := 0x3fffffffff
def pool6G : List Nat := [45204785471032, 47343879469101, 31951002941470, 48443425627694, 29751962843166, 46291411217720, 47404009011245]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 5
  | 6 => 12
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xfad0776dea4b3d73a72c9b135eba081010d62296
  | 6, 0 => 0xf61649e1ee12c54ddf3078b4d43a869fb749d50ab160e5e2b03b1c5f9990e4096e4243825dbd098849134c5c154a7685
  | 7, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0f0f0f0cc00cc00cc00cc00aaaaaaaaaaaaaaaaffffffff00000000ffff0000ffff0000ff00ff00ff00ff00e0e0e0e0e0e0e0e0cccccccccccccccc
  | 0, 1 => 0xf0f0f0f0f0f0f0f33333333333333330000ffff0000ffffc0c0c0c0c0c0c0c0ffffaaaaffffaaaaff000000ff000000f000f000f000f000ff00ff0000000000
  | 0, 2 => 0xff00ff00ff00ff00000000ffffffffeeeeeeeeeeeeeeee
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x851c055229202a8d09015468398aa4188205
  | 6, 0, 0 => 0x20ce02c9862380b1620c47801883100af620c472b988251c056208e02b588311d8561890701588312405622c6238188311cc56
  | 7, 0, 0 => 0x8311c056
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 29
  | 6 => 34
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf0e03f81fc007801e1eaa19ae6567ffffe0000ff0007ff8003ff1ff9fe0003e01ff3078c1e7e
  | 0, 1 => 0xf1fc07e00cf873e18100fff8007f0000c007eff19afffe400001ff8000e007807c03ff00000
  | 0, 2 => 0x3fc00e0060000007ffffb87ef9f7f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf0eabfa9ff3178cbe7eaa39ae6567fffff5595ff9547ffabfffffffffe06abea9ff3178cbe7e
  | 0, 1 => 0xf15405600ce8734181006ab800570128caa7effbdefffeffe551ffeaf0eabfa9fffffff5595
  | 0, 2 => 0x2a9abb9fefbf7f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 38 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 38 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 1
  | 6 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x8052bc10
  | 6, 0 => 0xb91fed18a7eb8b527319db9a69904ec93e51fe3b
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x40100
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_62 roots_62 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 19 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 12 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 0 = true)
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
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 8 := by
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

theorem low_63 : Lower dom_63 roots_63 goal_63 8 := S_63.noCircuit

theorem low_111 : Lower dom_111 roots_111 goal_111 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa0000aaaa0000aaaa0000aaaa, 44, 45)] (by decide +kernel) (by decide +kernel) low_110

namespace S_125
def pairsG : List (Nat × Nat) := [(4, 68), (5, 69), (12, 76), (13, 45), (13, 77), (16, 80), (17, 81), (20, 84), (21, 85), (24, 56), (24, 88), (25, 57), (25, 89), (28, 60), (28, 92), (29, 61), (29, 93), (32, 96), (33, 97), (36, 100), (37, 45), (37, 101), (40, 56), (40, 104), (41, 45), (41, 57), (41, 105), (44, 45), (44, 60), (44, 108), (48, 56), (48, 112), (49, 57), (49, 113), (52, 60), (52, 116), (53, 61), (53, 117), (64, 68), (64, 80), (64, 96), (65, 69), (65, 81), (65, 97), (72, 76), (72, 88), (72, 104), (73, 77), (73, 89), (73, 105)]
def r1sG : List Nat := [4, 5, 12, 13, 13, 16, 17, 20, 21, 24, 24, 25, 25, 28, 28, 29, 29, 32, 33, 36, 37, 37, 40, 40, 41, 41, 41, 44, 44, 44, 48, 48, 49, 49, 52, 52, 53, 53, 64, 64, 64, 65, 65, 65, 72, 72, 72, 73, 73, 73]
def r2sG : List Nat := [68, 69, 76, 45, 77, 80, 81, 84, 85, 56, 88, 57, 89, 60, 92, 61, 93, 96, 97, 100, 45, 101, 56, 104, 45, 57, 105, 45, 60, 108, 56, 112, 57, 113, 60, 116, 61, 117, 68, 80, 96, 69, 81, 97, 76, 88, 104, 77, 89, 105]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [80372414570576, 80454018228292, 80492472321120, 80389644764241, 45205762365496]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 5 => 1
  | 6 => 6
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xe7f8a0ab
  | 6, 0 => 0xeeaae7c2ce189fc0b1faa86dab927ca7a22344f88b634550
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccccccccccc888888888888888b333333300000000333333330000000000cc00cc00cc00cc00cc00cc00cc00cf3330000333300003333000033330000cccccccc00000000cc00cc000000000303030303030303030303030303030308888888888888888888888888888888b3333333333333330000000000000000
  | 0, 1 => 0x3300330000000000330033000000000000000000cccccccc00000000cccccccf33333333333333333003300330033000000000000000000cccccccccccccccf3003300330033003300330033003300
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0x64c21064821b0664a2106964821664827066421506
  | 7, 0, 0 => 0x6482106
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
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
  | 0, 0 => 0xfffcc1cd66568003ffffe000003fff00f8078c003fc001ffe000000ff000000003c3839e19fe38cc1cd6656bffc000000000
  | 0, 1 => 0x3fc00000fff000007ffffffc03fc1fe1c000fffffffffff0003fc1fe1c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffeebeff77fe493ffffeaa0803faa00b8078d24bfd241ffe0924fffffaa820927c3939e19fe38cc3cd6656bffeaa4af55f7
  | 0, 1 => 0x240157fd0aa086db00000557dfffffffffffff000556d42a823f0157fd1fe1c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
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
  | 5 => 1
  | 6 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf7abb98
  | 6, 0 => 0xd61221bdc3e03a50b31c75feaed23dd2aa938d8773bf584e596020a7328aca9e159f1e9e
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x25526
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 1 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 2 => checkCutEntry dom_109 roots_109 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 2 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_109 _ hc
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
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
def pairsG : List (Nat × Nat) := [(4, 68), (6, 70), (12, 76), (14, 30), (14, 46), (14, 78), (16, 80), (18, 82), (20, 84), (22, 30), (22, 86), (24, 56), (24, 88), (26, 30), (26, 58), (26, 90), (28, 30), (28, 60), (28, 92), (32, 96), (34, 98), (36, 100), (38, 46), (38, 102), (40, 56), (40, 104), (42, 46), (42, 58), (42, 106), (44, 46), (44, 60), (44, 108), (48, 56), (48, 112), (50, 58), (50, 114), (52, 60), (52, 116), (54, 62), (54, 118), (64, 68), (64, 80), (64, 96), (66, 70), (66, 82), (66, 98), (72, 76), (72, 88), (72, 104), (74, 78), (74, 90), (74, 106)]
def r1sG : List Nat := [4, 6, 12, 14, 14, 14, 16, 18, 20, 22, 22, 24, 24, 26, 26, 26, 28, 28, 28, 32, 34, 36, 38, 38, 40, 40, 42, 42, 42, 44, 44, 44, 48, 48, 50, 50, 52, 52, 54, 54, 64, 64, 64, 66, 66, 66, 72, 72, 72, 74, 74, 74]
def r2sG : List Nat := [68, 70, 76, 30, 46, 78, 80, 82, 84, 30, 86, 56, 88, 30, 58, 90, 30, 60, 92, 96, 98, 100, 46, 102, 56, 104, 46, 58, 106, 46, 60, 108, 56, 112, 58, 114, 60, 116, 62, 118, 68, 80, 96, 70, 82, 98, 76, 88, 104, 78, 90, 106]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [48499008609848, 81424428191812, 81596497027152, 81553546698820, 81596228587616, 81475766469720, 72800133863494, 81484557733956]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 6
  | 6 => 44
  | 7 => 21
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xa6075bda5dc18e604d1a98e722cc99f71025b31908d421a9
  | 6, 0 => 0xfdfd1678fb022fcef61df846f1baf8f2f09684d3e6f74433e42f692edc3bbb75d7dcbb9cd4bac72ec5920f95c47512ebbfe59930b9965a73b82a80b4b8114d91b07a5041affe837b9a82ee4c812f92d3796298326a12ba945e2e1a3a5de930955204903b476852ff449e8a5c3be4b0ea37d45d54365b989034efbed12f2285752cc3c1982bbf5b542a53819527436743233de51b2227845c1d8a736a1b5ec6e91930a14317bcb8090794ed70062913b1
  | 7, 0 => 0xfb022fcedd5a9d66d37497c9d208be0ace5d6c26c9dcc0d19f09004283f0f7ea77c76deb743552236d2b30af635d6ed14900c2cb45cf79b54121a4993b20f4e134e3af232cdfff61183a16db17d70c3014e06d24
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaa00000000aaaaaaaa0000000155540001555400015400000154000002200220022002200220022002200220055550000555500005555000055550000aaaaaaaa00000000aa00aa000000000141414141414141414141414141414142222222222222222220022002200220055555555555555550000000000000000
  | 0, 1 => 0xaaaaaaaaaaaaaaab0101010101010101010101010101010002a802a802a802a802a802a802a802ad05050505050505050005000500050008888888888888888888888888888888954015401540154015401540154015402828282828282828202020202020202000000000555555550000000055555555
  | 0, 2 => 0xaa00aa00aa00aa14141414141414141414141414141416aaaaaaaa82828282aaaaaaaa8282828555555555555555544444444444444440000aaaa0000aaaa0000aaaa0000aaab55555555555555555401540154015402a8022002a8022002a8022002a80220011111111111111111111111111111111
  | 0, 3 => 0x88aa88aa88aa88aa88aa88aa88aa88ab555555555555555501010101010101000000000000000000888888888888888d5005500550055004400440044004400aa00aa00aa000000aa00aa00aa00000155555555555400015555555555540002aaaaaaaaaaaaaaaa20022002200220055005500500050005500550050005000
  | 0, 4 => 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa0155554141555541415555414155554142aaaaaaaa22222222aaaaaaaa222222255555555555555555555555500000000aa88aa88aa88aa88aa88aa88aa88aa8955555555555555554141414141414142aaaaaaaaaaaaaaa802a802a802a802a91001100110011001100110011001100
  | 0, 5 => 0x55505550555055505550555055505550
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x1c424d01440cc2c050c608b014428920051c608501440c20405
  | 6, 0, 0 => 0x71022d7018010a090200600428238801803c71022cd600428b58801801c4482400600711208e01801c4094340600f1ca08b4d801c448b58060151c428e01801ca0944c0600448308b01801c44422c0600f1c428241803c710a08e6
  | 6, 0, 1 => 0x1c428901401c4090340600710238d01803c710a085600711b08b01801c42d6340668710a08e01c01c4282640600710a50901801c4085340600728215301801022cd200600a08b4c801801d208b4c0600711808b01801c448c2c06
  | 6, 0, 2 => 0xf1c428b59801c408b340600710a51601801c42827c060071022e101801c4482040600710a0a001801c448214060071027cd01801c4282780600710a09d01801c42827006
  | 7, 0, 0 => 0x710a2d601871122822c0700710a085018010a08b20061c4a0a08b01c01c44822c061e710a08b01c03c710a08b61e610a08b01c01c4282500694710a08b01e41c42822c071c42822cd01c71232822c071c42a208b01c01c42822c06
  | 7, 0, 1 => 0x1c408b340668710a08b01c01c4282400600710a08e018710a0942c07
  | 8, 0, 0 => 0x1c42822c06
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 34
  | 6 => 46
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffff80000000000007f800e00001c00e038000ff0007ffc000000ff000000000f0e0e7073fe38001c00e038fff0000000000
  | 0, 1 => 0xffffffffff000c000c0063a03fff00f807c300000e007003ce38cc1cd0e6bafc000ff07f83c000c000c0063afff000007ffff
  | 0, 2 => 0xff00f807c3fff0f1f18f8c0000ffffff073ffffcc1cd0e6bafff00fff8003ffff00ff07f83ce00001c07f8381c733e32f1945
  | 0, 3 => 0xe3fff1cf8e7fbfffc000c0063a00033e32f1945fc0001c00e03800000ff07f800000ffffffffc0fff001c00e03800000ff07003c
  | 0, 4 => 0xfc0ffff07fffc000ffe0e7ffffe38fffff8e6baffffffff80000ff8ccffd7febeffff0e0e7073ffffff00f807c31c000e3071804
  | 0, 5 => 0xfc0f0ffe7ff3f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x924fffffa4810492ff4907ffc8e00443c41e238492ff4907ffc8924fffffa4810249f0e4e7273fe38cc3cd1e6bafffaa92bc95e7
  | 0, 1 => 0x556d436a18208c024c1263a03faa00b805c3249f0e4e7273fe38cc3cd1e6bafc055ff47fa3c249e0a4e5273f6db000005b7ef
  | 0, 2 => 0xdb60f1b18d8c0b6dffffff6f3ffffeebefdf7ffb6d00b6f80037fffffffffffffe80557d47fa381c733c32e1945
  | 0, 3 => 0xe3fee3cf9e7fbfffeab6fdb7ff0001141020800fc044be45f23cd8055ff47fa18db6ffffffffd8fffeebefdf7ffb4055ff476a3c
  | 0, 4 => 0xfd2ffff47fffc6dbffede7fffff3cfffffbeebaffffffffeddf7ff8ddffd7febeffffaf6ffb7fffffaa92bc95e71c011c3061804
  | 0, 5 => 0xfc9f5ffe7ff3f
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
  | 5 => 6
  | 6 => 45
  | 7 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf405eed7bfe599308bed3ac35aa639df18305cbb11b368a2
  | 6, 0 => 0xf5ad4878e40e2048e399ed5fe0379701d37497c9d208be0acf097fc5c9dcc0d1c141bd9bc0e5ddb8b6213bcda83d884ca14b8656996c682497485f95938cfe1e8eac80a88870eb76870511b783f0f7ea7829dace77c76deb7541fa40721a0e6b6d2b30af67d0031b672c3e165e502c7459c88df7556cd20e4f1910f24d2160bd4900c2cb47d0e34d45a379424121a49938ed4b972c0bc92f29bc494728dd5a3c1f376cbd14e06d2411d0d48804f3b3ee0114de3f
  | 7, 0 => 0xffa47019c4b9451aa6db65159eb586be91edaff88a8e20287d9312506b3ea21160b05f565f44859744996c48407e18382faee1db2ebb9d3527880699112cbf77
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x401014010140101000004010100000
  | 6, 0 => 0x100002000020000200000000000000200004000030000100004000010000100002000010000200002000000000000001000010000000001000000000200002000020000000002000024010100003
  | 6, 1 => 0x801040000000002000020000200001000000000200003000040000200001
  | 7, 0 => 0x10000400004000040000300001000010000200002000000000400002000020000000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 1 => checkCutEntry dom_62 roots_62 6 s ws hint
  | 2 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 3 => checkCutEntry dom_94 roots_94 6 s ws hint
  | 4 => checkCutEntry dom_110 roots_110 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 20 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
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
private theorem z7_16 : ∀ i, 16 ≤ i → i < 21 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 21 → Z 7 i = true := (range_split z7_0 z7_16)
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
def pairsG : List (Nat × Nat) := [(4, 68), (5, 69), (6, 70), (7, 71), (12, 76), (13, 45), (13, 77), (14, 30), (14, 46), (14, 78), (15, 31), (15, 47), (15, 79), (16, 80), (17, 81), (18, 82), (19, 83), (20, 84), (21, 85), (22, 30), (22, 86), (23, 31), (23, 87), (24, 56), (24, 88), (25, 57), (25, 89), (26, 30), (26, 58), (26, 90), (27, 31), (27, 59), (27, 91), (28, 30), (28, 60), (28, 92), (29, 31), (29, 61), (29, 93), (32, 96), (33, 97), (34, 98), (35, 99), (36, 100), (37, 45), (37, 101), (38, 46), (38, 102), (39, 47), (39, 103), (40, 56), (40, 104), (41, 45), (41, 57), (41, 105), (42, 46), (42, 58), (42, 106), (43, 47), (43, 59), (43, 107), (44, 45), (44, 46), (44, 60), (44, 108), (48, 56), (48, 112), (49, 57), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (52, 60), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (64, 68), (64, 80), (64, 96), (65, 69), (65, 81), (65, 97), (66, 70), (66, 82), (66, 98), (67, 71), (67, 83), (67, 99), (72, 76), (72, 88), (72, 104), (73, 77), (73, 89), (73, 105), (74, 78), (74, 90), (74, 106), (75, 79), (75, 91), (75, 107)]
def r1sG : List Nat := [4, 5, 6, 7, 12, 13, 13, 14, 14, 14, 15, 15, 15, 16, 17, 18, 19, 20, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 26, 27, 27, 27, 28, 28, 28, 29, 29, 29, 32, 33, 34, 35, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 41, 42, 42, 42, 43, 43, 43, 44, 44, 44, 44, 48, 48, 49, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 64, 64, 64, 65, 65, 65, 66, 66, 66, 67, 67, 67, 72, 72, 72, 73, 73, 73, 74, 74, 74, 75, 75, 75]
def r2sG : List Nat := [68, 69, 70, 71, 76, 45, 77, 30, 46, 78, 31, 47, 79, 80, 81, 82, 83, 84, 85, 30, 86, 31, 87, 56, 88, 57, 89, 30, 58, 90, 31, 59, 91, 30, 60, 92, 31, 61, 93, 96, 97, 98, 99, 100, 45, 101, 46, 102, 47, 103, 56, 104, 45, 57, 105, 46, 58, 106, 47, 59, 107, 45, 46, 60, 108, 56, 112, 57, 113, 58, 114, 59, 115, 60, 116, 61, 117, 62, 118, 63, 119, 68, 80, 96, 69, 81, 97, 70, 82, 98, 71, 83, 99, 76, 88, 104, 77, 89, 105, 78, 90, 106, 79, 91, 107]
def mpG : Nat := 0x1ffffffffffffffffffffffffff
def pool6G : List Nat := [82580061315160, 48443424651310, 73904226658373, 80389357851205, 82699849974882, 29752502010910, 46292422185272, 47404009011245, 31951002941470, 48499025321528, 82528251566156, 82700084793441, 48701358563396, 81596243726662, 82699848926288, 82700337169490, 45205795525176, 82700051959904, 81596513083716, 82648310301792, 82700319744070, 46291411217720, 47344689103917, 48490434473272, 46300001152312, 82700050255940, 81424445034820]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 16
  | 6 => 168
  | 7 => 922
  | 8 => 515
  | 9 => 38
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xfd6e6f9beabbb51be375eb48d47e58e9c7574e49c6b91f8ea1662bed9ac17943926e998e72fea4996b52390b655c1b8b41b886d23c83009b2a8097f11b890592
  | 6, 0 => 0x5f1cf7b05da880b95acc249759a691fb5983388f5925362b591270ca56b462a4522f59bf4c4c8e4c4c38fbc34aceb9e14a219f0048e7f28048401b45467ddd6e434c1daa4159166840a5fb9b3e2e59313d08c6953ca803853bf38b793ad6a2213a800f5538fccd12389e560035ca778a35c45e02350b9b2933e6088d2e24b6902d94106d2cdcea402c2425a32ae46c0528eef70c2727332c26e2686b25d76b1723856868227f91d7212b1e6e1ed3bd641b70001919ed020919dc43ca17f6bf5a164beffe122fb39211d7c64d10da272c0f865a3d0f5200600c554e590c14b7660a455a0e0a3ccef107694c6e06639c3504eba3e0033e54480235f1fe01916a9b
  | 6, 1 => 0xa7632794a62c569aa3e17beca35571fda2363c5ca05c18b89b5522bf994affca9931274d97dba3e1973cfc1b96d045899688d5e89655ec4794d354bf9411ea559359091293573af5911513b990cdb793901a1f858ff9fb088faa17cc8dbdcd138cf978fa8cf2e96d8cdb9e198b5599978b22a4e689be48d488989ec6879215c88619a6fa840ffb7c83d7022f8177b2da7f43c1fd7f3766487ac6b67576bb3dac75e10ace75949951754c40af74173338737c541f72a720b6722dd6cc712001ad70551e076dfad40d6d987fa46cca9f0c6ca8a16d6c842eab6aee25846aea4fba69f0ce2c69e74acf698462ae67325fff64cceaec63d0569462a5f69760972b8f
  | 6, 2 => 0xf26ab961f1b55c88f066bc90ef76ec00ec24f400ec173cdfebcbcf81e9d2f151e9cfd7c6e9b9ffdee778a757e773f731e704dad0e4957099e30b7d49e1bd8902dc6dce7cd9acb87dd7483a83d6ef1f1fd6686236d2025e84c84dee38c665e1dbc50810aec3b072c2c2017ecec1f5e1a3c1bdee8fbf57b79abeed9b19bd171af1ba683543b83dcb28b2d8c3e2ae54a40cad81d232a949f36aa8db01a6a8a816c2
  | 7, 0 => 0x12d65d8612456c1d11925abc10820ec2106f59aa1066cc860fe8f2f00f51ff090f22631f0f1efc4f0e9f10b40e9ae28d0e6baf640e150fb00d933ef30c902a490c703de10bf89b9b0ba6353d0a8a9ccb0a35e04f0a2be9900a15f3e70a11968d09e8b8d70990f8f6098f4acd091053d109054535089a90f1087b508f085e96e207d0f22206ed000306eb86ba06d02214067fba6506477c68054c2f75054191a104cf7e7604c8ed370490ad91045ad5920453a716043937500424c20d03ffcf7303daa9df03c5c9eb03037fac02c0323a02b50720020c792f01cc892a01c0a2e7016b7ff10162624001092b8800a77701008284670075077b005d104900139f1f
  | 7, 1 => 0x22bfdaee225336432239875a21abed4121146e2c20909de820787545201cd3e82014f6c61ff0cd831fcad10f1f732c101f58caf81efd96b61eeae19e1e6a2cb51e502afe1e40eba91de50b0d1d5aa8681cfaceec1c9ac4421c9097a41c5e583b1bf5e1041bf0ceec1bb37d8c1b7e49071b594fd71b072cbb1ae869901a05dbac19fed26a19edad7f19ba782319a7c30b191b9f8b1917860919011df918de6b0e188ddd571885cd54187aa23a1837f0ce1823ad1117f36915174ef929174d7911173fb09716fa15e016d5794f168b241c163d2d17162a77ff15c9631715bd1ec4158098231479277d146ac20b1361064e13608136134b066a134094ce132ddf4e
  | 7, 2 => 0x33a2557d338cd1a7333b1703328181fc325632be32348153316a0d3031400f67313b15c130fc9c9530f2eb1130e7574830298b25300a61342ff4e49e2fa77c282fa1bc442fa12ac32ef0477e2ea2529b2e8cb5ee2e2bc1752e08965c2dd1e7c02d46e0c92d10bf462cd3970b2cc663a72c9b14692c8965cb2c1954252bf013192bba257a2bb276332b57f9062b1724b42a6e6cd02a6c56e02a23f4e029ffda8d299b334d293bf0c229018c1128e7344628c747de281857b928063d3827e6dd3527daf619272ca48626b8d8fd2634f4c425bb388b25b8ea7e25444ead252081eb24ae4393249ed5922457c97323daaaca23d7209d23b2d78a2304fb0d22e906b4
  | 7, 3 => 0x43929960434e2aa4432f857d42d04324428bfec1428814b9421ddd714208802a41ff797741c98f55417fc09440d5f5a1409ab4b7407c88214073459e405f465d405d4138400fc7a63fc5c2233f66c3a93f0028873e7243073e43a00d3e1d5f403df86ca63d6d90453d0b30453cf23fa03cdabede3cae30d83cabcc2d3c857be93c763adf3c5f2e903bcbb1963bb7bdcc3bac22e33b61e9e63b41eb9b3b38293d3ab1f0823a7811d43a5873ea3a53e6de3a277e923a04e496395d73d2394c72bc38f3c14b38e9f4c438dddf4337ccf3823752719f367181b035fecd0835a1233634dbcbf634b92a0c34b1ebf234b07cb83498c889347ab70e3449c64133aaa627
  | 7, 4 => 0x56b4d74f5682f50d56144fe555e5f96d556ef3b35533c8e454eb3cb654c5c3a15462dc16541e9fcf53e2c52953ba0d8353b315565346d4865340aefa52f9014652f4068052ab43455290a2e2522f72ed51bceae6510786b54fc130dd4f9b58fd4f7935564f69438b4f2f8ef04edadf1c4e851d114deb8f024dd8e1274daf738d4d66e6e34c63f2f74c2ad3174bfae40b4bf834c04bec6c984b17522e4ada54534aa167104a0af3574a06b6c94a01e49c49c8cacf496638ed491384b748c46ed548addaa0489aa3a848471d1647c39e7f47abc88e477db3114776b23b472c79c2466fb4c24634331745f52fd44598f8e7452a8d1e449dfa5c449aec0f43f0fb04
  | 7, 5 => 0x6ab70fe66aa1c1416a817e016a59cd9d69d90e1a6897b12f689745af6861f12767f50e0767d818ff67d1b34a67828600673ef01567130765668de60a6674f27665953af26576df226566451d6533a78264e4a61b63f6989a637fdd1c637b8abd6354271c6279d816624bcccb6236c44d6204a61d61b207b26181971b60d2c7b5603ef224600d08be600c5bfc5fa49b895f97c6c95dca229c5d557ca95d4a518f5c79e6b45c6f7e7f5c5ebee25bf9ce315bf97f805be9bf4c5bdf3d865bae00af5b415c655aaf4dde5a7d058d5a1bbdbb596bc9435948580759053ad55902bad758fc3f3e58b6388d5830b5a3578f333a57211ea656e7dcee56cf2e8f56c054eb
  | 7, 6 => 0x7bbd82d77b4d9d897b286e4b7b22aca07ae9533b7a9564a57a5ea1907a49cba17a12264779f31e1879bc33b478c3b6787828a36477be71ec777accd57713c9a176edce1f76e2099a767f722f7653c782763b0d3e75e5f45875969a3f758df98c7570a549755d61e3752e34e675220ce474e94e5574aa8db574846fdc747e6c5c743ee0ce743d0d7a73ec189473c50db873af0b607321822a7318b35072fee9d372bf372771d4fb06716ac3be713c407e70e4d45270b2b894708c04e0703d20ac6f25326b6f0d31046e81ef256e6c0d696e0f47026c3955c36c27a52b6c183ada6bc0cd6e6bac40aa6b5988376b12ba756b04a4196adc270e6abcc9086ab8e667
  | 7, 7 => 0x8cb289aa8c4661908c3df0498bd3b9018b0b9c438ad8f92289f3052f89ccbaf589b5f81089188cf688dc4f8288c8444a88aa60cf88856b3a884a06e788422075880cee8687c77d85875bae168742d58c86f7343186e9adc286e0833686909a6e868b433b8664e40f856d995c853f3a0184a63bd9848f919483a36f538395fa1283631c428334e44f83134f6282e797e482d8d870821dbf8b81e9e95c81c1eef58168d1ec816145a2813abf1b8094519480799b18805082fa80462b63802f8b5e7f87e8c37f43c67b7e692fd17e5bbcb07e0ebedd7e01dd267dd476297d7fd5b67d58310d7d439d357d367cb37d2fe58a7caad4247c0ee5d77c06d0a07bf7a088
  | 7, 8 => 0x9f3403d49f01d6f19e4b06549e1e2fe69e0cc7289dbfc3e49d4cc44f9d29df2c9cb31c739ca0039b9c4469fe9c1dcc969c1c79df9be78a539b6496b69b246eef9b11dea19b0d9c679acb64e89ac039ce9a9905989a8db0ae9a552cae99d44819999aa732998c1a0099891073995eda829834e555983180049787e530972ba97397202e209659883f96416d5295d7360a95a69de295738f3a950961959506cb2f93ff3e4592f47ab592ee617191945fd990faa97290e847ba90e07a219094177790864efd90779954901c6615901c17b58fc3ac9c8f7116658f43dacb8f156fc48f0fd9888ef135108e441ff08e112fb38d391bff8ce480b68cd964bb8cccd511
  | 7, 9 => 0xb3a34628b34e3acdb30ac071b2b0923cb2115aa0b1a4cd32b111bd77b0fc4020b0b93c27b0420868b010d0e0aff5525cafbdde2cafa095e0af24759caee0abfdaeb1f0d4ae35aaadadf88a58ad3a037dacd913d2acc4bd5cac9d4b7eac1622fbabde7ba7aba17a17aaf7b587aab8e90baa69395ba9ff0213a9f41e6da9be5ca7a92d2baba87a8c58a82b1c4ca7bf6816a72a4aaaa681b707a620425ea6122c92a5ed39f8a5ecd2b1a5b7b460a5a5b896a5277123a500c3e0a43e9933a418a43da3ede3aaa37e4e9ca3190697a2feb719a2f70621a2c6791ca2c013dda26cdf26a1c4a359a17cfcbda0a7792fa086833da08012299fd0e7a39fc1b3f69f473ef1
  | 7, 10 => 0xc716a2d2c67f23bdc67ed741c64ed787c59c36dbc56630fac5464492c537b917c5330afec52bd675c4d19655c4378b27c3c55828c3aba13ac3377371c2d18c7bc27ba007c21e179cc1ef4465c1609695c0ff2c16c0979772c03c5ecdbffe1095bfce9f72bf83f7c1bf7ad17dbf4999e1bf37d734bf16cc31be86551cbe1895fcbe029550bdddba75bdaa5c44bd2e868dbd166e26bbd7c7acbbbb1634bbb2d512bba7e2a8bb3418a8bb05fcc3bb01353cbad43c93ba282891b8d0c4b4b84bc6d0b846c6edb8327a40b7c8b347b7b5fe2fb78e6097b6f6144cb6abe16ab6a0808bb5f03dbbb57cd63cb55bb435b5191e3eb50cda0bb49bca52b48743cdb471f2e3
  | 7, 11 => 0xd985908ad969bdaed8de652fd8124109d7c0e84fd7b888aed7626a25d73a597fd72631afd70b5b35d69cd7bbd6655e09d654ba97d63f6913d5efd82ed5b7f70fd59440b6d52afe11d4f3ebffd4e71ac7d40d082cd40b140fd3e51f19d3e467f1d34d1e49d34b7e3fd2bdedd3d2b1965ad240b5b8d1b51155d19f0515d1752684d1740445d16d7dc2d15ac8aad144a0a0d0797279d0743fe4d0563805d056190dcfcce651cf38cdaacf19ba4bcf007eb0ce4ff5bace474e05ce2a00c4cd7b9949cd02cf7ecce6fea4cc5c9d4fcbfc2d62cb761153cb214f4fcb03894cca8cb4aac9bc49cfc945605bc8b63699c89041a3c87c470dc7e75edbc7b683f0c756b471
  | 7, 12 => 0xe83af8b5e7962871e6ebad45e69800b5e670b23be6609b19e65dfd23e5e5d6b4e5e03d15e5d309aae5abbc3ae592816be58bbf71e52a800ee4b88c32e4b3fc33e491634be485ba91e46b6022e4281d62e403b329e3f79f46e35a96c8e31ab5a9e303b1d1e2a2270fe223b97fe1db0a1ce182e072e1366727e057432ce0277a65dfdd4bbcdfbe9c6fdf6f9a27df56673fdf565032df0681a5dee297f6ded644f6de50faa1de4894d4de3f65c5de05407dddf1c139ddb4559edd5f9754dd0fc000dccb7daedcc0a45bdca588b8dc9f5b07dc6c6ad8dc414afbdbaaf683db57c61adb4c28afdae8fa02dad3b4f7dabe21efdaa84752da49790bda222d67d9ec8cf9
  | 7, 13 => 0xf7a2f977f7716ffdf7470b40f616a27bf55daa45f5353541f50333f7f4dc82a0f4ab13bdf48dc47df4694b06f4216b0bf40fc289f40e2feef3ba0ee0f3b2c976f2bc6806f2967310f294ebd8f28da394f264f621f26323a3f2467e6df239e115f222443af1df7265f1b5788ff19ff405f16f41caf0c0c958f05a6807f008d9a9efc75da9efc6d38fef68a1a2ef11549cee9f484bee587d50ee42a838ee27e5b4edcb0e42edbc0432edb65947edb1d2a7ed8889f2ed2e5410ecfd6279ecf3e473ec63bf3bebfa5a3aebf5478cebdb1f48eb4bb17aeaf3ab7dea72fa38ea4dbb54ea3aa59be9f0726be9d2a346e9c81d94e89db55be8773174e85ca14de84f7cea
  | 7, 14 => 0xff9a7237fec11671fe8e9fb3fe0093cffd9b6b34fd59d46cfd1ec5d8fd0f887dfd022995fcc07c0cfcb2b799fc821ce0fc5978d2fc23983dfc01cb48fb7065a6faa30be3fa663212fa0eb0fff9c94e43f992519bf9573119f8d54773f8c94348f8b68fc1f88a64e1
  | 8, 0 => 0x2cf9bc572c6d94d32c54b4db2bacdc4f2b1fd4852a6571862a134ad928e43b1e28e371b9278bc27426c7b76426c574dd263c19f425eb3ab625dedf7425b8ea7e25050bbd2491b93824582c8423d4433c23c8f7f122643afd211ed87820ed85b020d44a151ebe6d631d29cf891cf51ab41c60800f1c4397801a69146e1a512f1a1a18ad0219532120194af0fa19056fde175364fb168f19c11634e8be15ecdf7b14e4c63814a557e012034bf41147512f10fb98ac10cf47f7105fae6e100673930f4b63b70ea2ab780e1b74d10ca807f80c5d09e50c00dc9d0b0609310a1fa6d609ba04ca072f7f9a066f95b704e2615e04782a16039fa6b50027446100097612
  | 8, 1 => 0x4c976bcf4c39fd774bb054c54b9d19a84b9cd3284b7de2204a46c8134a1c8d4e48c49ed04881287347aeab82479eb2bf4747e7a84729fcca46b54ddb462e36a145c7f056454ab35b438943f4431145a44210a9cf41dca50e416b83fa4129e34b40bb73743fa2db913ee651823e01a1153d4090303c82caf53c1a0eb13b6409d33b20111c3a9af68e39a40a0839a231d33969f3d6394fb8b4392da8b6392c4c5d3842a06a379bce5137933a553758d8c13670394336652eb035d77e8e34ee810e3415ef49333debc032ffd8c232d3b47831b11721316461b03157935130f8a7682fed1c872ecb0af82ecb07db2e1d54c32d9c2f0a2d9095e52d7ec1e82cfa0dc6
  | 8, 2 => 0x6aef6af06aad1ab569a020e9692144766810f87c67fe4364679d2e7c6789331866a00faf66337e2b661c891c65a9e55465a3f96a6591c7776589e6d0657e3cb1648b31c7641f140363e72fb76256236e61c4ca0961aab76f6170563461437d3a60de9ed75fe8db155e7a70745e76f40d5e46c38d5e39d9dc5e10b92b5d16d8ca5cf92bd15ccd19515c5e68305c09abb45be9bf4c5b104e755b0a368f5abc8ed05ab1743c5a4f1bf45a3189ca58d9d41758afec95582b812f57897d185627727b562090c7555817c954faa4b653ad0ab1533f4b5652f4ce4052d9dbb352c7434052877815527b426652564fcc51b693ab4fd860234ef8d9b44ed5f4fa4d5b0f1f
  | 8, 3 => 0x8bd8affb8bd5dd3d8b313f378ab1aaa88a59084f890870db88d988be87e97044869920c38679d8ee863e8dca85d3cf878595705b84554d618429fe2383a2a3aa8379858d82912c538245fc6c81fd568a80761e007f1aac2e7e439ce07e29b6107e29734e7dc3de7e7dbe67387cc55b347be224367b6994847b4f81ea7a4f05177a4a86af796de2c77824a817781b5a2d7761408c775fe21d771805597646b1b3763302ef7610422375f5044775ae762f74a1af3c73effae773e2a59b73c806ee739aba4d737fb8a672e83991718bd788712e11c7709007b37014b70e701382ee6ece9a516e9f6f316e6463096ddf9bf86dc9ac696ce1db266ccba2d86b6945db
  | 8, 4 => 0xae9a4c6fadb40031ad512624ac857047ac4113c9aba938e9ab8343f3aaab0016aa048108a990779ba90a9eb1a8f285a3a8a06769a86d7689a81a4110a69ea38aa693bdeea6132c8fa53e5d47a35d48d6a2dc573ea23a47c4a22ad984a1227608a0580e3aa01ea3699fdffdca9f3ab2489dfe9e7c9d7dd3be9d5b548d9d4346a79af4a6149ac5a49b9abe4f199a6fb1559a24df759a1ae87b99f35381999769e49832770f980b9786974b55c3971b78fa96bfd52d95f6170295244d0694a40e89948b2054943c37c093ef512a92c712f7924c0e4490bb5efa906cc8fd9052b6639016997d8f76f72b8d9f7cfb8d1ef3018cf9d90f8c39ef2c8c27b2438bf8ef46
  | 8, 5 => 0xc5abd77cc57e8c6bc4c3a943c42f1e97c3b68ee5c3a8c66bc39c7c4bc397ce49c33e8f23c2938dd3c2797b39c1c7c6d9c1666d39c01f313fbf45b7d7bf344d4bbe91cc00be9151c1bdfb7090bceb6dddbcd86f7ebc99bf6dbc61b383bc2f8825bc25a7b5bba1d803bb73ec4ebb004d94baf6b536bac7e909ba7e2584ba6412eab91526ddb8a6039ab861b16fb7f3667ab77b7096b7304f88b6ec6992b6e81122b6b87180b6ad522db64ac61eb5c96880b521d7e2b4e46663b4ca53c9b38bd90ab36f1e86b359fd8cb3491b5db3294770b2eae545b2aee19fb1aaa775b1969067b110a28cb0ba412eb0a24d24af3dcd76af29480eaf1e1cf4aed3962eaea6f46e
  | 8, 6 => 0xe19a597ce17f6a1ee174a1bfe144e1cae08c5b21e05891e7e0197569df80c0bcdf632782df3590d5df333469df3041e7deea97d0ded08536de1a2cf5dd999779dd836026dd55e609dd2676c2dcdb46dbdc3c4b8bdbfc84aadb9cc1d4db6181a4db194a79d9d02d79d9997548d980a4dad92f797bd909a4cbd8bf007fd8a058a1d8233b4ed76b586dd7575791d744e4e4d513ef94d4e71ac7d422d79ed395ba5ad303e22ad2244e5fd18f0176cfe6e6c3cf7e006acde2b13ccd6a2309cd1adb1fccbd1ea0cbed43b8cbeb459bcb9ed109cb53f772caa8a944ca4e20e1c9dc7472c96f945ec963e4c0c95ae30ec949d226c8f9ad78c8df9adec78ef939c610d8df
  | 8, 7 => 0xfe9888c1fe27bbcafe1aa226fe120a71fdaf2c18fd95197efd6648a9fcfd74c7fc53be82fbd7cab9fbb7c077fb8c9ad2fb615ed6fa7fc083fa46cffdfa3b72c5f9073b8ff855826cf7f40dc3f7e43a7df7705476f6ba45b7f65a6128f5fca222f5d284e5f589f083f4d26aa8f4a756a7f498f3c6f42ebc7ef3af6996f37db4a2f2d80fa1f25a4ea2f1551f9cf0e506c5f062e301ef56e089ef463ff4eeeb9debee9ef714ee18f3a5edc89cd9edaebc5dec06ed34eb9a0147eb6e52dfe98d012ee86b9dcae81538b7e7ab016fe7489cb8e60659a2e605e7c2e5d309aae5b3348ae5439b84e4ee52bee48b24f7e38914cee267e2dce231d891e1e9a166e1b418c1
  | 8, 8 => 0xff42f187ff350b83feb4916a
  | 9, 0 => 0xf7e6f7f4f4ea3e47f1b3c92fe2409462ddcd7784d54d50f2cd3d5fe9c56e85b2c2f82f95b777c4cfb398956eac905a35aa83b7fa85e9baae7be7163e4f82f77d4d8b8bdc475dbbe84328eb013d421e4436c21e2330be63352efa42272eaf12402a92cbe4227957f71b37b0251acd78dd158a5a4a1467593812859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff06b831c80542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffffff00000000ffffffff00000000f0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0ffff0000ffff0000ffff0000ffff0000ff00ff00ff00ff00ff00ff00cc00cc00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffff00000000eeeeeeee00000000ffffffffffffffff0000000000000000
  | 0, 1 => 0xffffffffccccccccff00ff00cc00cc00eeeeeeee00000000eeeeeeee00000000ff00ff00cc00cc00ff00ff00cc00cc00ff00ea00c000c000ff00ea00c000c000ff00ff00ff00ff00ff00ee00cc00cc00ffffeeeeccccccccff00ee00cc00cc0000ff11ff33ff33ff00ff11ff33ff33ffff00ee00cc00cc00ff00ee00cc00cc00
  | 0, 2 => 0xffff0000ffff0000ffff0000ffffffff0000ffff0000ffff0000cccc0000ff00ff00ff00ff00ff00ff00ff00ff00ffffffffffffffffffff000000000000ffffffffffff0000ff00ff00ff000000ccccccccccccccccccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffffff00ee00cc00cc00
  | 0, 3 => 0xffffeeeeffffeeeeff00ee00ff00ee00ffffffffffffffffcc00cc00cc00cc00ffffffffffffffff00ff00ff00ff00ffffffffff00000000ff00ff0000000000ee00ee00ee00ee00ee00ee00ee00ee00ffffeeeeccccccccffffeeeecccccccc0000000000000000ffffffffffffffffc0c0f0f0c0c0f0f0c0c0e0e0c0c0e0e0
  | 0, 4 => 0xffffffffccccccccffffffffccccccccff00ee00ff00ee00ff00ee00ff00ee000f0f0f0f0f0f0f0f0fff0fff0fff0fffffff000000000000ffff000000000000ffffffffffffffffeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffff0000ffff0000ff000000ff00000033333333333333333333333333333333
  | 0, 5 => 0xf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0ff00ff0000ff00ffff00ff0000ff00ffffffffffffffffffff00ff00cc00cc00ffffaaaaffffaaaaff00aa00ff00aa00ffffeaeac0c0c0c0ffffeaeac0c0c0c0f0f0f0f0f0f0f0f0f000f000f000f000ffffffffffffffffcccccccccccccccc00ff00ff00ff00ff00ff00ff00ff00ff
  | 0, 6 => 0xff00ff33ff33ff00ff00ff33ff33fffffffffff0f0f0f0ff00ff00f000f000f0f0f0f000000000f0f0f0f00000000000000000ffffffff00ff00ffffffffffffffaaaaffffaaaaffffaaaaffffaaaaff00aa00ff00aa00ff00aa00ff00aa00cc00cc00cc00cc00cc00cc00cc00cc00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
  | 0, 7 => 0xfffff0f0fffff0f0ff00f000ff00f0000000000033333333000000003333333300000000ffffffff00000000ffffffffff00ff00ff00ff00ff00ee00ff00ee00ffffffffffffffffffffeeeecccccccccccccccccccccccccc00cc00cc00cc00f0f0f0f0f0f0f0f0f0f0e0e0f0f0e0e0ff00ff00ff00ff00cc00cc00cc00cc00
  | 0, 8 => 0xf00ff00ff00ff00ff00ff00ff00ff00feeffeeffcccccccceeffeeffcccccccccccccccccc00cc00cccccccccc00cc00f0f0f0f00f0f0f0ff0f0f0f00f0f0f0fffffffff00000000cccccccc00000000ffffffff00000000fff0fff000000000ffffffffcccccccceeeeeeeecccccccc0000ffff0000ffff00ffffff00ffffff
  | 0, 9 => 0xeeeeeeeeeeeeeeeeee00ee00ee00ee00ee00ee00cc00cc00ee00ee00cc00cc00c0c0c0c0c0c0c0c0c000c000c000c000ff00ff00ff00ff00ff00aa00ff00aa00fffff0f0fffff0f0ffffa0a0ffffa0a0ff00ee00ff000000ff00ee00ff000000ffffffffcc00cc00eeaaeeaacc00cc00f0f0f0f0f0f0f0f0e0a0e0a0e0a0e0a0
  | 0, 10 => 0xffffffff00000000ffffeeee00000000ffccffccccccccccffccffccccccccccffffffffffffffffff00ff00ff00ff00ffffeeaacc00cc00ffffeeaacc00cc00ffffffffffffffffffffffffccccccccffffaaaaffffaaaaffaaaaaaffaaaaaaff00ff00cc00cc00ee00ee00cc00cc0000000000333333331111111133333333
  | 0, 11 => 0xffffffffc0c0c0c0eaeaeaeac0c0c0c0ffffffffffffffffff00aa00ff00aa00ffffffff00000000ffffff0000000000fffff0f0f0f0f0f0ff00f000f000f00011111111111111111111111111111111f0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffffffffffffffffffffff00ee00ff00ee00
  | 0, 12 => 0xffffffffff00ff00cccccccccc00cc00ccffccffccffccffccffccffccffccffffffeeeeffffeeeeffffeeeeffffeeeeefefefefccccccccefefefefcccccccc0f0f0f0f0f0f0f0f1f1f1f1f1f1f1f1f00001111333333330000111133333333f0f00000f0f00000f0f00000f0f00000ffff0000ffff0000cccc0000cccc0000
  | 0, 13 => 0xfffff0f0fffff0f0aaaaa0a0aaaaa0a0ffffffffffff0000ffffffffffff000000ff11ff00ff11ff00ff11ff00ff11ffffffffffffffffffc0c0c0c0c0c0c0c0ff00e000ff00e000ff00e000ff00e000ffff0000ffff0000fff00000fff00000ccccffffccccffffcccceeeecccceeeeff00ff0000000000ff00ff0000000000
  | 0, 14 => 0xff0000ffff0000ffff0000ffff0000fff0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0ffffffffffff0000c0c0c0c0c0c00000f0f0f0f0f0f0f0f0f0f0f000f0f0f000cccccccccccccccccccccccccc00cc00f0f0f0f0f0f0f0f0f0f0f0f0f000f000ffffffff00000000ffccffcc00000000ffff0000ffff0000ffff0000ff000000
  | 0, 15 => 0xff000000ff000000ff000000ff0000ffffaaaa00000000ffffaaaa00000000ff00ff00ff00ff00aa00aa00aa00aa00ff00f000ff00f000ff00f000ff00f000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0a0a0a0a0f0f0f0f0a0a0a0a0f0f0f0f0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e000000000000000003333333333333333
  | 1, 0 => 0xafaaafaaafaaafaaafaaafaaafaaafaaff00ff00ff000000ff00ff00ff000000afafafafafafafafafafafafafafafaff0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0000000000000000000ff00ff00ff00ffcfcfcfcfcccccccccfcfcfcfcccccccc00000000000000003300330033003300ffff00ffffff00ffffff00ffffff00ff
  | 1, 1 => 0x3333333333330000333333333333000011001100110011001100110011001100aaaaaaaaafafafafaaaaaaaaafafafafcccccccccccccccccc88cc88cc88cc88ffffffffffffffffaaaaaaaaaaaaaaaafafaaaaafafaaaaafafaaaaafafaaaaaaaaaaaaaaaaaaaaaaaffaaffaaffaaff00000000000000005555555555555555
  | 1, 2 => 0xffffffffffffffffccffccffccffccfff000f000f000f000f000f000f000f000fafafafafafafafaeaeaeaeaeaeaeaeaccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ffffaaaaffffaaaaeeeeaaaaeeeeaaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaaaaaaaaaaffaaffaaaaaaaaaaffaaffaaffffffffff00ff00ffffffffff00ff00
  | 1, 3 => 0xff00ff0fff00ff0fff00ff0fff00ff0ffffff0f0fffff0f0fffff0f0fffff0f000000f0f00000f0f00000f0f00000f0fcccccc00cccccc00cccccc00cccccc00f0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f0cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfaaaaaaaaffffffffaaaaaaaaffffffff
  | 1, 4 => 0xffffffffffffffffffffaaaaffffaaaaeeffeeffeeffeeffeeffeeffeeffeeff00ff0fff00ff0fff00ff0fff00ff0fffffffff00ffffff00ffffff00ffffff00ff000000ff000000ff000000ff000000ccccccccccccccccccc0ccc0ccc0ccc0ffaaaaaaffaaaaaaffaaaaaaffaaaaaaaaffaaffaaffaaffaaffaaffaaffaaff
  | 1, 5 => 0xff00ff00f000f000ff00ff00f000f000afafaaaaafafaaaaafafaaaaafafaaaacc00c000cc00c000cc00c000cc00c000ffffffffffffffffff00ff00f000f000fff0fff0fff0fff0fff0fff0fff0fff0ffffffffffffffffeeaaeeaaeeaaeeaaffffffffffff0000ffffaaaaffff0000fffffffff0f0f0f0fffffffff0f0f0f0
  | 1, 6 => 0xff00ff00ffffff00ff00ff00fffffffffffffff0f0f0f0ccccccccc0c0c0c0ff00ff00ee00ee00ff00ff00ee00ee00ff00ff00ff00ff00ee00ee00ee00ee0033333030333330303333303033333030ffffeeeeffff0000ffffeeeeffff000000005555000055550000555500005555ffffffffffffffffff00ff00ff000000
  | 1, 7 => 0xfffff0f0ffff0000fffff0f0ffff0000fffff0f0f0f0f0f0fffff0f0f0f0f0f00000ffff0000ffff0000aaaa0000aaaaffffffffffffffffffffccccffffcccc33333333333333333030303030303030ffffffffffffffffffffaaaa00000000af00af00af00af00af00af00af00af00ccccccccccccccccccffccffccffccff
  | 1, 8 => 0x111100001111000011110000111100ff00f000ff00f000ff00f000ff00f0c0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ff00ff00ff0000000000ff00ff00000000ff00f000f000f000ff00f000f000f000fffff0f0fffff0f0ccccc0c0ccccc0c033003300330033003300330033003300cccccccccccc0000cccccccccccc0000
  | 1, 9 => 0xffffffffffffffffaaffaaffaaffaaffffffffffaaaaaaaaeeeeeeeeaaaaaaaa3030303030303030303030303030303000000000000000000000555500005555ffffffffffffffffffffeeeeffffeeee00ff00ff0fff0fff00ff00ff0fff0fffff00ff00ff00ffffff00ff00ff00ffffccccc0c0ccccc0c0ccccc0c0ccccc0c0
  | 1, 10 => 0xf0f0f0f0f0f0f0f0f0fff0fff0fff0ffcf00cf00cf00cf00cf00cf00cf00cf00ccccccccccffccffccccccccccffccfffffffffffffffffffff0fff0fff0fff0ff00ff00ff00ff00c000c000c000c000cccccfcfcccccfcfcccccfcfcccccfcfffaaffaaffaaffaaeeaaeeaaeeaaeeaaffff0000ffff0000ffaa0000ffaa0000
  | 1, 11 => 0xff00ff00fc00fc00ff00ff00fc00fc00fff0fff0fff0fff0ccc0ccc0ccc0ccc000000f0f0f0f0f0f00000f0f0f0f0f0fccccccccc0c0c0c0ccccccccc0c0c0c0ccccccccccccccccc0c0c0c0c0c0c0c0ff00ff00ff00f000ff00ff00ff00f000ffffe0e0ffffe0e0ffffe0e0ffffe0e0ffff0000ffff0000ffff00ffffff00ff
  | 1, 12 => 0xffff0000ffff0000ff000000ff00ffffffff00f000f0ffffffff00f000f0ffccffccffccffcceecceecceecceecccfcfcccccfcfcccccfcfcccccfcfccccaaaaaaaabbbbbbbbaaaaaaaabbbbbbbbc000c000c000c000c000c000c000c000aaaaafafaaaaafafaaaaafafaaaaafaf33333300333333003333330033333300
  | 1, 13 => 0xffffffffffffffffeaeaeaeaeaeaeaeaafafafafaaaaaaaaafafafafaaaaaaaaffffccccccccccccffffcccccccccccccc00cc00cc000000cc00cc00cc000000ff00ff00ff00ff00ff00ff0000000000ffffff00ffffff00cccccc00cccccc00aaffaaff00000000aaffaaff000000000f0f0f0f0f0f0f0f0f000f000f000f00
  | 1, 14 => 0xaaaaaaffaaaaaaffaaaaaaffaaaaaaffffffffffffffffff3300330033003300ccccccffccccccffccccccffccccccfffffff000fffff000fffff000fffff00000ff00ff00ff00ff33ff33ff33ff33ffffffffffffffffffffffff00ffffff00fffffffffffffffff0f0a0a0f0f0a0a033333333333333333300330033003300
  | 1, 15 => 0xffffffff00000000ffaaffaa00000000ffffffff00000000aaaaaaaa00000000ffffffffffffffff3030303030303030ffff00f0ffff00f0ffff00f0ffff00f0ffffffffff000000ffffffffff000000ffffccccffffccccffffccccffffccccffffffffffffffffffaaaaaaffaaaaaaccfcccfcccfcccfcccfcccfcccfcccfc
  | 2, 0 => 0xffffff00ffff0000ffffff00ffff0000ffffffffffff0000f0f0f0f0f0f00000ffff0000ffff0000ffcc0000ffcc0000ff00ff00ff00aa00ff00ff00ff00aa00ffffff00ffffff00ffffaa00ffffaa00afafafaf00000000afafafaf0000000000005500000055000000550000005500ffffffff00000000ffffffff00ff00ff
  | 2, 1 => 0xaaafaaafaaafaaafaaafaaafaaafaaaf00000000ffffffff00000000ff00ff00cfcccfcccfcccfcccfcccfcccfcccfccaaffaaaaaaffaaaaaaffaaaaaaffaaaaffffaaffffffaaffffffaaffffffaaff00ff00ff00cc00cc00ff00ff00cc00ccffffffffffffffffff00ff0000000000ffffffffffffffffeeeeeeee00000000
  | 2, 2 => 0xa0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0fffffffffffffffffcfcfcfcfcfcfcfc33333333330033003333333333003300000000000f0f0f0f000000000f0f0f0fcc00cc00c000c000cc00cc00c000c000ff00fc00ff00fc00ff00fc00ff00fc00aaffaaffaaaaaaaaaaffaaffaaaaaaaa00000000000000003f3f3f3f3f3f3f3f
  | 2, 3 => 0xccffccffccccccccccffccffccccccccf0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0ffffffffffffffffffffffffff00ff00cccccccccfcfcfcfcccccccccfcfcfcfffccffccffccffccffccffccffccffcc00ff00ff00f000f000ff00ff00f000f0aaaaaaaaffffaaaaaaaaaaaaffffaaaa00000000000000001111111111111111
  | 2, 4 => 0xffffffffffffffffff00f000ff00f000ff00ff00ff00ff00ff00f000ff00f000cccccccccccccccccfcfcfcfcfcfcfcff0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0ffaaffaaffaaffaaffaaaaaaffaaaaaaaaaaaaaafafafafaaaaaaaaafafafafa000000ff000000ff000000ff000000ffffffee00ffffee00ffffee00ffffee00
  | 2, 5 => 0xaabbaabbaabbaabbaabbaabbaabbaabbffff00ffffff0000ffff00ffffff0000aaaaaaaaaaaaffffaaaaaaaaaaaaffffc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cc000f000f000f000f000f000f000f000fffffffffffffffffffffccccccccccccaa00aa00ff00ff00aa00aa00ff00ff00ffffffffffffffffffff0000ffff0000
  | 2, 6 => 0xfff0fff0f0f0f0f0fff0fff0f0f0f0f0ff00ff00ff00ff00ff00ff00ff000000ffffffff00ff0000ffffffff00ff000000ff00ff00ff000000ff00ff00ff0000f0fff0f0f0fff0f0f0fff0f0f0fff0f0000000000000000033ff33ff33ff33ffccccccccccccffffccccccccccccfffff0fff0fff0f0f0f0f0fff0fff0f0f0f0
  | 2, 7 => 0xfffffffff000f000fffffffff000f000fffffffffffffffff0f00000f0f000000000000000ff00ff0000000000ff00ffffffffffffffffffe0e0e0e0e0e0e0e0ff00ff00ff00cc00ff00ff00ff00cc00ccffccccccffccccccffccccccffccccffffffffffff0000cccccccccccc0000aaaaaaaaaaaaaaaaaaaaaaaaffffffff
  | 2, 8 => 0x33303330333033303330333033303330ffffffffffffffffffffaaaaaaaaaaaaff00fa00ff00fa00ff00fa00ff00fa00ffcceeccffcceeccffcceeccffcceeccfff0f0f0fff0f0f0fff0f0f0fff0f0f0ffffffffffffffffee00ee00ee00ee00aaaaaaaaaaaaaaaaafafafafafafafafff00ff00f0000000ff00ff00f0000000
  | 2, 9 => 0xff00ff00ff33ff33ff00ff00ff33ff33cccfcccfcccfcccfcccfcccfcccfcccfc0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0fffffffffffffffff0f0f0f000000000ff00ff00ff00ff00ff00ff00f000f000ffffffff00ff00ffffffffff00ff00ffff00f000ff000000ff00f000ff000000cccccccccccccccccccccc00cccccc00
  | 2, 10 => 0xffff000000000000ffffaafaaafaaafaaafaaafaaafaaafaaafaaaaaaaaaaaffaaffaaaaaaaaaaffaaff33333333303030303333333330303030ccccccccccccccccc8c8c8c8c8c8c8c8fffffffffffffffffafaaaaafafaaaaaff00ff00ff0fff0fff00ff00ff0fff0f00000000000000005500550055005500
  | 2, 11 => 0xffffffffffffffffffffffff00000000fffffffffffffffff0f0f0f0f0f0f0f0ffffffccffffffccffffffccffffffcc00000000000000000000ffff0000ffffffffffffffffaaaaffffffffffffaaaafffcfffcfffcfffcfffcfffcfffcfffc0000ffff000000000000ffff00000000ffffffffffffffffffccffccffccffcc
  | 2, 12 => 0xfffffffffff0fff0fffffffffff0fff0ffffffffffffffffffffffffaaaaaaaa0f000f000f000f000f000f000f000f00fffffafafffffafafffffafafffffafa00000000ffff000000000000ffff000000000000000000000f0f0f0f0f0f0f0ffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffffffffffffffffffaaffaaffaaffaa
  | 2, 13 => 0xfffffcfcfffffcfcfffffcfcfffffcfc0000ff000000ff000000ff000000ff00ffffffffffffccccffffffffffffccccffffffffffffffffff000000ff000000fffffffffffffffffffffffff0f0f0f00000f0f00000f0f00000f0f00000f0f0ffffffffffccffccffffffffffccffcc000000000000000000000000ffffffff
  | 2, 14 => 0xffffffffeeeeeeeeffffffffeeeeeeeefffffff0fffffff0fffffff0fffffff000000000f0f0f0f000000000f0f0f0f0fffffffff0f00000fffffffff0f00000ffffffffffffff00ffffffffffffff00f0f0f0f0f0f00000f0f0f0f0f0f000000f0f00000f0f00000f0f00000f0f000000330033003300330033003300330033
  | 2, 15 => 0xf0f0f0f000000000f0f0f0f00000000ffffffffffffffffffffffffffff000000000000ff00ff0000000000ff00ff00ff00ff00ff00ff00f000f000f000f000fffffffffffffffffffff0f0fffff0f0fff0fff0ff00ff00fff0fff0ff00ff00ff00ff00ff00ff00ff000000ff000000ffffff00ff00ff00ffffff00ff00ff00
  | 3, 0 => 0xfffffffffffffffffafafafafafafafafffffffffffff0f0fffffffffffff0f0fff0ff00fff0ff00fff0ff00fff0ff00ffeeffeeffeeffeeffeeffeeffeeffeefffffffffffffffff000f000f000f000ffffffaaffffffaaffffffaaffffffaafffffffffcfcfcfcfffffffffcfcfcfc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xc81808080128182a180b80140c160a81400a160a808020050a04c041208a81808100100140c040681400a04078081c005020340401002818080c0100140c040580800a06020280400503010040900281808080380140c040181400a040180802005
  | 6, 0, 0 => 0x18080f0108800c00030105a021100180006020b054120030000c2b020540400600010382a0888000c00030100a291400180027030104c020030000c21090444a0060009026020904400c00030101a021180180019030101a021130003821010444000600018081f0104800c0003010041e08875800040e008361200300032060d0102a026
  | 6, 0, 1 => 0x640c041300824c000301064021c00180006108a822200030000c04010886e006000106c350904400c000301006021100180027020081c2800300008021884468006000cc081c010c400c00020706402090018001c010c422170030000c210106c240060001038310881c00c0003054602f0b80180006020541002003000082e0104822006
  | 6, 0, 2 => 0x10842a0904400c00030101a020d801800060d0102a07003000081c150c02200600010382a1d04400c000c89c081501039800060200882280030003802090448000600018083f1804400c0002054040e1f001800040a8c05e3d0030000c041e008240060001876040a80800c000e0840430088018001c1080874110030000c040a8e452006
  | 6, 0, 3 => 0x7042120881c00c00030100a121400180006108a860110030000c21150e8220060007042021104800c00030102a480f001800060211c24110030000c0401118500060009c0c040a81400c00030582a021180180006068084417003000081c0111422006000102a440904400c000203404430880180006020c854120030000c04068880e006
  | 6, 0, 4 => 0xcc081c1504800c000e0a824110b8018001c1080862110030000c04190083c0060001808260901c00c000301098021880180006258102a30003000080d010887a00600018084a0104800c00030540a290b80180021010482234003000661c1080824006000640c041900862c00030102a0224801800040e0a844120030000c2a0904480006
  | 6, 0, 5 => 0x1808560106c00c00138101a0207001800060d010aa020030004e15010382e00600018422a1104800c000315008150100180053020540401003000081c150c422006000180826010a400c0029070420209001800060205404510030000c040a808a00060001038022784800c00020a824111a0018000602034044e003000081c1513422006
  | 6, 0, 6 => 0x18422a1884400c00030100602118018000413008243d0030000c040a9040e0060001842022784800c0003010b812088018000602034045b0030000c211513422006000182a5a0904400c00030cc422a09001800590a80824110030000c0416008740060001808580104800c0029818081502801800040a814523d003000ae040a80852006
  | 6, 0, 7 => 0x10d0023384400c0003010041b3300180006020c862070030000c6502034040060001808153201c00c00030102a2931801800062908454120030000c040a808c40060001834040400800c00030fcc2120880180006020540a600030000c040a808be006000182a022085c00c0003010bc02188018005d10808241100300000060202004005
  | 6, 0, 8 => 0x18082c010c400c00380700412088018000602054606f0031b80c4b0a80824007000180832010e800c0003010602f140018002702154040e0030000c0401048da00600070422a0904400c00030540a120b80180006020540a6c0030000c0435808240060001808080104800c00108a824111e80180006350a824110030000c15011a42e006
  | 6, 0, 9 => 0x18080d011e400c00030102a053c0018001c010e822170030000c041e0085200600018ee020904400c00030102a761180180c040a808ea11003800081c1d0440e0060001842740904400c0037050aa0209045800040e008e6110030000815028487a0060001038720904400c000200c0443088018000419008623d0030000871010e022006
  | 6, 0, 10 => 0x180815028e000c0003010f87b08801800040a8c0f43d003000081c090444a00600010043a088d000c0002070580209001800060d010042800300066040e00874006
  | 7, 0, 0 => 0x10380209045060070001866042a8a824007000180815410440e0070001808220901c50007000100430088a07a0070001808150104502007000180815011042400700019000209044fe00700018aa2a090442e00700018fc040a8084000700018aa21010c422007000182a023c8482e007000182a02070482e00700018081c010e822007000180815010c0fa0070001808150108cc0007
  | 7, 0, 1 => 0x180815010a50a0070001808550113c24007000182a21090440e0070001808150123116007000102a8a010487a007000100466088a07a007000180802092250600700018fc040104850007000180815092200e007000180815010490e0070001808551513422007000180886090440e007000182a02092142e0070001808024204850007000180815011e4520070001808150103852007
  | 7, 0, 2 => 0x1866044300824007000180802110a4500070017408550104822007000182a02092202e007000182a111001c2e007000180855150c422007000190c02090442e007000000c040a81424006000102a02092447a007002400868010c022007000180815010451e007000180815010491c00700018a4551080824007000180815010491a007000180422090a02e007000182c15010a422007
  | 7, 0, 3 => 0x180886010c422007000102a02091e87a0070001808290881c50007000180815092600e0070001866040901c50007000102a02089e07a0070001808150125c220070001808320125824007000180815012545200700018085501250220070001808150124c52007000640c9202054041270001808522a80824007000182411038a02e007000180886010a4220070001866040a8800e007
  | 7, 0, 4 => 0x1808124581c50007001544202090447a0070001808310881c5000700018d4550104822007000182a02092602e007000186602090a02e007000182a2a090442e007000180815180453a00700010e215010a422007000180815012711600700018089b0904534007000640c040a80836127000180815458800e007000180815010c51000700018088601049160070001808554c8440e007
  | 7, 0, 5 => 0x640c040a809081270024008680111422007000180815010a530007000186604010a450007000182a02458802e007000102a021c0447a0070001948a3090440e0070001808550128822007000114215010487a007000640c040a88824077000640815010c0223d7000180802092803a0070001866040a8a82400700018089f0104822007000193c042a8c022007000180429088a02e007
  | 7, 0, 6 => 0x2a066040a8d424007000640c15010882417700018083201048500070001952040a80824007000180412458a02e007001b848550104822007000180431088a02e007000180802180443a007002a02a35090442e007000194e040a8480e0070009c0815010887a0070001808025319850007000180815118480e007000640c7e0205404127000180802090454a0070001808151900840007
  | 7, 0, 7 => 0x180802090443a8370001808ac01048220070001948a3010a422007000194e15010482e007000182a02118482e00700010aa02092607a007000184202090450600700010aa2a090447a007000640c0455a5824117000180802330443a007000180815012a83c007002a008151a8a422007000102a023c8487a007000180815010c530007000186604010c4500070001808260108824007
  | 7, 0, 8 => 0x1808150108162007000100422090a07a0070001808b00104822007000640c33020542407700018080218a2c500070001808af01048220070001808554500824007002a008151a84916007370180815011b02200800018087c0104440007000180815092b80e007000640c15090440e177000180815068084400700018ca041300824007000102a02092147a00700018087c012b422007
  | 7, 0, 9 => 0x180802090a1620070001808b50108824007000544202090447a007000180815012d024007000180815091f40e007000194e040a808620070001808150104566007000102a024e0447a00700018082a0904506007000102a02092207a007001b848860104822007000102a111001c7a007000110c02090447a00700154382101048220070001964040a808240070001948a30104916007
  | 7, 0, 10 => 0x2a008af1a848220070001866040a8093200700018085501049120070005404111005c7a0070001974040a80824007000180815010497200700240086801088240070001808150128040007000182a024c8442e0070001808025c04506007000180802090456e007000102411038a07a007000640c040a8c422077000180815012d8220070001866041300824007000640c330a80824177
  | 7, 0, 11 => 0x2400868090440e0070001808150130116007370193c330a808240080000824111405c7a007000640c15010c422177000197e330a80824007000197c042a848220070014c08150110c2200700010aa1c1504822007000cc0815010807a007000182a020905d7a0070001978150118022007000182a02091f42e00700018fc040a808600070001808150108cf60070001808150104576007
  | 7, 0, 12 => 0x370180815011ec22008000180815010c4fa007000182a300881c2e007000102a02458807a0070001808a12a808240070001808150126516007000100429088a07a007000197c046184822007000cc0802090a07a00700018081501308220070001808021d04450007000640c3302054043170001808150f0440e007000102a2a090447a00700018081508b040e007000640c040a8c804127
  | 7, 0, 13 => 0x54382101048220070001866040a80982007000182a02090bc2e0070024066043400824007000100412458a07a0070001808152600824007000100431088a07a0070001866040a8c00e007000193c15308a4220070009c0c042a808440070001808021884588007000182a020f0442e00700018081c010c422007000182a0208b042e00700240d002090442e00700000081c010e822006
  | 7, 0, 14 => 0x29c0815010487a007002a00c040a9e424007000102a02118487a0070001808c901048220070001808026404450007000180815010498e007000640c043e00824117000180855011e4240070001808550103824007002914602090447a007000180815010492200700064081501088243d7002400868010a4220070001866040a8083c007000180802090458c0070001808150131422007
  | 7, 0, 15 => 0x180815013385200700018081501049120070001808150122d82007000182a0208b342e007000640815090440e3d70024008680104916007002400868010c4220070001808151822c0e0070001808150104998007000180855010490a007000640c040a80824b17000180802110483a0070001996040a8085200700018080209045940070009c0c040a808b6007000193c153084916007
  | 7, 1, 0 => 0x18081519008600070001808d41504822007000642a02090442e3d7000182a021822c2e007000180855088800e0070001808150134c22007000640c040a80824a0700018081501348220070001808120881c3a00700018080222844500070001808150129824007000102a1c15048220070001866040a8099a007000180815013445200700019a0150104916007000180815010499e007
  | 7, 1, 1 => 0x18aa02088802e00700018085501048221d7000180412088742e0070001808150122d9a007000102a024c8447a0070001808020916c5000700019b2040a8082400700019b00209045060070006466040a808243d70001808d709045060070001808024b8443a007000180815130082400700018081501358220070001808150135422007000102a02600447a0070001808550127022007
  | 7, 1, 2 => 0x1808150119c2200700018081509045ba0070001808150108cf00070001808124281c500070001808026e04450007000640815010c4223d70001866042a80840007000102a026d8447a00700010e2550104822007000180803010a422007000640c040a808cc117000102a02091f47a007000186604010483a0070001808da010482200700018aa2115048220070001924040a8480e007
  | 7, 1, 3 => 0x180855012e022007000180815010c162007000193c040a9b022007002782a61090447a00700018081501049c20070001808130104822007000180802188443a007000640c040a8099011700018081501045c00070009c0c6502054040070001808df01048220070001808c30104822007000180855010493000700018087c010c0220070001808553a048220070001808150137822007
  | 7, 1, 4 => 0x1808150108c7000700018aa0209045ce007000102a02090bc7a00700018fc040a8480e007002a008551a848220070039808020904450007000102a020f0447a0070001808150139424007000180815720440e007000102a0208b047a007000182a020d8482e007000102a300881c7a00700018e05501048220070001924040a8085200700018081501049c60070001808150138916007
  | 7, 1, 5 => 0x180802360445000700010380215048220070001808150119940007000cc0815010c07a00700018ca040104850007000180802093a450007000182a220901c2e0070005404300885c7a007000180815010c14000700018087c013202200700018083f0104822007000640c040a8088a1170001808150101452007000180886010482200700018085509045d00070001808150106c52007
  | 7, 1, 6 => 0x18085501045e0007000180815013bcd8007000180815093b80e0070001808152f00824007000195696090442e00700019da0401044500070001808024b84450007000180886013b02200700018fc040a808520070001808eb010c4220070001808150121052007000182a211504822007000180815013a822007000640c040a808245b7000102a0208b347a007000180815110a40e007
  | 7, 1, 7 => 0x1038a3010482200700019e4210104822007370180815011e424008000193c040a9ec2200700018085539048220070001808560a8084400700018fc040a808620070001808ab4b0a422007000640c040a8490a0770001808550130022007000180868010e022007000640c040a809b811700018660455a5824007000180815013c424007000182a02110a42e007000102a021822c7a007
  | 7, 1, 8 => 0x193c045784822007000182a0209045ce0070001866040a8a40e007000180815013d4220070001808ab4b0491600700019e8a30104822007000182a290881c2e00700010aa02088807a007000000c040a8c05e0060001808142a8082411700018081501045e6007000180815012e0220070001866150901c2e007000100412088747a0070001808550126422007000180855011cc22007
  | 7, 1, 9 => 0x1808860130022007000186615010a42e00700018081501004520070001866040a8c40e0070001808556b848220070001808027c04450007000182a61090453a00700000081c010c422006000180815190480e007000182a124581c2e007000182a310881c2e00700018081501049ee00700018081501045ec007002a008684b04822007000640c04010444028700018081509045d0007
  | 7, 1, 10 => 0x11fe150104916007000102a020d8487a007000180815013f840007000180855180440e00700018081501045fa00700019f80209044500070001808020888106007003ec086801048220070001808af0104440007000640c6502054041270001808551d0440e00700019f40406808220070001808f90a80824007000193c5530848220070001808023d8445000700019b0550104822007
  | 7, 1, 11 => 0x180815094080e00700018081501344700070001808150104a020070001808990881c5000700018aa021d0442e00700018081518a2c0e007000180802093f850007004000802090450600700018d021010482200700018081501045e0007000640ced02054041170001808150284916007000180802118a45000700018087c010882400700018085501045820070001808024a04450007
  | 7, 1, 12 => 0x1808551600824007000193c0418044500070001866042a8086000700018660482008240070001808020933c3a007000640c0406808241170001838210104822007000102a02420487a00700018087c090440e0070001866042a8087400700010aa1c01044400070001a06040a80824007000184202150482200700018aa02180442e007000102a220901c7a0070001808151900852007
  | 7, 1, 13 => 0x1808020904614007000180868150482200700018f802090442e007000180855090444a007000180909010c422007000180815118145200700018081501420240070005404220905c7a00700018080250080500070001a0ea3010482200700018081519008620070001808150901d62007030102a028304822008000182a0218a2c2e007000180855010459a0070001a0a15010a422007
  | 7, 1, 14 => 0x1808156b84822007000180815868440e0070005424110385c7a007001b80868010c42200700018081c150482200700018080209430500070001038024b0482200700018087c010a422007000180815092800e0070014c0c040a808440070001866043e00824007000102a02110a47a007000102a024c0807a007001b8480209044500070001a16040a80824007000115696090447a007
  | 7, 1, 15 => 0x3701946024b04822008000182a02092802e00700018087c010491600700018087c010c4220070001808550138822007000102a290881c7a0070001808020944450007000180815010a562007000cc08150901c7a007000180815010462000700019b015010482200700018082d010482200700018081501088cc0070001004124c0a07a0070001808150104a1e00700010aa02090461c007
  | 7, 2, 0 => 0x102a124581c7a0070001808a315048220070001808026284450007000102a310881c7a007000180815010a540007000cc2a020905c7a0070001808af0144c22007000640c045780824117000180815010c5620070001996040a80824007000180815330440e007000180912010482200700018088a010485000700018080f0104822007000640c040a809281170001896040a80824007
  | 7, 2, 1 => 0x180802089e0500070001866040a808cc0070005404124585c7a0070005404310885c7a0070001808550106c240070001038020904450007000640c9e0205460117000180815010c540007000182a02330442e0070001808150134424007000cc0815010a47a007000102a1c0104440007000102a350904628007000640c040aa64220770001924042a808240070005404290885c7a007
  | 7, 2, 2 => 0x1808158b1ec22007000640c040104940287000180855110480e00700010aa02180447a0070009c0c040a808f2007000180815010462a00700064dc240a8082411700018aa21010444000700010aa021d0447a00700018080253048500070001038210104822007000197c040904450007000000c1a0205404006000cc0815010c47a0070001808020933c50007000102a32010487a007
  | 7, 2, 3 => 0x640c04010c022287000102a0218a2c7a00700064081501049303d7000102a02094647a007000000c040680844006000180803010482200700018fc042a808240070001808150119916007000193c043e0c022007000102a02090461c0070001808550121024007001b8d0a30104822007000180815010a630007000193c040a9e4240070001808020945c5000737010d0024b04822008
  | 7, 2, 4 => 0x400085501048220070001842024b048220070001808021d04506007000640c040aa28041270001808551504440007000640c04011982228700018081501321160070009c0c04010885000700010f802090447a007000180802090446e0070001808153b0a42200700018aa02110482e00700018080209046340070001808021c04450007000640c0434008621170001808a10104850007
  | 7, 2, 5 => 0x1808028f844500070001866042a8480e0070001808158f0a422007000180868010782200700474081c0104822007000182a020916c2e00700018aa120881c2e0070001808023c848500070001808020704850007000180815014702200700018091b010e022007370180815010485e008000180815010c1fc007000102a02092c47a00700018080218045060070001808af010c022007
  | 7, 2, 6 => 0x102a02094887a007000186655010482e007000102a021d0447a0070001808150921c0e0070001808360104822007000182a124281c2e0070001946020904642007000180815012204000700010aa1c010c0220070001808860104440007000102a02092807a00700010aa1c010e8220070001a40040a80824007000180815010a4b600700018081501115160070001808020921450007
  | 7, 2, 7 => 0x1808023328050007000102a02182607a0070001808159204916007000102a02330447a00700018420209044500070001834040a80824007001b82815010482200700010845501048220070001808024e0445000700018081514a140e007000180802182805000700018080209220500070001809230a808240070001808111001c50007000640cbe0205424117000180855188440e007
  | 7, 2, 8 => 0x102a02640447a007000644e0602054042270001808150126040007000186604010805000700018092601048220070001866042a808620070000038210104822006000180815014942200700018085519008240070001808150137116007000180411100a02e007000180815360440e007000640c04508540412700018aa02188442e007000180815010887c00700018ca040a8480e007
  | 7, 2, 9 => 0x3701a5015010c022008000180927010482200700018ca040a808520070001866040a808d800700018080d090440e007000640c040a808f2127000000c040a81452006000640c040a8081c127000180802092605000700018082a09044500070009c0c040a808460070001808680138822007000182a02360442e0070001a0a55010482200700019da040a8440e0070040008150104822007
  | 7, 2, 10 => 0x2a00c043e0482200700018080296044500070001808960904656007002a0083509044500070001a54040a80822007000102a02094a47a007000102a1c010c0220070001808af013702200700000081c1504822006000640c040a80824857000102a02228447a007000180821150482200700010aa02110487a007000102a1c010e8220070001808024588050007000193ca34b04822007
  | 7, 2, 11 => 0x194e0401048500070001808021184850007000640c040a8093811700018080d010a4220070001808680106c24007000640c040a84440077000640c0443008241170001808150104a5a007000102a020916c7a007000186604068082400700010aa120881c7a007000000c0413008240060001808550104962007000640c040108824287000194e040a80840007000181a02090442e007
  | 7, 2, 12 => 0x180815118a40e007000cc0855010487a0070001a5c02090445000700018080d0104916007000102a124281c7a007000640c150104440177000102a026e0447a0070015404120885c7a0070001808550104940007000640c04090440e28700018080211049060070001808af010882400700018aa21010c02200700018081501298cc00700019da040a8091600700018aa21010e822007
  | 7, 2, 13 => 0x1866040a808f6007000640c040a80824987000640c3302008242870001809300904450007000180855150e82200700018081511814240070001808150104a5e00700010aa1c01088240070001808026004450007000180815093f80e007000182a023d8442e007000640c0209044501770001808120881d0600700018aa0209044800070001808af090440e007000640c330205404207
  | 7, 2, 14 => 0x180802091f450007000180815028a424007000182a02093f82e00700018087c0104822007000100411100a07a00700018041208a0c2e007000195e02090442e007000180815010466400700010aa02188447a007000004e040a8081c006000182a02118a42e0070001808024c84450007000180815014c422007000180815011f440007000180855150c0220070001808550119822007
  | 7, 2, 15 => 0x102a02360447a007001b84815090440e007001940815010487a0070001866040aa640e007000640c04010c42228700018093309044500070001808af010a4220070001a160401048500070006550040a8d4241170001808550132022007000180815092e40e00700018660401049060070001808026d84450007000186604578082400700010aa1c090440e007000182a990881c2e007
  | 7, 3, 0 => 0x1808021884506007000180815012d0520070001808af010c422007000193c610904450007000000c2115048220060001808021119850007001543802090442e0070001809360104822007004d40802090445000700240086801044400070001808150125116007000180815010c1100070001808020904668007000180886010c0220070001808125001c50007000640ca45180824117
  | 7, 3, 1 => 0x180412500a02e0070001808020f0445000700018080208b045000700018081501434220070001808029d04450007000180815014e4220070001808154ca2c0e007000180868188440e0070001808150104a700070001808300881c500070001808550111422007000cc08550e008240070001809374b04822007000180815010c5fc007000102a124c01c7a0070001808af0104916007
  | 7, 3, 2 => 0x18d002188442e00700010d002090467a00700010aa1c010c422007000180815014f024007000180430088a02e00700018085501048b600700018080214a80500070005404124c05c7a007000193c040a8c116007001b84815010a4220070001808558f048220070001808660881c50007000101a02090447a007000180802090bc5000700010aa02090446800700018093b0104822007
  | 7, 3, 3 => 0x18080208b3450007000180466088a02e0070001866043400862007000102a0214a607a007000180815010c13000700018081501088f0007000186604010c0500070001808681900824007000180815015082400700018081501198220070001808150104a82007000640c040a809801170001809400104822007004fc08680104822007000193c159f04822007000102a1c0108824007
  | 7, 3, 4 => 0x186604a280824007000180815089e00e0070001809440a80824007000102a0218a607a00700018081545008520070001809434b048220070001808150104a30007000102a1c090440e007000180855092140e007000186604011985000700064081501044403d7000180855013702200700018080218a8050007000640c040a80932117000000c040a80882006001b848150104916007
  | 7, 3, 5 => 0x180802a684450007002a00815a604822007000193d280a8c022007000180815010887000700018094b0104822007005280802090458800700018094901048220070001808550152022007000102a023d8447a007000180868010c516007000180802088803a00700064080209044503d7000180815010468e0070001808021822c500070001a8c040a8082400700018aa210108824007
  | 7, 3, 6 => 0x10041208a0c7a007000115e02090447a0070014c0c040a8084600700018aa21090440e007000640c9e0a98424117000cc08150e0082400700018094f01048220070001808156b0440e0070009c0c040a80836007000194e040a80860007000182a02089e02e0070001808150153822007000102a02118a47a0070001808023322c50007000102a024a0447a007000543802090442e007
  | 7, 3, 7 => 0x18ca042a80824007000197c040a8a4220070009c0c040a8880e00700018085515088240070001808150154d16007000640c040a80822c17000180815a90082400700018095101048220070001808151c0440e0070006520043400824117000102a990881c7a0070001808a10a8480e0070001866040a808f0007000640c040a8c0220770001808150104a520070001808150104aa0007
  | 7, 3, 8 => 0x180868010e822007000180958010e022007000902a0209046ae007000640c33020540430700019da042a80822007000000c0419008620060001866551080824007000182a021c0442e007000193c7c3084822007000640c15010c02217700018080209558500070001808150104aaa0070001924040104850007000102a1c010c42200700018081501046a8007002780815180447a007
  | 7, 3, 9 => 0x9c0c0406808440070001808860108824007000100412500a07a007000640c040a80822cd70001808020d848500070001808a10a80852007000197c040a84916007002a00868010c4220070009c0c15010882e0070001866040a80870007
  | 8, 0, 0 => 0x56c0c330205404120040000c040a80852113c002000060215404610904401000000180815011b02200700018095a0a80824110040000006328102a0209001c00060a80824110bd6401000020540412088a07a008372a00c040a8082411004800000602008222014001c000003010aa021884400e000327808150104916008000193c040a808621100400120040a80824111e80200006020082411038a0010000001866042a80824007
  | 8, 0, 1 => 0x194f280205404120040000c9e0aa8c0412088020000602055360209044010001381808020904450008000180815010a470110040000c04120082411140020000652010aa0209044010000c81808150104822078000180815010482314004000000602034041208801c0006ae8102a0209044010000327a501501048220080024008153400824110040000c040a8082411ae00200000033b408150104400e000246c2a02090447a008
  | 8, 0, 2 => 0x1808550a8082220004000000602054042314801c006e030102a120881c01000032900815012702200800018081501048221d004001200602154041208802000fb030102a020904401000000180815011ec22007000003206020082411143800dc06020540422090020000602054041208cac01000000640c040a8082220700000085501048223d0038015006020552c12088020009e020540412088f40100003010aa024b04822008
  | 8, 0, 3 => 0x180855108082411004000dc06198102a0209002000190301048150104823000000193c040a8c02200700018081501048223e0040000c040a8085243088020006e0305404120885c0100003010aa0209044500080057c0c040a8086011004000000602055321103801c0000030102a02093f800e6e030102b5e010482200900019e8040a80824110040004e067d0102a02088020000003010041208a0c00e000001808af0104822007
  | 8, 0, 4 => 0x182b61010482217004000dc0602054041245802000060215404350904401000370180815010c422008000000c040104940280038000cfa020082411140020000602055d6020904401000001b8481501048220070001808158b00852110040003227030102a0209046000060246caa02090440100003010d0a30104822008000180815af009b611004000dc0602054042908802000000215438020904400e0003012c0150104916008
  | 8, 0, 5 => 0x2a00c9e0205424110040023a060215404120880200006b20cc081501048010000001808154500824007000000c04011982228003800081501048223db1802000064f010aa020904401000030126e1501048220080001978040a80852110040000c040a80824114e8020000602056c2021484401000030102a0209046c40080001866040ad8404120040000006021a0043108801c0000030100430088a000e00000102a02092607a007
  | 8, 0, 6 => 0xcbe02054241100380150060200824111400200000030102a02089e000e000301028150104822008005a40c040a808241100400000040a870041208801c00a8030102a020888001000030102a0209046d00080059c0c040a8082411004000dc069405404120880200166030102a020922c01000030102a02118a424008000180815b0808248b0040000c04558552c12088020000602054041208d94010000341c08150104822008
  | 8, 0, 7 => 0x182a02090442f6a004000000602054043808801c00000301142150104800e00000640c040a808601170001809580a80852110040000c040104822281e80200006021a00496090440100000018aa210104822007001b8081501048223d0040000c040104822280b8020006e0305546020904401000030102a02088807a00800018081501048235700400032067d0102a02090460dc0602054049609044012000301286150104822008
  | 8, 0, 8 => 0x1b808153400824110040000c040adb00412088020000602054d002088800100003010aa15010c022008000000c042a8a82411003802be06020542411038020000602008cc12088a00100002056c202090447a0080001808550a8087411004000000602054047909001c0000030102a020704800e00030102b090104822008005ac0c040a80824110040023a0602054041208802000001381808150108800e00af81808150108824008
  | 8, 0, 9 => 0x1808150104822780040000c040104822286200200000030102a020922000e00000180815088800e007000000c0443008241100380032a8030102a02090460015f030cc081501048010000305404120881c2e0080001808153e0082411004000000602008441214001c0006940102a02088800100003010d00209044500080057c0c150104822170040000c9e02056bc1208802000060228c04960904401000000180815010490a007
  | 8, 0, 10 => 0x197e040a80824110040000006198102a0210001c00060205404124581c0100003012bc020904450008000000c150104440170038000c04558540411100020015f030102a0218844010000c818081501048223d8005b40c040a8082411004000000602048220714001c00000305442020904400e00030102b5e0104440008000640c040a80824110bc0000c040a80852110380200006940100412088a001000030cc0815010480e008
  | 8, 0, 11 => 0xc040a80916200038000d6f02054041208802000060a80824110bdb8010000001808021484450007000000c040a8082498003800000619810041214001c0000030102a2a0904400e0037018085501048220080001808150104823210040000c6502054042209002000060228c0412088a001000030102a02090e022008000000c020904450170039b80c9e0205404120880240006022ac0412088a0010000320008150104822008
  | 8, 0, 12 => 0x9c0c150104822170040000006538102a0209001c0000030102a021184800e0003010ab610104822008002a2be040a808241100400000065228c041208801c00000c81808150108824e00540180815010c022008000000c04010491628003800320602054d0020904600000030100431088a000e00138180815090440e0080000150040a8d424110038000c044d8082411140020000602054041208dc001000030104815090440e008
  | 8, 0, 13 => 0x1948040a808222000400008150104822071e80200006021542a0211048010000327808154b048220080057c081501048223d0040000c0401048221d1400200027030102a021484401000030102a02180447a0080009c0c040680824110040000c040118424111400200027030cc08150104801000000640c040a848220770001808240a8085211004000dc060221804120880200006328cc08150104801000030102a120881ee2008
  | 8, 0, 14 => 0x18aa150104822170040000c04010a424111400200006020092c12088a00100000018081501048fa00700000081501044403d003800000602054049908801c0006020562c0209044010000329008020904450008000180815014f824110040000019030cc081501049c0006021542a120881c010001381808150104916008000640c040aa8c041208c00000190305404120885dc001903011561501048230000301048150104916008
  | 8, 0, 15 => 0xc040a80822c10038003206020540461090460000048010d0020904400e00000180815180440e007002400c0401048222800400000064f054c21208801c0006940102a02180440106e030102a02b9048220090001978040a8082411004001200602054041110002000067d0102a120881c01000030cc08550a808240080001809582a808241100400000040104822281e801c00000c8180815010c422e00030102a68010c022008
  | 8, 1, 0 => 0x2a00c040a8084412004000dc060205404c0088020001903290081501048230000001866040a808600070009c081501048223d0040027e0602054041208802000000305404300885c00e00030115615010c02200800018081501048233d0040000cfa0205404290880200000030102a02090bc00e00030102b5e010c0220080001808150104440280040000c042a85404310880200000030102a020f04400e005401808150137022008
  | 8, 1, 1 => 0x1808021a8482228004002e8060205404120880200006020540422090f401000030102a0d0104822008002a00c040a84822070040000019020540412088f5c0006025602a020904401000000180815010c1160070001808550104822070040003206020540496090460000602154041208a0c01000b98180815010482200800018091b010482228004002940602054041208802000067d0102a020922c01000000180815010459a007
  | 8, 1, 2 => 0x180815010a422170040000c150104822171e802000000324808150104800e00540180815010a4220080001aec040a80824110040015006198102a0209002000042a8540412088f4010000327808020904450008000180815090440e3d0040003290030102a0209046000a80305404120885c010000001808550104440007000000c0401048221d003800081501048223dba802000060205424110385c010000327808150104440008
  | 8, 1, 3 => 0x1808242a80824110040000c040a9a024110380200006940102a0211048010000c818091b0a808241180001808150104916170040000c040a80824114180200006020555e0209044010007d0102a02090447a008000000c040a80836120038000c040a80852111e802000a8030102a020922c01000032900815010c022008002a00c040a80862110040000c330205404121e8020000602054d00211048010000c81808150104822288
  | 8, 1, 4 => 0x182a680104822170040000c040ade4041208802000042a85438020904401000035e0081501048220080001a50040a8482207004002ee060205404220900200000031f808150104800e00030102b5e01088240080009c0c042a808241100400032060205404350904600000030102a024204800e00030102a020922c7a008000000c040a888240700380000040a80860111e801c0006020540431088f401000298180815010a422008
  | 8, 1, 5 => 0x1900040104822280040000d280a80824110b80200000030102a02110a400e00035ec081501048220080001808150104940280040000c040ad782411038020000602054d00214844010000c8193c040a80824118000000c0455a5824110038000c04bd0540412088020000602350aa020904401000030cc08153400824008002400c040a808601100400000060a80844120b801c0006022ac2a0211048010005401808af0104822008
  | 8, 1, 6 => 0x193c043e008241100400150040a80824111e80200000030102a290881c00e0003056bc02090442e008000000c330205424070038000c040a9a004124580200006020082411141fc01000030102a68010c422008000180815010a4c0110040000c040a8086011140020000602054041208db801000030ce50040a808240080001808155184822070040000c040a80af81208802000000305424110385c00e00030115615090440e008
  | 8, 1, 7 => 0x180815af00862110040012006020540445088020017e030102a020904401000030102aa3010a422008000000c15010a42217003800000602054248b03801c0006022ac2a021484401000020540412088f6fa008000000c040a8c4220700380000061985404120b801c000619811561501048010000205404120885c7a0080001a50040a80862110040000cab0a80824110b80200006198102b5e0104801000030102a023304450008
  | 8, 1, 8 => 0xc042a808741100380150040a9a0041208802000064f0102a0218044010003701808150104440008000000c330205404310038000c046a05404120880200000030102a320104800e00030102aa3010491600800019f4042a808241100400000060a808248b0b801c000602054054c09044010000301156150104916008000000c15010c422170038000c04558540431088020000602054241103dfc010000001866040a80852007
  | 8, 1, 9 => 0xc040a80824b10038000c040a8a424110380200128020540412088f401000c001808150104822008000193c040a80990110040000006021f0041208801c00060205404611484401000000102a02110487a0070001948040a8482207004000000602054043145801c0006022ac2a024a04401000031542a210104822008001b80c04010482228004000000602154043008801c0006520102a021104801000030102a021188824008
  | 8, 1, 10 => 0x180815016082411004001500602154041208802000060a80852120885c01000030540496090442e0080001948040a80852110040000d81198102a0209002000040ad780412088f4010000329c66040a808240080001948330205404120040000c040a808c2124580200090030102a02110480100003012c2020904450008000000815090440e3d0038000c042a854541208802000065205404120885c01000030100412088a134008
  | 8, 1, 11 => 0x1808150108c248b0040000ca4020540431088020000679010aa020904401000000cc0815010487a0070001808550104822170040000c040a8092c290880200006020540422090a001000030cc0815010a424008000102aa301048223d0040000c330205404960900200090030102a120881c0100003010ac150104822008000002a02090442e3d00380008ab0a80824111e80200000030102a020928000e000301306150108824008
  | 8, 1, 12 => 0x2400c040a808521100400000040a808248b1e801c0000020540431088f400e004801866040a80824008000197c040a80824110040000c040a8092c124580200000030102a023304400e00030102a120881c5000800064dc0602054041208c00120060a80824110b8020000602054241103d940100003010aa02090447a008000000815010a4223d0038000ca70205404124580200006520102a020922c01000030102a860104822008
  | 8, 1, 13 => 0x6140c040a8082411004000000602154042209001c00068d85404120885c0100003010aa680104822008000193c040a808441200400008150118424111e80200019030102b610104823000030102a0214844500080001809840a808241100400120060205404124580200006198102a02090a001000480180815010c422008000180815010a4f6110040000c048d854241103802000060a80824111405c01000a501808020904450008
  | 8, 1, 14 => 0x180815010d4521100400000060205404122d801c000003010aa120881c00e00030cc0815010d42400800290081501048223d0040000c040a8082411be802000065205546020904401000032780815090440e00800019e4040a80824110040000c15010d424110b802000060246c2a02148440100003010aa1c01048220080001808150104916280040000c040a80862111400200006198123615010480100003010aa021504822008
  | 8, 1, 15 => 0xc040a8490a070038000c042aa8c0412088020015f030100412088a0010000327866040a80824008000000c550104822170038000c045595404120880200006020570c020922c010002981808150104822008002a00c040ad7824110040000815010a424111e802000064f05404120885c01000020540496090447a008001babe040a80824110040000c048d8540412458020006e030102a021804401000af81808150104440008
  | 8, 2, 0 => 0xc040a808cc1208802000064f0102a021484401000030102a021a84916008
  | 9, 0, 0 => 0x30102a021484822008030102a024b048220080329008150104822008030102a0230848220080001808150104916007000180815010c422007000180815010a4220070001866040a80824007030102aa30104822008000182a02090442e0070301156150104822008030102b5e0104822008000180815090440e007034a0081501048220080001808150108824007030102a680104822008
  | 9, 0, 1 => 0x640c040a808241171381808150104822008030104815010482200800018080209044500070001808150104440007030102a02090440e008af81808150104822008030102b610104822008370180815010482200800018085501048220070327808150104822008030102a021a848220080301236150104822008030102a0209044500084801808150104822008000102a02090447a007
  | 9, 0, 2 => 0x30102a02090447a008030102a02090442e0085401808150104822008000180815010c022007033e80815010482200803010aa150104822008
  | 10, 0, 0 => 0x1808150104822007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 49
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
  | 0, 0 => 0xffffff00ff0ffe03c0ffc0f0000000007fffffffffe0000000000000003f0000007e0e000f83fdc000001fffe0000007fffffe000fff0000000fffe0000fc000fc00000007f807800fe1f801f87ffc000003f3f03fe7ee0000000001fffffe00000000000000000000
  | 0, 1 => 0xfc0fc00000fffe0000fc000fc00000007e7e07fcfdc0000000003f000000003fff80003f0003f0000000000001c70000000001f80fff00000000ff80000fc000fc07e07e0000007fc00007e0007e000fffffffffc01ffffc0fffc0fff8000000001ff00001f8001f80
  | 0, 2 => 0xffffff0000ffffffc000000fff8000007fff800000007e1e60003ffc0000003fff800ffff003fe1fffffffffe00000000000000000000000000fffe003fffc000007e07e0787807e0f1807e1e67e338e38e3333038e66ae38ccab8d5fffffe00001ff00001f8001f80
  | 0, 3 => 0xff8ff800000ff8003fffc00ff07fffff800007e000007e0007e03fffffffffc0007ff0000ffc01e0000000001fffc000000000000ff800000000ff80038ff000ff07e07e07fff87fcfdc07e1e67e30000003fffffffffffffffffffe000001e0000003f00000781fee
  | 0, 4 => 0xfc0fc0ffffffffffc0fc3ccfc67fc000000007fc001fffe007f83fffffffffc3fffff03ffffc01e000001fffe0000000000000000fffffffcfc0ff9fbb8ff3eeff77fc7fc7e7e07fcfddc7f9f77fb80000000000000000ffff00000007e07e1e1fe07c39fe07866073
  | 0, 5 => 0xcc000001983800320e350007ff80007fff0000001ff803ffffffc0003fff80003f0003f01c71c7000001c70007fff801c60000000ffff0e39fa80003c0fc600000000007800001f800007fc3ffffffc3c03f078c03f0f33f18001ffffffe0003ff80007fe00f
  | 0, 6 => 0x3ffffffff0001ffff03fff03f80000000007fff001f800007fc0000003fc03c007f00000000001fffffffffe0003ffffffffffffe38e38ffff0e399abffffffe3571c0000000071c001fffe007183f0000000003f000003f0003f00000001e0000003c00000781f8c
  | 0, 7 => 0xf000003fffc00ff801f81f80000000001f81e1981cffffffc0000000000ffffffffffffe00000001ff0007fff801fe0ffffffffff0ff9fb80fc3ccfc67e07e0000007e000007e0007e00000003fc000007e0fc00fc3fddffe00000001f800001f8001f80
  | 0, 8 => 0xfff00fff00003ff0000fff87e07e07fff87fcffe07e1e67e33f00003c3c03f078c03f0003f01fffffffe01e003f801ff81e000000000f0f00fc1e300000000000000007f807ffffe00000000003f03f03f3f03fe7ee03f0f33f19ffffffffffffffff80007fffff
  | 0, 9 => 0xff8ff800000ff80038ff000ff07e0000000007fc00007e0007e0000000000000000000000003f01ffe00000001c70007fff801c60000000ffff0001983ffffffe35000000000007fc001fffe000003f0000333303fe66a03f0003f0000000198000003307000641fea
  | 0, 10 => 0xffff0ff9fb80000000007e07e078787ffff1807e1e67e33fffffc0003fff800ffff003fe1f80001fffe1ff33501f8001f80ffffffffffffffffc0fc3ccfc671c71c6666071ccd5ffff9571abf0000000003fe00003f0003f0007e07e0607e00c08fe07866073
  | 0, 11 => 0xfccc0e39fa80003c0fc67fffff8000071c001fffe007180000003fffffff80000000000000000000001e000007e00001ff00070070303f006044700c11008ffffffff8007ff01ff801f80003fffffffffc0000000000003ffffffffe00001ff0007fff801fe0
  | 0, 12 => 0xfff000f0f00fc1e300fc000fc07e07ffffff87e0ffe07e1fffe3ffe3fe3fffc3fe7eeffffffffddf81f81f9fe1ffff781f8799f8cffffff03fffffe07c7ffc1f00881f81f80007803023f81e1981cc000003fc00000000fc00fc0000000001e1e000000001f8798000
  | 0, 13 => 0xcccc00019838e332ae350000007ffffffffffffffff800001ffffffffc01fff0000ffc03fffffffe0000003c00000781f8c00000000000000003fffc00ff00000007f800000001fffff80003ffffffc3c03fe7ee03f0f33fdc0000000001fffc000000000000
  | 0, 14 => 0xfff00000001ffffffc000078000007f807800fe00001e07e30000003c0000007800000f00000000001fe01e000007e007e1ff0fc0fc0f0f00fc1e300fc000fc00000007f807800fe1f800007fc0000003c3c3ffff8c0000000000000001fffe0000007fff800000
  | 0, 15 => 0xffff00000000003ff0000000007fff871ccd40000000003ffc000000038e000e38c0038c00000000001e000007fff801ff0000000f0000001e000003c0fc600000066000000cc1f801f87ffc000003f0000007e0e000f83fdc0000001e1fe07c39fe07866073
  | 1, 0 => 0xfffe38cccc0fff9ab8fff2ae3500000000007fff001fffe000003ffffff33fc3ffe6fe3ffcbf8d4000001fe000003307e007e1c6a000000ffff0001ffc0003ff007fe07e0787f87fff1e07e1e67e300000000003c0f800fc0f0000e0001ffffffe0003ffffffffe00f
  | 1, 1 => 0xf0ff03e1cff03c33000003800000078030003806000043ffffff333038e66ae3ffcbf8d5f81f8181801f830401f8611f88ffffffcccc0e399ab8e332ae3571c71c7fe6071ccd5ff19fd71ab8e38e3fffc38e7ffe38cfff8de0000006667e38cca8e399aa395
  | 1, 2 => 0xffffffffff0fc1ffc0fc3fffc780000000007800001f800007fc38e38e3f33038e7eae38cfabfddf80001e0001f83c001f8781f8ce38e38fcfc0e399ab8ff3eee3571c71c7fff871ccd5c7199571abfff8e3333038e66affffcabff5ffe001ffffffffffffff801ff0
  | 1, 3 => 0xffffff0000fffe03ffffc00ff80000007ffff800fe1fffffffffffffffc00003ff80f0000000001f80001e1e01f800001f8799f80000ffffffff001ffff003fffff8000007f800000fe00001f8003fffffffc3fc3fff8f03fff3ff19ffffff99981c73357fffffffff
  | 1, 4 => 0xffffffffff0e399abffffffe357fc7ffffff87fcfffc7f9ffffbffffffffffc3fffff0000ffc01fffe001fffffffc007ffffffff000000000000000003fffc000007e07e0780007e0f0007e1e07e338e38e3333038e66affffcab8d5c71ffffffe1c73fff1c67ffc6f
  | 1, 5 => 0xfffe003f00000ff871c71c667f871ccd5c7ff97f1a8000000000000000003f0003f01fffffe0001fffc007e00001ff0fff000ff00fffffc3fffff0fffffffffe66607fccd5c7f9957fa8000003fffc38e66affffffc000000001fffffffffffe007e1fff
  | 1, 6 => 0xffffffffff0001ffc0003fffff800000787807e0f180001e07e33fe00000003fff800e3fc003fc1ffe00000001ff00071fe001fe00000000f0ff0001c3f03c330398000007fff87fcfddffffff800071c71c0003c71995000000072bfffffe0001fffc007fff800000
  | 1, 7 => 0xfffff001fc3ffffff0000000007ffff800fe1f801f87ffffffffc000038e66a00000038d5fffffffffe1f83c67fffffff8c03f03f0f00f0001c3f00030039ffffffffff871ccd40000000003ffc00000003ff800e3ff0038c1f81f81fffe1f83ff81f87fff8f
  | 1, 8 => 0x70070000f0060440000000088000007fff8000fe00001ff803c003ffffffc0007ff0000ffff1e000001fffe0003ff80000000000000000000f000003f00000ff800000078780000f0007e1e67e300fc0000003c0f800fc0f0000e0000001e1e01f83c601f8798000
  | 1, 9 => 0xffffffffff0e39fff8e33ffe37f1c71c7e7e07fcfddc7199571a80000003c03c00070fc000c00e60000000001e38cca8000000395ffffffffff0ff9fbbffffffff77fffffffff8000ffe07ffff803ffffffc0003fff800ffff003ffe000001e1e00003c001f8799f8c
  | 1, 10 => 0xfffff001ffff003ffffffff800000007ff00007fe007e03f03fffc3c03f078c03f0ffff1ffffffffe01fffff87ffffe1ffffff00000000000000000000fc07ffffff87807fff1e07e1e67e33fff8e333303fe66ae3fccabfd400000199980000007fffe54000
  | 1, 11 => 0xfc00000000fffe003ffc000ff87ff800780007e0f0007e1e07e33fffffc00003ff80f03ff03c000000001e1e01f83c60000781f8cfc0fc0f0000001e000003c0fc600000000007fff001fffe007fc0000003fffc0007e0ffffffffdc000001fffe0003ffffffffe00f
  | 1, 12 => 0xffffff0000fffe000000000ff80000007fffffffffe0001f8003fffff03c3c03fe78ce3fcf33fd9f81f81e1fe1f83c601fff9ff8ce3fe3fcccc0e399abfe3f3be3d800000000000000000000007e03ffffff33303ffe6fe38ccab8d407e0001e1fe07c007e07866070
  | 1, 13 => 0xfffffffccc0e39fab8e33eaff771c71c667f87ffcdfc7199571abf03f03fffc3f078c03f0f33f1800000000001f800001f8000000fff0000000fffe0000000000007ff800787807e000007e1e67e00000003fffc38e7ff0000000001fffffe00001ffc0001ff800000
  | 1, 14 => 0xe38fffcccc0e39fff8e332ae37ffffff8000781f001f81e0001c3f03fffc3c03f07ff03f0f33f1e000001ffffe000007ffffffff0000ffffffff03fffff03fff03fffffffffffffff001ffffffffc3fffffffc00000660fc00fc38d407e07e0001e07c007e07800070
  | 1, 15 => 0xccccffff9a80000000000000006666071ccd40000000003fffffc3c03c00070fc000c00e6000001fffe0003f87fffffe00f000000ffffffffffffffc000007e07e07fff87e0f19fffffffe33ffffff333038e66affffcab8d5f81f81ffe01f83fe01f87f9f8f
  | 2, 0 => 0xfffffffe003ffffff0000000007f807800fe1f801f80000000003c3c0000000fffff30001c700000001fffc007fff801c60fff000ffff0e38003ffffffe30000000667f87ffcde000000000071c0000003c718000000000720000001ffffffffff80007fe00f
  | 2, 1 => 0xe38fffccff0e399bf8e332fe357fffff80000000001fffe007fc3ffff03c3c03fff8c03fff33f19c71c71fffe1c733571c67ffc6ae38fffffff0e39fffffffffe378007e07fff8000ffe0001e60033fffffc0003fff8000000000001fffffff9f81ff3f70000000000
  | 2, 2 => 0xff000001fc38003f0e37fffffffff87fe0ff9ffe1fe7ffc0fc0003c3fc0f873fc0f0000e1fffffe000000000001ff81e00000000000000fc0000000000fc07e000000007fe0001fffe007fc38e38e3fffc38e7ffe38ccab8d40000001ffffffc3fffff87e073
  | 2, 3 => 0xfc0fc0ffff0fc1ffc0fc3ccfc600000078007800f01f801e07ff3ffffffffffffffffffff003fe1ffffffe1e01f83c601fff9ff8cffffc0f0f0ffffe33ffffccffe0000007fff8000ffe0001f8003f8e38e3333038e66afffffff8d40000000607e00c088e01822011
  | 2, 4 => 0xffffff0000f000003fffc00ff87ff80000007800001fffe007fc3f03f03c3fc3fff8f03fff3ff180000019801e003307e00641ffafffe38cccc0e399abffff2ae3571c71c6666071ccd5ff19fd7ffc003ffc00000007ff000000001fff0001fffe1ff0007fffffffe0
  | 2, 5 => 0xe38e3fcfcf0e399ef8e333be358000007fff8000fffffffff8003ffffff333038e66ae38ccabffe001f81e1e00003c60000799f8c000fff00ff000003c00000f0007fffffffff87e0f1807e1e67e33ffc000000038e000ffff003fe1fffffffffe0000007fffffe000
  | 2, 6 => 0xff00fffffc3f003f0ffffff80000007fff001fffe000000000003ffffffffff0000ffc000000001fffe0003ff80007fe000000000fffff001fc3f003fffff8000007ffff81fffff81fff81ffffffffc3c03f078c03f0f33ffe000001ffffe003fffe007e1fff
  | 2, 7 => 0xffffffffffff00000ff87fffffff800000001f801f80000003ffc00000000000000ffc01ffffffff8000003f070007c1feefc00000000fffe003fffc00fc07e07e07fff87e0f1807e1fffe30000003c3c03f078c03f0f30001c71c7199981c73357fffffffff
  | 2, 8 => 0x3f0000f00f03e1c3f03c30039ffffffffff871ccd5c7199571ab8e00000003f8e000ffff003fe1ff1f81e1e01ff3c67ffff99fec000000ff00f001fc3fffff0fffffffff800007fc001c7f8007f838e38e333fc3ffe6fe3ffcbf8d40000000001fffc007e00000000
  | 2, 9 => 0xfff03f0000fffe003fffc33ff9fe07fff87f87e0f1e07e1e7fe30000003fc000007f00000fc3f1ffffffffe01e003f80000000000fff0000000fffe003f00000ff80007ffffffffffffe0001ff803c0000000003c00000ffff000001f81f81e1e01f800001f8799f80
  | 2, 10 => 0xffffff00000000000000000ffff1c71c7fe6071cff5c719fd71bf8e3fff333038e66ae38cfff8de0000001e1fe07c39fe00060073fc0fc0f0c00e01e200e03c8fc67fffffffe6071ccd5ff19fd71abfffffc0003fff800ffff03ffe00000000001e38c000e39800390
  | 2, 11 => 0xffffffffffffffffc0000000007fffffff807800fe1f801f87fffffff03ffffffff8cfffffffff80000000001ffffff8000001fffe38e38fffffffffffffffffe357fffe07ff87fffff9fffffe7ffc0000000003ffffff0000000001ffffffe1e1ffffc67ffff99ffc
  | 2, 12 => 0xfff000ffffffffffffffff0ffffffffffffffffffffc7199571abffc00000003ff80003ff000001c71c71fffffc73fd7fffffffff00000000000000003ffffff000000000007f87ff01e07fe078003f03f03ffc3ff07fcfff0ff3fffffffff9999ffff357fffe55ffa
  | 2, 13 => 0xfc0fc0ffffffc1ff3ffffffffffff80000007fff0000000007fc3f03f03ffffffffffffffffff19fffffe00000000007fff800000ffffffffffffffffff003f0fff80000000007800fe00000007fffffff03fffffffffffffff33ff800000000000000007fffffffff
  | 2, 14 => 0xff8ff8fffffffffff8ff3eeff77ff8007ffffffffe1fffffffffc0000000000000000fc00fc3ffe000001fffffffffffe007e0000fff000fffffffffffffffffff80000007f807800fe1f801f8000000000003fc00000003ff03c00000007e1e1e0000398000066003
  | 2, 15 => 0xff0ffe03c0000000007ffffffffffffffffffffff8003ffc0000000000000ffff003fe1ffe0000001e000007e00001ff0fffffffffff001fc3ffffffffffff8007f807ffffe1fffe007fc3ffc0000000000000ffff000001ffe001fffffffc007fff801ff0
  | 3, 0 => 0x7fffffffe67f1cff5ff19fd7ffc000003ffffffffffffffffffffffe001fe01fffc007ffffe1ff0fffff8fcfcfffffbbffffeefff7fffff80007800001f800007fc3fff8e3fffffffe6afffffffff5f81f81fffffffffffff87f9fff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xdb6db600ff0db603c0dbc0f0004924927fffffffffe924a002480924927f802c927f0f490fc3ffe924925fffe8924007fffffe480fff0005555fffea83fffd40ff8124924ff807924fe1f921f87ffe492493fbfafff7ff4124001241ffffff5555124aafc92557f25f
  | 0, 1 => 0xfe4fe4ffffffffffdbfd7ccfd64904907e7e1ffcfdc8248002483f900015557fffaa06ff5503f414c0000aaaafdf55036daa81fa0fff0005555fffea83fffd40ff87f07f07fffbffdfdcdfebe67eb007fffeaaaa00155f900aafc0bffc0000aaaafff55037faa81fa0
  | 0, 2 => 0xb6db6d0000bb6dffc000000dbfa492497fffa249001ffffff9203ffc0015557fffaa0ffff503fe1ffffffffff9b6eafedb7d7f25fdb6db6fffffffffffffffff6d07e07e0787817e0f184fe1e67e338e38e3333078e66ae38ccab8d5ffffffffffffffffffffffffff
  | 0, 3 => 0xffaffaffff7ffbfbbffffffff77ffffffd7d57f2fbf6ff5ffff7ffffffeaaaa24955f924aafe4bf249249ffffffffffa492800920ff800054543ff8a839ff140ff07f07f07fffbffdfdcdfebe67eb00000015555db6aa06db5501b40492493e0016493f81248781fff
  | 0, 4 => 0xfe4fe4ffffffffffdbfd7ccfd67fd0002aaabffd541fffea07f836db6d803fc36d80f036f03c000000001fffe8924002492800000fffffffefebffdfffdffbfffffffc7fc7e7e1ffcfddcff9f77fb924924bfffd124800ffffffc90007e07e1e1fa07c39ec07866073
  | 0, 5 => 0x249249ee009209dc3c203b0f3fc9236daaaaffff540924b5fa4bfffffffffffffffffffffffffffd75d75fffebd77357ffffffceaa60a60ffff7efbfa9b6d7c0fd6124924ff807924fe1f921f87fffffffffebeabf97dfb7faffffbe001fff55540002af800057e00f
  | 0, 6 => 0x1bfffaaaa000157e402abf02fdb6db6ffffffffffffb6bf87ffc000003fc03c927f04800001240db6db600000000005b6d7ff6dfebaebaffff5ebb9abffffffe7575d0002aaaaf5d441fffea07383f000014140bf028027f0503f00480481e0004483c01248781f8c
  | 0, 7 => 0x6db6dbfffff6dbfc3fffffffff80d80d80000000001201419814db6db6c0000000000b6daffedbfffe000aaabfffd507fffa81ff0fffffffffffffffffffffffffffe07e0787817e0f184fe1e67e30924927fc03c927f0fc90fc3fffffe000a0a15fc9405bfd281fd0
  | 0, 8 => 0x249db655aaf248abff2414fff87f07f27f7f1ffcffecfe9e67eb3f02403c3c0bf078c27f0503f00924925fe01e493f8252501e920924924fafaafe5f7c0480004804924927fffffffffe924a002483f93f93fbfafff7ff67f4f33f596db6da000176dbff8000001b7f
  | 0, 9 => 0xff8ff8fcfc3ff9fbb9ff3eeff77f00002a2a1ffc540cfe8a07e80900903c0008907802490f03f19ffe000aaabbf7d107fffa81ef06db6dbffffd69bdc3fffffff7fed90002aaabffd541fffea03683f92493fbfafff7ff67f4503f40492493fc016493f87a487e1fff
  | 0, 10 => 0x924924ffffffffffd2494004907f27e07afafffff58dfebe67eb3fffffffffffffffffffffffffffc1041fffefff77537faa81fa0fffffffffffffffffffffffffff5d75d7fffaf5dcd5fffffff3abf900015152fff2a067f4503f4003603602028004004c05866053
  | 0, 11 => 0xb64b64feeebf7dffd9653c0fd67fffffffffefdfefffffffffbfe492493ffffffffff4925001240492493ffffedb7f87edafe1fff0070070303c006044600c11008c924927f80249201ff921f81200924927fffd12480049250024bfffffffffffffffffffffffffff
  | 0, 12 => 0xfff924fafaafe5f7edfe940fe87e07fffd7d17e0fbe4fe1fffe3ffebfebfffdffefeeffffffffddfc9fc9f9fe7ffff7b3faf99facdb6db601ff4db603c2dbc0f00000f80f80004002023201419814c000003fc01000000fc90fc0900924925f5f40900005bfd7fe480
  | 0, 13 => 0x6db6dbeeee9619dc3cf3bbff3fedb6db7ffffffffffffffffb680017ffeaaaa00155f0000afc03ffffffff55556cbefdb6d7fffdf6da000555576daa83fffd40ff02492497fffa249001ffffff9203fb7fb7c3c2ffb7ff27f0f33fff248000aaabfffd502492800920
  | 0, 14 => 0x492b6d5555449357ffffd40247924924ff807924fe1f921f87fff6db6dbeaaaad97dfb6daffdb00492493fe01e493f87e487e1ffffc0fc0f0f02fc1e309fc3ccfc6124924ff807924fe1f921f87ffe492493ffffffffff4925001240924925fffe8924007fffffe480
  | 0, 15 => 0x492aaaa00000000002bf0004104107fffaf5dcd4924a002083ffc00111127cf220f3ce403ce0db6000aaabedb5507fffa81ff0249249fa00a241f42d243f0fef924924e6000904cc1e921f87bfc920923f000c927e0e490f83fdc0000000a0aa034102402800020
  | 1, 0 => 0xfbee38ccdd1fbf9ab8fbf2ae356db0002aaaffff541fffea03683efbefb33fc7efe6fe3efcbf8d4410411fe00a413307e487e1cea000000000000000000000000007f27f2787f97fbf1e4febe67e3000000014154068204805000040925ffffffe8926afffffffe48f
  | 1, 1 => 0x360360f0fd03e1cf603c330100038000080e0030003006000043aebaeb333078e66ae3cecbf8d5f81f81e1e05f83c613f8799f8cffffffeeee9f3ddffcf3bbff3ff1c71c7fe62f1ccd5ff39fd73ab8e38e3333078e66ae38ccab8d40000002222c184400618880180
  | 1, 2 => 0xfffffffafaafe5f7edfebfffef9248002a807924541f920a07fc39e79e7fb32f9e7faf79cfebffff80481e0a05f83c013f8781f8cebaebafefe1eb99abdffbffe7571c71c7fffaf5dcd5d75b9571abbef8e3333078e66af7dedabdf5fff249ffffffffffffffa81ff0
  | 1, 3 => 0xfff9245555fffeabffffd40ff836db6dfffffb6dfe1fffffffffe492490000024900f0000000001f80901e1e05f814013f8799f80249fffffaaf249ffff243fffff800124d5000000aa0000158003ffdbfdbc3fcbfdf8f27fff3ff19df7df799983c73357bef7ffeff
  | 1, 4 => 0xffffffffffdfbfdfffffffff7fffc7ffff7f1ffcfffcff9ffffbe493ffeaaa824955f0000afc01fffe925fffffffd507ffffffff049200055554492003fffd402407e07e0787817e0f184fe1e67e33aeb8e377757aee6affffdab9d5c71fffdddc3c73bff1c677fc6f
  | 1, 5 => 0xb6d0005555fffea83f6d540ff875d75d667f8f5dcd5c7df97f1a9b0000141409b028027f0503f01fffffffffffffffffffffffffffff249ff55fffffc3fffff0fffffffffff7f5ffefffeffdffffff6db6dbffff7eff7fffffffd9416db6dbfffffffffffedafe1fff
  | 1, 6 => 0x249fffaaaa000157c0002bf92fdb6db6fd7d57f2fbf6b61f87f7fff00015557fffaa0effd503fc1ffe000a8a97ff9507bff281ff001b01b0f0fd01a1c3603c33039ed96d97fffbffdfddffffffb6805145140002851195000000062bffffffffffffffffffffffffff
  | 1, 7 => 0x492492fffff6dbfc3ffffff6d0124924fffffb6dfe1fb6bf87ffedb6db400026cb77f00000034ffffffffffffdfefefffffffffdf03f03f0f0ad02c1cf602833039ffffffffffefdfeffb6df5fe9ffef800111547efa20e3ef4038c1f81f81e1e05f83c613f8799f8c
  | 1, 8 => 0x50050000800404400000000880036dd5550000aa000015f803c903fffeaa88907df2490ffff1e00124955540002af80000000002490005555f6daa83f6d540ff836db6dfd7d5360fa16ff5ffff7c0fc000141740f820d80f0000e1b01b01e1e05f83c613f8798d80
  | 1, 9 => 0xffffffeeee9f3ddffcf3bbff3ff9e79e7f7f5ffefffc7599575a80240243c03402070d8000c00e600000000004080400000000100ffffffffffffffffffffffffffa497ffd5550000abe04955f803fffc9255557fffaa0ffff503ffed80d81e1e04d83c013f8799f8c
  | 1, 10 => 0x249249ff00f249fc3f243f0fffffb000282a97fb5004ffea07e03f03f6fc3c0bf078c27f0ffff1ffffffffffffffffffffffffffffff0005000ab64a02db6940fe87f27f2787817f2f1e4fe1e67e33fff8e37372fff6eaf7fedabff4924925fffe8924007fffffe480
  | 1, 11 => 0xfed0005555fffea83ffd540ff87ff924fd2857f2fa16ff5f87f7f6db6d8000024900f024a03c001681681e1e05f83c612d8781f8cfc0fc0f0a02b41e309b43ccfc67ff8002aaaffff541fffea07fc1b69b6bfffddb6fe0ffffffffdc924925fffe8924007fffffe480
  | 1, 12 => 0xb6db6d0000bb6dffc000000dbfc925b6ffffffffffe924b5824bfffff03d3d2fff7acf7fef33ff9fa5fa5e1fe5fa7c613fff9ff8ce3be3bcccc1e399abce3b3be3d920000280011205004920a07e03cf3cf333307cf66fe38ccab8d407e0241e1fa07c106c07866070
  | 1, 13 => 0xfffffffeeebf7dfffdf7bffffff9e79e667f8fdfcdfc75b9571abf03f03fffdbf4f8c6ff5f33f19b00000a0a05f814013f8280d80fff0005555fffea836dbc00db87ffa497d7d57f25016ff5ffff42082493bbb878e77f4104001041b6db6c01fe1b6c0781b781e000
  | 1, 14 => 0xe38f7dcccc1e39dff8e332ae37ffffffd7d7ec9faffb49f5fc9fff03fb7c3c0bf07df27f0f33f1edb6925ffffedb5507ffffffff0000fffafaf501b5fd2016bf017ffffffffffffffffffffffffffffffffffeab6cb77ffedafffdfe07e07e1e1fa07c39ec07866073
  | 1, 15 => 0x924924ffffffffffd24940049049249277774f9eefe8208002083fffffebeab64b57fda4aafe4fe924db7fffe8926a87fffffe48fdb6924ffffffffffffffd406d07e97e97fffb7e9f19fffffffe33ffffffffff7eff7ffffffffdfff81f93f5e05f83ee13f87f9f8f
  | 2, 0 => 0xdb6492fffffffea83ffffff6d06db6db7fd57db6ffffdb5ffb68124924bfffd124800ffffffc901f7c000aaabfffd507fffa81de0fff492ffffdfbe883fffffff78492492667f8fdfcde824a00208051400000028510800000000621249249ffffffffffa492800920
  | 2, 1 => 0xe38fbeccee1e399bf8e332fe3536db6d800000000016db5ffdb7ffdbf03c3d4bfdf8c27fff33f19c71d75dddc3c733571c677fc6aebafffffff5ebbdffffffffe778007f255550000abe0001460033ffffffffffffffffdb6faff6fffffffffdfd7ffbffe9b757fb7f
  | 2, 2 => 0x208249ee001209dc38203b0e37fffffffffd7ff6ffffff5fffffc0fc0903c3f40f873d80f0000e09249240000000000012501e000b4000050502fc0a0096c140fc07ed8002aaaffed541fffea07fc38e3cf3bbb878e77fe38ccab8d40000000aaaa934102492800020
  | 2, 3 => 0xfc0fe4fafa2fc1f7c9fc3ccfc6124924ff807924fe1f921f87ffffffffffffffffffffffffffffffa5fa5e1e05f83c613fd79ff8cffffc0f5f5ffffeb3ffffccffe0005b6d5550000abe000158003faebaeb333078e66af7defff9d400000002028004000400800000
  | 2, 4 => 0xfffffffffffffffffffffffffffff8002aaaffff541fffea07fc3f03f03c3d4bf4f8c27f5f33f18492493fe01e493f87e487e1ffffffe38dddddfbf9abffff6af7d73cf3ce6660f1ccd5ef39fd7bfc002db4000000055f000000001fff4925fffefff5507fffffffe0
  | 2, 5 => 0xe38e3fcece1e399ef8e333be35a496db7fffa249abfffffff92039e79e7333078e66ae38ccabcfe481f81e1404483c61248799f8c000db600aa000003c00000f0007ffffffffff7fbfbfffffffff7fbec001111078e220f7de503de1ffffffffff9b6eaffffffff6df
  | 2, 6 => 0xb6d249ff55fffffc3f6d7f0ffffff8002aaaffff541fffea07fc24936dbffffffffff4925afd240001b6d55540002af800057e0002496dbffaaf249fc3f243fffff8000000282a80d040900a000083f27f27c3c0bf078c27f0f33fbe4936dbff55e493fffe487e1fff
  | 2, 7 => 0xb6d924ffffffffffff6d540ff87fffffffd56492abffdb5ffdb7c001b6c00000000000000afc01ffffffffd5576dbfffb6d7fffffff60005555fffea83fffd40fd07e07e97d7d17e0f184fe1fffe336db6dbebeabf97dfb7faffdb01c71c7199983c733573ce6d5cea
  | 2, 8 => 0x3f0090f05d03e1c3603c30039ffffffffffefdfefff7dfdff9ffbec0015557fbeaa0ffff503fe1ff5f81ebeafff7d67ffff99fec6db249ff55f6dbfc3fffff0fffffffffff7f5ffefffeffdffffff8e38e333747aee6ae3adcab8d5248000aaabfffd507edaa80da0
  | 2, 9 => 0xfff01b5555fffea83fffd73ff9fe07fb787d17e0f1e4fe1e7fe30900927e8008907d02490fc3f1fffffffff55f6dbffed2557fb7ffff0005555fffea83fffd40ff84927ffffffffffffe924b5fa4bd2480015557db6aa0ffff501b41f81f81e1e05f83c613f8799f8c
  | 2, 10 => 0x2492490000000000000000092ff1c73cf7660f1cef5c719dd71bf8e3bef333078e66ae38ceff8de05a05a1e1fa07c39ec02860073fc0fc0f0e02f41e309f43ccfc67ffffffff76f9eeffffbdfffbffffd2495557fffaa0ffff53ffe00000002222c184400618880180
  | 2, 11 => 0xfffffffffffffffff6dbebfdbfffffffffd57db6ffffdb5ffffffffff4bffffffffacfffffffff800000000006491500000000920fbefbefffffffffffffffffef57fffe4fffaffffff9fffffe7ffe4924900002edb7ff0000001241ffffffffffffffffffffffffff
  | 2, 12 => 0xfffb6dffffffffffffffff0fffffffffffffffffffff7dfdffdff6d8000015436d800036f000001df7df7fffffdf7fd7fffffffff49249200000000002db6bff240000000002a8249000024a000003f27f27ffc3ff27fcfff0ff3fffffffffffffffffffffffffffff
  | 2, 13 => 0xfdbfdbffffffdbff3fffffffffdb680000005db65400000006dc3fdbfdbffffffffffffffffff59ffffffffff9b6eaffffffff6dfffffffffffffffffffffffffff92492480005924fe00000006dffffff93fffffffffffffff33ff800000000000000001248280480
  | 2, 14 => 0xffcffcfffffffffffbff7eeff77ffb6dfffffffffe1fffffffffc9249240000000000b490fc2dbf249249fffffffffffedafe0da0fffdb6fffffffffffffffffff80000007f807924fe1f921f8368124924803fc124800036f03c00000007e14140000298000066003
  | 2, 15 => 0x92492400ff0db603c0494000007fffffffffffffffffffffffffdb6c0000000000000b6da502da1ffe000aa01f6d9507f6d281ff0fffffffffffffffffffffffffffff8007faafffffe1fffea07fc3ffc001555736d800ffff502da1ffe001fffffffd507fffa81ff0
  | 3, 0 => 0x7ffffffff77fbefffffbdffffffffffffffffffffffffffffffffffe001feabfffd507ffffe1ff0fffff8fdfdfffffbbffffeefff7fffffffd57db6ffffdb5fffffffffaebfffffffeeafffffffff5fdbfdbfffffffffffffaff9fff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 105 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 105 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 391 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 391 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 391 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 391 then wireAt i else 0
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
  | 5 => 6
  | 6 => 140
  | 7 => 1362
  | 8 => 842
  | 9 => 29
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xed30c9fcb83f77a89411ea5560ef72e7423e1ef03bbd00af
  | 6, 0 => 0x7c7b36e97c2d66217bbc94857b242961786568d0772574f4767d2a0d736e1bd372fee9d37263bfc2720ac77d71781f196f4984276ed53f5a6e4abb766e02b6ec6d9857e86d63add46855611165126de75d3a68625b46e62a59c9515858b976ee5762ea48556cfc1753532d3c51b926934b2cc8f447706ed4466119f045c8f01e4337c760429744e6427aef0a41f34c553cc557c136f6ec1436d86b8636b561d633e5e0d1322376b231aad3ba2e7e1a3b2e286f672d92a3ce2cf472b02a55bf552a55086c292b24b828e9b87525179b7a241d9345238933fe20278c5b200866b01d178c5119bd6b56199d22291704ce5315d640f813ef45f20a11968d04c4b405
  | 6, 1 => 0xe9aae52ce9877aade85ca14de4592339e3077b15e01c8683dc5b6f19dc23c9e1dbef28cdd928b456d705d8edd5e89621d51d52b4d3febe27d3f39baed357d6bcd2cc6ac5cd708ee5cb5dee62c9b60668c8fd1bc0c7870dcfc71e419ac473675ac4378b27c169598fc0fe34c7bfda5db8bbbb1634bb291d6bbadc8891ba680d87b53a29dfb2c6843fb1454f7fb0333520b02fa124aea17ebfabbd3e94aaf17220a99c9a41a75d330ea5c21363a5698ad4a437f5bea2a8f802a0161edd9e0cc7289cb7b19899a55fa59834e555962841049500f81e93c3405a8f1f732e8ed866cb8e15ea7f8c401e298871504c86946e968684ffd483785377800c6c327fdd00af
  | 6, 2 => 0xfcff56c3f88cf433f79af05ff6a9e9c9f5b3b367f3dc98bbf0fe6020f0a3483ef066752af0295605eeb29911e9e5ac37
  | 7, 0 => 0xa27a3d709edd5f10967e0a0095ced4b0942ee060915a7cb08c604af0897378e0891d3ec080ed28007afb533079d593f07682a9a075b23c207538b610741760d0703f3cf06d864de06b831c80693111506702c4b066f95b7062a64c905f4b6be0593684104f27c6e04e8cafd04c274a2049c212e046c56c70469870f0390d2f9038237f103688d650342b742030e74a702f3ef2a02d6b59702bf725f02af43b602a5da07029cf2ff02884e510285c8da023088800218019b0204513002039a1e01c8edaf017362d001701e9d01520e140151c799010903cc010131ed00fe0bba00e7463600e3454100ddacaa00d459b8006f4674005c8f53005a07ef002483ea
  | 7, 1 => 0x14742edb146759381414971e13675ed813593a4e134c178f132cab8212e3be4f12dfbd1b12a578e81269d43e124b489e12373fbc12344f221217d218120d0f3e11baf47f1170a81411523d8b113bba2e1101aadf10d0e74110a1038e1090d493105fae6e105286ac1033d6121023f01b10215d4f0fd0eae90fb2c18e0f9bb3750f7709dd0f6354fd0f3ec5f50f00ef090ed0b87e0ea00bde0e07e7d70df55ab60da8d0900d5877940d1410b50cd2b54b0ca807f80c8fa28a0c51f0e90c1a8ae60c18f2de0bffd62a0bff36ba0b8ad0ed0b4e86960b35b8ad0b13688d0af91c830aec1de60ae66ab50a9620d80a91bd830a7485a10a5779500a448bfe0a333870
  | 7, 2 => 0x205b4efb20525893200418631fe61bc21f989a2d1f83d1e61f39f1401f33d85e1f21239b1f0d534a1ef403fe1e89ccb61e54eed61e545d791e42d59d1d910a851d63285b1cbc460c1cb72b1e1cadccc41c1b4f211bbca6341b86f3c51b6db82a1b61e0a31b4ae3291b37b0251afeb1ca1ad7126d1acd78dd1aa030a61a8af6b41a858e851a7b5e1e1a1c587a19f6988819d25a4c19cfb5731946ae231931313f18ee90b718c949bb18c2ec081874ded0185335d217c643f8178e88c917115e6916f9ee2416e8ff5b1666cf1b166030cc1622a10b162174ac160187df15d145f6158a5a4a15670eae15383f8b15323cde14e560e014e04d8314a557e0149189b6
  | 7, 3 => 0x2ae907422ab8bc422a6230c02a5c92ff2a23497e29ea602029e3487529d4d7cb29a144a8295b615629529a61291c0d98291bb89a28a985ec28727a4428643ac728370b7228182ffd278bc274277ca5ed2757f5d6274327e32701554826cf67d3268b581726464a642616ccf42604df582604191425c134f625ba81a2259527902557a55d2534f6d32529384d251c576524dbb8c024d1ae5b24b64aa324a7126b2491b9382490f636244f8714244f7956240f7bce23d89a07239e170623977c0c234d7525231151c22303c0fb22ee679722901f12227764612225308921e0260021be36b52116864820ed85b020e5525020b904b8208cfc2520784d89207819f8
  | 7, 4 => 0x343c79b93429b5c1340361eb33a6d6313347206533444f00334420223315346132c06a0632607e9c32041ec831fa49f931d426d331cb1f3231b117213164e7e830fe9cc530ea050630e893b330c1874830be63353070eca33065364c30166e862fc3c1782fab20bf2f8b44352f890e292f6d5e252f3605002f2b60ce2f0206e32edc79862e8bd2fe2e3b9e252e2d98992e17c79a2e0e63d32d7ec1e82d7e1fcd2d7813492d3c4e342d160b892d13142b2d121e5d2d054bb12cf997152ce16d0d2cbc7aba2c8f927f2c76e7bc2c46766c2c0bc31d2c09cb8b2bdfc8002bacdc4f2ba205482b92157d2b8d7b032b46e2812b41ce8e2b2ee6b12b2191372b03cfe6
  | 7, 5 => 0x42bf322f429614b64212096d41ff68cf41dca50e4128b85840f3479240b0f8cf40615e6b405a00c33ff50f153fe06fdc3fc90f903fb322fb3fa1949d3f48fca23f4384b93f341a963f0ca2f23e64f3fa3e5214dd3e22b2093d1524cf3cca3eb23c7613233b80d3a53b801cbc3b0f6b8c3adfe3693ac8ab9f3a9d51493a98b8af3a6dfa2b3a2def253a136117398eef70398866643969f3d63926d0fb39023eba38c7b1963881096a386169bc38468b1c37ffac0337dc1a51373f368237246ae436ee023836e9b4de36ad3e36367e9fd23619a3e6361313f13610934135a094a83582d567354007b0352b63633524c51435182b3f3506e00b34ee810e34e232f4
  | 7, 6 => 0x513ee1765030d8995025c54b50163bdf4feffdfe4fad27fb4fa81e234f82f77d4f52c2784f30dcbe4e50438c4e04f6154dd8b96b4d95b4044d9065bf4cdeec904c39fd774bcddd2b4bc468224b8ff42f4b7d54014b55cbb84b0b215c4afd6da54af7ca634abd17144a1cc89e4a1c8d4e49f3b1cf49dd75b749d8bf49499f4b43497468f2495d7fa1494dc8ea48ce6b28480d3d374803ee584800850a47da95af47cdac8a479248a74763d51246d36b8c46bbdc06463687bd462bf69345c7f0564567e38b45553f8844c973a044b5fb63449cab7f44902830448c1b35446036eb445891644417dafc43c02be143a3e10443a04d08437e87c543558a7e42c0cfc5
  | 7, 7 => 0x5e1e3d015e0819015e0501665dfd2e695ded0e415dde03f45dd1373a5d81b6995d448e255d2738d75cb9cc0e5c5e381e5c2afb815bfa40e15bf87bce5bc1c96e5bb897685bb6d3e85b30b8b05ae63bb05a82492a5a7aa1765a25d2055a1e2c7e59913760598fc8a5595449c5594ea54059328e735913de895913636a58b173cb5896f180585f81d5584cfaac57b392b157b36da457896fd057070c4f56f9ffcb56b5173b56a319c9569187ca56832d615627727b55d15a3455cf124055681191555573fe54ff352254ac1808548765b65476faa35402e19b536a91e2533f4b5652bc5a995275974e526d246d51f84f4f51f5741951d60f315171bdfd515f6346
  | 7, 8 => 0x6965fb5869031bbb68fdd11e68dd93a068631a7e681828b06810f87c67fe6ecb679e9220679d2e7c678eeb5e67886c836770f194672a9d2f670bb15e66c882a066afd555669967ef66627ffd663d16a9661f6e2b6615e6486604f7c46501cb2c64bc79c5645d12ab6444381b642bfda963e0daa363d7187c63bab28b63522ea4630f96c5630f583262fb681962e9a1cf62d1bbfe62ccf2c4629ec87762369c9161f528b461b2090b615093096105ed1760f11f4260c1d93160a49185603d677f6024a0b25fd6dc105fb94ce95f58cc9f5f57bf115f21d5805ef28c9d5ed58aa55ece81bf5ec9c80b5e91c3d35e8a566b5e84028c5e7a70745e7a48b85e21f32a
  | 7, 9 => 0x775bb92977238cbc76d7146b76b53c2b76abe47e769aab27767826f97664c19b76547652763e52c0762e75cc76048d3e7603029975d3785875ab53c2759330d27567283f75524612754a326c74fe44c97495ee7c73f9fb957395e601737fb8a6730835df72562a0c721be5d9712d926170f0696570ba086170b89b5770abd6ca7047e4446fcc1afd6f9475c56f620e026f5fd4b16f58f7c36edad0276ebd3d3c6e872d706e6463096e295eb96da50fba6d9f73646d00f4e16cf2899a6cc13a4b6c6df3a36c4707fb6bfb4b7e6be78ade6bd1049d6b956cd36b7f01cc6b72a6146b2975c86aaf79396a5d6d8d6a2d206169d17f0b69bc5eab69a3cd406981ab5c
  | 7, 10 => 0x83b3d10983a1def0838eca5c834dc40283420aeb82f8a7a782c6b67682aa160b829bc4ac8255a15a81d3c32f8159c9f081467299812d36fe8115236180b9fb4580b0623380a62af7804fcc117fefb15a7f6653577f570ff07f42175f7f1d24c57f1aac2e7f16c98d7f0d5c5f7f0181c57eeebb767ecb9a337ec36c387ebd748f7e95877f7e8830077e36f1407e1641fe7e0913087d7f39fa7d56581b7d4e079d7cf842807cb96cf87bf5e21c7bde63107b4e4f277b4e07a07b2246947b0f8c157b0d64677a9af9cf7a94adbc79fe75a079b41a4379802c0d79739b36794199d57923b56e78c7996a78804a33787a557c785591a877c9cf1d77c7038b77658d67
  | 7, 11 => 0x8ed7b53c8ec594d28e4095808dee3e7e8dd7aed18d9a8b918d4c72af8d38fc838d31ab898ce6217b8c6ed1b08c27b2438c05c9388bd8affb8b8c1a448b0637128adf24788ac96ee18abe55c88a8258948a6c67b38a60965c8a4a0af689a81592898c180c897a6cf8896d434e896c9c9e896ab4c88959ec9e890b578788cdd0f9882df267881bae09880948ff87ef607b87e4af5d878ee184874d449f874670d28715f0ed86d2dcde86c1205886721e10864f6fe98637cc5d8611d76785caad4c85bd055585af0b4385ab3a868583aa29854b18bd853986be8530b54b84d3cffb847892e4846c584a846045eb8413f42283f258eb83e4a92083e2b03383bdb7d7
  | 7, 12 => 0x9b6fb6219b680f909b0e5f319aba76649a7412fe9a3a2cdd99ffa31e99d4205d99d39a8b99c2e0bf99beb85e999572f6998be164996a544a9958e45c993a63059932bd7e991a769d98dce24798980c91983f724e98355fe997d4481497bb0c7997acbdb197457b0a970a5a1796db472e96c5f82596be1b99966ae86f96306b77957fab219574a010952955e394b4569094a40e89946fe80a93e5cbe993e3975693dbdd1893da54a1939290c4934742739305119f923e8a8f91f8021391a1805b9163212f9113a2ba9110daea90fc68cc90dcb83e907002a790243caa901e67d39004c8ca8fe4f7088fd751e68f4736618f3d7c9e8f3b64ba8f2cd8398ef38f19
  | 7, 13 => 0xa6e34638a6d67604a6971700a66dbff2a651fbc7a641fffca640357ba62644baa620dd3fa5df2d46a58cc0c7a4dddfcfa4cde5cda48b30b0a488fc3ea465844ca454e127a425bd94a403ce49a3e230dda323c780a3120dc9a2fbb8eea2d4b0bba2b7fc6fa2939eb3a232fd31a20e0a97a20951b7a1bba7cca121793ba0fd57dfa0df0324a0c97d86a0c698b2a08ce95fa02c928a9ff826e09fe3b1b99faf0e8a9f78bc5b9f6208409f25729f9f0120089ef5815a9ef1b5419eeddbd39ee8402f9ecddde99e1bb3ea9dfe9e7c9dede79d9db3b2ca9d693aad9d59fc909d2030b59d1992669cdb8c079cc5a1d89c9face29c60dd669c30737d9befbcf09bab27c5
  | 7, 14 => 0xb398956eb398383fb3791294b363f10bb3467aafb33be837b30c7f63b2e5cbcfb2df2d80b2c32d25b21132e4b1e2c690b1b2f5b9b1aaa775b151df95b0e19e3db0e010e0b0a24d24b070b436b050b63ab032b5edb01f7f16afc067caaf58abbfaf586127af4ae345af4220a6aef12931aeac7f4fae98a93cae7097a9ae322b3fadc0bf04adb39d25ada54cd5ad4bf114ad3c9579ad3340f4ace5c93aacbe40f2ac92ea60ac5bd2c7ac523555abf60691ab951a5aab4a57d0ab392a54ab267fe8aafa63baaa757a37aa4fffd9aa1d5a1caa06d6bfa9b78b09a99d8d6aa946ecdca8cdcb30a84df81ca84c7657a7e5dc3ea7df69cca7d3d57ba76b286fa70ff54b
  | 7, 15 => 0xbfcc71d9bf071140bed35d5dbe8be309be844f39be4ffcfabe3befbebdd7fd38bdd6c696bdd1ba64bdc66b39bdc5b450bda6d551bd9f2fcabd816734bd67066dbd5deb7cbd5007a4bd343ab3bcb499b3bcaeb2babc9bd09cbc62989dbc4b637fbc42ac35bbd9aa7dbb65c3acbb5b3ba3ba700658ba2d1138b9b17a84b9b0e6b0b9a207dcb9a197a3b99e9bd5b9012b50b8f8d12bb8c43766b8c36772b89c9b0fb89a4bd5b894dea5b82f4b4cb8154242b801eb92b7eeb56eb7abe818b7a5b791b7a1f54db77caf05b777c4cfb7599c14b754e947b725aa10b69bac16b6223002b5a4d64fb59682bdb58526fbb57b861fb5179399b506019ab48a66c7b44b4698
  | 7, 16 => 0xcbedf5bbcbc0b069cb91f61acb159846ca631999ca4e20e1ca260dbaca100e84c98542edc97a315fc95e9bf6c9586994c952a32ec90df1b9c909674cc87c1f51c871f6cbc861f688c7f61b65c7e261f9c7d6f5bac7568cb5c71ad989c6b48785c6adc326c654369ac639282cc627700cc5fce653c5c6048cc5baed76c55a2346c506b13dc504c9c3c49e94e4c47e3942c439c78cc427aa15c3fedd7ac3df3122c3c4dcd5c3931b8dc33a5035c3376a2fc320bfdbc2ed7ad7c2af464cc29ff45cc283dc0cc26c7280c24298edc21db6f2c1e6d52bc19019f2c18604b2c15ab574c1275bc5c11c134cc10ff2eac1034fb2c0e62d03c047c27ec041c7fec03691f8
  | 7, 17 => 0xd74b9fccd6ecf6dfd6cf9d79d6cb5601d670a0d3d65b3f0fd633f60ad621e117d6132763d6076318d56132d8d4872c3ad46a395dd44bf036d445b925d42cda16d411b917d4035e0ad3cffe8dd3c8e790d3b75591d3a750bdd3984e2ad34c6c91d349a2bdd2deebe0d2d081b0d28a48fcd27dc9bcd2239776d1d4c5dad1b12bfdd1a91410d17678aed0f9b3c2d0e8f49cd0dafc25d0cf9e62d0b6098bd0aad1dcd07c3b97d02833bad008803ecfb91ec9cf92f234cf8fac33cf8088dccf1b5330ced644e2cebd4ff2ce860bb7ce843374ce428ef9ce143b7dce09ffb6cdd1fc9ccd9d804ecd88a925cd6bcaf0cd679067cd3d5fe9cceb452acc493475cc2a1858
  | 7, 18 => 0xe1ee79a3e17f25fde102f5a9e0cf0ae9e06c77bfe03222aae02ea024e00806dadfc005fcdf739917df6be908df2f56a6df28418fdf0df2f6dedfcd84dedefa8ade6cf44bde635fcdde495e59de1a2cf5de13e98edda7b50cdd777b33dd5737c6dd3d3700dd35b4f6dd0150f1dcdc3decdcda2a33dc944d12dc8abbcedc6b6999dc63c412dc44bed7dc335ae4dc185a64dbf01d07dbef145fdbc2816ddbb49797db8b9fa6db640746db503990db2f55cddb126aabdac79d07da72ed59d9d910ead9c529f5d9b8e341d98405e5d93c85d5d90dbaecd8c55910d8c02ba6d8aed5b3d8ab8c6dd871370bd8445b32d82b1f97d7c9d0fdd7b78622d79fc674d7885f1b
  | 7, 19 => 0xf0ab1446f0a226bdf08ed41ff08ed00def237065ef1d2838eefdf988eeefc172ee7470cdee5db8d9ee573222ede010e7edbb4d49ed3c9defecbb661cec953893ec809f2cec4ed445ec319ce4ec296628eba62559eb795483eb5f082aeb5b6847eb59dbd0eb0a9791eab87239ea033a97e9615dc4e8dda7fbe8d5c756e89f477be7e545a2e7e1bd1ee7ce666ee776ca17e776c717e73c13c8e6af0601e668c321e5fd3d0de5fce83be5eb0704e5d3c32de5661d35e54b256de4d7559fe4d5976ae4ae3a4ae482eb0ce42b15fce3e02e5be3d9d697e3d1af63e3932ba4e391f66be2a5312be24d3f82e2446f84e2409462e2269ec9e2134819e21090ece1fee47d
  | 7, 20 => 0xfc79fb90fc64b55cfbc60cf5fb762a92fb48ea22fb3c0fc5fb3400ebfb32c630fb2c27e1fb1b8d44fb10c087fb0763e3faec58acfaebec65fae01976fac76612fac55874faa06856fa73d564fa0e9511f9dc8960f9bc3bd3f9b23920f9b12052f9337a90f85763bff84a24d2f8489a2df7b57b24f7aedcd5f795dec8f783d16bf7747193f75ce064f707a615f6fc0241f6819ca5f64e6eebf6016e92f5e3b212f5843789f4fcfb72f4f61812f4b52652f494a606f4668ef8f4328f65f3f424f1f3e928d1f3c3f0e4f3a53ff6f38624b5f31f4ae7f3006995f2f16e5ef2d47587f28d7bd8f25056e8f2411646f1a6c6a7f147f350f0f52b22f0efa983f0c5b5e6
  | 7, 21 => 0xfff9a920ffaaea1cff939f31ff6babe3ff2af262fee102d9feda9194fed01455fe9edf05fe9888c1fe611dbdfe578b65fdb3b671fd3cf676fd3b8b21fd1e2335fcef2995fcb48e90
  | 8, 0 => 0x1023c85f0fd78a7a0f597a970f3ad1d20f0eb80d0ea43b7c0e0815b50df8ccb50d82bce40d1f0d050ce9471e0ca67d530c96cc030c8c6ab90c773f860c6a0e1c0c0d30c80bfe0a830adca4e30ab35a530a944c7d0a7c280e0a7b81a90a6e173a0a165c0409de22d10958a75709362f25090539cd089092cb0833f08107db97c8074f518406eb5efe06d9ccff069910f8068a022606313f6305dedabf057b545f053879fc05133d1404f0cf2c04d9263804c063540455b2390449746d04372296030b9f2e02c61e3b02b569a2029f3d0302364b0c0207384501dbcf080177affb012c9525012c772401203cb5011ae94c00e490f200e34df100ddf2a30028e6e6
  | 8, 1 => 0x23771c9923511c7e2337f35b22fecb4122a83ace224ab5592192b39b217a73ff216a7a5e20e98c79209f6777207f553120413c611fdf7d941f714bb31f6c42e51f598dcd1f1de2f31dedaf2f1d6cc1251d12c60c1cb620801c4f9d401c4f95081b7a5e6c1b5837d81b3c369e1b23c1681afe2ed51aea0a4d1a9c5f011a19358c19cec221198c7073191da05118d249fc1884162217d0b1b817beeb92179e92531795e897165c071915c9f8f41566e6f21526407d14577e26143b447a13f1825713e03d4013d5d6711398ef5013741cbf133beb4813172ba712afea60127e08431203cd3d11f56dd811aa665d1148f4dd1133706110bf01891088948f1082a12f
  | 8, 2 => 0x37839df3375cae673739210536703f8936650291360b263135a63ddb35758c3a353ad8eb351f28e73517af4534f24128340a2dc33380ffa7337f06c1331bd8e23281b02f326090e23242a89b322fe9df321af59831cd2cc2315b8c382ee480802e8161812e5e87332e5ad0f42dc2dfc42d964cd22d85324f2d3e919c2c07c3d52b7606152b6edaf12b61d0852b57d14a2af013f42adb030f2ac29ecb2a7f57d22a709c152a4383fa29cf964b29c14690299e18fb2993b03c298a64c92977ee9b294880552946da27292cd5a028c93b4a28c111d327b71d74277001772629e4ba2603f20d25c7729b254a64ef252c39f924ebbc02247c3e7f2406283b237cdf75
  | 8, 3 => 0x490f85aa48729a874824f9f147f169e847aa8650479b573f4732c7a147311ff74719203d460f7327455186bb451cc42c44cc331244bce07c44a1f9124424224d440ef93743ce3f7143cc671743007ac44299814b4273a13c4231548841f729fd41ee016441bedf3841a5e6104157e95441579f7d4127055140fbaa5140e84f8e40cb0052404f1c0b404bf1994005044c3ff68f7c3f3c68383f236fb03ea9d6383e95daab3e8e344a3e70b6583e26646d3dc259163d79f0be3d5b38783d4653de3d421e443cecc7523ceb48163cd658e83c5548163b7a38d33ac240543ab903833a93fdb63a909cad3a5d6d8d39def1f939b5888338b5980337db8c59378e462f
  | 8, 4 => 0x5ec4e5225df314645d9313835d2960755d2251fb5d220a4f5cd9d4965c99a7b05c84385a5c2d37a15c2d31435bc117205b642e405a9e160e5a659f515a07587a592756c65843cc14583fe4dd57fe302e57b36da457071c3856f6dacc56cab36256be7b5a56bc14ea566fec935648323b55802c5955432b305534d3d154c439e754b439e8547a381d53af9a6d536d36bc52bb119b5288adbf528823fa5259d3f6520cb61851e8ca485169f3c25146eedb511cac5650f2b44d4fd5168d4fb656414f8c4ec84f67b15a4f47666b4f3dc68f4f23b3f54d654bd94d1f0d0a4ceeee9e4c3413564c197ce34beff0934b8bd0864a225d604a1c6592498946894982a83a
  | 8, 5 => 0x6ffb47d66ff842d26fe334a96fdfd4706fdeeb236fc605806fbcfbd86f7703606f18262b6ecdba586def1a866def14606d9071996d7021b16caaddd26ca5b7746c7230226c6fb5386c3fb0cc6c2af9786c21c35c6be59fe46bdfc9916bd100ab6ba380d86ba28d866ad2bbe86a37b7066990f250698745fb696c7d4d68cac957689a8b93686b79bd6845dcd767c3833567372ecf670c27f9668492776673a3f36633c4bb65cf86ba659bd6d4658d4dec650d018564fe0ced649c97a1640b0b2163e0daa3638ebfe4637cf86f632cf89862e4a824623d59bb61da8d7c619d587e616e6cfb6145551e611f4c9560e283725faa0f485f42f66a5f2c42f95f007002
  | 8, 6 => 0x80bf2f2980a4cea9808328c3805cdfa18059a252800163fe7fd0a08c7f4e6f717f3218677ee6df907eb1fcf27e66cd0b7e1a41d17ddf8e827dc5044a7d8efbe07d7af2fe7d6c23487c5b23ec7c35fc257c29ac4f7bf5a68f7be69e977b71e4607b34b1e67b2665c67b0410d47a915ed17a7d51517a73dcc57a72d59579eed83c79eac4a479e4cdcf78bbf1df789c2ad678684b4e781bbe887703944876f5200b769239d876808453767fbeac7656ba3b75e3473375a33844757c98e975799391749a9120744b2fc67433b9e77432ac4a73f2d57473d65445737eae2a7349f80672de8bd97265fc27724be98d723112c2722f1a60712eded371246430709f29e0
  | 8, 7 => 0x92251e7691d4f78c91b43b41916cbbed9117501e90e558af90bdf7529073265d904481bd8fd5b8278f532f108f50254b8f07ff298ebcd71a8e53f6198e2c693f8dbb17a38d8d8c8c8d7050208cf5db518cb3aece8ca426748ca08ee28c711cae8c564a1f8bf9ac1f8af104c38aebb8cd8ad60a1f8abc432d8a80765f8a31c075897f98c8896c6154891d8b7388f3d1a288d9bf08887fc31787d44ae6878f7c00878bfb77873abcfc86f6d09985ed797e85a5fba685618e778517eb8785096e758494356b848e7339847d64f5845f52cd84515c62843c7a35834f78638338b34d82d244e082bdd06b82af41db81c436db81a0fddb81825f168160916380f86743
  | 8, 8 => 0xa81cf1a1a7b6a8d1a7b45779a7a52599a787170ba7451c10a7325707a729c84aa5e1048ba595d4a4a570bcdca51d260fa4df4548a477a994a4219285a3bc95ada381d7eaa2856c09a2801d8da1f93924a1798e48a0d911b69fe86e8d9f7083209f697f699f665d639ed6f20d9ea809f79e9534d49e87d3649e7fde839e6b37349d9b0b2d9d99e6009d74f3089c702a6a9c5f7a039c2db8489c0081ff99e605dd99601a5b99563c299953801d98a02c33988a940b9856c76d9838f14497c1956c973ed5bb971b0b0c971576b39625d4d496207c3895b9b45395b644f095a5e4029579d74f9575775e94ba15be94354ce09422854893ed392e92e0a5cc92b76c1d
  | 8, 9 => 0xbe3cff8dbe351768bda4d002bd919daabd29a123bcb08eaabc493651bc358b80bc234ea6bbec2fc5bbe65413ba5dd02cba193071ba0fad65b94a71c2b917cd8fb8df7cc3b8d96746b8aa9a25b883a0bab873dd03b764c07bb6e1f9a3b5f3d32ab55cf615b428e0a8b3a73663b30751c1b270e6dfb21132e4b1b9b89cb1835a13b12b8a76b0def860b02a5e0aafe6373aafdbe466af18598aaec60e88ae320383ade478c5ada8e087ad59fbe6ad0ecbffacade3f4ac905a35ac88f15aac6a2aeaac36fad4ac0707d9ac03c689abd6dc81aba72f48ab31a285aa913bfaaa8f5ebaaa0ea173a9dcb0daa9b5990ba9873909a9167427a8cdcb30a854886da8249728
  | 8, 10 => 0xd0c5d5bfd0a58c92d0a04b2ccfe6bf07cf2bfc21cf1e1ca8cee4c0d7ce88a557cdfdc547cd221a8ccd087d4bccf611f9cce12fccccc2315bcb82b72ccb56f0a8cb4cccc0cb10881bcaea6e3dca6bc390ca61dc07ca5fb61ac9723d2ac93813c2c89dcc01c88e04d1c8200e9bc8056c20c7d6cdfec7ca2bc0c7b2b977c77f12c8c74fc98cc749d4ecc6961c3bc669b9e1c665ab70c6160ec4c5bd75a7c5abd254c550af1cc51ebd74c4fea445c4724e40c401c7bcc3c94e1ec35c2706c31a71ffc30c1d85c28895cfc25b793ec24a4dcbc1d0a481c1c961a3c1a17268c188a4c0c1162fb5c0b1d38bc068b8e9c007f3c7bffa6377beaa9bedbe46a967be447e4c
  | 8, 11 => 0xe7529919e6c9add1e6b6c017e65117a9e646e807e642a797e62d067de6004226e5e6e061e5b9d19ce59bb07ae548998ee5443967e52a3fb8e4f1973be4c3df4fe3e7eb29e3db6be9e39c45fae37423f2e2b31bb3e2699555e25122e0e1f7d916e1daa23be11b01c6e052c65fe02ff8c6dffc3c88dff6d8e6dfdc66f4df7e4a35dcda0277dcae7700dc400327dbed03a1db22e5a3daaf06cdda67937eda3e4308da3bba91d965f631d962ace9d8a178c2d866e599d7202886d714b7dfd6cc961cd64c5e49d5a17579d5785759d56e1b5dd4a1fb70d4950c5cd4029aa7d2ffd68cd2cc32a8d2239776d220727dd1d1994cd1866965d170931fd1300d07d12c9509
  | 8, 12 => 0xfc481500fc1715cdfb7f6cb6faea3f8cfa8ae9a3fa61561cfa551912fa15893bf9f4cbb4f9305a69f83aaf27f8213c27f7e6f7f4f6b1a46cf6775773f65cc7a3f61bebd9f50052a3f4eb2b32f4ea3e47f4d53b27f4c26ffbf4a87c20f412b20ef3481209f2d2750bf2cdd8a2f29d48ebf2806609f16dda4df110d2ecf0fd7c3cf0fa02bdf0f93e04f0cb414af0ca0198f0c94cbff0c1a738f0af7675efced22eefa70086ef83ac5cef7f5168eef0d408ee7ae469ee43f5cfed4cb68ced407379ec4d3744ec49cb77ec02065ceb94363ceb693e5bea35130de9c11186e9b0e5b2e955a311e92179cde90c618ae905cf20e8b74285e7f270b6e7b46f4be7919837
  | 8, 13 => 0xffdc5800ff175aa7ff1600c5fea82cddfe4a5a22fe2600bafdcbb131fdae81a5fcd07d12fc519ce6
  | 9, 0 => 0xfbb07c3ff98822dedec9a6b6dac79d07d292fa8ecd087d4bcbc2a3a1c439c78cbe137c31b2f317faaa179779a31aba40a11191f49222e770904481bd7b9511f56aa615616992b6f763e0daa35e7a48b85c4f4d0e586cdc5d3f2081f13dd5d1c1343d60ba31caa44b19d9378515d5932113753dcd
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x2322c02a602000008010000000400818000002040000000102060000000002
  | 6, 0 => 0x18830481230c012a6020046095204c21b04a98080000000004002c28240918610953018c3004a98080000200400000520240200000000010000000000460d8254c04000000000e003114c205002304a9020014c32081400000000040026041205628b00a9808000000000a30c212a602005310c205003106090216059054c07086c12a6031836095301002304a90200188304810004c08240a0046095204
  | 6, 1 => 0x120118254c04000000000400620c120400000000010014c32081630c012a6020026041205002304a90200000020423006c12a60200530c820500000000010000000001c002ca8040a005310c205402304a9808011825481000a621840a0000000000002304a90200118254810002c28240800160152040010840102c6180254c07086c12a6020016540205050b00a980801010588040000000006003210c205
  | 6, 2 => 0x188304812306c12a6031860095301402304a980800c4530815b84a90060200404122010000040081800981048141c2c02a602000000000200202201008014c310817086c12a60200001081040000040081e0118254c0400000000060021080205001b220102000c8430816384a900602006210120100190861028000e404804002c02a40800260412050020203100c6184254c0400c41824080016015204
  | 6, 3 => 0x4080000000000080000000000003114c205002304a9020000000000c006229840a00460952048c3084a98080000000009b0c212a6020000000000001084010280059500814002c2824091c254803018c1b04a98080000000008000008020c00255002018c3084a98080000100418002c02a4021216015301003106090200101200804002c2824091836095301000b00a9008000000000800c41824091861095301
  | 6, 4 => 0x8c3084a980e10d8254c04008c12a40800000000010013020902c60d8254c0400c418240800530c420500000400840000020040c00000000048046095301
  | 7, 0 => 0x400820000000000c00001002000065480201000004208280000028414004c004402004140a2010000060882000000000200000000006000000000400310869008010942080400000000040000016104000040510080000430414000000000a0000000008000000000400095200804000000000000000000010001c0a90080000018414000000000200000951040000c401008000004841000000000040003806201
  | 7, 1 => 0x8018025480400000802080003815201000008008200000000008000002c2080000006105000000908280000000008000000000e000000a10500000000040000003841400070804020065440201000000000280000000004000000000200424122010000000001000002544100007100402000000e101000000000100000000004000019020a000000e105000000708200000000014000000000200000c4105
  | 7, 2 => 0x24201008000000001400c42024020000000009002320a9008000e200804000000420a000000000600000000040000004841400000000040000000000000000000200000210414000700c40200029042010000000001801080188040000000004001600220100000000040000000000c002012a402006050c201000008088280000058410000019020a004310d20100000000010001243480400000142020000000000
  | 7, 3 => 0x300000000004000312a4020000000008000004a8820000000001800c212a4020003816201000000000480000000000000028020a000000000800000070820000000000400c418a402000380620100210071008000000000c000018820a000000a1040002c091008000000001400000000040000000008000000000480000420410000008220a000010c105001300710080000000004000020220a0000000002
  | 7, 4 => 0x1001082008040000000006000000000900000000010000e254804000019020a000000000200000000010000000001400c42024020041416201000000000280000000010000b0044020021085201000244a9008018425480400420244020004806201000000000400002254804008080c402000010c1050000c0a90080000000020008402a40200000000040032a0510080188304810000021020800000c1104
  | 7, 5 => 0x1c429008018841480400000000000000000008000240a90080000000000008082a4020000000000000004a88200000000010000019020a000000000200310809008000605480400c418a4020006815201000000000480000018410000000000400454022010001c091008000e404804002c02a402000580a201000000a8820000000001c000000000200000000070001c0310080000000010000310a4020000000005
  | 7, 6 => 0x2124a9008014c310814000020220a000000210400024401008000030441000000000040000000002000000a8808000e048804000000001000000000020001c0a9008008505480400000000100001880201000000908200000000024000c81440200000061040012a4010080000038410000c80c4020005904201000002088280000000024000010820a000000000100102051008000a454804000d12a402000000e105
  | 7, 7 => 0x4800000000200000000010000010c105000000000180000000004000001c20a00001411040000000000800000000140007100402002550d2010010a4010080000038410000312a402000008010400000000008011825480400000000040000000008000000508280000058414000002c20800000000010000c64900800c51008040000000008001001220100000030828000000001c00000142080000000004
  | 7, 8 => 0x180000000004002012a4020003895201003002a90080000000000008c12a40200000000070020a201008000000001000c012a402000001210500000000028000002841400050044020000000005000000000400000000018006298840200038c92010001c2090080000058414000000001000000c5104000000a8820010c434804000010820a0061095201000008408200000000008000018220800000c1104
  | 7, 9 => 0x400000000020000c81440200000c0105000000308200000000020000001c208000000e1050000009082800000000100000000006000000a101000000a88200180214804000001420200038062010021040100800000000200000024208000000e10500004091008004002880400000142080000000004001920a90080000000004000010820a0010415201000008088280000018414000000c20a0000000002
  | 7, 10 => 0x2020910080000314410000000000200000000090002403100800190288040000000002000000e104000006088200012254804000029820a0000000001000000000480000310414000010820a00000000070012a4010080000000004008c12a402002041620100000620828010820080400000000040000000003003108690080188314804004212a40200018952010000000001000c920080400000242020001815201
  | 7, 11 => 0x2c011008000000000c000012a208000689520100000a608280000048410000000001000058022010030a861008000000001c00000000100003880201000006288200000304410000020220200000801050001c09100800000000040042824402000000000500000000038001a05480400000000040000141104002304a90080000310414000002c20800000151040001c4a90080000000010000702a4020000000004
  | 7, 12 => 0x80180414804000000001000000c5104000000108080012200804000000420a0000006104000000000100000000020000000000a00260152010020a2010080016100804000c8144020000000009000000000100000000000002012a402003609520100000000008000a0588040000000004000280220100000050820000000001c000000000800600952010012a4010080000310414000712a4020004815201
  | 7, 13 => 0x30820000000000400000000060001812201000006088200000254410000001c20a000189520100000420828010825480400000000040000000009003084a9008000003841000c0a184020004895201000006208280188314804000002c20a0006815201000000000100115100804008c12a40200000000000002464900800410488040000000002003609520100000050820000000002400ca8804020046095201
  | 7, 14 => 0x380000000024000312a40200000121040000007080801050188040062804402000000e104000000000480002018804000000c20a006210d20100000030808000e04880400c021a4020062101201000000708280000430414000010820a000000000300000000000000010441400000000120061095201002304a90200000000008000000c20a0003806201000000908200188404804000002c20a0000000008
  | 7, 15 => 0xb00a9008000e254804000502c4020046095201000000000300000210414004292a40200000000020020a0710080000000004000c814402000380220100000000040000000001c00000000080000016104000006088200000104414000702a402003140a2010000c0510080000000018000b0044020000016104000244a9008000000000800001822080004815201002024a900800d825480400000000040046095201
  | 7, 16 => 0x344a9008000000001c000000000a0062105201000aa051008000000000400000000000061095201000000000080000404414000001420a00425082010000040080801050548040000000004000380a201000000a8820000000000c000002c2080000000001000000908280000404414002a804402000001210400000000018000000002400091004020000041105000000000180000430414000000000200000c8105
  | 7, 17 => 0x8088280099054804000510040200314402010020a82100800003104140000024202000000000100000000010000032041400000000040002802201000000000200000000008000002420a00254802010001c821008000010441400000000000036095201000004a882000000184100082900402000000000200032031008000042041000000000040000000002000000000080000000000000502a4020000080103
  | 7, 18 => 0x2c0310080000310414000012a2080000000002003084a90080016100804000312a4020000000002000000000200000028410008621a4020000000002000006008280195100804000002c20a00000000000000000001000000484100000000008000000000100000070820000000000c00000000120000000004001906490080118254804000000001200410152010000000004000c925480400000000100010495201
  | 7, 19 => 0x300649008000000001c00000000040000002104000000308200019028804000012a2080003812201000000000100000058404008c01c40200000841050001c0b10080000000018000002420800204062010022a0310080000028414006c92a40200621012010001c4a90080000000008008410040200000d51010001420100800000000240000000000001010d20100310829008000025441000c0a184020031416201
  | 7, 20 => 0x40000000000000000000040002802201000000b08280000530414004a9004020005802201000000000100012254804008282440200000000020001c4090080000028410000722a40200008122010000009082800d8254804000000c2080000000005000320310080000000020000000000000000801050000020882800000000040000000010000000000300310629008000031041400000000020000000003
  | 7, 21 => 0x5082000c531080400ca8804020000000006002320510080185430804000000000c00000c1104000000000200000104414000100c402000000a104000b00a9008000a058804000010820a0006815201000000000400000000008000001c20800000c810500000000018000000001400000802080000100104000000000100000000010008c12a4020000000004000240510080081054804000b100402000000a105
  | 7, 22 => 0x800000000240000000000000000a10500032031008000e008804006c12a402006050c20100000050820000040441400ca900402002600220100000070808001a25480400c420a4020042508201000000b082800c5100804000000000a00000000000000c2010080000210414002c02a4080000000008000000908280000000014000000000200000c4105000000000200000400404008a9004020061095201
  | 7, 23 => 0x300629008000000001800000000080000041105002304a90080055100804008481440200000c410500004869008000000001c008c12a40800000000040018a201008000000001000c420240200038402010021284100800c8324804000000c2020000012104000000000080000304410000010820a000000000100000000010000005441000848044020000000001001300a9008000000002000c292a4020005840201
  | 7, 24 => 0x400000000010000712a4020005812201000000000200000254410000000000600000000030002c01100800000000080000210208000489520100000840820000000000400000000080000000008000004a88200000058410000521a4020000101105000008408200184254804000028020a0000000003000008088280000000008000000000c0000000008000b00110080000038414000002c2080000000000
  | 7, 25 => 0xb0071008000000002000000000040041495201000000000000000000004004082440200008952010022a0910080019028804000002c20a0000000008000000000100016018804000000000a00008062010000003082001884348040000000000006540a201000004008280000254410002c02a4020002816201000000000080000000008000018820a000014c105000000000300108200804000018820a0002840201
  | 7, 26 => 0x13001100800000000200000000004000000000200000000010000000001c00000000000000141104000000000100000000024000702c40200000121040001c0110080000000014000001c2080000000001000000308200000000008000001c20a000000a104000b205100800000000040000000006002100a201000140310080000058410000d12a402006210520100108429008000000000800000000100036095201
  | 7, 27 => 0x608820001643480400000000040000108104000140a90080000500414000102440200000000070030a8610080000000008000008220a0000000005003084a90080000000008000001c2080046095201000000000100104254804000008220a000681520100000000040010905880400c092a402000380a2010000000001000c510080400000802080000100104000000000480000000000002c0044020000000004
  | 7, 28 => 0x190649008000005441000000000080042080201000000000080000000000000000c20a0002840201001300a900800000584140000000010000584020100014401008000e028804000029820a000000a1050020a82100800d825480400000000040000006105000000508200040048804000001420a00000951040000000002000000000240000000008000588020100218869008000000001000070044020000000002
  | 7, 29 => 0x40910080184254804000021820a0000000008002100110080000404414000000000000210162010002c031008000003841400000142020000000004000008088280000430404004210a40200000121050000000002000003104040000100200000640a201000000000180000000010006280c402000001210500000000040000002841400000042080016015201000000000400059054804000002a2080000000008
  | 7, 30 => 0x6208280000000014000000001000415042010018a0a90080081254804008c12a40200000121010001c0b100800060548040000000004004244020100000000040009810481400030aa4020000015104000000508200000420410000502c4020000000001000000000100108028804000000000600000000040000007082800003104140000000004003140e2010001c031008000004841400000000060000000004
  | 7, 31 => 0xb0820000000000c006c12a402000000000900000000000000e054804006290040200018802010002c0910080000304410000018820a000009510400004091008000004841000000000040003855201000006408280000000008000000000200000000030030a8610080000320414000100c402000640620100310869008004043480400000000120000895201000340a90080000000020000008220a006150c201
  | 7, 32 => 0x108429008000225480400000042020000000003000000000080000000020000010820a000000000200000000010000e20080400000242080000000005001300a90080000304410002c02a40200001411040002c2010080105410804000000000000038022010010a011008000005441000050244020005880201000148090080000000010000702c4020036095201000000000480000000020000500c4020000000001
  | 7, 33 => 0x1000000000040000210208000009510400000000010000032040400c212a402000000000800000000000000a0548040000000004006548020100000000010000000000c004c004402001009520100300849008010942080400c212a4020001840201000008608280180254804000000000a0046495201000000000200000000010006298840200154802010001c0510080085028804000002c2020000000000
  | 7, 34 => 0x40000a104804000019020a00320c920100000200808000000001c00002002080000000003000008088280000018410000010820a0000895201000000b0828000000001800c418a402003144020100000000030000a200804000000001200000c5104000000000200000028410000002c20a00008c92010001c201008000000000800000000080000016104000140b1008010805880400000242020000000008
  | 7, 35 => 0x2c091008001640480400030144020000080104000000000180000000018000000c20800000000010001c2010080016018804006c12a40200000000020000000004800000184140000080208003141220100000000028000000002000000000100004806201000000b08280000430414004a814402000000000000000000040000020042000c421a4020000000005000000708280000000010002c004402003240a201
  | 7, 36 => 0x4a8820000010441400000000100015412201000000308200000038410000702c40200000000080002c42900800000000040000082212006540a201000000000080000000004000008020c000000000800000050828000000000c000702440200001081040000000002800002104140000000010000000a1040001c0110080000500414000010820a000000e105000000000080000000010000018820a000000e105
  | 7, 37 => 0x21020100800000000240000000012000081220100032051008000000000c00000242080002815201000000000000019018804000029820a000000000900000a608280000054410000000000000000161040000005082000000000040000182208000000a10100000000008000005841000000000120000000002000000000000000038414000902a402000010110500000000040000000001000070144020000895201
  | 7, 38 => 0x400109038804000000001200320c92010002c6490080016104804000000000e0000000009000000000280000000008000321a402000001210500000000018000a2008040000000004000014c105000140910080016200804000000c2020000000006000000b082000000000040000100200000000000400000000048000000000400091004020001840201002120310080000000008000000000c0000095104
  | 7, 39 => 0x4a88200109200804004288040200000000080002a869008000040441400000000040000000008000000b08200000000004000000000a0000000007000008408200000000018000020020800018162010032a4010080040048804004c00440200000000020001c8690080188414804008482a4020000000001000006008280006100804000000000800100952010018a6210080180254804000018a2080000000008
  | 7, 40 => 0x40000204880400000000040000080105000000000100000000024000c80c402000000000100000620828005800880400000000100000000000000000908200080434804000002c208000000000900108429008000000000c0000000000000014c105000000000380000028410006292a40200000000060000c4a9008000e0588040000000004000000000000000a08820000000000400000000020003840201
  | 7, 41 => 0x806490080000028410000021820a000000000100000000008000a048804000000000000210152010000c0a9008000000001c000b1004020000000002000000000100000000000000000c20a0000000002000000000100000048410000b02440200000000030000000004800002004100000000004000000000000000a608280000000000000010820a00038952010001c421008000e018804002c02a4020000000001
  | 7, 42 => 0x80000080100000044a90080000000004000008220a000000610400000000020010500880400000000040000006101000804a9008019502880400000000080000041105003004a9008000e02880400000000020000000008
  | 8, 0 => 0x80000018404000000000a000000e101000000508080000404404000000000400000000050000000000800003544040000210202000000000400000030808000000002400000000080000000007000006408080000000020000000000a0000101101000000000200000000000000001c202000009510100000820808000000001400000000000000012104000000000080000000004000000c202000010c101
  | 8, 1 => 0xa880800004044040000100202000000000100000070808000021041400000000040000015101000000308080000320404000000c202000000e101000008488080000214404000002c2020000041105000000000200000048410000022a2020000012101000000000200000000024000001c2020000016101000000a8808000000000800000aa202000000000000000000000000000001000000000080000000002
  | 8, 2 => 0x48000000000c0000000012000000e101000000000180000028404000002420a0000000005000000000200000000024000000000a000008010100000000020000021040400000000000000002101000000000280000000024000022a20200000161040000040080800000184040000000010000009510100000050828000000001000000142020000040101000000000200000000010000008220a0000040101
  | 8, 3 => 0x3080800004304040000000008000009510100000000040000000840400001002020000040101000008a88080000000014000001420800000c41050000042880800002544100000080202000001210100000050808000000000000000000040000000005000006208080000210404000002c2020000015101000000108080000000008000000000a0000000002000006088080000000004000000000a0000101105
  | 8, 4 => 0x6488080000000014000000000a0000012101000000000100000354404000012a20800000021010000009080800000544040000000010000000e1010000000004800000544040000000002000009510100000420808000000000800000242020000000009000000000200000000010000002c202000000a101000000000280000404404000002420200000c9101000000000080000304410000000c2020000000004
  | 8, 5 => 0x90808000000000400000000080000016105000000b08200000000014000012a202000000000100000000008000005840400000242020000000000000000b0808000000001400000000080000041105000004008080000038414000000000800000000030000007080800000000040000212202000010510100000030828000002840400000000040000000004000000b08080000000010000002a2020000000008
  | 8, 6 => 0x80882800000384040000000008000000000300000000000000000002400000000080000000005000000000100000000014000002420a00000c110100000408808000000000400000000040000000004000000508080000000010000020a2020000000004000008088080000000024000010220200000000050000003080800000384040000000004000010c10100000000008000002841400000142020000000004
  | 8, 7 => 0x4008080000048404000018a2020000095101000006a88080000000014000000000800000c4105000000308200000154404000000000400000c510400000648808000000000400000000100000016101000004a88080000000010000002a2020000000005000002008080000420404000010020200001041010000000002800000000240000000008000000000800000000048000000001000000000040000000004
  | 8, 8 => 0x6088080000028404000001c2020000000009000000a88080000018410000000000e0000000000000008288080000000024000000000a000000e101000000000280000100404000021020800000c81010000000002000000000080000014208000000e10100000428808000000002400000142080000000004000004a8808000010440400000aa202000000610100000200808000025440400000000020000006101
  | 8, 9 => 0x8688080000000008000000000200000841050000000002000000584140000000000000010c10100000000020000000001400000000080000000004000000308080000304410000000000a0000080101000002008080000038410000002420200000801010000007080800000084040000000004000000000900000000020000000001400000000080000095101000008688080000038404000000000a0000015101
  | 8, 10 => 0x8288080000000008000000000800000c9101000004a88080000028404000000c2020000000001000000b0828000000002000002102020000002101000000b08200000000004000002a202000000000400000000008000000000400000000040000002101000000b08200000000020000000000a0000000000000000a88200000254404000001c2020000000001000006208080000000008000000000a0000012101
  | 8, 11 => 0x4840400000000040000000004000000000080000000010000002a2020000000009000002a8808000004840400000242020000000004000000000080000038414000000c2020000000006000000000480000000020000001c20200000151010000084080800000000240000108202000000e101000004a8808000000002400001aa202000000000200000030828000002841400000142020000000009
  | 8, 12 => 0x848808000000002000000000000000016104000000000480000000014000020a202000001210400000000020000043440400000000080000000005000000a8808000025440400000000040000006104000000000200000000010000000c202000000000500000848808000000001400000000120000000008000006408080000038404000010a202000000000800000000008000000002400000000120000000004
  | 8, 13 => 0x7080800000000100000082202000000000800000408808000000000400000242020000000000000000b0808000000001400000000080000000002000000000080000000004000012a20200000c110400000000020000005440400000000080000000004000008408080000000000000000000a0000000009000000708200000200404000000c20200000000050000000002000000000240000014202000000e101
  | 8, 14 => 0x4008080000320404000018a202000000e10100000428808000000001400000142080000115101000000000200000028414000000000a0000000008000002a880800000384140000000008000000000200000000028000041040400000000020000015104000000000080000054404000002a20800000061010000062080800000000100000100202000008010100000208828000001841400001aa202000000e104
  | 8, 15 => 0x7082800001004040000100202000000a10100000090808000000002000000042020000000005000000b08080000000000000002a20200001011050000042080800002544040000000010000000000400000000020000000840400000000000000012105000004a8808000000001400000000000000015101000000000080000000020000002420200000c910100000000020000031440400000000120000000005
  | 8, 16 => 0x508080000058410000000000a000001210500000000020000000001000002082020000012104000006208080000000014000000000a0000012101000000000100000000014000010820a000000000800000000028000042440400000000040000000005000000000280000254410000018820a0000000004000000000300000028404000000000800000401010000064082800000000100000000008000000a104
  | 8, 17 => 0x2008080000410404000001c2080000012101000000000100000000000000002c2020000006101000000a8808000021040400000000120000115101000000000480000000010000000c2080000000009000004088080000000014000000000800000061040000064880800000000200000082202000001210100000000020000000000800000000040000000004000004a88080000000010000000000a0000000002
  | 8, 18 => 0x280000054410000010820a000000a101000004a880800000000040000000002000000210100000628808000042440400000000080000000002000000000380000018404000000000e000008110100000608820000000840400000142020000000008000000b08280000000010000021820a0000000005000006088200000038410000012a2020000000001000000000480000000010000002c2020000002101
  | 8, 19 => 0x5080800002544040000000008000010c101000000708280000104414000000000a0000040101000000000280000000024000000c2020000002101000002a88080000204404000000c20a000010d101000000000280000000010000012a2080000000001000000000000000254404000002a202000000610100000000040000002840400000000000000015104000000000000000028404000000000a0000000000
  | 8, 20 => 0x240000000002000009510100000090820000000001400000000040000016101000000000400000054404000000000800000c510100000070808000000000800001822020000041101000000000480000000010000000000a000000a105000000000280000058404000001c2020000000004000000000280000000024000000000a0000101101000000000100000000004000000c2020000104101
  | 8, 21 => 0x6208280000000024000000000400000951010000005080800004044040000000000000000000000000000000000000000400000042020000000001000000000280000200404000000000a0000000009000000108080000000018000000000400000000050000040080800004044140000000010000000000500000000020000004841000000000080000012105000000b0808000000000800000000080000015101
  | 8, 22 => 0x2008080000018410000021a202000001510100000050820000010040400000000000000006101000000508280000000020000000420200000000010000060880800000000080000000008000004010100000000028000000001000000000040000012104000002088280000000014000002c202000000000900000000020000000001000000000000000000004000000000100000000024000000000a0000000004
  | 8, 23 => 0x4a88200000000000000002c20a0000000005000000308080000104404000012a208000000000400000000020000002840400000000040000000005000000000380000254410000002c20200000c110400000000028000003841400000000040000000005000000908080000038410000020220a000000000400000010808000000001000000242020000000005000000308280000048414000000000a0000000005
  | 8, 24 => 0x6288080000058404000000000a0000000004000000108080000000010000000000c0000000002000006088200000038404000002a2020000000002000000000200000000014000001c2080000000004000008288080000048404000001c2020000015104000000000200000000008000000c202000000000900000428808000000001400000142020000040101000006208280000210414000022a2020000006104
  | 8, 25 => 0x100000000000000002c20200000000090000000002000000000140000000012000000000400000200808000000002000000000120000000000000000908080000028404000002a2080000000004000000000280000000010000020220a000000e1010000000000800002004040000014202000014c105000000000200000008404000021a2020000000004000000908080000254404000000000200000c4101
  | 8, 26 => 0x21020200000951010000000001000000584140000000004000000000400000000020000002841000000822020000000006
  | 9, 0 => 0x400000000020000000001400000000020000000001000000000200000000004000000000200000000010000000000800000000100000000002000000000100000000008000000001400000000020000000001000000000280000000004000000000200000000010000000000800000000100000000002000000000400000000028000000001400000000020000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_94 roots_94 6 s ws hint
  | 1 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 2 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 3 => checkCutEntry dom_110 roots_110 6 s ws hint
  | 4 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 5 => checkCutEntry dom_63 roots_63 8 s ws hint
  | 6 => checkCutEntry dom_62 roots_62 6 s ws hint
  | 7 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 8 => checkCutEntry dom_109 roots_109 6 s ws hint
  | 9 => checkCutEntry dom_111 roots_111 7 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_109 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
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
private theorem z6_160 : ∀ i, 160 ≤ i → i < 168 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 160 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 168 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160))))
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
private theorem z7_912 : ∀ i, 912 ≤ i → i < 922 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 10 912 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 922 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split z7_112 (range_split z7_128 z7_144)) (range_split (range_split z7_160 z7_176) (range_split z7_192 z7_208)))) (range_split (range_split (range_split z7_224 (range_split z7_240 z7_256)) (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320))) (range_split (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384)) (range_split (range_split z7_400 z7_416) (range_split z7_432 z7_448))))) (range_split (range_split (range_split (range_split z7_464 (range_split z7_480 z7_496)) (range_split (range_split z7_512 z7_528) (range_split z7_544 z7_560))) (range_split (range_split z7_576 (range_split z7_592 z7_608)) (range_split (range_split z7_624 z7_640) (range_split z7_656 z7_672)))) (range_split (range_split (range_split z7_688 (range_split z7_704 z7_720)) (range_split (range_split z7_736 z7_752) (range_split z7_768 z7_784))) (range_split (range_split (range_split z7_800 z7_816) (range_split z7_832 z7_848)) (range_split (range_split z7_864 z7_880) (range_split z7_896 z7_912))))))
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
private theorem z8_512 : ∀ i, 512 ≤ i → i < 515 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 3 512 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 515 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112))) (range_split (range_split (range_split z8_128 z8_144) (range_split z8_160 z8_176)) (range_split (range_split z8_192 z8_208) (range_split z8_224 z8_240)))) (range_split (range_split (range_split (range_split z8_256 z8_272) (range_split z8_288 z8_304)) (range_split (range_split z8_320 z8_336) (range_split z8_352 z8_368))) (range_split (range_split (range_split z8_384 z8_400) (range_split z8_416 z8_432)) (range_split (range_split z8_448 z8_464) (range_split z8_480 (range_split z8_496 z8_512))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 38 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 6 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 38 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282366920938392351104391981234651136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [4, 10]⟩, ⟨.and, [5, 11]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [1, 13]⟩, ⟨.or, [12, 14]⟩, ⟨.and, [3, 15]⟩, ⟨.or, [9, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_106050__k11_aux

theorem PEqualNP.Outside.V_meta_106050__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938392351104391981234651136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938392351104391981234651136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_106050__k11_aux.upper, PEqualNP.Outside.V_meta_106050__k11_aux.lower⟩
