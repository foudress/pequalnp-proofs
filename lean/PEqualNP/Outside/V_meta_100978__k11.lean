import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_100978__k11_aux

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

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xeecceeccc000c0000000000000000000eecceeccc000c0000000000000000000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfff0aa00ff000000f0f0000000000000fff0aa00ff000000f0f0000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffcccccff00c000f0f0000000000000fffcccccff00c000f0f0000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffceeccff00c000f0f0000000000000fffceeccff00c000f0f0000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_111
def pairsG : List (Nat × Nat) := [(14, 78), (15, 79), (34, 98), (35, 99), (38, 102), (39, 103), (41, 105), (42, 106), (43, 107), (45, 109), (46, 110), (47, 111), (66, 98), (67, 99), (70, 78), (70, 102), (71, 79), (71, 103), (73, 105), (74, 78), (74, 106), (75, 79), (75, 107), (76, 78), (77, 79), (77, 109), (96, 98), (97, 99), (97, 105), (100, 102), (101, 103), (101, 109), (104, 105), (104, 106), (108, 109), (108, 110)]
def r1sG : List Nat := [14, 15, 34, 35, 38, 39, 41, 42, 43, 45, 46, 47, 66, 67, 70, 70, 71, 71, 73, 74, 74, 75, 75, 76, 77, 77, 96, 97, 97, 100, 101, 101, 104, 104, 108, 108]
def r2sG : List Nat := [78, 79, 98, 99, 102, 103, 105, 106, 107, 109, 110, 111, 98, 99, 78, 102, 79, 103, 105, 78, 106, 79, 107, 78, 79, 109, 98, 99, 105, 102, 103, 109, 105, 106, 109, 110]
def mpG : Nat := 0xfffffffff
def pool6G : List Nat := [111356915830370, 84969039422030, 111373993271913]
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
  | 0, 0 => 0xffc000ffcf03fc0fc3ce383ce330007bfdbf0db672b6affffff000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffe56bffcf93fd4fc3ce3abce33a6dfbfdbf5db672b6afffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 36 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 36 (i % 8)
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

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_111 == dom_111) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_111 goalM u ys) : RunD dom_111 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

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

namespace S_125
def pairsG : List (Nat × Nat) := [(20, 52), (21, 53), (24, 88), (25, 89), (28, 60), (28, 92), (29, 61), (29, 93), (36, 52), (37, 53), (41, 105), (44, 60), (45, 61), (45, 109), (48, 52), (49, 53), (56, 60), (56, 120), (57, 61), (57, 121), (72, 88), (73, 89), (73, 105), (76, 92), (77, 93), (77, 109), (80, 88), (81, 89), (84, 92), (84, 116), (85, 93), (85, 117), (97, 105), (100, 116), (101, 109), (101, 117), (104, 105), (104, 120), (108, 109), (108, 124), (112, 116), (112, 120), (113, 117), (113, 121)]
def r1sG : List Nat := [20, 21, 24, 25, 28, 28, 29, 29, 36, 37, 41, 44, 45, 45, 48, 49, 56, 56, 57, 57, 72, 73, 73, 76, 77, 77, 80, 81, 84, 84, 85, 85, 97, 100, 101, 101, 104, 104, 108, 108, 112, 112, 113, 113]
def r2sG : List Nat := [52, 53, 88, 89, 60, 92, 61, 93, 52, 53, 105, 60, 61, 109, 52, 53, 60, 120, 61, 121, 88, 89, 105, 92, 93, 109, 88, 89, 92, 116, 93, 117, 105, 116, 109, 117, 105, 120, 109, 124, 116, 120, 117, 121]
def mpG : Nat := 0xfffffffffff
def pool6G : List Nat := [84787711259736, 49603876050996, 84856161186921]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf2d1af56
  | 6, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x33003300330033003300330033003300cccccccccccccccc00000000000000033333333000000003333333300000000cccc0000cccc0000cccc0000cccc000303030303030303030303030303030308888888888888888888888888888888b3003300330033000000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x23c8d6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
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
  | 0, 0 => 0xf003ff3cfcffffff00000fff000fff00f00fc0fc0ff0cef3803bf3c0dcb6cb6ca0f003f00000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xaf55fff3cfcffffffa24acfffa24fff53faafdbfdbff5cef385fbf3c5dcb6cb6caaf55ffa24ac
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 44 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 44 (i % 8)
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

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)]]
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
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
def pairsG : List (Nat × Nat) := [(14, 78), (20, 52), (22, 54), (24, 88), (26, 90), (28, 60), (28, 92), (30, 62), (30, 94), (34, 98), (36, 52), (38, 54), (38, 102), (42, 106), (44, 60), (46, 62), (46, 110), (48, 52), (50, 54), (50, 114), (56, 60), (56, 120), (58, 62), (58, 122), (66, 98), (70, 78), (70, 102), (72, 88), (74, 78), (74, 90), (74, 106), (76, 78), (76, 92), (80, 88), (82, 90), (82, 114), (84, 92), (84, 116), (86, 94), (86, 118), (96, 98), (100, 102), (100, 116), (104, 106), (104, 120), (108, 110), (108, 124), (112, 114), (112, 116), (112, 120)]
def r1sG : List Nat := [14, 20, 22, 24, 26, 28, 28, 30, 30, 34, 36, 38, 38, 42, 44, 46, 46, 48, 50, 50, 56, 56, 58, 58, 66, 70, 70, 72, 74, 74, 74, 76, 76, 80, 82, 82, 84, 84, 86, 86, 96, 100, 100, 104, 104, 108, 108, 112, 112, 112]
def r2sG : List Nat := [78, 52, 54, 88, 90, 60, 92, 62, 94, 98, 52, 54, 102, 106, 60, 62, 110, 52, 54, 114, 60, 120, 62, 122, 98, 78, 102, 88, 78, 90, 106, 78, 92, 88, 90, 114, 92, 116, 94, 118, 98, 102, 116, 106, 120, 110, 124, 114, 116, 120]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [50707631855668]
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
  | 0, 0 => 0xffc0003fff80380fe00fe01fe1e007e3c787e466f18601dde700331df36ee57ffffff000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffea117fffa9bd4ff28fecdfe9e15febc787e566f19657dde72af33df36ee57ffffffa93359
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

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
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
def pairsG : List (Nat × Nat) := [(14, 78), (15, 79), (20, 52), (21, 53), (22, 54), (23, 55), (24, 88), (25, 89), (26, 90), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (34, 98), (35, 99), (36, 52), (37, 53), (38, 54), (38, 102), (39, 55), (39, 103), (41, 105), (42, 106), (43, 107), (44, 60), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 52), (49, 53), (50, 54), (50, 114), (51, 55), (51, 115), (56, 60), (56, 120), (57, 61), (57, 121), (58, 62), (58, 122), (59, 63), (59, 123), (66, 98), (67, 99), (70, 78), (70, 102), (71, 79), (71, 103), (72, 88), (73, 89), (73, 105), (74, 78), (74, 90), (74, 106), (75, 79), (75, 91), (75, 107), (76, 78), (76, 92), (77, 79), (77, 93), (77, 109), (80, 88), (81, 89), (82, 90), (82, 114), (83, 91), (83, 115), (84, 92), (84, 116), (85, 93), (85, 117), (86, 94), (86, 118), (87, 95), (87, 119), (96, 98), (97, 99), (97, 105), (100, 102), (100, 116), (101, 103), (101, 109), (101, 117), (104, 105), (104, 106), (104, 120), (108, 109), (108, 110), (108, 124), (112, 114), (112, 116), (112, 120), (113, 115), (113, 117), (113, 121)]
def r1sG : List Nat := [14, 15, 20, 21, 22, 23, 24, 25, 26, 27, 28, 28, 29, 29, 30, 30, 31, 31, 34, 35, 36, 37, 38, 38, 39, 39, 41, 42, 43, 44, 45, 45, 46, 46, 47, 47, 48, 49, 50, 50, 51, 51, 56, 56, 57, 57, 58, 58, 59, 59, 66, 67, 70, 70, 71, 71, 72, 73, 73, 74, 74, 74, 75, 75, 75, 76, 76, 77, 77, 77, 80, 81, 82, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 96, 97, 97, 100, 100, 101, 101, 101, 104, 104, 104, 108, 108, 108, 112, 112, 112, 113, 113, 113]
def r2sG : List Nat := [78, 79, 52, 53, 54, 55, 88, 89, 90, 91, 60, 92, 61, 93, 62, 94, 63, 95, 98, 99, 52, 53, 54, 102, 55, 103, 105, 106, 107, 60, 61, 109, 62, 110, 63, 111, 52, 53, 54, 114, 55, 115, 60, 120, 61, 121, 62, 122, 63, 123, 98, 99, 78, 102, 79, 103, 88, 89, 105, 78, 90, 106, 79, 91, 107, 78, 92, 79, 93, 109, 88, 89, 90, 114, 91, 115, 92, 116, 93, 117, 94, 118, 95, 119, 98, 99, 105, 102, 116, 103, 109, 117, 105, 106, 120, 109, 110, 124, 114, 116, 120, 115, 117, 121]
def mpG : Nat := 0xffffffffffffffffffffffffff
def pool6G : List Nat := [65005593453108, 85037758898766, 82717568808024, 42152074238260, 119117920037218, 84986420147278, 119122619348056, 82665761420393, 63970506398004, 95859900953698, 111374263015529, 61694173733684, 82597511705678, 82838735631704, 118872601944664, 82717300372578, 94756094424418, 111356915830370, 118876899849560, 65005595217460, 51811489503284, 84864784675945, 65074312993076, 111417011361844, 82838735893592]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 14
  | 6 => 446
  | 7 => 2382
  | 8 => 1327
  | 9 => 64
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xe4688969decb1860d7d1f856d65d3b40c6494a81c2d00fd76aae3b7035cc90312e3e19e62cf2ba052a80fc972043bc2a1ea04f361a254f3c
  | 6, 0 => 0x2383dbf12326d94b23068726223c27f4217b1e8d2017874b1f0b491e1dfa4e5d1dee37bb1d178c511d09eee71c54db261bd8e0cd1ae710781a7dc82a18f3c42818aa20c117f6bf5a1714d63a16ee493b16e6837416b9ceba169515e6145f84c0142cf698140a285c13ffbd0f13fd840713ef45f213de1fc9133958aa131c2410123f87e111cc76e711362eb1101dc71a0f295bfd0ea4666b0dfdc9e40db6a65d0b21d55c0afd6ddb0ac37812097b9ba3090aa74a08bff74b084bc9f2077eb0bd0549c06c051015dd04c1f8bd0493a314047c4d100466fa42041c488303eb20ac03cabfe003c07d4e0239c64c021f9dbc01c6b552017ab00b0166335400bbd0e5
  | 6, 1 => 0x49cbd2f7491f085648d8159447022a4746afa9ab4653b9b34646170d461001e7445c0c24444f54574441ba7744257aef42fc3e0840c700493faaf09a3f8ac88b3f3d903c3f0116653ec959fc3e6bdf3b3b6e416039fe346c39a3bab139a19661386e5ce637e1ea7f37681ecc37552c303701c37135c26700354d4bbe34e3dcaf3485aa12346b9a7a344316173310d8b732e0b8db3225bfe73211508031ab916e31436cb13142d32430d6b87e2fda22242e2a1c682debadaa2d94106d2cec23da2c68bdbf2c56322b2c554b2b2c0753bf2acc9de82a70458b282cef9a2816ec2927d9ee2b269d9c5425d2a5a02592bdf7254b6d9d2522590325023ac523976c19
  | 6, 2 => 0x7263bfc2723fdf1a713ac3f9711096da6fecf7ca6fdf89c66f4d82696f2620596e7e028a6e4065b26ca8a16d6c39e2526b1a143a6a57a6bf695afc9d68a0861a689764df67a1983466b398d16633502565ca3b6d657cbedd64ae7cd260ccbe3a600fc13a60066f0f5fe6913e5f503b0a5ed340b95e6c68e65e0cd01e5bb4ebf35b4f67085ab6fbef5a3a6be4594311d4591270ca5909163058f51d0e58af88635896577c585e83735622dfa25549e79b53b11752538e8b235339feb952e8ea6d52db392751ef9e5651c871dc512e35cf50c2a47750b57b714f67317b4f434f184dd36cce4dc56e354da03f984c163b964b73177a4a722e714a40d3f54a219f00
  | 6, 3 => 0x8fea71078fdea9848f2ea8118e7bc27b8e73126c8e22395b8d8f95dd8cf978fa8cdb9e198cd45e178c7097fd8c17e1c88bd1ffd18b72df238b25fc2b8a2145cb89f7d1be8946f2e7890e09fe880dcdf88782bddc8732e83887193fc286074a9885b60a38852873e2850085268461fe8e84187b83836b2d9e8253d980812efffb809d9653808a3fa37f6d558d7f54d1e87eeced897e7e89fa7e5d5d2e7e193f567d5803057cfb40037ce3924f7cd0a2357c5d8ef37c4178027c20e0af7c1e34a67bea158a7bd68ede7bcac8437bbef55c79f7e39a79dfb3f679dcffc279d3966c789afcba783c42b577e0b53877a671057747ab737603d7077457dfdf72ee8c7c
  | 6, 4 => 0xb7ac179cb7567ed5b5e4d07bb4d72856b4b1ba39b4a46f24b4787f69b392eba2b36cc8c7b33c4a78b1c02771b0b441d2afeaaa2bafd872eeaef9064cae9bd81fae723600adf4fb33ad812c23ad4c80a8acc9f550ac92f09aac887f43ac6f287fab85b20eaac8e873aa8ffddcaa76cdb4aa72edc9aa6a22e1a9e0ef06a7da6ba6a66b8f6ba6105696a5c9bdffa5625688a53af67ba4d61e64a3d9c7d9a3640776a34746ffa3020134a2c9cf7aa2323886a219fa78a10f204ba06331889f1b000f9e9b7b749bb074d59a704953998800d7993e5d9c9718e6699625d45f94c53d639436e0d0929862959266a6f9911513b9906ab60a905c76c2904d10a48febfa52
  | 6, 5 => 0xd7ff5deed7b84166d6fc3f47d6e1423dd6cded7ed6b38245d5cf7c80d539bd9ad47d3dc6d449a3e3d4422f30d4290501d3f17004d34035b4d2f128e8d1ed9e6fd195ad5cd12d4ba0cff07eabcfa39cbdcf8a878ccf3d774dcf355808cf312c41cea51bc2cd92c0c1ccf5e60bcb78c11aca66455bc951df52c8f319c0c8a47e6cc82c2ed6c6e971cec68c3d0ec5cbd982c57362dbc5024fa1c4c4167cc4378b27c41c6b72c407723ac405e489c387725bc383f280c2b52095c2247d94c21c1dcec1ec04e1c1cd65ecc11ed75ac115d336c0b98036c07a7d8fc0799cbdc001035dbd171af1baa66940b96108cfb94e09f7b917ea7ab9172830b89c60b2b880a789
  | 6, 6 => 0xfed3f6a6fe8895b6fe010d0dfdc7b43cfdbca722fd3e00d1fca3a56ffc9cba2bfbcc7433fa427031fa21ddacf9c61795f892b545f808a852f745ed34f6e2e917f61155def600675af490ecd5f48751dcf2899314f24d96d4f1ffe195f0ec8ed8f06f46d9f066752af002b6e6eeebb615ee8b5526ee4aa60cedf48bd6ed265bceec266b17ec160c32ebfb2b3feb44f827e99a75fbe86049dbe7f99fc4e7d79c75e7ac0757e704dad0e60aac35e5a9c753e595ed11e53f7f2fe43e08cee3ef3edce3df57a6e2c08206e15cd18fe0a272b6dfcae0e0df68e9fddf4548b4dd17ce62da94d0ddda942eefd9419791d926985fd9095ab9d89fcd77
  | 7, 0 => 0x7afb533076ca8b50758499e0752c675072f7f9a071d76d306eb5efe06e6a5af06e51c2a06931115067fba6506702c4b06477840061fa530060dadcc05f4b6be05d95f52056c0a580553aae6054191a1052519cc051015dd04fb8a0104f7dfb104e2684b04d04f7504c274a204b784ae049cc46f049c212e048b09aa044817e303f8ce1903d14905038237f103688d65034955b5034602490341c1ad02f6077a02e3c52702d6b59702c0323a02af43b602a5da07029d95b702884e51023627df01f3334801e3fbdb01db182601d9bbc601c8edaf01c0a2e701b90754016987a1016262400104198300ef0bbb00e3454100d8554d00bd337000828467002483ea
  | 7, 1 => 0xc902a490c6403fc0c5d80320c5937bf0c5693820c52c6710c51f0e90c18f2de0c00dc9d0bffd62a0be626c50bda75390b9faaee0b918e6c0b5267ab0b4507a70b4428630b37ca880b35b8ad0b21d55c0aef37990aec1de60ad222a80ad0f4b90ab2fe060a91bd830a6e173a0a5779500a4627ff0a448bfe0a3ba75e0a35e04f0a3338700a16031a0a03363809f759ae09ecdd2d09e8b8d709e56f4409e03d6509bd396809af755a09928d3a0975d7d209380fd4092e377c091053d108ff05a508d2564308aec669089a90f10891d3ec08809e49087b95a0087b508f0877c8980877477e085b41480853a23f0827c1c5080ed28007fc343f07c812d807b3f6a5
  | 7, 2 => 0x13f1825713e7346713db80c413cca60e1399e5af138e48961385109f137d159a13675ed81361064e13525e141339c75f12e3be4f12e1a7ed12aab171126d9114124bebdf124b489e124a94ac12373fbc122445001200980a11d845c511bef23911baf47f11a7f5891184775f1170a814115dfbf9110d860010ffcc9c10cb24df10c2f50510a7616c10a1038e1092fa6510820ec2106f59aa1050cf8710215d4f1019d1a60ffd77280ff63e310facef040f51ff090f4dab8f0f1d5d6a0f050e7a0efe9d130eb4685e0e9bbe830e9ae28d0e7231730e6fa2b50e150fb00ddfc2d80d95e8dd0d8014360d69f8b30d314a0d0cfb183d0cebf57e0cd142340ca67d53
  | 7, 3 => 0x1baa94c31b6db82a1b4ae3291b072cbb1ad7126d1ad303bf1abab8251aa030a61a8af6b41a7d1fc81a1c587a1a156fdb1a0e2ba91a05dbac19edad7f19a37236198d37cb19832d15197b085e195324bb193520121931313f191cc7be190d62d619011df9188ddd571885cd541874ded0184c389d17e67a6017d0b1b817bf34b4179f56e0178e88c917650aec175808f01720c06617115e6916672ff0166030cc1651f1841641208d163d2d17162a77ff1626f008160187df15e7beba15e1007b157da31b156458fb155cd01c1557faf415418abf153bfe36152e33751515822c14e9bf2214e04d8314c20e4a14a2713214929691149189b6146ac20b14260f3d
  | 7, 4 => 0x20b16fa020ae55402095c482208e2214208cfc252086e9f0205b4efb204a08292042ab812014f6c6200418631ff036351fe61bc21fdd55ed1fb56d7a1fb278471fa05fb21f33d85e1f259a1e1ef8e0651ec773911e7ffdba1e6fead41e6fda161e6bce7c1e6a2cb51e5688dc1e50b53c1e502afe1e4bb9171e41514a1e40eba91e2ef8a01df8bd821debdb6e1de9b2d51de50b0d1dbcaf411db1811b1d8e46ca1d79596f1d1043301d0e612b1d01ac191cf6aac91cf51ab41ceaccc41cd9d5571cbc460c1caf01861cadccc41c8e841f1c8014c21c71e4881c355ec21c1edb651c1b4f211c0f84c21c08dc181bfc3ee21bf5e1041be5404a1bbca6341bb52a8d
  | 7, 5 => 0x268b58172688cd3c2682d000267858ab26653d7e265d7657263cde6826399d282634f4c4262dec042604191425fbf88525ea264325d99be225c8bcd825c134f625b1b486259602d125615580255e7f55255a9f6a254d36b0254128a7251ff9a024d1ae5b24b585542491bd392490f636246cacb82465667b245e3bae2457c9732456bfc2244f0573243de989242877e8241e76af23f4142323eb44e023daaaca23b2d78a238c1e28234d752522f80cc922ee679722ebc6ca22cbbd5722bed4602291958e227764612272eecd2271615e22508b89222d056d2220601b21fdaa3a21b8a3e121b89a8621821d1c214ee9ae20fa014820d44a1520c57e8d20b904b8
  | 7, 6 => 0x2bdfc8002bbf38c12bba257a2bb31bf82bb16ccb2b92157d2b895bc02b7c66cd2b7649282b6bd6b12b6264c42b57d14a2b2ee6b12b2caffd2b2191372b03cfe62aff62512adb17f52aafe87f2a9d14172a89d37c2a23497e29e3487529e0b7ed29ce02d529b8cb4329689b07296451fd2959e7a1293cc1c1293a71f92931c02929118cb728fb3b4428f77bf628e7344628cc5aa928b48a2f28a985ec28727a44285c4dd9284d8d95283e1289283432492829122c28063d3827eb5c7527daf61927d4feb727bd0b26279dba68278b7ca527848d53278056112773b8db277030e42757fe68274327e3272ca486270a080326c474c426bde4b626a0a84a2690bff9
  | 7, 7 => 0x32f050173293c93d328181fc327dfa05327acf14327a3587325fc72432574ada323e30763233e70f322ea591321c086431fa49f931e4767f31b11721318250eb312906ef30fc9c9530ea050630e893b330cb4cad30c1874830be63353096061d309341e8306c48762ffe65202fce003c2fc5f1592fbed9f72fa77c282f996bda2f9746aa2f96fda92f60310a2f4f3ae72f3605002f2ce4cc2efc0c8a2edc79862ea2529b2e8eee022e7a9d432e2d98992e2a65232e1b1a982e17c79a2e0e63d32e08965c2dfeff862df7d7e62dd1e7c02dcef4e22d964cd22d8fa4172d8cad8e2d36a8552cf997152cf0b8ef2cc663a72c46766c2c1954252bf013192bef5f27
  | 7, 8 => 0x3af7f12a3adc8da83abcb91e3aafa0d53aad92d93a6dfa2b3a12801f39f0b0df39d003cd39886664395d73d2393e29753904278738e8bcf238b4604b389bd6ff388c8e9338460891381e1c903804dfb937d726b937af075b377e35a037754f5e37246ae437235dc336e0461736c96b7d36c2c61036b1bf2b36ae235836a54b32368c4a3b367e9fd2365c1b033652973f364a85543613f78235fb847f35d8f16f35d32f5835d2ac5935bd0c7535a094a8357a787a35758123352a87163524f82634fd8f9434f5a8ff34ee810e34dbcbf634b1ebf2347febe23435bb9834181b3e33fed9d133aaa62733a2557d338ad150335a973e33444f003315346132fd2d27
  | 7, 9 => 0x417fc094417754764173eeaf416478b34131d7c8412ec8844128b85840fe280f40f24ed140b38b234074f29f406abf2a406732c94062af31405a00c3404f3bbe403d4dc3403878c83fea01423fe461e13fd7371e3fabc81d3fa3419e3f939def3f7e665d3f61959f3f4384b93f3f760b3f0ca2f23ecf05c43ea2494b3e7ea2cb3e7a741d3e7243073e2428083df1af803db5a0413da1925e3d6d90453d6763583d6446dd3d4c1ae43d45f12b3d3953f53d306db33d2edc593d0b30453cf23fa03cd1237f3cb5178d3c766e513c58ab683c26095c3c1464d73bdd40a63bd24c173bb7bdcc3b8dcaae3b7d12d03b6e41603b614e5e3b56b80b3b4a39333b3596cf
  | 7, 10 => 0x4a9105ab4a7a9e7b4a77870c4a2528ee4a0ee0714a01e49c498c6bec4982a83a497468f2496638ed495d7fa1493c112548eba98648d1af4748a6f85548a0f85a485b9b8f48471d16480d3d3747f5327947ea749447c2e0ae47bfe513478b1c16478b049c4776b23b47629c2a47555d4e4747644a473b8c36472b46ac46ec3db9464570ed464014534634331746250cd245f52fd445cebaee4585f898457ccba745791cda45553f88454df6fc452fd3f84482dbe7446036eb443b71ab443990f34417dafc43ed5e4243c39038434e2aa4432d4a3a432281ad4313e07742e5da0542bf322f428bfec141e127b141d1236f41c8dd0941c1df4a41bfbb26419026f0
  | 7, 11 => 0x52659832525c070052564fcc521abe4551f84f4f51bceae6519b33e65161dccf50b72e215066d3f15030d8995025c54b50216f3b50145d9c4fe661fa4fe461ae4fdc9dd44fd24aa64fc893494f9b58fd4f7804794f56601e4f475a144f3dc68f4f3155844f2366ae4f0acf314edfaee24eddeff44ed921a54ed7a1fb4ec9c2a14e6491014e5062214dec75334deb8f024ddc67e94daf738d4da03f984d993b704d5c45354d5727714d1dba7f4d00fea84cdeec904cafc42b4caa79dd4c83a5fa4c7b214e4c2af7bb4c163b964bec6c984be803844b5bdbda4b49022a4b38e61c4b1abb974b03355a4afbefe14afb42544af7ca634ad8304c4ab3b23d4aa16710
  | 7, 12 => 0x598fc8a5597b1e44596dacc0595a8fb5593190ac58f51d0e58db0a745896f180588f5d8c5830b5a35821f3d6581dde9757896fd0577cac4657725e56575a4205571f6706571ac8f057105f8756f8a74456cf2e8f56b3e7e056a319c956887ab05676f0ec56706fb2566cd1dc56659ea355ff330b55e5f96d55a7471255999c045584b2875510b39e54ff0d6654c5ed86549851f05476faa35471611c5455a1155442c47554204cd05410e65d54101a5e540e4a005402e19b53fe502253da855c53d69f4a53b74a9a535d1a36533f520a5339feb9532700b9531613a65302960f52f635d452e70f8f52c2d72052bede4352b0354c529eb812528d876d5275974e
  | 7, 13 => 0x5f57bf115f4ccf1d5f1c13215ef28c9d5ec9502f5ec709475ea479365e84028c5e7eeda35e0501665ddd122b5dd98a345dca229c5d81b6995d557ca95d448e255cc698bc5cbda0f15cb206c45ca815a85c86c96b5c8581a55c6f06355c5e381e5c4483305c4423e25c13b8715c10f28a5c09abb45c071ca95bff5dc45bfa40e15bf9ce315beaa7ec5be1c1aa5bd7019d5bc1c96e5bbae5095bb897685bb6a05d5b9b31fa5b72c7095b71ce475b5bdba75b56835f5b4f67085b2f385c5af9d14a5ab74c2b5a82492a5a659f515a5d4b9d5a4f1bf45a3f1ea55a2c7f715a25d2055a1bbdbb59fde2ca59e6eac659cbb91359b96e7759ad5abb5991bd9f5991b0c8
  | 7, 14 => 0x67886c8367828600673ef015670e1cb867019dd066f00f7066e9484066e2dce066991e5366335025662ec624660923086602d4796602c52a66028f3c65f834e665a550f965a3f96a65a07173656a31066522b22b65148ae764e7d4c564e4a61b6482279c647282f1641f14036414c61363e7f167638adff96370652b632d2c43630f3999630a18df62e1516562d1bbfe629bae856266b0386214d4956200f11861d3d5a461c56d4a61c4ca0961ba7c1961b8fef361b2090b61b207b26134f11b612176f4610723526105ed1760e056b160c1455560b4ef9f60927ba8603d677f6039df88602730d060171ebd5ff749165fe8db155fd6dc105f97c6c95f80e100
  | 7, 15 => 0x6eaa9c526e93a4626e379d406e295eb96dff6f096def1a866de78ef06dd00a476dc9ac696dc3f9396d7144b56d5cf94d6d3548756cfe579d6cf2dada6cf2899a6ce793366cb60a406caaddd26ca9e6966c8448876c543ca86c51769d6c0ef7276bf5dc346bdbbe3f6bd440796bcf0e766bc734426ba53ddb6b956cd36b91a0936b9178b06b606f4e6b56f87a6b34f9f16b2975c86b12ba756b04a4196b03f0276af397156ac05b686a9942516a925f006a77507169a3cd406989a0f6697306c7696165c7694a596a6937a9b76929db10692016786900398868c9207468c831296897b12f6884795d6869785c68631a7e6810f87c67fe4364679e9220678a2830
  | 7, 16 => 0x755e06ef755d61e3751f57d87516bf66750ad79974ffc07c74c31e3374bf4ee57480cfe8746f70fc7415c86473fad5ba73e0f25573bb31c973a2ad45737a66e67377417d73728860731e70dd731958767318b35072fb49e772f0c8e172f059f372bf372772b66a127265fc27726504eb7256e8c1722e46e572226be5721be5d972045d5271f0a60171ee1d6671d703ac71ca9ab8719899b97188c43a71809d01717ad9b4713c407e7116ec2970f9077f70e818fb70dab2b370bf0e7c709b34bc708c04e0706e7105705d82bc705a60a2705096567047e4447014b70e6ff9f4c36feafa706fe36aab6fd68da76fb564ed6fa3fd866f6c091b6ee49ddb6ed9ebf3
  | 7, 17 => 0x7bf5e21c7bf4613e7bd4fcb57ba719f27b92d5907b87862a7b7453dc7b6994847b4e4f277b4e07a07b2f45fd7b2cdee67b286e4b7b2246947b205a2c7b1716597b0f8c157b0af8cf7af6e92c7ae5581c7ab75ba97aa2ea437a939a467a90138879f31e1879a807f87994591679478440792b56327923b56e7918179b7911f3f078ddd36878af36c178975718788830f1787a557c786ac26e78431196783dceec7825b27277f5cd5477d71bc977a6710577919002776d562d774daf8577238cbc76f2570576e2099a76b425d4768628ac7664c19b762e75cc76287fba7603029975e24ff775b65fd375b5bd0575ae762f75972010759330d2757ec6317567283f
  | 7, 18 => 0x83420aeb83337b9383089a6582c7909582b6e30482af60f18269d1828266625e82649a208255a15a82483f678215a08081d4f8b681d3c32f81c1eef581c1a20681a119188168d1ec8159c9f08141899c812d36fe80b0623380a4b7f08094519480761e00806bd01080295af180244fec7ff7c77e7fa338027f7dac247f7740317f6653577f6643967f03fa247ef0b9af7eeebb767ebd748f7ea82eef7e95877f7e92f75d7e8f65687e8830077e36f1407e1cc0b37e1af4b27e0913087dfe23147ddc08ac7dc3de7e7dbea5f77daa2bf37d78da657d573e807d4e079d7d475ee27d2177ed7d0df1417d033f977caee35a7c8e66227c5a822b7c4de4f57c06d0a0
  | 7, 19 => 0x8959ec9e88eb1ddf88ba203f88856b3a8850a225884e307c884a06e788100a5d87ef607b87e6404787bc9a8487ad3a82878ee184876543ae875cc5a7875bae168746381b86e9adc286d4761386d2dcde86a6bff68698f625868e9052868b433b868ac88b86815118865fd645864f6fe98645f25586388b14860986fd85caad4c85c8c0fd85ab29b385a16367859960f1857a9b8085325e8684d3cffb84c8866884bddf9184b54a5f84a63bd98494ef12848f91948479f775847892e484634d448462995284554d61844e15b2842f58ea842ce847842a2c14841b1ca4840328a083e51be583d55b4e83b3d10983af9dc383a36f5383a1def08395fa12836a57f8
  | 7, 20 => 0x8f7062738f599bbe8f4736618f235d358f212ce38f0d1f5a8ef1d9fd8ee76eb08ec6f8408ec5d16a8ebddac68e4e612b8e45c9b88e1d882c8e1bccad8e0bc07a8e0ae66d8df3f5888deb1aab8de891008de4625f8dde53a18dc931fe8da15e9c8d6532c38d4f442b8d4c72af8d4791518d391bff8d32f1478d321c798d31ab898d2f65d38d2739828d1a424e8d0962348ce6217b8c8f94688c484c108c4661908c3351a28c1de0528c1c911a8bee0bd78bd1ffd18b9bc9e58b34b7658b313f378b05909f8b02c9b08adf24788ada6f528ac96ee18a3541e58a11c3458a10f8d18a09ebf989f3052f89e8889489b5f81089a68d6f898c180c8973e9a4896d434e
  | 7, 21 => 0x985048cc984e9bcb981c1dba980bf9119805368397f1a08897e19724979656a2975d36c2972ba973972a9ea59708ce5c96ec295d96908a20965f42d8962e593b95fc9fc695a0e2ee9575994b956579cb955aa24e95567c7d950e31d494c45f1a94b45690947399ac9457f3ef93e5cbe993cfc4f893b4f316939971f693646bf092cbdb9a92addc80928f37499254013c9236fb1a91d5fadc91d10b0191a2186d91a1805b919a97cf9193d9259181ceca91519451913fc5b29117501e911658e29113a2ba9110daea90fc68cc90faa97290f27a0090ec2ed19099e29590660a74903084ac901e67d38ff38e718ff1716e8fcb74758faa74cf8f8fbb278f711665
  | 7, 22 => 0x9ef5815a9ef185e49ea443139e8f5cc69e7e74ea9e6b8d929e5a14da9e57715f9e522e459e4b06549e1e2fe69dede79d9dbfc3e49d94ea5e9d65f69e9d4c36309d487c209d1992669d0b531e9ce7d7389cdbcf409cda10aa9cb6e0b29c6c5b109c542b6c9c1267809c115c8e9bc9c8119b69b2ca9b680f909b1f3d8e9b0e5f319b0d9c679aff38ec9af7551b9ae247539ae143e99a9c48d39a9a9c9d9a8db0ae9a75bfff9a757b5a9a74c3bf9a552cae9a3e72399a1ae87b9a03611b99ffa31e99f2fabf99d39a8b99baf1f699a96ef699a7df6a9997dd09998ff080998c1a00998af3f9993a6305992c23bd9907b8ee98f368bc98f0df7498d5e95c9886f9ef
  | 7, 23 => 0xa610798ba5fb676fa5f12649a5ed39f8a5ecd2b1a5b70c88a5b44f89a5b00606a5625688a541e7aea5131d6fa5112a3ca500c3e0a4e608efa47ea962a46ae2b5a454e127a4396397a4291be7a3f671d0a3c7c2c5a3c6529da3375adea323c780a314a13ba3120dc9a3058112a3020134a2ff69a9a2feb719a2d4b0bba2d128c4a27a91eba23cb56ba20e0a97a1ff4b3ca1bba7cca1af4b50a17419bfa16164ffa14e09a6a144e972a13bc272a1237ddaa0c97d86a0c6f477a0c698b2a0ba5741a07a6f98a03607f4a0331f3ea024f5469ff826e09ff4e7b19fe9ec669fe893649fdc60179fd9c12b9fd2ddd79fac8b849f73db939f54ea2d9f473ef19f2dd707
  | 7, 24 => 0xacbd1471ac9d4b7eac65e7a8ac5bd2c7ac564c50ac52b293ac523555ac3e8436ac2c6002ac2a84c5ac2a7b54ac16f3faac004ad6abd1ae2fabc7603fabc4f88babae3017ab8d39dcab4a57d0ab40e85fab1e6490ab00c198aafa63baaaf7b587aac8e873aac1d3c5aaab4b85aa6a22e1aa69395baa5056b2aa3e2e3aaa1d5a1caa06d6bfaa048108a9f31830a9e43a3ca9c19100a999d69aa964a337a940e727a92d13a9a8dc3fafa8d35f4ba84b7043a7dcc229a7a2f1cea76b286fa7506f60a73cfccca736751fa71f4004a7012062a6d67604a6a8f0bfa699b8eba6971700a696b787a681b707a67bea5ba66ecf14a659c14ca640357ba626a7f1a62644ba
  | 7, 25 => 0xb4b86120b4acccbbb48a66c7b473acdbb471f2e3b4581ccab4098ec8b38e477eb35d48eab358ba44b3467aafb33f8c24b31bc409b2df2d80b2de4f3db2d0ee38b2b73e45b2789a5bb25f9167b24ac5edb21132e4b2050e1db1dd2f62b1d6f7a8b1c24a7fb1aaa775b1a4cd32b18e2331b17be717b151df95b12b8a76b0fcf396b0ad8d9db07ac4c7b044a1abb03607c1b03068afb0040d53aff6235bafdf39f1afb0dd90afae72acafa095e0af7c2f46af6debc9af4ca8e9af29480eaef18a41aec5fbf8aeb88e86aeb1f0d4aeac7f4fae996afaae320383ae27b593ae0157b3adf88a58adc0bf04adbfe1a6ad97e07ead5428b2ad49e388ad3340f4ad222919
  | 7, 26 => 0xbbc3745abbb2d512bba7e2a8bb45d26abb08f23ebb0557aabace1b3bbacbf2a2babe8c3aba92a23bba856c5aba815dacba7e2584ba4e8a93ba307dcfba2d1138ba2541ddb9f8178bb9d3c315b9b809ecb9b17a84b98d5ddfb95390dcb951b987b94cd0e8b9375b9fb9012b50b8e379ffb8c3dad5b89c9b0fb89a4bd5b8342741b8160f6db7fa50e7b7c8b347b7b5fe2fb7ae08a2b7abe818b7a1f54db78e6097b777c4cfb739b4d9b725aa10b6fad843b6b87180b6a0808bb6783b91b655f301b60e8ab9b5f18713b5f12616b5e91c9cb5afe1ccb5a4d64fb56f331db55bb435b5582c3eb54488cab5179399b50f3ebfb50cda0bb4e46663b4ca4e05b4c746eb
  | 7, 27 => 0xc24e5a2fc21db6f2c1ef4465c1e6d52bc1a7f180c18604b2c17e92afc17a63ddc1609695c153693cc13b6b54c1389ad5c1322c55c1275bc5c10ff2eac0f7b388c0c99b53c0979772c07bc497c047c27ec041c7fec02b1d27c029304abfee87bcbfd37632bfd151e2bfcc71d9bf9f4a40bf9a88d3bf7ad17dbf4c849dbf3fd4d6bf3a9d18bf127549bf0d2c90bf071140bee07221bed23e65beb062d7be844f39be6838b1be455becbe0edd4dbdcde662bda6d551bd816734bd67066dbd5bf9ecbd57b953bd482c64bd2c47f6bcd86f7ebcb82618bcb499b3bc7c18cebc71e911bc6b6046bc62989dbc5c52a1bc346a2ebc2fee86bc041709bbddcba3bbc864cc
  | 7, 28 => 0xc952a32ec945605bc90df1b9c8c84686c8bb1e6fc89ee897c8958e33c871f6cbc861f688c83e3575c820d431c81737b1c813aa97c7d6cdfec76058dbc719b769c65ac91bc639b204c639282cc61e73d1c5fce653c5f95e5cc5f8d7a5c5e34eb1c5c6048cc5bbbe75c57678aac56630fac55a2346c537b917c53386e3c5330afec5321e52c506b13dc4ce538dc4a27a40c49e94e4c490a242c47e3942c47709d4c463f80ac46159fdc45af3f8c4552337c454b06bc4497720c444f3fac4378b27c42598aac3ec82f8c3aba13ac3a682a9c38904b7c35bdff7c3246cf4c304c84fc2cf240ec2aac395c2a9caabc29cc184c292d9e1c27d1fc5c26d2e4dc25696b2
  | 7, 29 => 0xd008803ed0070b00cffcd5c1cffc8818cfdc7e25cfd71f6ecfb91ec9cf8088dccf4d4a37cf407144cf1008b0cf007eb0cefcf6b9cec6b64ccec1974ace98c8f3ce909258ce85770ace7c4248ce763cc4ce28f730ce229952ce21b9b5ce21b05ace143b7dcde4a846cddc2cc9cdd1fc9ccdd09c0ecd92c0c1cd88a925cd886acdcd7b9949cd7581b5cd679067cd3d5fe9cd2dcdf1cd1e72efcceb452accd1c87eccb0237dcc9c318dcc88d239cc669e25cc493475cc478247cc3ff22ccc3dd6abcc15e770cc057ca9cb8cf8d9cb82671bcb308965cb24dcb8cb214f4fcb03894ccadd409eca9d12e7ca8941b5ca4e20e1ca2b00b9c9dbe0cfc994b0ecc98542ed
  | 7, 30 => 0xd64c5e49d63718a9d633f60ad621e117d6076318d600bbaed600ba5dd5fe0f03d5ec46e8d5cb5d14d5c22955d5810646d5669d3bd545c405d528d267d5221d85d4fca1f7d4ac1b9bd4a41cafd4a27a0dd460756dd45cea96d43ee6d4d40d082cd3f0c7d1d3dcceafd3cffe8dd3c8e790d3984e2ad395ba5ad36a990dd32500d2d2deebe0d2cd0fbfd2c617f7d2866056d275bea4d23315a7d2270463d2218c4dd202a09cd1e0950bd1ca6251d1b12bfdd16d7dc2d168923cd15ac8aad127e10ed10a9143d0e8f49cd0e5cc5ed0e5aa67d0daff20d0cf9e62d0af28cfd0aad1dcd0942b99d06cba6bd06952e4d066fb3cd0563805d045cd86d02cc86ad02833ba
  | 7, 31 => 0xdbc2816ddbbe72bfdbbbd8b2dbb46fdbdb8b9fa6db8828b0db80ec10db69d66cdb60e298db57c61adb3e4505db2656a1db234179dae8fa02dad9416cdad63e3ada78f9f4da706628da5dfac2da566b4dda222d67da208f12da1b93c2da17b84ad9ec8cf9d9c529f5d9baf25ad9a07129d98405e5d969bdaed9541a87d936c051d92f797bd90af540d904582ed8de652fd8c49050d8c02ba6d8b3a6c1d833a1aad824ae78d8233b4ed818a4a0d7f60505d7d4e6b9d7b762f6d7a57b10d79fc674d74b9fccd73a597fd739dc77d72c8f8dd72631afd723b091d723a94bd71006a7d6fc3f47d6ecf6dfd6e674d7d6cee20ad6711ffdd670a0d3d66a4724d654ba97
  | 7, 32 => 0xe2e25028e2c2be6be2a40986e29b2344e29433f2e293de15e243d4c0e23a58aee22be860e2269ec9e2134819e1f6455ae1e899f6e1d46842e1c74f9de144e1cae13de105e13cfe9de13c0a65e123dac1e119c07de0f8803fe0cf0ae9e0a04c60e08fee79e075f5ffe05786c3e02fe6a6e02ea024e0277a65e01c9ac7dfdf8bdfdfdd4bbcdfc005fcdfb58e84df75648adf2502f8deea97d0dedfcd84debf7683dea8297cde6f68a2de635fcdde50faa1de495e59de1a2cf5de1622acde096a95dda7b50cdd8c6fafdd6ea5dadd5f9754dd455094dd41dc4add23eededd1950dedcc11cffdc9f5b07dc75ddbcdc223d35dc198727dc185a64dbef145fdbd46349
  | 7, 33 => 0xebf8487bebf5478cebc656c8eba62559eb8a2c20eb7388ebeb6b3dcfeb50b2f4eb477ce2eb1ba777ead661aceac73b67eab89a10ea993233ea86bbddea5ac554ea450fffea2c7e8aea0dd1faea02c810e9d2a346e965b42be9615dc4e95de944e9310227e90efed8e8bdf12de8b96856e7f99fc4e7e1bd1ee7bf7392e776c717e74bdd42e676e192e6311454e60aac35e603d098e5eb0704e5d574bbe5d3c32de5abbc3ae5840e29e56d3d5be5661d35e53031e4e5170c23e4fa7372e4f43369e4d3fea7e4d0d922e4cb9d88e4ae3a4ae485ba91e441dd62e3e115d3e3d9d697e3b94e5fe3aa4360e37b7936e36cade1e329c42fe31ab5a9e316bd54e2e37376
  | 7, 34 => 0xf3c3f0e4f3ba0ee0f3b3c8cff384f937f380d692f3786805f3077764f2c98bc9f2c866d9f28e22a6f264f621f25e5fc3f234ecb7f223f13bf1ee5b8bf1e57f38f1a6c6a7f1a6a93cf16bc5caf0eb88a8f0c94cbff0befecff0b3f493f0af8180f06c2724f0231878effe0a6feff5c473efd9d97defc2b789efb97255ef660c43ef5f6388ef2bee39ef189e53eefdf988eedf4630eeaa9cb3eea940afee9f484bee5ea42fee5c41c7ee587d50ee0f2c2aee0badebede010e7edbf1e98edb1d2a7ed853575ed5dcd7aed36b700ed32a9ffed328da2ed2790bbed0991efecbb661cecb0f16cec63bf3bec48cf8fec3145c3ec22759aec1a5c24ec1a55b1ebfda99a
  | 7, 35 => 0xf900f0f7f8d54773f8cce7b9f8bf6ecff8b68fc1f8aa079bf8a1eedff87d4f97f860be5ef85763bff855826cf7c4f1aef7aedcd5f7ae3510f7a652a3f7a09d8df783d16bf76bee8ef766e720f7610cd8f75b0221f748b841f7481018f7454094f737c9bdf71cb87af6cd4f05f6be407ff6be1b59f6ba9977f6a9e9c9f6a6a6fdf665e77af66241cdf65f197bf65173b6f64e45d9f5f49226f5ef30d3f5d72480f59c2682f59a2e45f5730216f55246cef54f39fbf523895df51d4c03f51b9b1bf4f61812f4df953bf4d94c77f4d2ce40f4cad83af4c76597f4c4b163f4a87c20f494a606f48dc47df4737d4cf4628877f4216b0bf40ddffff3f11e62f3e928d1
  | 7, 36 => 0xff0e5f39ff002d24feff169ffefc7330fee102d9fed01455feb05e48feae58c2fea131e0fe8e9fb3fe756334fe5d0d34fe52d258fde4a316fdac0e7dfd9b6b34fd70ca7afd3cf676fd3b8b21fd1e2335fd03d696fcd36892fc792c06fc5978d2fc09642efbc6e395fbb805a1fb9fd784fb9b0fd5fb8547f4fb7b65c8fb71f144fb70e3a1fb4c067bfb48fb2efb44f4a7fb3a3182fb3400ebfb33ed66fb1d43cffb1b8d44fb0291e7faebec65facdb0a8fac76612faa82b37faa06856fa860c56fa7ade33fa73d564fa6d2ca9f9d49f2af9ca17a8f9c1622cf9bc3bd3f992519bf9573119f94afaa9f9450ecff9400ab5f93ef3d4f938b34ef906bdb1f905cab7
  | 7, 37 => 0xffed5e5cffe836c7ffdf9f6affd52eb8ffc39132ffbff819ff7f6ccdff797c13ff6babe3ff68985bff4a72cdff49b02fff369054ff27f417
  | 8, 0 => 0xbfe0a830b179fc80b0609310adca4e30abeb7b10ab35a530a7b81a90a79ceff0a7084620a6e173a0a4627ff0a39349c0a332f510a2c15650a1fa6d609de22d109d68ccf09c00ece09b19a350958a75709362f25092d7b59090539cd08f35af2084ce464082f42f207db97c807c4f17b07b290a5078c2302072f7f9a06f8520306eb5efe06b831c8069910f8068a0226064778400632ec640611f02b05dedabf0542e9eb05133d1404f8aa7204f0cf2c04c06354048b09aa0449746d0437229603b7b653039fa6b50335e21d030b9f2e02c61e3b02b2e7c0029f3d030225911702073845012c952501203cb5011ae94c00ddf2a300cfb35b0028e6e600274461
  | 8, 1 => 0x168f19c115ecdf7b15c9f8f4155cd01c1527ed7e1526407d14e4c6381472a59a14675938143b447a13f1825713e213d413e03d4013b9b2991398ef50137f559c13741cbf13525e1413172ba712dcf80212afea601297dbf8127e084312125046120d0f3e1203cd3d12034bf411f2fca411aa665d11a74fbc1134d98b10fb98ac10cf47f71088948f100ddd37100673930fd78a7a0fc3b1df0f5b4b4d0f4b63b70f3ad1d20f3808bd0f0eb80d0ebf39420e0815b50dcb36fc0dadfa5a0d8df5e50d82bce40d7d6c860d3268a60d1f0d050ce9471e0cd5cba30ca67d530c96cc030c8c6ab90c773f860c6a0e1c0c5d09e50c5937bf0c51f0e90c3965cf0c00dc9d
  | 8, 2 => 0x24bbdf59247c3e7f24582c84242898c82406283b23d66c0123c8f7f123511c7e22cbe4a522a83ace224ab55922406769213adaef211ed87820e76f1520d53b2f20d44a15209f67772073dbac204a082920413c611f6c42e51f598dcd1f233dd11f1de2f31ebe6d631e6c691a1e1f0c7f1dedaf2f1de9b2d51d6cc1251d29cf891d12c60c1cf51ab41cca14431cb620801c4f9d401c429a3b1bfa5e071b7a5e6c1b5837d81b458e0c1b2c93f61b23c1681afe2ed51ac0a6871ab270b81ab26ac11a8a871e1a69146e1a3c9bce1a19358c1a0a904719d9378519adf713198c7073194af0fa19056fde18f6971718d249fc1884162217d0b1b817beeb92179e9253
  | 8, 3 => 0x2efa42272ee480802ed6cecf2ecb0af82eaf12402e8161812e5ad0f42e4d59812de250752dc2dfc42d9c2f0a2d964cd22d8fa4172d85324f2d616a342c76797b2c75d4d22c6d94d32c6412602c54b4db2c1b908a2c07c3d52bef5f272b7606152b6276682b61d0852b57d14a2b1fd4852adb030f2a92cbe42a709c152a4383fa2a23fcd82a134ad92a03bd0c29cf964b29c1469029bd37e22993b03c294880552946da27292cd5a028f77bf628e43b1e28d33cda28c111d3283e128927fbd72727b71d742795f4ba2770017727335ae826e916e926e82b01263c19f42629e4ba2617efd52603f20d25ece7b725c7729b25b09a14254a64ef252c39f925050bbd
  | 8, 4 => 0x3b6409d33b6203c23ac240543ab903833a93fdb63a5d6d8d39d3396239b9f00639b5888339a40a0839a231d33958a0f3394fb8b4392c4c5d38e1339038b59803386f3fd63804dfb937db8c59379bce5137839df337599ab23758d8c136c21e2336b8da2f36703f893670394336650291362d840b360eea82360b263135d682b235a63ddb357b3705351f28e73517af4534fd8f9434fa3e9534f2412834ee810e3415ef49340a2dc333fa8a6f3380ffa7331bd8e2330fd5ca32f7a62632ebe777326090e2322fe9df321af598320ae77e31caa44b31b1172131a90883316461b0315b8c383157935130f8a76830ef0df930be6335309341e82f407caf2efb36e4
  | 8, 5 => 0x4747e7a84729fcca4719203d46a7880d467d24f34674aa7a466ebc01465f8381462e36a1460f732745f2116545c4a49d4553225e455186bb454ab35b451c491b44fac76444cc331244a1f9124464ac9d43cfec724328eb01431145a443007ac442a966054273a13c4210a9cf41f729fd41a7931141a5e610416b83fa4129e34b41082a1640fbaa5140cb005240bb7374404f1c0b404bf199400668274005044c3ff68f7c3fb6052e3f96d4a93f6bf1183f22939f3eeef4383ea9d6383e95daab3e8e344a3e70b6583e26646d3dd5d1c13dc259163db6d5af3d79f0be3d64d1663d5b38783d421e443d09ae7a3ceb48163c82caf53c5a87423c1a0eb13bef7fd4
  | 8, 6 => 0x566fec9355b5695755802c59555817c955432b3054faa4b6548865cf547a381d5471611c53f2a6e152ffcd5b52f4ce4052d9dbb352d7e4e852c7434052c2d72052993f325288adbf528823fa528778155259d3f652564fcc5214412e520cb61851b693ab5169f3c250d3f8895030d8994fd860234fb656414f67b15a4f47666b4f3dc68f4f23b3f54ef8d9b44ed7a1fb4ea4dd984ddd2f934d8b8bdc4d625a1e4d5b0f1f4d1f0d0a4d0926484c976bcf4c197ce34beff0934bb054c54b8bd0864b7de2204a3e12424a0329c54982a83a497468f248c49ed048812873487a726248729a87485d335648262bfc4824f9f147b97a1f47aa8650479eb2bf475dbbe8
  | 8, 7 => 0x62df2e226256236e623d59bb61f8a7b861cbcfb861c4ca0961aab76f619d587e615fcb7161437d3a612176f4611f4c9560de9ed75ffebdc45fe8db155faa0f485f42f66a5f0070025ee1b02f5ed814615ec4e5225e7a48b85e76f40d5e46c38d5e10b92b5dfdfb1f5df503545df314645d220a4f5d16d8ca5cf92bd15cd9d4965ccd19515c99a7b05c86c96b5c5f392f5c4f4d0e5c19f3645c09abb45c0969285bd7019d5b94ae005b642e405b104e755b0a368f5abc8ed05ab1743c5aa50f235a659f515a4f1bf45a3189ca5a2c7f715a126cd75a04d7e259e10fc758d9d41758afec95583fe4dd57b36da45709eed656f6dacc56e8bb2356dea97556bc14ea
  | 8, 8 => 0x6ddf391b6dd00a476dc9ac696db13d6a6d9071996d7021b16ce1db266ccba2d86caaddd26c6fb5386c53776b6c3fb0cc6c2af9786c21c35c6bdfc9916bc50eb06b6945db6ad2bbe86aad1ab56aa615616a98c82a69a020e96992b6f76990f250698745fb696c7d4d6905f1de686b79bd6845dcd76820446d6810f87c67fe436467fd978d67c383356718f764670c27f966a00faf66963696668492776633c4bb66337e2b661c891c65cf86ba65a9e55465a3f96a65a07173659bd6d4658d4dec6589e6d0657e3cb1653f8376650d018564ea79b1648b31c7642c250c641f1403640b0b2163edca6b63e0daa3638ebfe46379968f632cf89862e4a82462e15165
  | 8, 9 => 0x7a32246e79eed83c79eac4a4796de2c77947844078ddd36878bbf1df789c2ad67824a817781bbe887761408c775fe21d7719b25a7703944876f5200b76ce8273768084537656ba3b7610422375f5044775ae762f75a33844757c98e975799391756a51b37546e97a7506df3b744b2fc67433b9e77432ac4a74202eff73f2d57473e2a59b73d8428573d6544573c806ee739aba4d738e4b2472f0848b72de8bd972b23c177265fc277261ed79724be98d723112c2722f1a6071ed8a39716e180b70c409cc709f29e0709007b37014b70e6ffb47d66ff842d26fe72bac6fe334a96f18262b6efb5b9c6ecbe70b6e9f6f316e99fac66e6019a66def1a866ddf9bf8
  | 8, 10 => 0x85e9baae85d3cf8785618e7785096e7584c7ef0684a4eb09848e733984833e2e84554d618379858d8335bccb8319792382d244e082bdd06b82912c538269d1828245fc6c81a96b4a81a0fddb81825f1680f8674380bf2f2980a4cea9808328c380761e00805cdfa18059a252800163fe7fe33ba27fd0a08c7f4e6f717f3218677f07cb617ee18e567eb1fcf27e66cd0b7e439ce07e29b6107e29734e7e22d36f7e1a41d17dc3de7e7dbe67387d8efbe07cd1c3137caee35a7c5cd0ed7c5139427bf5a68f7be7163e7be224367be06ce07b6994847b560a617b4f81ea7b34b1e67b0689127b0410d47ae5581c7a915ed17a7d51517a72d5957a4dbe1a7a4a86af
  | 8, 11 => 0x923e8a8f92271bc392251e7692239134916cbbed913ca0a89117501e90f3b9b090ca03d590bdf75290bb5efa904481bd903fd50c9016997d8fd5b8278f7e85b78f7d2c1b8f532f108f0d1f5a8f07ff298f0439188e53f6198e51afca8d9263128d8d8c8c8d7d2b808d7050208d6196138d0962348cf9d90f8ca08ee28c11d1b58bf9ac1f8bf8ef468bd5dd3d8b485b348b44b64e8b313f378b1feaf78af104c38aebb8cd8addefd28abc432d8a59084f8a31c07589aaf21e891d8b73890870db887fc317887d9a7e8836d17687eccaff87d44ae6878f7c00873ff224873e4523873abcfc873a7812869920c38679d8ee863e8dca860986fd85f541f485ed797e
  | 8, 12 => 0xa02f27bea01ea3699fdffdca9f9d36f59f796eda9f7083209f665d639ef185e49e7fde839e6b37349e57715f9e3da5289e2ebeaa9ddc40279d9b0b2d9d99e6009d7dd3be9d74f3089d5b548d9d4346a79cc887c49c702a6a9b2729919af4a6149ac5a49b9abe4f199a74c3bf9a6fb1559a24df759a1ae87b99f3538199e605dd99a889eb9980045f99563c299953801d98a02c33988a940b9856c76d980b978697c1956c973ed5bb971d1063971b78fa971b0b0c971576b396bfd52d9676bde995f6170295beaa3695aafc0f9575775e9501a08594f64d1294964da3948b20549462b9ff93ef512a93b4f316936e5d7d92e0a5cc92b76c1d925f47ca924c0e44
  | 8, 13 => 0xac004ad6abd1ae2faba938e9aba72f48ab8d39dcab8343f3ab658904ab623f55ab5143c1aaf8f363aac8e873aaab0016aa83b7faaa0ea173aa048108a9dcb0daa9873909a87d0737a86d7689a854886da850758ba8249728a81a4110a7d86a90a7d6ccb2a7b6a8d1a7b45779a7a34756a787170ba7451c10a7325707a729c84aa6c36e48a69ea38aa699b8eba641cd3da61d6b52a6132c8fa5b90342a5979a20a54897d8a53e5d47a51d260fa5131d6fa4c972f6a4b1058ea46ebd41a4396397a4219285a3a5a005a381d7eaa2dc573ea2bcd0bba2856c09a250b03aa23a47c4a22ad984a1f93924a1227608a11191f4a0cdf1f5a0996627a08c4c90a0580e3a
  | 8, 14 => 0xb7f3667ab77b7096b777c4cfb7304f88b6e81122b6c6f64cb6b9fdb8b6b87180b6ad522db655f301b64c94f2b5fea94eb5f3d32ab5c96880b55cf615b4e46663b4ca53c9b3a73663b398956eb38e477eb38388a0b36f1e86b359fd8cb3294770b2eae545b2c58594b2aee19fb288bb04b2840b19b270e6dfb21132e4b1c7f7b8b1b9b89cb1b2272ab1aaa775b1969067b1835a13b12b8a76b1209a82b0ba412eafe6373aafb0dd90afb0ccd5af29480eaf18598aaedf1bd4ae42d19aae320383ae13f666adeac070ade478c5adb40031ad512624ad3efc7bacd12ef0acade3f4ac905a35ac88f15aac857047ac6a2aeaac36fad4ac0707d9ac040c56ac03c689
  | 8, 15 => 0xc4c3a943c439c78cc438d050c4068671c401c7bcc3fbbc62c3c94e1ec3b48228c397ce49c35c2706c31a71ffc2938dd3c292d9e1c2797b39c24a4dcbc2054b3fc1c961a3c1c7c6d9c1a17268c1162fb5c05ae385c01f313fc007f3c7bffa6377bf45b7d7bf043721be9151c1be46a967be3cff8dbe33af47be28080dbe137c31bdadf2e6bda79e73bda2c2a9bd919daabd343ab3bd29a123bceb6dddbcd86f7ebcb08eaabca839f7bca76cc7bc61b383bc493651bbe65413bb73ec4ebb314856bb004d94baf6b536bac7e909ba7e2584ba6412eaba5dd02cba193071b9b6b765b94a71c2b917cd8fb91526ddb8c3dad5b8acea46b8a6039ab893fc46b873dd03
  | 8, 16 => 0xd2ef6187d2ef3c3dd292fa8ed220727dd2093797d1d1994cd1866965d134612bd0cad57cd0a04b2cd08ef8b3cfe6bf07cf7e006acf2bfc21cf1e1ca8cee4c0d7ce88a557ce21b05ace092ae1cdfdc547cd8669b3cd75390ecd6a2309cd3d5fe9cd2c68a3cd221a8ccd1adb1fccf611f9ccaea0ebcc498e70cbc2a3a1cb9ed109cb644391cb4cccc0cb0bf4d2caff024acaea6e3dcacc134fcaada87dcaa8a944ca6f605dca5fb61aca4e20e1c9eba3e0c95ae30ec93813c2c88e04d1c887f139c8056c20c7d6cdfec7a1eb60c78ef939c74fc98cc712a95cc665ab70c65c11b6c5d12534c5abd254c57e8c6bc57678aac56e85b2c550af1cc541960cc4fea445
  | 8, 17 => 0xdd999779dd836026dd2676c2dcdb46dbdcae7700dc73032bdc400327dbfc84aadba8f6f6db9cc1d4db8dcdb0db6181a4db22e5a3db1f1e4fdb194a79db1011a3da67937eda4257a3da3e4308da3bba91d9997548d980a4dad96314cbd962ace9d95c10dbd92f797bd8bf007fd8a058a1d866e599d863f1f0d833a1aad8233b4ed7a55292d76b586dd7575791d744e4e4d7202886d70629ebd702bf77d6d9413cd64c5e49d63718a9d621e117d6069045d5a17579d5785759d56e1b5dd54d50f2d544fd3ed4f48d21d4a1fb70d4950c5cd46d5c29d4555e61d4289873d4029aa7d3e96be5d3dcceafd3c2bc15d395ba5ad3770f2dd3360f72d3261dd9d303e22a
  | 8, 18 => 0xe98519f3e955a311e9310227e90c618ae815afe5e7b46f4be7a23e5ee79942e3e7919837e7489cb8e7484ecae6c9add1e6b6c017e6666fb2e646e807e642a797e60659a2e6004226e5b9d19ce5b3348ae56d3d5be548998ee5443967e5439b84e4fa4eb6e4f1973be4ee52bee4c3df4fe48b24f7e4491768e3e7eb29e3db6be9e39c45fae2b31bb3e2699555e25122e0e1daa23be1b418c1e145aa89e144e1cae11b01c6e0ad28e6e052c65fe02ff8c6e0197569dffc3c88dff6d8e6dfdf8bdfdfdc66f4dfdbee33df995cf2df80c0bcdf7e4a35df752a01df632782df3590d5df333469df3041e7deea97d0ded08536de635fcdde2301cdde1a2cf5ddcd7784
  | 8, 19 => 0xf5fca222f5d284e5f589f083f50052a3f4eb2b32f4e5aef1f4afca68f4a87c20f43ab31cf42190f3f3f7ad9df3e99500f3af6996f39a63bcf2d80fa1f2d2750bf2becd6af2a3282df29d48ebf28e22a6f2806609f2721ab8f23707acf2301733f1c13b9ff1b3c92ff16dda4df1585dc2f1551f9cf0fd7c3cf0ca0198f0c94cbff09d6ea6f07ed1b1f062e301f02010b5efced22eefa70086ef8f5aa1ef83ac5cef602a22ef56e089ef463ff4eef680fbeef0d408ee9ef714ee5c5056ee43f5cfedd61869edc89cd9ed4cb68ced235708ec628b55ec4d3744ec49cb77ec02065ceb9a0147eb6e52dfeb3a2a73ea5ac554ea35130de9ece1f0e9c11186e98d012e
  | 8, 20 => 0xffdc5800ffa59132ff6babe3ff42f187ff27f417ff26a433ff1600c5ff11ddb5fea82cddfe2600bafe1aa226fe120a71fe02d276fdcbb131fdae81a5fd7c02acfcfd74c7fc959272fc566e63fc481500fc1715cdfbd7cab9fbb805a1fbb7c077fba678c4fb8c9ad2fb7f6cb6fb692170fb443382fb12882dfa3b72c5fa15893bf9305a69f891dd94f886cad6f855826cf8213c27f7e6f7f4f7e43a7df7c4f1aef783d16bf7705476f6ba45b7f6b1a46cf65a6128f649ea54f60a30a3
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f4ea3e47f1b3c92fdec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2c439c78cc2f82f95be137c31b777c4cfb398956eb2f317faac905a35ac004ad6aa83b7faaa179779a31aba40a11191f49222e770904481bd85e9baae7be7163e7b9511f56aa615616992b6f763e0daa35e7a48b85c4f4d0e5c19f364586cdc5d4d8b8bdc475dbbe84328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf12402a92cbe425b09a14227957f719d9378515d593211467593813753dcd12859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff06b831c80542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ff00ff00ff00ff000000000000000000cccccccccccccccc0000000000000000ffff0000ffff0000ffff0000ffff0000ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0eecceecc00000000eecceecc00000000ffffffffffffffff0000000000000000
  | 0, 1 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffcceeccffcccccc0000000000000000ffffeeee00000000ffffeeee00000000ee00ee00cc00cc00ee00ee00cc00cc00ffccffccffccffcc0000000000000000ffffffff00000000ffffffff00000000ff00ee00ff00ee00cc00cc00cc00cc00ffffeeee00000000ffffaaaa00000000
  | 0, 2 => 0xcc00cc00cc00cc00cc00cc00cc00cc00ffcceeccffcceecc0000000000000000eeeeeeeecccccccceeeeeeeeccccccccffccffccff00ff000000000000000000ff00ee00ff00ee000000000000000000eecceecccccccccc0000000000000000fffff0f0fffff0f0fffff0f0fffff0f0fcfcccccfcfcccccf0f00000f0f00000
  | 0, 3 => 0xffffffff000000000000000000000000eecceecceecceecc00000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0000ffff0000ffff0000ffff0000ffffff00aa00ff00aa000000000000000000eecceeccccccccccaa00aa0000000000eeaaeeaacc00cc00eeaaeeaacc00cc00ffffaa00ffff0000ffff0000ffff0000
  | 0, 4 => 0xffccccccffcccccc0000000000000000aaaaaaaaaaaaaaaa0000000000000000ffffaaaaffffaaaaffffaaaaffffaaaa00ff00ff00ff00ffffffffffffffffffeeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaaffff0000ffff0000ffff000000000000ff00ff00ff00ff00ff00ff0000000000cccccccccccccccccccccccccccccccc
  | 0, 5 => 0xfcfcfcfc00000000fcfcfcfc00000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0aaaaaaaa00000000aaaaaaaa00000000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0cccccccccccccccccccccccc00000000aa88aa88aa00aa000000000000000000ffff5555ffff5555ffff5555ffff5555cc33cc33cc33cc33cc33cc33cc33cc33
  | 0, 6 => 0xffffffff00000000ffffffffeeeeeeeeeeeeeeee0000000000000000ffffffff00000000ffff000000000000ffff0000ffff00000000000000000000ff000000ff000000ff000000ff000000f0f0f000f0f0f000f0f0f000f0f0f000aaaaaa00aaaaaa00aaaaaa00aaaaaa00aa00aa00aa00aa000000000000000000
  | 0, 7 => 0xff00f000ff00f000ff00f000ff00f000f0f00000f0f00000f0f00000f0f00000aa00aa00aa00aa00aa00aa00aa00aa003333333333333333ffffffffffffffff55555555555555555555555555555555eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeecccccccccccccccccc00cc00cc00cc00ffffffffff000000ffffffff00000000
  | 0, 8 => 0xf0f0f0f0f0f0f0f0f0f0f0f000000000ff00aa00ff00aa00ff00aa00ff00aa00f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0ffccffccff00ff00ffccffccff00ff00ffffffff00000000f0f0f0f000000000ff00ff00ff00ff00f000f000f000f000f0f0f0f0f0f0f0f00000000000000000ff00aa00ff00ff00ff00aa00ff00ff00
  | 0, 9 => 0xaa88aa88aa88aa88aa88aa88aa88aa88eecceecceecceeccaa00aa00aa00aa00f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0ff00ee00ff00ee00ff00ee00ff00ee0033333333333333333333333333333333aaaaaaaaaaaaaaaaaaaaaaaa000000000ff00ff00ff00ff00ff00ff00ff00ff0ee00ee00ee00ee00ee00ee00ee00ee00
  | 0, 10 => 0xffccffccffccffccffccffccffccffcccccccccccccccccc8888888888888888ffffaaaaffffaaaa0000000000000000ff00ff0000ff00ffff00ff0000ff00fffff0fff0f0f0f0f0f0f0f0f0f0f0f0f0cccccccccccccccc8800880088008800aa88aa88aa88aa880000000000000000ffcceeccffccccccffcceeccffcccccc
  | 0, 11 => 0x5555000055550000555500005555ffffffffff00ff00ffffffffff00ff00ff00ff0000000000ff00ff0000000000eecceecccccccccceecceeccccccccccffffffffaaaaaaaaffffffffaaaaaaaaffcceeccffcceeccffcceeccffcceeccffffaaaaffff0000ffffaaaaffff0000ff00ff00ff00ff00cc00cc00cc00cc00
  | 0, 12 => 0xcccccccccccccccc00000000ccccccccaaffaaffaaffaaffaaffaaffaaffaaffffffeeccffffeecc0000000000000000aa00aa00aa00aa00ffffffffffffffffaaa0aaa0aaa0aaa0a0a0a0a0a0a0a0a0aaaaaaaaaa00aa00aaaaaaaa00000000f0f0f0f000000000f0f0f0f000000000eeeeeeeee0e0e0e0eeeeeeeee0e0e0e0
  | 0, 13 => 0xffffaaaaffffaaaaffff0000ffff0000a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5eeeeeeee000000000000000000000000ff00ee00ff00ee00ff00aa00ff00aa00ffeeeeeeffeeeeee0000000000000000ee00ee00ee00ee000000000000000000ffffaaaa00000000ffffaaaa0000000055005500550055005500550055005500
  | 0, 14 => 0xffffaaaaffff0000000000000000000055ff55ff55ff55ffffffffffffffffffff00ee00ff00ee00ff00cc00ff00cc00eeeeeeeeeeeeeeeeeeaaeeaaeeaaeeaaaa55aa55aa55aa55aa55aa55aa55aa550000000000000000ffffffffffffffffccccccccccccccccc000c000c000c00055ff55ff55ff55ff0000000000000000
  | 0, 15 => 0xff00ff00ff00ff00ff00ff00ff00ff0f0f0f0ff0f0f0f00f0f0f0ff0f0f0f0ffff0000ffff0000f0f00000f0f00000ff00ff00ff00ff00aa00aa00aa00aa00ffff0000ffff00000000ffff0000ffffff00ee00ff00ee00aa00aa00aa00aa00fff0aaa0fff0aaa0fff0aaa0fff0aaa0f000f000f000f000f000f000f000f000
  | 1, 0 => 0xffffaa00ffffaa0000000000000000001111111111111111ffffffffffffffffffffeeeeffffcccc0000000000000000ffff0000ff000000ffff0000ff000000cccccccccc00cc00cccccccccc00cc0011111111111111111111111111111111cccccccc00000000cccccccc00000000aaaaaaaa88888888aaaaaaaa88888888
  | 1, 1 => 0x55005500550055000000000000000000ff00ee00ff00ee00ff000000ff000000fff00000fff00000fff00000fff0000055555555000000005555555500000000ff00cc00ff00cc00ff00cc00ff00cc00eecceecceecceecceecceecceecceeccf0f0f0f0f000f000f0f0f0f0f000f0000033003300330033ffffffffffffffff
  | 1, 2 => 0xfff00000fff00000f0f00000f0f00000ffff000000000000ffff000000000000ffffffffffff00000000000000000000f0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0eeeeeeee00000000eeeeeeee00000000eeeeeeeeccccccccaaaaaaaa0000000000ff00ff00ff00ffff00ff00ff00ff00f0f0f0f00f0f0f0ff0f0f0f00f0f0f0f
  | 1, 3 => 0xaaaaaaaaaaaaaaaaffffffffffffffff00000000ffffffffffffffff00000000f00ff00ff00ff00ff00ff00ff00ff00faaaaaaaa88888888aaaaaaaa00000000ffeeffeeffeeffee0000000000000000aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0ffffeeeeffffeeeeffffeeeeffffeeeeffffeeeeffffeeee0000000000000000
  | 1, 4 => 0xfefefefe00000000fefefefe00000000e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0ffffffffccccccccffffffffcccccccc0000111100001111ffffffffffffffff11331133333333331133113333333333ffffffff00000000f0f0000000000000aaaaaaaa55555555aaaaaaaa55555555aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0
  | 1, 5 => 0xcccc0000cccc0000cccc0000cccc0000ffffeeeeffffeeeecccccccccccccccc0033003300ff00ffffffffffffffffffffffaa00ffffaa00ffff0000ffff0000ffcceeccccccccccffcceeccccccccccffffeeeeccccccccffffeeeeccccccccfff0fff0fff0fff0f0f0f0f0f0f0f0f0f000f000f000f0000000000000000000
  | 1, 6 => 0xffffffffff00ff000000000000000000ffccccccffccccccffccccccffccccccdddddddddddddddd555555555555555588888888888888888888888888888888ffffeeee00000000ffff0000000000005555555555555555000000000000000055ff55ff55ff55ff55ff55ff55ff55ffffffccccffffccccffffccccffffcccc
  | 1, 7 => 0xff00ee00ff00ee00ee00ee00ee00ee005555555555555555fffffffffffffffffafafafafafafafafafafafafafafafaa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0aaffaaffaaffaaff0000000000000000cccc3333cccc3333cccc3333cccc3333cccccccccc00cc000000000000000000ffffffffffff0000ffffffffffff0000
  | 1, 8 => 0xeeeeeeeeeeeeeeeecccccccccccccccc0000555500005555ffffffffffffffffcccccccccccccccccccc8888cccc8888eecceecceecceeccccccccccccccccccff00ea00ff00ea00ff00ea00ff00ea00f0f0f0f0c0c0c0c0f0f0f0f000000000ff00ee00ff00cc00ff00ee00ff00cc00aaaaaaaaffffffffaaaaaaaaffffffff
  | 1, 9 => 0x333333333333333333ff33ff33ff33ffff00ff00ff00ff00ff000000ff000000ccccccccccccccccffffffffffffffffaaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaaaaaaaaaaaaaaaa00aa00aa00aa00aaaaaaaaaa00aa00aaaaaaaaaa00aa00fafaaaaafafaaaaafafaaaaafafaaaaacccccccccccccccccccc0000cccc0000
  | 1, 10 => 0xaaffaaffaaffaaffffffffffffffffffffaaffaaffaaffaa0000000000000000ffffaaaaffffaaaaaaaaaaaaaaaaaaaaf0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffffeeeeeeeeaaaaaaaa0000000000000000f0f0f0f0f000f000f0f0f0f000000000aaaaaaaaaaaaaaaa5555555555555555
  | 1, 11 => 0xffffffffff00ff00ffffffff00000000ff00ff00000000000000000000000000aaaaaaaaaaaaaaaa8888888888888888ffaaaaaaffaaaaaaffaaaaaaffaaaaaaffffaa00ffffaa00ffffaa00ffffaa00eecceeccccccccccccccccccccccccccfcfcccccfcfccccc0000000000000000cccccccccccccccccc000000cc000000
  | 1, 12 => 0xf0f0f0f0f0f0f0f0f0f00000f0f00000aa00aa0000000000aa00aa0000000000ee00ee00ee00ee00aa00aa00aa00aa00ffaaffaaffaaffaaaaaaaaaaaaaaaaaadddddddddddddddd0000000000000000cccc8888cccc8888cccc8888cccc8888eeeeeeeeeeeeeeeeee00ee00ee00ee000000aaaa0000aaaa0000aaaa0000aaaa
  | 1, 13 => 0xcccccccccccccccc3333333333333333ffffeecc00000000ffffeecc00000000fefeeeee00000000fefeeeee00000000fcfcccccfcfcccccfcfcccccfcfcccccffffeeeeffffeeeeffffaaaaffffaaaac3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3eeeeeeeecccccccc0000000000000000aa00aa00aa00aa008800880088008800
  | 1, 14 => 0xff00ff00ff00ff0000ff00ff00ff00fff0f0f000f0f0f000f0f00000f0f00000aaaa0000aaaa0000aaaa0000aaaa000011111111111111115555555555555555cccccccccccccccccc00cc0000000000fffffffff0f0f0f0fffffffff0f0f0f000001111ffffffff00001111ffffffff0f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0
  | 1, 15 => 0xffffeeee00000000ffffcccc00000000cccccccc33333333cccccccc33333333aa88aa88aa00aa00aa88aa88aa00aa00ffffaaaaffffaaaacccc8888cccc8888aaaaaa00aaaaaa00aaaa0000aaaa0000ffccccccffccccccff000000ff0000009999999999999999999999999999999900ff11ff00ff11ff00ff11ff00ff11ff
  | 2, 0 => 0xf0f0f0f0f0f0f0f00f0f0f0f0f0f0f0fffff0000ff000000ffff000000000000ffffeeeeffffeeeeffff0000ffff0000ffaaaaaaffaaaaaaaaaaaaaaaaaaaaaafffffffff0f0f0f00000000000000000ccccccccc0c0c0c0ccccccccc0c0c0c0aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0eeeeeeee00000000aaaaaaaa00000000
  | 2, 1 => 0xffffffff0000000000000000ffffffffffffeeeeffff0000ffffeeeeffff0000ddddddddddddddddddddddddddddddddcccccccccc00cc00cc00cc00cc00cc00f0f0c0c0f0f0c0c0f0f00000f0f00000aaaaaaaaaaaaaaaaaaaa0000aaaa0000ccccccccccccccccc0c00000c0c00000ccccccccc0c0c0c00000000000000000
  | 2, 2 => 0xffffaaaaaaaaaaaaffffaaaaaaaaaaaaff00ff00ff00ff00ee00ee00ee00ee0033333333333333330000000000000000ff00fa00ff00fa00ff00fa00ff00fa00f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0aa00aa0000000000000000000000000000ff00ffff00ff0000ff00ffff00ff00ff0000ffff0000ffff0000ffff0000ff
  | 2, 3 => 0xaaaaaaaa000000000000000000000000fff0f0f0fff0f0f0f0f0f0f0f0f0f0f0aa88aa88aa88aa88aa00aa00aa00aa0055555555ffffffff55555555ffffffffffffee00ffffee00ffffee00ffffee00ffffff00ffffff00ffff0000ffff0000ff000000ff0000000000000000000000ffaaaaaaffaaaaaa0000000000000000
  | 2, 4 => 0xffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaafffffffffffffffff0f0f0f0f0f0f0f0ffffffffffffffffffffffff00000000aaaa5555aaaa5555aaaa5555aaaa5555aa88aa88aa88aa88888888888888888800ff00ff00ff00ff33ff33ff33ff33ff
  | 2, 5 => 0xffffeeaaffffeeaaffffeeaaffffeeaafff0fff0fff0fff0fff0fff0fff0fff0333333333333333322222222222222225500550055005500ff00ff00ff00ff00ffffaaaacccc8888ffffaaaacccc8888fffffffffffffffff0f00000f0f00000ffffffffffffffffff00ff00ff00ff00ffccffcc00000000ffccffcc00000000
  | 2, 6 => 0xff00aa00ff000000ff00aa00ff000000aaaaaaaaafafafafaaaaaaaaafafafafffff5555ffff0000ffff5555ffff000000ff00ff00ff00ff0000000000000000ffffeeeeffffeeeeeeeeeeeeeeeeeeeeaa00aa00ffffffffaa00aa00ffffffffeeee0000eeee0000eeee0000eeee0000ffffffff00000000ffffffff0000ffff
  | 2, 7 => 0xaaffaaff00000000aaffaaff00000000ccccccccccccccccffffffffccccccccaaaaaaaaffaaffaaaaaaaaaaffaaffaaffccffccffccffccff00ff00ff00ff00f0f0f0f0f0f0f000f0f0f0f0f0f0f000ffffaaaaffffaaaaffffaaaaffff000011001100110011001100110011001100ffffffffffffffffffff0000ffff0000
  | 2, 8 => 0xffffffaaffffffaaffffffaaffffffaa55505550555055505550555055505550ccccccccffffccccccccccccffffccccffffeeeeffffaaaaffffeeeeffffaaaa11115555111155551111555511115555ccccccccccccccccccccccccffffffffffffff00ffffff00ffffff00ffffff00ffffaaaa00000000aaaaaaaa00000000
  | 2, 9 => 0xfefeeeeefefeeeeefefeeeeefefeeeeeaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0a0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3fffffaa00ffffaa00aa00aa00aa00aa000f0f0f0f0f0f0f0fffffffffffffffffff00ff00ff00ff00ffccffccffccffccfffffffff000f000fffffffff000f000ffffffffff00ff00ff00ff00ff00ff00
  | 2, 10 => 0xff00ff00ff00ff00fffffffffffffffffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0ffccccccffccccccccccccccccccccccccccddddccccddddccccddddccccddddeeaaeeaaeeaaeeaa0000000000000000aa00aa00aa00aa00a000a000a000a0000000aa000000aa000000aa000000aa00
  | 2, 11 => 0xffffffffffffffffcccccccccccccccc00ff00ff00ff00ff00ffffff00ffffff0f0f0f0f0f0f0f0f0f0f0f0f00000000fafaaaaafafaaaaa0000000000000000f0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f0f0f0f000f000f000f0f0f000f000f00000ff00ff00ff00ff00aa00aa00aa00aa
  | 2, 12 => 0xfa00aa00fa00aa00fa00aa00fa00aa0022222222222222220000000000000000cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cffffcccc00000000ffffcccc00000000ffffffffffffffffaaaaaaaaaaaaaaaaf0f0f0f0f0f0f0f0f0f0f0f0f0f00000ffffffcc00000000ffffffcc00000000
  | 2, 13 => 0xcccccccccccccccc8888888800000000ff00ff00ff00ff00ff00aa00ff00aa00ffff0000ffff00ffffff0000ffff00ff00000000ffffffffffffffffffffffffeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaaaffaaffaaffaaffaaaaaaaaaaaaaaaaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeafffffffffffff0f00000000000000000
  | 2, 14 => 0xfffff0f0fffff0f00000000000000000ff00ff00ff00ff00ff00cc00ff00cc00ffffffff00000000ffffff0000000000ffff5500ffff5500ffff5500ffff5500aaffaaffaaffaaff00ff00ff00ff00ffeeeeeeeeccccccccccccccccccccccccaa00aa00aa00aa00aaaaaaaaaaaaaaaa0000000000000000ff00ff00ff00ff00
  | 2, 15 => 0xffffaaaaaaaaaaaa0000000000000000eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaffffffffffffffff00ff00ff00ff00ffeaeaeaeac0c0c0c0eaeaeaeac0c0c0c00000000000000000ffccffccffccffccaaffaaff00ff00ffaaffaaff00ff00ff2222222222222222222222222222222255555555ffffffff0000000000000000
  | 3, 0 => 0x5050505050505050505050505050505aaaaaaaaaaaaaaaaffffffffaaaaaaaa00ff00ff00ff00ff55ff55ff55ff55ffafafaaaaafafaaaaafafaaaaafafaaaacccccccccc00cc00cccccccc00000000aa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0af0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0ccffccff00ff00ffccffccff00ff00ff
  | 3, 1 => 0xaaaaaaaafffffffffffffffffffffffff0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0ffffffff00000000ffffaaaa00000000eeeceeeceeeceeeceeeceeeceeeceeeceeccaa00eeccaa00eeccaa00eeccaa00eeeeee00eeeeee00eeeeee00eeeeee00aaaaaaaaaaaaaaaafafafafafafafafa
  | 3, 2 => 0xccccccccccccccccc0c0c0c0c0c0c0c033332222333322223333222233332222ffaaffaaffaaffaaffaaffaaffaaffaaffffffffffffffffcc00cc00cc00cc00ffccaa88ffccaa88ffccaa88ffccaa88ffaaaaaaff000000ffaaaaaaff000000ffffaaaaffff0000ffff0000ffff00000000ffff0000ff000000ffff0000ff00
  | 3, 3 => 0x55555555505050505555555550505050ffffffffffffffffaa00aa00aa00aa00aaaaaaaa00000000ffffffff00000000ffffaaaaffffaa00ffffaaaaffffaa000f0f0f0f0f0f0f0f0f0f00000f0f0000fff0fff0ff00ff00fff0fff0ff00ff0055ff55ff0000000055ff55ff000000000000000000000000aaaaaaaaaaaaaaaa
  | 3, 4 => 0xccccccccccccccccffffccccffffcccc000000000000000000ff00ff00ff00ffffff2222ffff2222ffff2222ffff222233333333333333333030303030303030ffffaaaaff00aa00ffffaaaaff00aa00ff005500ff005500ff005500ff005500eeeeeecceeeeeecceeeeeecceeeeeeccffffaaaaffffffffffffaaaaffffffff
  | 3, 5 => 0xaaffaaffaaaaaaaaaaffaaffaaaaaaaa55555555550055005555555555005500ffffaa88ffffaa88ffffaa88ffffaa88ff00ff00ff00ff008800880088008800fffffafafffffafafffffafafffffafa00000000ffffffff0000ffffffffffffffeeeeeeffeeeeeeffeeeeeeffeeeeeefafaaaaafafaaaaaf0f00000f0f00000
  | 3, 6 => 0x333333003333330033333300333333ff00ff00ff00ff00fff0fff0fff0fff0ddccddccddccddccddccddccddccddccffffffffeeeeeeeeffffffffeeeeeeeefffff0f0fffff0f0ffff0000ffff0000eaeaeaeaeaeaeaeac0c0c0c0c0c0c0c01155115511551155115511551155115555555555555555555500550055005500
  | 3, 7 => 0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0ceac0eac0eac0eac0eac0eac0eac0eac00000555500005555555555555555555503030303030303030303030303030303faf0aa00faf0aa00faf0aa00faf0aa00ccccccccccccccccccccffffccccffffccccccccccccccccfcfcfcfcfcfcfcfcdd00dd00dd00dd00dd00dd00dd00dd00
  | 3, 8 => 0x55005500ff00ff0055005500ff00ff0000000000ffffffff00000000ffff0000eeeeeeeeeeee0000eeeeeeeeeeee0000fafaaaaaf0f00000fafaaaaaf0f00000eeeeeeeeeeeeeeeeffffffffffffffff00001111000011110000111100001111f0f0c000f0f0c000f0f0c000f0f0c000fcfcfcfcccccccccfcfcfcfccccccccc
  | 3, 9 => 0xccccccccccccccccffccffccffccffcc00ff00ff00ff00ff0fff0fff0fff0fffaaaaaaaaaaaaaaaaaaffaaffaaffaaffffffaaaaffffaaaaffffffffffffffff0000000000000000ffffffff00000000eeeeeeeeeeeecccceeeeeeeeeeeeccccffffffffffffffff003300330033003355005500000000005500550000000000
  | 3, 10 => 0x5555555555555555ffffffffffaaffaa000000000000000055555555000000000000000000000000eeffeeffeeffeeffeeffeeffeeffeeffffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000aaaaaaaa00000000ffffffffffffffffeeeeeeeeeeeeeeeee0e0e0e0e0e0e0e0
  | 3, 11 => 0xff00ff00ff00ff00ff55ff55ff55ff55ff00ff00ff00f000ff00ff00ff00f000eeeeeeeeeecceecceeeeeeeeeecceecc00003333000033330000333300003333f0f0c0c0c0c0c0c0f0f0c0c0c0c0c0c0aaaaaaaaaaaaaaaaffaaffaaffaaffaaeeeeaaaacccc0000eeeeaaaacccc0000ccccccccccffccffccccccccccffccff
  | 3, 12 => 0xffffffffffffffff00000000ffffffffee00aa00ee00aa00ee00aa00ee00aa00eeeeeeeeeeeeeeeeeeeeeeeecccccccc00555555005555550055555500555555ffccffccffccffcccccccccccccccccccc00cc00cc00cc000000000000000000ff00ff00ff00ff00f000f000000000000000000000ff00ffffffffffffffffff
  | 3, 13 => 0xee00ee0000000000ee00ee0000000000fcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0eeeeeeeeeeeeeeeeeeee0000eeee0000aaaaaaaabbbbbbbbaaaaaaaabbbbbbbbffffaa0000000000ffffaa000000000000ff00ffffffffff00ff00ffffffffffff00ff00ff00ff00ffffff00ffffff00aaaaaaaaaaaaaaaaeeeeeeeeeeeeeeee
  | 3, 14 => 0xfff0fff0fff0fff0fff0fff0fff0ffffafaeaeafafaeaeafafaeaeafafaeaeaeeeeeeeeee00ee00eeeeeeeeee00ee0000000000000000003333333333333333eeaaeeaa00000000eeaaeeaa00000000f0f0f0f0c000c000f0f0f0f0c000c000fcfcfcfcfcfcfcfc0000000000000000aaaaaaaaaaaaaaaaffffaaaaffffaaaa
  | 3, 15 => 0xffffaaaaffffaaaaffff8888ffff8888ffffaaaaffffa0a0ffffaaaaffffa0a0fffffffffffffffff000f000f000f000cccccccc000000000000000000000000ff00ff00ff00ff00ffaaffaaffaaffaafffff000fffff000fffff000fffff000aa00aa00aa00aa00ff00ff00ff00ff00ffffaaaaf0f0a0a0ffffaaaaf0f0a0a0
  | 4, 0 => 0xaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeffffeeeeeeeeeeeeffffeeeeeeeeeeeef0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3ffffffffcccccccc0000000000000000ffccffccccccccccffccffccccccccccf0f0f0f0f0f0f0f0f0f0f000f0f0f000ffffaaaa00000000000000000000000055555555555555554444444444444444
  | 4, 1 => 0xff00ff00ff00ff000f000f000f000f00aaaaaaaaaaaaaaaa00aa00aa00aa00aaf0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0fffffffffffffffff0f0f0f000000000ffffffffc0c0c0c0ffffffffc0c0c0c0ff00aa0000000000ff00aa0000000000ccccccccccccccccccffccffccffccffbbbbaaaabbbbaaaabbbbaaaabbbbaaaa
  | 4, 2 => 0x11111111111111110000000000000000ffffccccffffcccc0000000000000000aa00aa00aa00aa00aa00aa0000000000ffffeeeeffffeeeeffffccccffffccccffffffffffffffffffff000000000000aaaaaaaaaaaaaaaaaaaaffffaaaaffffaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeee000000000000000000000000ffffffff
  | 4, 3 => 0xaa00aa00aa00aa00aa000000aa0000000f0f0fff0f0f0fff0f0f0fff0f0f0fff00000f0f00000f0f00000f0f00000f0f0000aaaa0000aaaa0000000000000000ffffaaaaaaaaaaaaffff000000000000aaaaaaffaaaaaaffaaaaaaffaaaaaaff0f0f0f000f0f0f000f0f0f000f0f0f00fffffffff0f0f0f0ffffffff00000000
  | 4, 4 => 0xffff1111ffff1111ffff1111ffff1111333333333333333333330000333300000000aaaa000000000000aaaa00000000ffffff00ffffff000000000000000000ffffeeccffffeeccffffeeccffffeecc55555555555500005555555555550000ff00ff00ff00ff00aa000000aa00000000ff00ff00ff00ff00ff00ffffffffff
  | 4, 5 => 0x33333333333333333300330033003300ff00ff00ff00ff00fc00fc00fc00fc00f0f0f0f0f0fff0fff0f0f0f0f0fff0ffffffaa00ffff0000ffffaa00ffff00000000fff00000fff00000fff00000fff011111111555555551111111155555555ffffffffccccccccffffffff00000000ffffffffffffffff0000000000ff00ff
  | 4, 6 => 0x55550000ffff000055550000ffff0000eeee0000eeee0000eeee0000eeeef0f0f0f0f0f0f0f0f0f0f0f0f000f000ff00ff00ff00ff00ff33ff33ff33ff33ff00ff00ff00ff00f0000000f0000000ff00ff00ff00ff00ffffffffff00ff0000005500000055000000550000005500ee00ee00aa00aa00ee00ee00aa00aa00
  | 4, 7 => 0xccffccffccffccffccffccffccffccff00cc00cc00cc00cc00cc00cc00cc00ccffffaaffffffaaffffffaaffffffaaffaaaaaaaa00aa00aaaaaaaaaa00aa00aaaaffaaffffffffffaaffaaffffffffffffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000ff00aa00aa00aa00ff00aa00aa00aa00
  | 4, 8 => 0xffffffffffff0000ffff0000ffff000000000000ffffffff0f0f0f0fffffffffff00ff00ff00ff00ff00000000000000ff00aa00ff00aa00ff000000ff000000eeeeaaaaeeeeaaaa0000000000000000ffffffccffffffcc0000000000000000afafafafafafafafafafafafafafafaf0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
  | 4, 9 => 0xff00ff00ff00ff00a000a000a000a000ffff0000ffff0000ffff0f0fffff0f0fffffffffaaaaaaaa0000000000000000aaafaaafaaafaaafaaafaaafaaafaaafff00ff00ff00ff00cc00cc0000000000f0f0f0fff0f0f0fff0f0f0fff0f0f0ffaaffaaaaaaffaaaaaaffaaaaaaffaaaa0f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c
  | 4, 10 => 0xeeaaeeaaeeaaeeaaaaaaaaaaaaaaaaaaf0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0ffffccccffffccccffff0000ffff00000f0f0f0f0f000f000f0f0f0f0f000f00eeeeeeeeeeeeeeeeeeeeeeee00000000f0f0f0f0fffff0f0f0f0f0f0fffff0f0ffff5555ffff5555ffff0000ffff0000f0f00000f0f0f0f0f0f00000f0f0f0f0
  | 4, 11 => 0xffffaaaaffffaaaaff00aa00ff00aa00fff0ff00fff0ff00fff0ff00fff0ff000f0f0f0f0f0f0f0f0f0f0f0fffffffffffff0000ffff0000ffff0000ffffffff00005555000055550000000000000000ffffffffffffffffffffaaaaffffaaaa000000000f0f0f0f000000000f0f0f0fffffffff00000000ff00ff0000000000
  | 4, 12 => 0xee00ee00ee00ee00cc00cc00cc00cc00fffffffffff0fff00000000000000000000055ff000055ff000055ff000055ffcccccccccccccccceeeeeeeeeeeeeeeeffffaaaaffff8888ffffaaaaffff8888eeeeaaaa00000000eeeeaaaa00000000ff00ff00ff00ff00aa00aa00000000000000000000000000cccccccccccccccc
  | 4, 13 => 0xfff0fff0fff0fff00000000000000000ffffeeeeffffccccffffeeeeffffccccff00ff00ff00ff0000000000ff00ff00111111111111111133333333333333330f0f0f0f0f0f0f0f0f0fffff0f0fffff00000000aaaaaaaa00000000aaaaaaaa33333333330033003333333333003300fefefefefefefefefefefefefefefefe
  | 4, 14 => 0xaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeffff5555ffff55550000000000000000eee0eee0eee0eee0eee0eee0eee0eee000000000ffffffff00000000f0f0f0f0ffffaaaaffff0000aaaaaaaa00000000aaaaaaaaffffaaaaaaaaaaaaffffaaaa00330033003300330033003300330033ff00ff00ff00ff00ff00ff00cc00cc00
  | 4, 15 => 0xffffaa00aa00aa00ffffaa00aa00aa00fffcfffc00000000fffcfffc00000000aafaaafaaafaaafaaafaaafaaafaaafacccccccccfcfcfcfcccccccccfcfcfcfffff0f0fffff0f0fffff0f0fffff0f0f0f0f00000f0f00000f0f00000f0f0000cccceeeecccceeeecccceeeecccceeeeffffffff00000000fffff0f000000000
  | 5, 0 => 0xaaaaaaaafafafafaaaaaaaaafafafafa000000ff000000ff000000ff000000ff00000000ffffffff00000000000000000000ffff0000ffff0000f0f00000f0f0dddddddd00000000dddddddd00000000f0f0fffff0f0f0f0f0f0fffff0f0f0f0ffff000fffff000fffff000fffff000fffffeeeeaaaaaaaaffffeeeeaaaaaaaa
  | 5, 1 => 0xeeeeeeeeeeeeeeeeeeeecccceeeecccc00000000555555550000000055555555ccccccccccccccccddddddddddddddddaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeeeff00ff00ff00ff00cc000000cc0000005544554455445544554455445544554455555555555555555050505050505050ea00ea00ea00ea00ea00ea00ea00ea00
  | 5, 2 => 0xffffffffffffffffeeeeeeeeeeeeeeeeff00ff00ff00ff00ff00ffffff00ffffeeeeeeee00000000cccccccc00000000ff00ff00ff00ff00ff00f000ff00f00003033333030333330303333303033333cccccccccccccccccfcfcfcfcfcfcfcfffccffccff00ff00cccccccc00000000ffffaaaaffffaaaaffffaaaa00000000
  | 5, 3 => 0xff55ff00ff55ff00ff55ff00ff55ffeeeeeeeeaaaaaaaacccccccc00000000eeeeeeeeffffffffeeeeeeeeffffffffeaeaeaeaeaeaeaea0000000000000000cccccccccccccccc00cc00cc00cc00ccffffaaaaffffaaaaf0f0a0a0f0f0a0a0ffffaaaaffffaaaaffffaa00ffffaa00ffffffff00000000ffffcccc00000000
  | 5, 4 => 0xfffffffff0f0f0f0f0f0f0f0f0f0f0f0ff00ff00ff00ff00ff00ff00ffffffffaa00aa00ff00ff00aa00aa00ff00ff00eeeeeeeeeeeeeeeeececececececececffffaaaa00000000ffff000000000000ffffffff00000000fafafafa00000000ffaaaaaaffaaaaaaff000000ff000000aaaaaaaaffffffff0000000000000000
  | 5, 5 => 0x22222222000000002222222200000000aaaaaaaaffffffff00000000ffffffffaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbeaeaeaea00000000eaeaeaea00000000000f000f000f000f000f000f000f000fffaaeeaaffaaeeaaffaaeeaaffaaeeaaffffeaeaffffeaeaffffeaeaffffeaea
  | 5, 6 => 0x22002200220022002200220022002200aaaaaaaa00000000a0a0a0a000000000ccccccccffffffffccccccccffffffff00000000cccccccc00000000ccccccccffffffff00000000fff0fff000000000aaaaaaaaaaaaffffaaaaaaaaaaaaffffffffffff00000000fcfcfcfc0000000000005555555555550000555555555555
  | 5, 7 => 0xf0f0f0f0f0f0f0f0f0f0f0f0ffffffff15151515151515151515151515151515ff00ff00ff00ff00ff0fff0fff0fff0f5555555555555555555555550000000011111111000000001111111100000000ffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f0f000000000f0f0f0f0000000005055555050555550505555505055555
  | 5, 8 => 0xeecceeccaa00aa00eecceeccaa00aa00eeaaeeaaeeaaeeaacc00cc00cc00cc00ffffffff00000000ffffffff0f0f0f0ff0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0ffffc0c0ffffc0c0ffffc0c0ffffc0c0ff0fff0fff0fff0fff0fff0fff0fff0f0f000f000f000f000f000f000f000f00ffffffffffccffcc0000000000000000
  | 5, 9 => 0xfffcfffcfffcfffc000000000000000000005555000055550000ffff0000ffffffffffffffffff0000000000000000005555555544444444555555554444444400ff00ff00ff00ff00ff000000ff000011ff11ff11ff11ff11ff11ff11ff11fffafaaaaa00000000fafaaaaa00000000aabbaabbaabbaabbaabbaabbaabbaabb
  | 5, 10 => 0xffffffffffffffffff000000ff00000000000000000000000f0f0f0f0f0f0f0fff00ff00ff00ff00ff00ff00aa00aa00ddddddddccccccccddddddddcccccccc00ff00ff00ff00ff00cc00cc00cc00cc11331133113311331133113311331133ffffffffffffffffff00ff0000000000ffaaaaaa00000000ffaaaaaa00000000
  | 5, 11 => 0xf0f0f0fffffffff0f0f0f0ffffffffff0f0f0f0f0f0f0f0f0f0000000000000aaaaaaaaaaaaaaaaaaaaaaaafffffffff0f0f0f0f0f0f0f0f0f0fffff0f0ffffffffaaaaffffaaaaffffa0a0ffffa0a033333333333333333333333300000000ff00ff00ff00ff00ff00ff00ff000000ff00ff00ff00ff00c000c000c000c000
  | 5, 12 => 0x111111113333333311111111333333330f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3feeeeeeeeeeeeeeeeeecceecceecceecc00000000333333330000000033333333ff00ff00ff00cc00ff00ff00ff00cc00f0f0f0f0fffffffff0f0f0f0ffffffff00000000f0f0f0f000000000f0f0f0f00033003300ff00ff0033003300ff00ff
  | 5, 13 => 0xaaaaaaaaaaaaaaaaafafafafafafafafffffffffffffaaaaffffffffffffaaaaff00ff00ff00ff00fa00fa00fa00fa00ff00aa00ff00aa00aa00aa00aa00aa000000000000ff00ff0000000000ff00ffaaaaaaaaaa00aa0000000000000000000f0f0f0f0fff0fff0f0f0f0f0fff0ffff0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c0
  | 5, 14 => 0xffffffffffffcccc0000000000000000aaaaaaaa00000000aaaa000000000000ddddddddddddddddcccccccccccccccc0000000000000000ffffffffff00ff000000ffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff00000000aaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0a00000000000000000000ffff0000ffff
  | 5, 15 => 0xf0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0eeeeeeeeececececeeeeeeeeececececff00ff00ff00ff00ff00ff00f000f000aaaaaaaaaaaaaaaa00000000aaaaaaaaffffffff00ff00ffffffffff00ff00ff00ff00ff0000000000ff00ff0000000011111111ffffffff11111111ffffffffaa00aa00aaaaaaaaaa00aa00aaaaaaaa
  | 6, 0 => 0xff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000ff00ff00eeeeaaaaeeeeaaaacccc0000cccc000000aa00aa00aa00aa00aa00aa00aa00aacccccccccccccccc0c0c0c0c0c0c0c0c00005555ffffffff00005555ffffffff00550055005500550055005500550055ffff555500000000ffff555500000000
  | 6, 1 => 0x5555000000000000555500000000ffeeffeeffeeffeeffeeffeeffeeffee55555500555555005555550055555500aaaaaaaaaaffaaffaaaaaaaaaaffaaffaaaaaaaa00000000aaaaaaaaaaaaaaaaffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000000000033333333303030303333333330303030
  | 6, 2 => 0xff00ff00ff00ff00f000f000f000f05555555500000000ffffffff00000000ffffeeeeffffeeeeaaaaaaaaaaaaaaaaffffffff00000000ffffffffffffffff000000000000ffff000000000000ffff55555555555555555555000055550000f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0ffffaaa0ffffaaa0ffffaaa0ffffaaa0
  | 6, 3 => 0xfffcfffcfffcfffcfffcfffcfffcfffc0000ffff000000000000ffff00000000fcccfcccfcccfcccfcccfcccfcccfcccf0f0f0f0f0f0f0f0f000f000f000f000ffffffffffffffffaaaaaaaa00000000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0fafafafaaaaaaaaafafafafaaaaaaaaaf0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3
  | 6, 4 => 0xffffffffccccccccccccccccccccccccfaaafaaafaaafaaafaaafaaafaaafaaaf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8fafafafaf0f0f0f0fafafafaf0f0f0f0ffaaffaaff00ff00ffaaffaaff00ff00ffffffccffffffccffffffccffffffccffffffffffffffffcccccccc00000000eeeecccceeeecccceeeecccceeeecccc
  | 6, 5 => 0xfcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f044444444444444444444444444444444ffffffffffff0000ffffffff00000000ffffccccccccccccffffccccccccccccffffccccffffccccccccccccccccccccffffffffffffffffc0c0c0c0c0c0c0c0ffffffffff000000ffffffffff00000033333333000000003333333300000000
  | 6, 6 => 0xfffffffffff0fff0fffffffffff0fff033330000333300003333000033330000f000f00000000000f000f00000000000fff0fff0fff0fff0ff00ff00ff00ff00f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0ffffff00ffff0000ffffff00ffff0000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0fff0fff0f0f0f0f0fff0fff0f0f0f0f0
  | 6, 7 => 0xffffffffffffffffffffffffff00ff000000f0f00000f0f00000f0f00000f0f0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0fff0f0f0fff0f0f0fff0f0f0fff0f0f0fffffffffffffffffafafafafafafafaf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0ffffffffffccffccffffffffffccffccffffffffaa00aa00ffffffffaa00aa00
  | 6, 8 => 0xfffffcfcfffffcfcfffffcfcfffffcfc0000ff000000ff000000ff000000ff00ffffffffaaaaaaaaffffffff00000000fffff0f0ffff0000fffff0f0ffff0000ff88ff88ff88ff88ff88ff88ff88ff88ffffffffffffccccffffffffffffccccffffff00ffffff00ff00ff00ff00ff00fffffffffffffffffffffffff0f0f0f0
  | 6, 9 => 0xfffffffffafafafafffffffffafafafaffffffffffffffffffaaffaaffaaffaaff00ff00aa00aa00ff00ff00aa00aa00ffffffffffffffffcccc0000cccc0000fff0fff000000000fff0fff000000000f0f0f0f0f0f00000f0f0f0f0f0f00000fafafafa00000000fafafafa00000000ffaaffaaaaaaaaaaffaaffaaaaaaaaaa
  | 6, 10 => 0xffffffffffffffffffffccccffffccccfafaf0f0fafaf0f0fafaf0f0fafaf0f00000cccc0000cccc0000cccc0000ccccffffffff88888888ffffffff88888888fffffffffffffffffcfcfcfcfcfcfcfcfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0ffffffffffaaffaaffffffffffaaffaaffffffff00000000cccccccc00000000
  | 6, 11 => 0xffffffffffffffffffccffccffccffcc50505050505050505050505050505050ffffffffffffff00ffffffffffffff00ffaaffaaffaaffaaff00ff00ff00ff00fafafafafafafafa0000000000000000fffff0f000000000fffff0f000000000ffffffffcc00cc00ffffffffcc00cc00ffffffffffffffffffffffffaaaaaaaa
  | 6, 12 => 0x33003300330033003300330033003300fffffff0fffffff0fffffff0fffffff0ffccff00ffccff00ffccff00ffccff00fa00fa00fa00fa00fa00fa00fa00fa00fcfcfcfcfcfcfcfccccccccccccccccc0000ffff0000ffff0000000000000000fffffffff0f00000fffffffff0f00000ff00ff00cc00cc00ff00ff00cc00cc00
  | 6, 13 => 0xffffff00ff00ff00ffffff00ff00ff0030303030303030303030303030303030ffff8888ffff8888ffff8888ffff8888ff00ff00f000f000ff00ff00f000f000ffffffffffffffff8888888888888888ffffccccffff0000ffffccccffff0000ffffa0a0ffffa0a0ffffa0a0ffffa0a0fafafafafafafafaaaaaaaaaaaaaaaaa
  | 6, 14 => 0xffffff0000000000ffffff0000000000ffffffffffffffffffffffffffff0000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0ececececececececececececececececffffcc00ffffcc00ffffcc00ffffcc00f0f0f0f0000000000000000000000000fafafafafafafafaf0f0f0f0f0f0f0f0fffffffffffffffffffff0f0fffff0f0
  | 6, 15 => 0xffffffff00000000aaaaaaaa00000000ffaaff00ffaaff00ffaaff00ffaaff00ffffffffcccc0000ffffffffcccc0000fffffffffcfcfcfcfffffffffcfcfcfcfcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0faf0faf0faf0faf0faf0faf0faf0faf0ffffffffaaaaaaaaaaaaaaaaaaaaaaaafffffffffffffffffff0fff0fff0fff0
  | 7, 0 => 0xffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0fffafffafffafffafffafffafffafffaffffffffa0a0a0a0ffffffffa0a0a0a0fffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0fc00fc00fc00fc00fc00fc00fc00fc00ff00ff00ff000000ff00ff00ff000000ffffffffffffffffa0a0a0a0a0a0a0a0
  | 7, 1 => 0xffffffffffffffffffffffffccccccccffffffffaaaa0000ffffffffaaaa0000ffffffffffffffffaaaa0000aaaa0000ffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f055550000555500005555000055550000ffaaffaa00000000ffaaffaa00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x280401c1a01940a010070640b50281801c0601540a0100705c1650280401c1505140a0100704c0550280401c0604940a0441003c0650280400c0703940d010070180550280401c0c02d40a010070240550200401c0601540400c02004005
  | 6, 0, 0 => 0x28330c8200c40060280401c06014306010030bc2e0b40060340400c2c0800060880301c2b03c1f60280401c200502a602829010070180560280401c2803c0060280400c0709c266028250101d018056088070800f07c0660900a0100708c0560882101c2003c1f60280401c060780560280f0741c0180560280401c0606c056
  | 6, 0, 1 => 0x10470800f07c0660102111c2003c1f602804118070180560340400c450800060280411007054006028040e40f074066010431082003c41602804100070800060280401c2d0180560283f0f8200f40060f00a010070ec0660282501c1c0180560280401c3a0e40660e00401c0f01805601007080370183660d4070800f0d0066
  | 6, 0, 2 => 0x280400c071585560105401c2003c0060280414c0f0180560280401c3d1480660280401c0601451602825010070e4066028041400301c006028070e40f0700660900a010070ec0560280401c4f0180560280401c20138066028041184d080006028041300712c0060280401c4a018056028040800f1240060280401c480800b6
  | 6, 0, 3 => 0x1900a010070800660280401c630180560280401c6201805601003184600800060280401c200240060100f074370180560280401c5f018056178041740717000616c0401c2d018056028041680705c00602859010070180560280401c0f1480660280401c580ec0560280415c07030006010070e837018056010070800f0dc146
  | 6, 0, 4 => 0x280401c200187060280405c0f0740b60286f010070180560280400c201b80060280401c200186d6028041b0070000560940401c370180560280400c070806b60f00a010070183060280401c061a805601c0f070370180561a40401c2007c0660280401c680180560280401c0f19c0660280401c660180560280400c07080656
  | 6, 0, 5 => 0x280400c071dc056028250100705c0b60280400c1d154056010070e40f0dc0661d80a01007018056028041d4070800060280705c0f0700b60280401c740e40660900a010070143060103501c0f0180560280401c201cc0060280401c560182660340401c200000660f00a010070b40661c80a0104c01c2060280401c7103c066
  | 6, 0, 6 => 0x280401c820180560280401c580b40560280401c5c0000660280401c150180560280401c200183660280301c1c15405601003008812000060340401c201fc006010030800f1f800600c431f42003c4160280401c7c1582660900a010070b40560280301c2003c7b60340400c0712c0060280401c201e8006028041e478080006
  | 6, 0, 7 => 0x280401c060148f602804238070800060280422c0703c0b60288d1e0200f40060280401c200f41460280401c8c0180560280422c07228006028042240f0180562200a0100705c0f60280401c200502660280400c0721c0562180a010070800660280401c201f03660280400c070808560280401c200181e62105d01c8303c006
  | 6, 0, 8 => 0x280400c200749860280725c0f018056258070800f25406602807070060142660100705c0f0dc0b601003250930800061c80d0100301c2060280401c92018056028040f41d0180560280400c022280060280401c3a0180560280401c2003c146028040740601426602804244070800f60280401c5c1fc006010032402003c006
  | 6, 0, 9 => 0x2825010070180560288d1e02028000627c0a010070180562780400c070800f6028042742003c0060280401c9c0180560280703c1c0180560100301c371540560280301c200709860280401c480809b60280401c9a0180560280400c2c2280060280401c0f09c066028070f41c0180560280403c1d0180560289901007018056
  | 6, 0, 10 => 0x28042ac0301c0060900a010070803662a80400c072040060280401c3903c066028042a40f2a00560100329ca60800062940400c070040060280401c390f40662900a0100301c2061c80a0100301c5c60280400c0728c0060280400c07068006010072882003c0660280401c390182660100301c202840060280401c8303c0b6
  | 6, 0, 11 => 0x284c01c20070006010070f4370180560280401cb50180560280401cb4018366010b300c07080006010070dc060142660280401c201603660280401c06014b260280401cb1018056028b000c072bc98602804130200740060280400c072600560280400c072b80562b40a010070800f6028ac01007018056028041b007080006
  | 6, 0, 12 => 0x880301c0f07c05601007300370180560280401cbf0800060f00a01c0f0700662f80a01007018056028042f4bc0180560280401c20018bb60900a010070e80560280301cba03c0060280401c0f018b962e09601c0f0180560100703c370180560100301c200dc9860f00a0100f0740660280411807080b76028042d84c01c006
  | 6, 0, 13 => 0x280401cca01805602804324070180560900a0100f0740560d40301cc803c3460280401cc70180560280401c170f40b60280408c1d0180560f00a0940401c0663180a0100301c0560280400c073145560280401cc40180560280430c07080006028043080f0180560286f00c070d005602804304070800060280401c1702c266
  | 6, 0, 14 => 0x280400c073205560280401c200ec1460d4ce01c2003c346028b0130072bc0060900a0940401c0563340a0100301c366028041600f074056028041300700005602804118320800060900a01c0f070056010430800f0184160280401ccc0180560280708c1c0180560105d2242003cb760280401c3932c0660d40301c0f0d0056
  | 6, 0, 15 => 0x280401c0f018d960280401cd803c06602825010071600560340400c2007400635c0a010070180560280401c3d3580560280401cd5018056028033502003c00634c0301c2003c006028071600f0700560280401c20018d26028043440f0180560280400c071540560280400c07080d060280401c4b0183660280401c0f33c066
  | 6, 1, 0 => 0x2807070e001805637c0401c0f3780560f00401c0f0dc0660200400c070000560280401c930180560280401c8a018056028070ec1c0180560280401cdd0180560340301c2007000602804370070180560900a010070e40f60104c01c200dc006028040ec1d018056028db0100701805601003008810b40060280401cda000066
  | 6, 1, 1 => 0x280401ce40143060900a01007080bb6028071f40f0180560280401c3d0180560280400c070801660280301c5c0700060900401c0f0dc0560280401c390ec0660288401c0f0180560280401c060142660100708c3701805601003008930800060280401c20018e360280400c073889860280401ce10800660280400c5c074006
  | 6, 1, 2 => 0x28eb010070180560280400cea03c00602804074060143060280401c20018e960280401c583a0056028b00100703c1460280439c0f0180560280401c200b4146010071600f0dc0560280401c0f0180560280401c7c0142660280401ce60180560280401ce50180560280400c07080986034b000c072bc0060340400c07000056
  | 6, 1, 3 => 0x282501cf50180560280401cf40180560280401cf303c066010070ec370180563c8041840f0180560100301c203c40060280401c80018056028040b41d0180560280400cf00800f602807070060143060280400c0703cef60281100c1003c0063b80400c07080006010033b4ec01c0060280401cc00180560f00a0100301c556
  | 6, 1, 4 => 0x280401c20260136028040080f0180560d40339c2003c3460280401c170ec0b6010033b4070800060280401c39018306028043e80703c0660280400c073e40060280401c203e000635c240280401c0560280401c2003cf76028070b41c018056010d10800f07c0660280401ca00180560280400c0706c056028043d80f018056
  | 6, 1, 5 => 0xf00a010070f40660280401ccb0180560280401c390b40660f00a0100701826601003185024040060280401c310180560280401d0001805602804130070800063fc0400c070800060280401c200001360100301cfe03c0060100301c5c0dc0060280401c203f41460280400c073f00560280401cfb0180560280413007080986
  | 6, 1, 6 => 0x900a010070f40560280400c2003d076028110f80f0180560290601c0f0180560290500c070803460280401c1003c0660900a010070142660280415c070640060280401d040180560f00a0100703c0660280400c070540b62580301c0f254056010610800f40c066028040b00f0180560280400c2c0809860280401c58374056
  | 6, 1, 7 => 0x10070b4370180560200400c070800060900a0100703c0560280401c58014266028042d80301c6b60280442c0f0180560280401c4e0180560282201c0f0180560280400c450809860280401d0a0180560280401d0903c0660280401c0f0190860280401c55018056028041180720c006028042d807120006010070dc06014306
  | 6, 1, 8 => 0x280401c170b40b60340400c07080986028040801d018366028041302c0800060100710c0f0180562105d01c2003cb7602804118890800060280401c7f1540560100301c2003d0f64389600c0708000601003185020b40060104001c200dc0060280401c580f40560280401d0d0180560281801c200000660280401d0c03c066
  | 6, 1, 9 => 0x280400c074600560280401c1713c0b602917010070180560280401d16080366028040c80f0180560280400c070d9156028070801c01836602804451130800060280401c3b0180560280401c06015126010070800f4440060291001c2003c0060340400c07080006028330c8200f40060280400c070001260280411c0f018056
  | 6, 1, 10 => 0x28044780f0180560280401d1d018056028040e81d0180560280401d010180560880311c2003c1f6028040800f0741460280401c202600660280401d1c0180560100703c3719c0660280401c480180560280401ce00180560291b0cc070800060280401c1702c5160291a01c0f4640560288d01c0f0180560280413045080006
  | 6, 1, 11 => 0x280301c204880060280401d210180560280401c201fc9860280401c0f48005603404130070800060280401c060d8056418070800f07c0660282501007080146028070e81c018056028070800f0701460280400c0712c9860f0240280401c0f602869010070180560280401c060151f6
  | 7, 0, 0 => 0x280401c200000606dc5e0112801c2003c007010071082003c37001c0a010070ac0f1fc0070280401c3d12c7f001c0a49c070800f4980070280301c7d0e820001c0a010070803b018057028690100301c4b001c0a00c07494200700070280301c2003c1c02dc0a010034900f12c4170280400c0712c0047dd230880301c2003c1f70280301c930801c001c0a00c200741c380007
  | 7, 0, 1 => 0x334720280400c070e9c720100301c430800f70280415c0712020001c0a4ac0400c07080007028250100301c2002dc0a0100703c7c12c0070280401d2a0800f019c0a0104401c2003c1470280400c070800023dc0a011290800f074067028040e8200747f001c0a01007081011fc007028990100301ce2001c0a0800f0741c0000672e0690100301c20001c0a0100703c7c158007
  | 7, 0, 2 => 0x280400c0703d2d001c0a010030c8200b4007028290100708000019c0a1a40401c201fc0070280400d2c01c20001c000280401c060143060280401c3a03c06015c0a094040801d0000670100301cc708037001c0a210030800f074007028044902003c7f105c0a010070807f0011f70280400c070e820261c0a00c070e84b0700070280400c2007400099c0a0100303c1d001157
  | 7, 0, 3 => 0x289900c074c420001c0a0100311c201280070280400c0708000349c0a00c7d0800f0740070280401c0f12c7f001c0a0100301c8a05c0070280400c200f41d001d300100301c2003c0070292f0100301c20001c0400c07080ca0dc007010033240708037001c0a0112e1e00f12c0070280401c20000060c1c0a0100703c561fc0070280400c0712c000d9c0a0a40301c2017c007
  | 7, 0, 4 => 0x280400cbd44c20001c0a010034dc070800070280400c0708136001c0a4a4070800f070067029350100301c20001c0a0100703c4b001347028070e8201fc1c001c0a0100339c3a0800070280400c0735400015c0a0100301c202480070280400c074cc20001c0400c07081320dc0073c80400c614080f001c0a2340301c200b4007190720280400c07081c720280400c470800f7
  | 7, 0, 5 => 0x280400c070813f001d3e0280400c0703c0070280301c0f07000455c38010070800f0000670280401c201fc000d9c0400c070813d0dc007028990100301c20261c0a0109601c0f018057028044f0070800f019c0a0100301c1703c0b7334720280400c0f075c0a010034ec2003c0070100301c3a2d037001c0a4e80400c070800070280400c0708139001c0a4e00301c20428347
  | 7, 0, 6 => 0x28db0100301c00015c0a0100301d4203c007029410104601c20001c000280401c2d0180560280400c0708140001c0a094044a4070800670280400c0703c00365c0a010b600c070002670282501c2007000019cb82580301c203300071c80a0100301c200edc0400c07080cc0dc0070280301c2007000099c0a01007080660f40070280301c7d0809a001c0a00c0f12c1d070007
  | 7, 0, 7 => 0x28250100312c1d001c0a0104401c203f4007028250100301c00455c0a010070802d0000672940a0100703c06015c0a0114801c2003c0670280400c2003c1d001c0a51c0411807080007028990100301c20001c0a01003080e607400702804084070802d001c0a0100301c205180070100301d4503c37001c0a5100400c070800070280400c3b07400015c0a0100301c2050c007
  | 7, 0, 8 => 0x280400c205381d001c0a010030800f5340070280400c070ac2d001c72029170100301c2070280400c070814c001c720280400c320800f70282003c1d1fc1c001c0a0100301c4b0003071c80a0100708006099c0a010dc00c0700005752c0a010034902003dc0a010b600c070f40071c80a0114a01c2003dc0a0a40400c0712c0075240400c610800f001c0a00c070803d070007
  | 7, 0, 9 => 0x48c0400c470800f07dc0a010070e8000180573c80400c610e820001ccd27c720280400c0770280400c203001d001c0a094040801d1fc0070280401c4208151001c0a00c070801c5400070280400c0717020001ccd0280400c0703c0571c80a010070803d019c0a0100301cdd00005702804118071e020001ccd1c80a00c0703c1c70280401c2003c00051c0a0100353cec01c007
  | 7, 0, 10 => 0x28250100301c20261c0a0940301c4b07000755c0a0100703c4b001c0a00d560b80f0700070280400d550800f001c0a0100301c8a0000570280401d5403c00019c0a010070807f0003070280301c203981c001ccd1c80a0940400c0770280400d240802d105c0a0100301d530800070280400c0708000549c0a00c070ec1c0000571c80a2340301c2003dc0a0a40401c201fc007
  | 7, 0, 11 => 0x280400c070b44b001c0a010070802d1f00070103500c070810a001c0a00ce70800f0700070280400d590800f001c0a010070800f5600070100301c2035437001d230100301c200ec1f7029410cc070e820001c720280400c0712020727c0a0100301c20001c880280400c070800f71c80a0100301c20381c0a0100301c2d158007028250100703c06015c0a0104601c20000067
  | 7, 0, 12 => 0x280400c0708000571c240280401c200ec0071c80a010070800f019c3c0100301c0f0dc0070280401c2013c00019c0a36c030cc070800071c80a0100301c4b099c0a010070804a0000671c80a0102101c2003dc0a0104601c2005c0071c80a0100301c20471c0a0102101c201280070280400c0703c0b015c0a0940400d560b80070280456c2003d5a001c0a0100301c93000057
  | 7, 0, 13 => 0x1c80a0100301c2b03dc720280400c070f44b71780a0104601c20001c0a0100301c2b1280070100329c070800f001c0a0112e1e0200b40070280400c0703c95015c0400c200ec1d0dc00736c0400c0708037001c0a0100f074000180570280301c203001c001c0a094070807f070007028250100339c20001c0a01003080800740070280401c2003d5e001c0a010030800f574007
  | 7, 0, 14 => 0x58c0400c070802d001c0a00c07070e00000570280401d6203c06015c0a0100301c0f3580570282500c203d41d001c0a010035842003c0070280401c200b4004d1c720280401c201fc267029410cc2003c1d001c043700301c200dc0071c80a010030e820075c720280400c070810170280414c2003c00019d600100301c2003c0070280401c200b47f001c0a0100301d5f374057
  | 7, 0, 15 => 0x280401c205a87f001c720280401c200f47f70280400c0738420001c72028690100301c207028030802d0741c001c0a010035a4200740070100301c2037437001c0a01003080a00740070280400c070800f5a1c720280400c070811f70280400d6701c20001c0a0100301c004556670280401ce403c06015c0a010031180712c007178041740720c0f001c0a010035940f590007
  | 7, 1, 0 => 0x280415c1703c1d001c0a4e00301c200ec3470280400c071284b001c0a5b40301c2003c0070280400c3e4080f001d6c48c0400c070800f7028044a40703c06015c0a010070e87f00005700c070803b07037001c0a0100301cc80002670280401d6b08000019c0a01c0f070000180573c8031842003c1c001c720280400c0703c5670280301c202001c001c0401c3a08037000067
  | 7, 1, 1 => 0x288400c0703c00015d230102101c2003c1f70280400d7001c0f015c0a0100301c0001426702804118070807f001c0a010030083a0800070100301c230dc00015c0a0100301c2d5bc007028250116e01c20001c0a01007080580ec0070100301c8a08037001c0a0100301c20000e370280401c205a8004d1c720280400c0703c4b71c80a010070800f1f1c0a0100301c4f12c007
  | 7, 1, 2 => 0x100301c2003c3702dc0400c0724c200dc00716c0401c200b400019c0a5d00400c070800070280401c205cc7f001c0a01007080060143070280400c075c820001c0a0100301cc80f400748c0401c2003c1f019c0a0104c01c3a080007028250100700006015d570280401c205c40073c8250100318420001c0a0100301c390ec007028590100708000019c720280301c3a0801c7
  | 7, 1, 3 => 0x280301c7d03c00015d230100301c2b03c1f70280400d2a0800f105c0a00c075a4200700070280401c201287f001c0a0117601c2003c0070280301c202801c001c0a0100301c3d0000570280401c2017c00019c72028044b8780800f75d40400c070800f001c0a2c00301caf0002670280400d4f01c20001c0400cec01c0f0dc0070100301d2508037001c720280400c07080367
  | 7, 1, 4 => 0x280400c0703d7d015c0a15c0705c0f070007028ac0100301c20001c0a0100301c8303cb77028b000c072bc3d001c0a0100301d7c0800071c80a010070800f4d1c0a0117b00c070800f70280401c205e87f001c0a0100f0747f0000570280401c4b5e400019c040800f074370000670280400c07080005e1c720280401c2003c7f7028030f82003c005ddc0a010070804f1fc007
  | 7, 1, 5 => 0x28b00100301c20261c0a0100760c0f0000670280401c2018800019d571c80a010070802670280400c206081d001c0a010036042003c0070280401d800800f001c72028030800f0741c7028990104c01c20001d230100301c2007d1f70100301c3a12c37001c0a0100301c0f2dcb972940400c8103c1d001d570280401c200b40070280400c07080005fdc0a010035f820074007
  | 7, 1, 6 => 0x280401c0f0d006015c0a0100339cc803c0070280400d8801c20001c0a0100301ce60000570280400c0739400015c0a01003080bc61c0070280400c2c0e820001c9f1c80a010030801d7028250105701c17001c0a2c00401c0f0180570280401c200b406015c0301c20070e00dc0076180a0100301c20001c0a010070800f6140070280401c2018c00019c0a0100308184074007
  | 7, 1, 7 => 0x280400c200c41d001d571c80a010070803d70280401c201a000019c5e0105d2242003c00763c0a0100301c20001d8e0280400d8d0800f70958c0100301c20001c0a01007080660000671c80a0940400c20075c0a0100301d8b08000748c0400c0703c4b07dc0a0100301d5f0142670280400c0762820001c0a1640400c0712c007028043380708000099c0a0100301d89080007
  | 7, 1, 8 => 0x280401c20000061a9c0a6440400c070800070293801c2003c34019c040d40301c200ec0071c80a0100301c200c1c0a010075ac201fc0070280703c7f07000015c0a0100339c0f0000570280301c2003d90001c044a4070800f0dc067010070e8201fc37001c070800f070370000670280401c0f018de015c5b0100301c2d12c007010030bc070802d001c72028290100301c207
  | 7, 1, 9 => 0x28030082003c1c001c720280400c070817170100301c200dc00099c0400c0f12c1d0dc0070280400c0701805099c0400c0703c370011572940301c8103c1c001c0a01003080cb0740070280400c0757c3d015c0a0119200c070800070280400c07080002c9c0a0100301c20000e9702804338070803d001c0a4380400c070800070900a0100703c4b001c0a0100301c4b17c007
  | 7, 1, 10 => 0x28046540712020001c9f1c80a00c070801c70280401c206500f019c5b010070802d1fc00702899010030b020001c0a0119300c0708000748c0401c2003c7f07dc0a0100301cc000005702825010071fc00015c0a1640401c201fc0070280400c940800f001c250100708037000067028eb0100301c00015c8400c070800f0dc0070280401c3903c00019cb82580301c20000267
  | 7, 1, 11 => 0x281100c3e0e820001c0301c7d0800f0dc0070280401c201fc5f001c720299d0100301c2070299c0100301c20001cb82580301c200f40070280400c2003d9b001c0a0119a01c200f40070280400c0708199001c0a0940400c0208000727c0a0100301c20661c0400c070803d0dc0070280400d9703c1d001c0a0100301c3d0180570280400c0712d96001ca50940400c07204007
  | 7, 1, 12 => 0x17804174070e820001ccd1c80400c0703c3770280400c072d082001c0a0100301c6612c0070280400c070819f001c720280400c070802d702804338070800f001c0a1bc0401c200000670280401c4208000099c0a0100712d791fc0070280401c206783d019c040800f0747f0dc0070280301c200c41c001c0a09404130070800071c80a0940301c20071d571c80a010070800f7
  | 7, 1, 13 => 0x280401c5803c4b001c0a01007108200f40070280400c0720000015c0a010ce39c2003c0070293800c0703c4b0d1c0a0119501c3d12c0070280400c890800f2ddc0a68c0400c0708000700c0703c4b07037001c0a01003688070800070280400c2d07400015c0a00c07080cb0700070280400c0768420001c0a0100301c6812c0070280400c0765c9a001c0a6800400c07080007
  | 7, 1, 14 => 0x282200c070e820001c250100301c4b0dc0070280301d9703c1c001c0400d560b80f0dc0070280400c450e820001c0a010070800f6980670100301c2003c37001c0a00c2c0800f0700070280400c0703c06015c0400c07080e60dc007028071f4420800f001c0a0100301c830ec007029a50100301c20001c0400c070ec370000570280400c0703da4001cf2010031840f000057
  | 7, 1, 15 => 0x2825010030b020001c0a0940301cf500005701c2003c7f07037001c0400ce70800f0dc0070900a01007080000c1c040d4070800f000067029410cc0703c00015c0a010070800f6780670280400c073d000015c0a2100301c203280070280400c076a020001c0a01003081790740070280401c201a07f001c720280400c070e80570280401c201987f001c72029a70100301c0f7
  | 7, 2, 0 => 0x280401c420800f001ccd0280400c070ec0070100301c2030037001c25010070807f0dc0070280401c3903c7f001c0a00c07080f517c0070280301c2d07000015c760280401c200000670280400c0728000015c720280400c4601c207178041742003c1d001c0a011a92d80301c0070280400c4d0800f001c0a0940400c0765c0070293801c2003c7f0d1c0a0100708066001347
  | 7, 2, 1 => 0x280400c070e8202ddc720280400c070804f70280400c07081af001c720280400c070804a70280400c07081ae001c0a2640400c450800070280400c0731020001c0a6b40400c070800070280401c2003dac001c0a010030810a0740070280400c07080001ddc0a6ac0400d130800070280400c2007400155c0a010033082003c0070100301c2003daa001c0a1bc0400c0712c007
  | 7, 2, 2 => 0x900a010070802d001c0a0100301c0f6dc0071c80a011b601c2003dc0a0100301cc70800070280301c205e41c001c0a0100301db50800071c80a0100303c1d015c0a01003080230740076d00400c0724c20001c0a6cc030f82003c0070109601c2003c1f019c0a0100301c206c80070282200c2003c1d001c0a0100301c206c40070280400c07081b0001d230100301c200b41f7
  | 7, 2, 3 => 0x280400c076e80f001c0a0100301c3a0809b70280401c8303c00019c0a01003434200740070100703c3700006015c0400c07080800dc0070103500c0703c4b001c720280400db901c0f70280400c076e020001c0400c200b41d0dc0071785d01c2003c1c001c0a0105722c0703c0070286f010070807f001c0a010070ec4b0000670280400c0708162155cf20280401c0f018057
  | 7, 2, 4 => 0x280400c076f820001c0a010030080f0000570280400c07081bd001c0a01003224200ec0070280400c2003c1d2ddc0a010030b80f6f000702804450070800f001c0a0100703c1c018057178250105d01c20001c0a00c070810a0700070280400dbb01c20001c000280401c200183660280400cfa01c0f001c0a0100301d020ec0070280400c0708132001c0a00c070801c000557
  | 7, 2, 5 => 0x28250100311420001c0a0100301c20708007028b00104c01c20001c040d4070800f1fc0070280400dc10800f001c2500c07080f50dc0075043301c2003c37001c0a010440800f0740070280400dc00b80f001c0400c0710c3a0800071c80a0100301d6b081c720280301c0f0700570280301c2008c1c001c0a010030800f6fc0070280400c070813d001c720100301c3a080377
  | 7, 2, 6 => 0x340400c070e820001c0a01007080580b40070280400c070c400015ccd0280401c0f0000670293800c070802d0d1c0a0100301d000000570280401c1508000019c72028250100301c0571c80a1640400c07081d230100301c201281f700c070802d07037001c0400c075a4200dc0070100301c2028037001c0a0100703c3701805770c720280400c07081c9f1c80a0100301c057
  | 7, 2, 7 => 0x1c80a0100301c2017dc0a0100301dca0800070280400c070e42d001c0a010031850203c0070280400c070800f725c0a0100311c3a0800070105701c1703c37001c0a0100301c207200070280400c07081c7001c3c0280400c070002670280401c2020800019c0a00c07434200700070100301c2003dc6001c7216c0400c070802d70280400c0771420001c0a0100371007080007
  | 7, 2, 8 => 0x280400c0774020001c0a011cf00c0703c0070280401c2003dce001c0a0100301c207340070280400c0703c55015c0a110070800f0700070f00a0100301c3d001c0400c430800f0740071c80a0100301c4b5e5c72010030800f0743770280301c2003c1c2ddc0a0100301ccb0000570280401c3a0801f019dcc0280400c07080007029cb010070800f019c241c80a010070800f7
  | 7, 2, 9 => 0x280401d0203c00019c0a2c0030b0af03c0070280401c8303c7f001c0401c0f1fc370000570280400c0775020001c0400c0710c202680072640d0100301c20001c0a09404110070800070280400c070800021ddd300c070800f748007010031842003c0040dc0a010033442003c007744720280400c07081c0a010070ec4b1fc007028250100301c202ddc0a010030b00f000057
  | 7, 2, 10 => 0x280401c201fc002edc7200c070800f0703770280400c0712c82001c0a01007080e40f40070280400c320e820001c0400c020800f0dc0071c80a0100301c201a1c0a010070808c00006735c0a0100301c20001c720280400c07080667028040800f0741f019c0a0100301c20001d57028042242003c00019c0a0100301c1512c0070100301d7e08037001c0a0100705c0f0000b7
  | 7, 2, 11 => 0x280400cec0b80f001c0a2340301c3a0800071c80a0100301c3903dc0a0100301c1003c0070280400c0776420001c0a010031300708000727c720100301c200ddc0a010030803b074007028db0100301c20001c0a0100301dd803c0070280400c0740901001c720280401c201600f70280400c07081d7099c7202804654070803d70280400c070800f759c0301c430800f070007
  | 7, 2, 12 => 0x280400ddb0800f001c0a0105d01c0f0180570000a010070800f05180a01007080821fc007028047680301c20001ccd0280401c0f1fc007028046544601c20001c0a010033b0070002670280401c150807f001c0a01007080000188f70280400c070800b099c250100301c430800070100301c200c437001c0a044030f80f0000570103500c070802d001c720940400c07080377
  | 7, 2, 13 => 0x2804084070e820001c0a010070800f40c067034250100301c20001c0a011de01c2003c0070280400c0777420001c0a45c0400c200740070000a010070e80601580a010033b0070f40070280400c070803d02dc0a0100301cc8428007028070800f0701f019c5e0105d01c0f0000570100301c2032c37001c0a00c072bc0f770007028040801d00006099c0a00c470800f070007
  | 7, 2, 14 => 0x280401de10800f001de00280400c070800f7028042d80301c3b001c0400c0765c0f0dc00702825010070801f019c0a011df01c2003c007010030b02003c37001c0a00c070803b0700070280400c0742800015c0a0100301c8c12c007028040803d07400019c0a010032240f12c007028250100311c20001c0a0100301c001540570280401c3a08000019c720286f0100301c207
  | 7, 2, 15 => 0x28070801c00006099c0a1649600c070800070280400c0724c20001c0a0100301de60800070280400c20074e0001c0a010074080f1fc0070280400d0b03c00015c0a4e00401c0f0180570280400c0713800015c0a0100301de50800070280400c0722820001c0a0100301c207900070282200c0703c00015c0a234030800f0740070280401de303c00789c0a0100708162018267
  | 7, 3, 0 => 0x280400c204701d001c720103500c070800f70f00a0100301c0f019c0a00c320800f0700070000a0100f0740601580a01c970800f000067010070800f79c37019c0a010070808c1fc0070280400c0720c2d001c0400c070b4370000570280400c070800f02dc0a010890800f1fc007028042a4780800f001c0a0112901c200182671c80a010070803b019c0a0100312020074007
  | 7, 3, 1 => 0x280400c0703cb7015c0a7ac0400c07080007028044a4070803d019c0a01c200f41c0000670288400c0708000099c5e010070800f7a8007028040800f07400019c72029e9010070800f70280400c4b07400099c0a2640401c200000671c80a0100301de8081c0a0100301c000991570280400c0743400015c0a010034903a080417028040842003c1d001c0a010071099703c007
  | 7, 3, 2 => 0x280400c077b420001c0a00c071f42000026702804338070810a001c0a2100301c200f40070280400c07081ec001c0a010030ac0f0740070280400c3d12c1d001c0400c07081790dc00755ccd0280401c0f001c0a0100301c3d0011570280400c0758856099c0a010070e8201f00070280401c4b000060c1c1100c3e0800f0dc007028044900703c06015c0a0940400c32080007
  | 7, 3, 3 => 0x28044b8780e820001c0a00c071f4200f4007028040cc0703c06015ccd1c80a0100301c2671c80a7c00400c07081c000280703c1c018056028044b80703c06015c0a0100301def080007028047b80703c06015c0a00c0712020070007028040801d1fc00099ccd0280400c070b40070280400c204041d001c0a0100301d6212c2670280401c205887c099c0a010070809a000067
  | 7, 3, 4 => 0x28042d80703c00019c0a010200f41d1fc007028044a4070800f019c0a0100703c060142670280401c3a0807f001c0400c070810a0dc007028070800f07000019c720280400c070ec4b702869010030801d001c0a00c0712c1c0002670100301c200dc00155c0a010037c82003c0070282101c2003c1c001c0a010070800f019f170280301c204701c001c0a010030801d0011f7
  | 7, 3, 5 => 0x1c80a0100301c8303dc720100301c0f0dc0570100301c2008c37001c0a0100301c0f0011570280400c0703df4015ccd1c80a0100301c3d7028990100301c4b001c0a0100301c230180570280401c3a080004d1c0a0119a1e02003c00727c0a0100708000019c0a01007081621fc2670280400c077cc20001c0002825010070180560880301c2003c37001c0a0100303c56074007
  | 7, 3, 6 => 0x900a0100301c0f015c0a0100703c3d0180570280401c0f02c06015c0a010074582003c007028250100708000019c0a01003490202684170280301c2b03c1c001c0a00c070f44b0700070100301c4303c00015c0a010035582e000267028250102101c20001c0a010070b44b0000670280400c0f12c1d001c0a010037d807080007028040800f1f01d001c0a0100301df5080007
  | 7, 3, 7 => 0x28034902003c1c105c0a00c070801c0011f70100301d0d08037001c0a0100301c9a12c007028250100301c2b001c0a010030801d0003670280400d560b83d001c0a7e00400c070800070280400c074082d001c720280401c200ec7f7028070807f07000099c0a0100339c200002670280401c204fc7f001c0a0112e0800f7dc007028030e8200741c001c0a00c0708101070007
  | 7, 3, 8 => 0x334720280400c0703dc0a0100301cc80ec0071780417407080ca001c720280400c070542070280401c0f07c06015c0a00c0703c560700070100301c2003c372ddc0a01c200f47f0700070280400ce70803d001c0a0100311c0f0000571c80a010037e407081c0d2c00400c07080007028040800f0747f001c0a1a40301c2007000702899010070807f001c0a01003224200b4007
  | 7, 3, 9 => 0x28250100301c56001c9f0280400c0712c0070280400c070ec00015c0a010070809a1fc0070280401dfd0800f019c0a010070800f019fc71c80a011fb01c2003dc0a0100301c205883670104401c2003c37001c0a0100301c2003c9870280301c0f12c1c001c0a01c2003c7c070007029fa00c3e0800f001c0a0940400d240804171c80a0100301c20209c0a0102003c1d001347
  | 7, 3, 10 => 0x2829010030801d001c0a01c2003c7f0700070280400ce70800f001d570280401c3a08000716c0400c0724c20001c720280401c0f12c067028b000c072bc3b001c0a4b8780800f0700070280301c20070000d9c0a0100301c5803c057028250100301c4b001c0a0940401c201f0007029ff0100301c20001c0a0100301c20394007029fe0100301c20001c0a0105701c1703c0b7
  | 7, 3, 11 => 0x280401c2d12c7f001c720280400c074080f7028250112e1e020001c0a45c0400c07000057028042a42003c002a1c0a01c2003c1c00134727c0a010070807f001c0a010030c80f0000570280400c20074000c1c000280401c3903c066028042d80703c7f001c0a01007000060142670280400c0708000805cf201003184200002670280400c0708200001d380d40301c2003c347
  | 7, 3, 12 => 0x280401c3e03c06015c0a0940401c200013470280400e050800f001dc33340a0100301c00755c720280401c200edc0a010070800f810067029410cc0708000099c720280400c070808c70280480c0301c3a001c720280400c890800f70280401c3d00006015cf201003184200f40070280400c07080c0001c0a0940401c201fc0070280400e020800f001c0a3ac0400c07080007
  | 7, 3, 13 => 0x100710c420800f001c0a0a40301c200700070280400c0738000015c0400c470800f0dc007029410cc070803d001c0a0100301e0903c0070282500c200741c001d57028040800f0740070280400c0757c3b015c0a010ce01c200ec0070280400c078204b001c0a2b00401c200000670280401c2081c7f001c0a8180400c070800070280400c07080ca2ddc0a2340301c0f000057
  | 7, 3, 14 => 0x100301c0f0dc67001c0a0102003c1d83c0070280400c200b41d001c0a0102003c1d0180570280415c0705c00099c0a00c070801c0003070280400c072b820001c0a010070807f8380070280401cc803c00019c0a010038342003c0070280400c0712000015c0401c2003c3707c0670280400e0c0800f105e0b010031842003c0070280400e0a01c20001c0a010030bc2e03c007
  | 7, 3, 15 => 0x100301c6124c20001c0a0100301c208480070280400c07080340d9cb82580301c200ec0070280422c070803d001c0400c070803b0dc0071c80a010030801d099c0a0100703c000180573c80400c610800f001c0a0100301c3b0180570280400c0708000261c0a0102101c0f0000570280400c0747000015c0400c07082110dc007028045b8070800f001c0400c070800f8401f7
  | 7, 4, 0 => 0x1c80a0100703c4b1fdc0a0100301c203d00070280401c20000062c9c0a010030800f8640078600400c610800f001c720280400c200f41d71c80a0100301c3a081c0a0100301c200021770280400c0708216099c0a0102101c20854007028b001caf03c00019c0a01007080b10000671c80a01007080060c1c0a8500400c070800070280415c0705c3d001c0484c0301c2003c1f7
  | 7, 4, 1 => 0x55c9f0280401c20001c0400c320800f0dc0070280486c0301c20001c0a0100301c4b0016670280400c0747400015c0a010033d82003c0070280400cec0b00f001c0a010071fc00014267029410100703c06015c0a0100301c20868007010070803700006099c0a010030e81d0000570280400c0740400015c0a00c330c82003c00755c0a01c2003c1c001c0a4e00400c07080557
  | 7, 4, 2 => 0x10070803d0dc00019c724f80a0100301c0f70280400c0208000099d570282501007080007028030f82003e1d001c0a010034900f104057028042d80301c2d001c0a0100301c000151f70280400c460801d001ca50100301c810002670280301c200b41c001c0a01c2003c1c0180570280401c0f01919015c0a01007108200ec0070280301c2007000871d170100301c200dc007
  | 7, 4, 3 => 0x280401c0f1f000015c72028990100301c2070280400c0703e24015ca50100301c810f400702a230100301c20001c0a0100301c208880070280401c2003e21001c0a0940401c200180572340301c2003c37001c0a010070800f88000702804338070821f001c0a010030800f8780070280401c3d1fc00015c0a0100301c152040071c80a00c070801c099c0a1a40400c07000057
  | 7, 4, 4 => 0x280400c0703e26001c0400c07120200dc0070280301c3a07000015c0a0112901c2032c0670100301c2038037001c0a00c070801c8940070280401c0f5f47f015c720280301c200f41c70280401d5f03c06015d8c0100301c2003c0071c80a010070802d019c720280400c2003c1d70280401c7803c06015c0a010030804f0740070280400c020803d001c0a010030804a074007
  | 7, 4, 5 => 0x10070800f0dc00019c0400c0712c370002671c80a0100301c20269c0a0112e1e00f00005702803118070801c001c04084070800f0dc0070100301c2047037001c0a0100301c208a80070280400c0700036015c0a0100301c4b000b278a40a0100703c06015c000100703c370180560280400c070800f8a1c0a010073200f1fc0070280400c072c44b001c0a89c0400c07080007
  | 7, 4, 6 => 0x100301c3d12c37001c240280401c3a0800070280400c0765c00099c0a010030082003c0070280400c078c020001c0a010030b0200002670280401c0f000054d1c0a010037d82c0800070280400c0703e2f001c0a0122e01c2003c0070280400e2d0800f001c0a0100703c7f00005702a2c0100301c20001d230100301c3a0801f72e09601c2003c00019c0a00c070800f8ac007
  | 7, 4, 7 => 0x100301c2040437001c72028042d80301c0f70280401c201fc002c9d571c80a0100703c4b702804130070800f001c0a010078cc2003c0078c80a010070800f001c720280301c2003c1c70280301c2013c1c001c0a2c0072bc0f1fc0072f80a0100708000019c0a01007080b11fc0070280400c0708231001c0a00c070804a0700070100301c2b03c37001c0a010bd080bc000067
  | 7, 4, 8 => 0x280400c0708100001c72028250100301c2070280301c7d65c0f001c5e0280401c0f0180570286f00c07080000d1c0a0100301d970f40071c80a0100301c2d12dc0a010ce01c0f12c0070880301c2003c0007dc0401c20300370000670280400c2c0803d001c9f1c80a0100301c207010070807f0dc00099c0a010035ac200740070280303c1d07000015c0400c3a0801d0dc007
  | 7, 4, 9 => 0x280400e3801c20001c0400c0703c560dc007028290100301c00015c0a0100301c208dc007010070803d1fc37001d23010030800f0741f7028250100307400015c0a00c070801c8d800702859010030801d001cc60280400c070800071a40400c0708037001c0a010038d42003c007028048d0070800f001c0a0100731020000067010034902003c37105c0400c07080370011f7
  | 7, 4, 10 => 0x280400c075e400455c0a010071984b1fc0070280401d5f03c7f015c0a044030f8200002671c80a010070802d1fdcb82580301c0f12c0070900a0102003c1d001c0a010030801d17c0070100301c0f12c37001c0401c2003c7c0dc0071a40400c0708081001c0a0100731c200000670280400c07000050c1c0a010070803903c067029a50100301c4b001c5b010030802d074007
  | 7, 4, 11 => 0x280401c208f07f001c0400c07080370003670280400c070823b001cbe0280400c0712c0070280401c3a08058001c0a010032f4bc12c0070280400c2c0800f001c3500c070800f0003478e80a8e40301c2003dc0a4e00301c3a08034702804490420800f105c0a00c075ac200700070280401c2032800019c0a0100312d7907400700c070e82007037001c0a010c901c20000067
  | 7, 4, 12 => 0x55c0a0100703c00015c0401c2003c7f0dc0070285900c070801c001c0a0100301cc80b40072940400c0720480001c0a0100703c7f0180570280400c070800090dc0a0100301c2003e4270000a0100705c0f02d80a01003082419000070280401e3f03e3e001c5e2105d01c2003c00702a3d0100301c20001c0a044030f8200f40070112e1e02003c37001c5e0105d01c20000267
  | 7, 4, 13 => 0x100301c2003e46001c3c0280400c070ec007010070800f0dc004d1c0a01007080cc00006702804914070800f001c5b00c070802d070007028046a40301c20001c0a010039100708000716c0a0100703c06015c0a010071080f12c0070100301cc012c37001c0a01003008202000072e09601c2003c7f001c0a010070e8b400006748c0301c2003c1c07dc0a0940301c1c000057
  | 7, 4, 14 => 0x1c80a0100301c05099c0a01007082491fc0070280400c201a01d001d230940400c070801f72f80a010070807f001c24028044a4070800f7028042f4202f07f001c0a01003080660740070282200c0708000099c0a010030800f9200070900a01c2003c1c001c0a00c070801c17c00791c9600c070800f001c0a010070800f79c0670280400c070b400015c5e0105d01c200f4007
  | 7, 4, 15 => 0x280400cc901c4b001c0a0880301c200f40070900a0940401c20001c0401c203007f0dc007028040805803c1d001c0a010070800f9340670280400c070824c001c0a2c00301caf0b40070293800c2003c1d0d1c0a011950803d0740070280400c0731c4b001d571c80a010070817170280301c4b5e41c001c0a010070824b03c0070280400e4a0800f001c030800f0741c0dc007
  | 7, 5, 0 => 0x100301c200dc000c1c0a010035582c03c0071780417407080e6001c0a0100301c06014307029410cc0708031001c0400e500800f0dc0070a40400c0708037001c0a0105701c0f0180570280401c2003e4f001c0a01007081af1fc0070280401c0f018a8015c25010030801d0dc0071c80a0100301c3d015c0a010030e40f07400702a4e00c070800f001c0a0100301cca12c007
  | 7, 5, 1 => 0x28041100708000099c0400c470800f0001f70280400c2003e54001c0a0100301c200005570280400c0794c20001c0a00c070806807000755c720280401c200b5c0a00c07080660700070288400c070800f2ddc0a0100311807000057010039482003c37001c0a0100301c202dc2670000a0100301c5501580a0100731c201fc00702a510100301c20001c5e0105d01c2003c007
  | 7, 5, 2 => 0x280401c2095c00019c0a010031142003c0070280400e560800f001c0a010ce01c200b40070280400c8920c0f001c0a1bc0400c200740071c9860280400c07081c0a654070803d07000702a550100703c06015c0a010d10800f0000670280401c203287f001c0a0100708c0f01805702804324070807f001c720280400c073200f70103500c070e820001c0a0100301ccc12c007
  | 7, 5, 3 => 0x55c0401c2003c37001c0a010070803d000d670280301c3903c1c001c0a0100301c190800070280400ce70810a001c720280400c0703c0570280400c0713c00015c0a0100301c201380070280401c2035400019c0a0100301c4a0000571c80a0100362007081c0a0100301c200f4b770280401c6103c06015c0a0125801c2003c0670280400c0757c2d015c0a01c201600f070007
  | 7, 5, 4 => 0x1c80a2c00301caf03dc0a01007080cc1fc00702a5a0100301c20155c0400c610800f9640071c80a0100301c202c5c0a0100301c2d0180570f00a0100703c00019c0a0940401c201600070280400cec01c3b001c0a0107900c070800070280400c070803b02dc0a010070e8b41fc0070280400d0b0800f001cd70280401c2000006702804110070803d001c2500c070801c0dc007
  | 7, 5, 5 => 0x103500c2003c1d001c0400c0710c200002670280400c2003e5d001c720100301c200dc2670280400c0778c0f015c0a0100301c3d14800702a5c00c070800f001c0a010200ec1d000067028250100301c39001c720280400c07080b27028db0100708000019ca5010030088103c0072e09600c070802d001c0a0100301c200025b70100301c200b437001c0401c2003c37018057
  | 7, 5, 6 => 0x280401c2037400019c0a010070e82001836700c0710c7d0800f001c0400c070e8370000570280400c0798820001c0a01007108200b40070100301c430803d001c0a010070800f9840071c80400c070803d0ddc0a0440401c0f0180570280401c209800f019c0a0100397c07080007028043700708000019c0a0100301c2003cb770286f00c070801c001c0a0125e1e02003c007
  | 7, 5, 7 => 0x280401c8a08000019ca50280400c0722800748c0400c0703c1f015c0a01003174071700070280400c070800f26dc0a1640400c070000571c80a0100301e6403dc0a0112901c200ec067028070803b07000019c0400c4601c200dc0070280401c2007c06099c0a98c0400c070800071c80a010ce01c2003dc0a0100311c200002670280400c073544b001c0a00c3f0f82003c007
  | 7, 5, 8 => 0x280400c0717c00015c0400c070804a0dc0070280400c0708267001c0a0100301c2003e66737c0400c070800f07dc0a0100301c209940070288400c070803b001c0a01007750201fc0070280401c200f41f019c0a010030ec4b074007028db0100301c4b001c0a0100301c3b0011570280401c2300006015c0a0100311c200f400716c0400c070b400015c3500c070800f070007
  | 7, 5, 9 => 0x1c80a01007080661fdc0400c0f074370000570280401d2508000019c0a010070800f02c067094040d40301c20001ccd0280400c070e80070100301c203026a001c0a0100301c0f9a40070280401c9308000019c0a010039a0a60800070100301c430800f001c722e09600c070800f70280401c203547f001c720100301c2003c3770900a0100703c00015c0400c070804f0dc007
  | 7, 5, 10 => 0x280400c0703e6f015c0a010200ec1d1fc007028db010070807f001cdf010070800f000de702a6e0100301c20001c0401c2003c379b40070280401c2003c95019cbe1c80a0100301c2071c80a010032f4202f1c0a00c071f4200ec0070f00a0100703c7f001c0a0100301c209b00070280400c2003e6b001c0a010dc00c0712c007028043b00703c00019c0a0100320c0f074007
  | 7, 5, 11 => 0x280301c3b12c1c001c0a010070800f07c0670280400c0708273001c0a010070e84b00006702804084070800f07dc640280400c070800071c80a010071082003dc0a0100311c2003c007334720280400c070edc720100301c203003770100301c209c837001c0a0100705c0f9c4007028049c0070800f001c0a0100301cdd12c0070340400c070800f001c0a010030c820000267
  | 7, 5, 12 => 0x1a40400c070800007dccd0280400c0f0740070280400c071a000015c0a0100301c200027670280400c079d420001c0a01003054200740070280400c0719800015c0a0100301c8a12c0070288d00c0708000099c5e0280401c2003c0b7028070801c38000019c0a010030c8200f40070293800c073200f0d1c0a0100703c3b01805702804370070807f001c0400c070800f9d0007
  | 7, 5, 13 => 0x280400c0703c4b02dc0a2340301c200f40070280400c0724c4b001c0a010032243a0800079e00400c070800f001c0a010071600f0000570280401c203747f001c720280400c0731c2070293800c0703c34015c0a0119501c3d0000570280400d560b83b001c0a01003082770740070280301c8303c1c001c0400c075ac200dc0070280400c202081d001c0301c0f07037000057
  | 7, 5, 14 => 0x2a7b00c2003e7a001c0a01007080000182670280403c4b07400019c0a0100703c000191570280401c8a0807f001c0a0102101c20000267028042f40703c06015c0a0940400c0720c0070940400c070dc00015c720280400c07080ca70280301e790801c001c000280401c060142661640400c0708037001c720280400cc901c207028070803b1fc1c001c0a0100339c200ec007
  | 7, 5, 15 => 0x127e00c070800f001c0a0100301c209f40073340a00c0703c1c001c0a0100724c201fc0070280400c079f00f001c720280400c070e8b470280400c07080001b5c0a00c07054200700070000a010070f40601580a0100301c201540570280400c320800f001c24010070800f0dc0070100301c2017c37001c240280401c0f0180570288401c2003c00019c0a0100708c7f000057
  | 7, 6, 0 => 0x286f0100301c00015ccd27c0a0100301c00702a800100301c20001c0a01c7d0800f0000671c80a0100301c20331c0a9fc0400c070800070280401c200f400019c0a010034080f074007028043b00703c7f001c0a00c07080820700070280400c070ac00099c0a01007494201fc0070280401c2003c7f02dc0400c0712d790dc00702804084070803d001c0a0100301c60080007
  | 7, 6, 1 => 0x280401c3a12c7f001c0a0100301c4808000702803a082003c1c001c0a01c0f12c1c0000670280401d5f1600f015c0aa040301c2003c0070280400d2408041099ccd1c80a0100703c06702938338070800f0d1c0a0100301c2b0f40070f00a0100301c2d001ccd028250100301c0070280400c202301d001c0a01007080e40003070280301c4b070e0001c0a0100301c20000707
  | 7, 6, 2 => 0x280401c2039800019c0a0102101c2003c007028070807f070e0001c0400c07080680dc007730720280400c07081c0a010070ec000180573c80400c610803b001c0400c07080660dc0070000a0100703c0601580a0100301c560002670280400cbd29820001c000280400c070809860291b0100301c20001c040d40301cc803c0070280400c07a0c20001c0a0112901c0f12c067
  | 7, 6, 3 => 0x10070805803c37001c0a0cc070800fa180070100301c2003de7a15d3800c070800f0dc3470280301c2003e84001c04654070803d0dc0070280301d0203c1c001c0a0940401c4b000067028034907d0800f105c040d40301c0f000057028045582e03c00019c0a2100301c0f12c0070280401c2003c00019c0a0100301c4b0002670280401c201f000099c0a01003490200f4417
  | 7, 6, 4 => 0x280400c07a2020001c0a01020074000183070100301c20a1c37001c0a0940400c074080070280301c7d03c4b001c0a0100301c3d12c0070280401c201f03d001c0a01007080583a00070100301c3903c37001c0a5043301c200ec0070280439c2003c00019c0a00c070808c070007028032242003c1c001c720280473c0301c0f70280d0100301c20001c0a0100301c3d158007
  | 7, 6, 5 => 0x28b00100301c8a001c0a0100703c061040570280401c20a2c0f001c0a01003081620742670280401c2030000019c720280400c07080d570288401c2003c7f001c0a0100301c20a280070280401c201fc00099c0a0940400c890800070280403c4b0747f001c0a0100301c20a240070280401c0f1fc00455c0a0105d01c2003cb770280400c3a0801d001c0a0112e1e020000267
  | 7, 6, 6 => 0x28030801d07000099c0a01c7d0800f1fc0070280400c07a340f001c6f0100301c200dc0070280401c200f47f001c0a00c070828c0700070285900c070f820001c3c1c80a0100301c0f7029410cc320800f001c0a1a40400c07080007028aa0100301c20001c0a0119501c0f0180570280415c0705c3b001c0a0112e1e0200f40070280400d240800f105c0a0100708000099347
  | 7, 6, 7 => 0x334720280401c0f1fdc0a0112901c2001830702a900100301c20001c0a01c200700001830702899010030801d001c0a0100301e8f08000701035338070800f001c0a010070800f1f00070280401c200f4004d1c0a010033b0070b40070280400c073984b001c0a2c00400c0703c0b70280400c070802d02dc720280400c200ec1d70100301c200b68e001c72028db0100301c207
  | 7, 6, 8 => 0x10070803b0dc00019c0a2340301c202800070280301c205881c099cf2010610800f0000670280401c2020000019c0a010070800f5f5347028042d80301c3a001c0a01c0f12c7f0700070280400ce703c4b001c72028047680301c207028030803d0741c001c0a010070829103c0071c80a010dc00c07081c0a00c070e820070007028040802d07400019cdf0280401c0f018057
  | 7, 6, 9 => 0x280400c020803b001c0a0100301c20a540070280400c073004b001c0a0940401c4b1fc0072940400c072043b001c0a010030809a074007028045582e03c7f001c0a0129401c2003c0070280401c2003c7f001c720280400c07080dd70280401c203987f001c0a0100301c0fa4c007028044b8780800f001c0a0100301e9203c0070280401c3b1fc00015c0a0100301c20000367
  | 7, 6, 10 => 0x280400c0720800015c0400ca701c3a0800070280400c070800006dc0a010f60800f0000670280400c07a5c200d9c720280400c072282070280400c0705400015c0400c0710d9703c00702804a58070800f001c0a010e70800f1fc0073c80400c6108101001c0a09407080f50000670280401c2003c004d1c0400c07080c00b40071c80a00c070803b071c720280401c3a080067
  | 7, 6, 11 => 0x27c0a010030801d001c720280400c0724c2070280401c203007f001c0401c610800f07c067028042d80303c1d001c5e0105d01c2003cb7755c0a0117001c2003dd570280401c20000267028044a4070802d019c0a0100301c200001e7028070802d07000019c0a010075a420000067028030800f0741c001c0a01007080a00000671c80a0100301c23015c0a2640301c20070007
  | 7, 6, 12 => 0x280400e500800f001c0a0100301c8012c00755c0a010070803d001c0a0940400c200740070288400c070802d001c0a0100301e9a08000702a990100301c20001c0a01007080060142670280401c0f018050c1c0a010030b44b0740071c80a010033b00703dc720280400c074942070280400c070b400455c0a0100301c2013c0b735c240280401c20001e980100301c2003c007
  | 7, 6, 13 => 0x280301c7d0802d001c0400c0708037002a072180a0100301c20001c0a0100301c20a7c0070280400c070800b145c0a010070803d0180570280400c070829e001c0400c07a74200dc0070280400c0757c200d9c0a0100301c200029c70280401c0f1fe9b001c72028040800f0740670100301c3b12c37001cf2010031840f12c0070280301c202681c001c0a0105700c07054007
  | 7, 6, 14 => 0x2804a98070800f001c0400c07082a50dc0070282500c073d44b001c0a5043301c0f12c007028040802d0747f001c0a0100301ea408000702804a8c0301c20001c0a0100301d970ec00755ccd1c80a0100703dc0a010070800f8580671c80a0100301c3a12dc0400ea201c2003c0070280400c2c0803b001c0400c0720c0f0dc0070280400c3208031001c0a01003a8407080007
  | 7, 6, 15 => 0x37c04174070800f001c0a00c070b44b070007028041e02003eaa001c0a0100301ca012c00702804aa40301c20001c0401c200ec7f0dc00727c0a00c070801c001ccd1c80a0100301c2d73c8041842003c7f001c0aaa00400c070800070280400c0723000015c0a0100301c2001836701003a9c610800f001c0a01007080801fc0071c80a00c070801c381c0a010032240f000057
  | 7, 7, 0 => 0x100301c20ab437001c0a0100301c203f00071c80a010070e8201fdc0a010070800f0193471c80a01c2003c1c019c0a01007080fb0000670280400c07082ac001c0a010020800f0000672e00a0100703c06015c0a0940400d550800070280400c07aac20001ca5010072040f00006755c0a010070800f001c0a0100703c2d0180570280401d7e08000019c0a6740400c07080007
  | 7, 7, 1 => 0x1003ac4070800f001c0a0112e1e02028000727c720280401c20019ccd0100301c0f0dc0070280400c0743482001c0a0100778c1703c0070280400c07082b0001c5b1a40400c070800070280400d560b82d001c0400c07054200dc0070282501c203d47f001c0a00c7d0800f0004170280400c0712eaf001c0400c07082ae0dc0070280401c2003e0f001c000280413007080006
  | 7, 7, 2 => 0x280400c1d00005099c0a01007080310000670281100c3e0803b001c0400c07ad40fad0007028070802d1fc1c001c0a0100339c200b40070280401d690807f001c7202825010070800670280401c202807f001c720288400c070800f71c80a0100301c20099c720280400c0f12c1d7012b300c070800f001c0a0100301c20ac80071c80a0100301c0f455c0400c07080820dc007
  | 7, 7, 3 => 0xae80400c2003eb9001c72028040800f0747f70280400c07082b8001c0a0880311c2003c0070280400c3d07400015c0a0100301c4badc0070100703c4b0dc00019c0a0100301c8332800717804174070803b001c720280301c7d0800f70280401c2032c00019c0a01007000060143070280400c070816a001c720280400c070803d7028250100301cc5001c0400c0710c20ad8007
  | 7, 7, 4 => 0x280301c1c00005099c0400c890800f0dc007028044f00703c06015c0a0880301c200ec0070280400c0708173001c240280401c2003c1f71c80a00c0703c4b071c0400c074080f0dc0070280401d9703c00019c0a010030080f12c007028040b02003c00019c0a01003118070800070280400c0724800015c0a01007080583740070280400c0758805099c0a0100301c20aec007
  | 7, 7, 5 => 0x1c80a0940400c0712dd570280401c2003c0671c80a010035582e03dc720280400c070800f70280400ebf0800f001c0a0100301c20af80071c80a0100301c20399c0a0115601c0f0180572580301c2003c00255c0a012bd01c2003c0070280400c07082bc001c9f1c80a0100301c4b70100301c2023037001c0a010033200f0740070280400c940e820001c720280400c070ec057
  | 7, 7, 6 => 0x280400c072282e001d230100301c2007c267028040082003c7f001c0a00c070f41c0000570280401c2d00006015cf201003184200b40070280400c070817a001c0a0100303c1d0000572940401c8103c7f001c0a010075f8201fc00702ac300c3e0800f001c0a0100301c3112c007028990100301c00015c000f00a0100703c06602804b082003ec1001c0a0100301c2003ec07
  | 7, 7, 7 => 0x280400d2465c0f105c0a01003080b10740070280400c07b1c20001c0a010070800f9b40070280401c2041000019c0a264b000c072bc0070280400c0732c4b001c0a0103f01c200f40070280400c07082c6001ec50100301c2003c0070280400ec40800f001c72028070800f1fc1c71c80a0100339c2003dd571c80a010070e8207028046d8070800f001c0a0100301c0f000277
  | 7, 7, 8 => 0x280400c0726800015c0a5043301c200b400748c0400c070803d07dc0a0100301c200ecb770290601c2003c00019c0a0100301c20b280070280400c20074002c9c0a01003b24070800070280400db901c0f001c240280401c200002670280400c0708236001c0a010ce01c3a0800070280400c07082c8001c9f1c80a010070807f70280400c530800f001c0a2c0032bc0f074007
  | 7, 7, 9 => 0x28040cc0712020001c240280401c200f40070280400c07082cc001dc3334720280400c0770280401c2003ecb001c0a234031e02003c00702804110070803b001c0a010030b00f12c0070280301cc803c1c001c0a0100301c2003c1470280401c205e400019c0a01007080311fc0071c80a0100301c20301c0400c20074370002671c80a0940401c201fdc0a0443e0800f000067
  | 7, 7, 10 => 0x280400c89080ca001c0a0100301c20b380070280415c0705c2d001c0400c07081620dc26755c72028040800f075c0a0940400c073200070280400c070800fb35c0401c0f12c7f0dc0070280400c0727000015c0a00c0703c1c0000572e09600c070e820001c0400c200f41d0dc0070280401c2032c7f001c0400c070e8200dc0070280400c070e806015c0401c200dc00018307
  | 7, 7, 11 => 0x48c0400c070800f07dc0a0940400c070000570280400d5f03c1d015c0a1640400c070800071c80a010030802d075c0a0102c0800f1fc007028043382003c1d001c0a0882101c2003c0070000a0100708c0601580a0100301c340142670280301c202c41c001c0a010070810a0000670280400c070800fb3ddc30280400c070800070280401c2000055019c9f0280400c07000057
  | 7, 7, 12 => 0x1c80400c070803b0ddc0a8f40401c201fc0070291a0cc070800f001c720280401c0f0180571c8f2010031842003dc0301c20070370002670280401c2008c00019c0a010070800fb4c007000240280401c0f0158720280400c070808070280400c07082d2001c0a012d101c2003c0670282201c2003c00019c0a012d000c070800070280301c20070002c9c0a0100765c0f1fc007
  | 7, 7, 13 => 0x10030800f07437001c0a0100703cbc0180570280400c0f07406015c990100301c200dc00702804b54070800f001c0a044030f80f12c0070282200c070ac0f001c240280401c2003c0070291a0100703c06015c0a0100301c2017c0070280401c2016000099c0a0100301ed40800070280401c420e820001c0a4e00301c200d02670100301c430803b001c0a0112901c3903c067
  | 7, 7, 14 => 0x280401c201603d001c0a012d701c2003c0670280401d0d08000019c0a0100778c0f01805702804080660747f001c720282500c07080f5755c72028070800f071c0a4e00301c200f43471c80a5043301c2003dc0a010030800fb584170100301ca20800f001c0a010070b47f00005700c070803d07037001cb8258030800f0740070280400c070e400099c0401c200b437000067
  | 7, 7, 15 => 0x1c80a00c070802d071c720280400c075a4207028ce01c2003c1c001c0a0100301c390f40071c80a0100301c20281c0a0100311c200ec0072f80a010030801d001c0a0100301c2065800755c9f1c80a01007081c0a012d901c2003c0070280400c020802d001dd10280400c070800070280401c20b600f001c5e0105d01c0f12c0070280400c0703020001ca50100301c810b4007
  | 7, 8, 0 => 0x1c80a0105701c1703dc0a0105701c1713c007028041082003c1d001c0400c203001d0dc0070280400edc0800f001c0a01007081791fc00702adb0100301c20001c0a0100301d0a12c0070280400c0712c00155c0a0443e0800f1fc00755c720282501007081c0a010070803b07c0670280400c0703eda001c0400c070809a0dc0070280301d5f03c1c015c0a010070800f2dc067
  | 7, 8, 1 => 0x2807080661fc1c001c0400ee20800fb840070280400c07080001a9c042d80301c0f0dc0070280401c2003ee0001c0301c2003c1c0dc0073c80400c2003edf001c0a00c0703c1c0180570000a010071600f01580a01003b782003c0070280400c0708068001c0a0100301c20b74007028250100301d5f015c0a0100301c2019800702825010ce01c20001c0a0880301c0f12c007
  | 7, 8, 2 => 0x293800ce70800f0d1c0a010030800fb980072f80a00c070801c001c0a00cbd080bc070007028250100301c06015c0a010070810a1fc0070100301c2d12c37001c0a010070807f0005570280400c07b9420001c0a0100331c200740070280401c420809a001c9f0100301c200dc0070100301c8103ee4001c0a012e301c2003c0073340a0100301e6003dc0a010070805803c007
  | 7, 8, 3 => 0x280400ee80800f001c0a010030b0200b40071c80a0100703c7f015c0a01007080231fc0070100710c2003c00019c040d40301c200002670280400c320803b001c72010070800f0dc0670280400c07082e7001c0a01003080ca0740070280400cc90801d001c0a0100301d0d12c0070282201c2003c7f001c0a0100301c20a1c00737c0401c2003c1f019c250100301c200dc007
  | 7, 8, 4 => 0x288d00c070803b001c728c80a010070800f70280400c3a2d01d001c0401c200b47f0dc0070105d01c2003eeb001c720280400c020800f7028250100313420001c722940400c072040f70280400c0700420001c720280400c075f82070280400c07080b7ba9c0a0100301c0f12cb77028071082003c1c001c0301c203001c0dc0070280400c0765c2d001c0a010030800fba4007
  | 7, 8, 5 => 0x280401c2003c7f2ddc0a010470800f0000670280301cc70801c001c000340400c0708000602804084470800f001c0a01003080cc0740070280401d0d0807f001c0a00c070800fbc03470280400c07082ef001c0a0940401c420800070286f0100301c20001eee1a40400c0708000702804bb4070800f001d6c0280401c2003c0670280400c07082ec001c040d40301c200f4007
  | 7, 8, 6 => 0x109600c0724c20001c0400c0710c0f12c0070280400c07000052c9c0a0100703cf50180571c80400c0703c4b0ddc0a0100301cb10000570281100c3e0802d001c720280400c07080cb70280401c200ec00019c0a010070800001912702804084070803b001c0a0100311c2b03c0070000a010070ec0601580a00c07080ca07000701003490430800f105c720280400c07080317
  | 7, 8, 7 => 0x280400c072d0000d9c0a0105a00c070800071c80a010030b02003dc0a00c07080cc07000717804174070802d001c0a0100301c2b0ec0070280400c07bd420001ef40280400c070800f70280301c2003ef3001c0a2100301c8303c0070280400c0720c00099c0400c070dc000142670280401c2003ef2001c0a010030801dbc40070280301c3a2d01c001c040d40301c2003c007
  | 7, 8, 8 => 0x2804338073200f001c0a45c0401c200000670280400c0720c3d001c0a0105701c2003cb77028040c82003c00019c0400c070f4370000570100301c20be037001ca50100301c930800070280400c070800fbddc0a09404450070800070103500c07082f6001c0a010070801f0191f70280400c072d400015c040d40339c2003c0071c80a0100301d9703dc0a0100301c3903c067
  | 7, 8, 9 => 0x28043380703c00015c0a0100301c200011870280400c203541d001c0a01003bfc2003c0070280400c07bf820001c0a0880301c200b40070280401c0f12c1f019c0a012fd01c2003c0070100301c200defc001c0a01003490200ec417bec0401c2003efa001c0a0100311c0f12c0070100710c2003c7f001c0a0100301c20be400755c720280401c0f015c72010070800f1fc377
  | 7, 8, 10 => 0x280400c07a7420001c0a01007080e000006748c0a0100703c06015c3c0280400c0f0740070280400c070ec4b001c0a010070807c0ec0070100301cc803c37001c0a010070803dc040070900a010070800f015c0a468070800f0011973340a0100301c00099c0ac000400c070800070900a010070800f4d1c0a234070800f0000670280400c071583b001c720280400c070b4057
  | 7, 8, 11 => 0x280400c0708302001c0a0100301c20a94007028250100301c55015c0a010070811c0000670280401c661fc00015c0a0100703c1d0180571c80a0100301c205e5c0a010070800f0183672e09600c0703c00015c0400c0703c370000571c80a044030f82003dccd0280400c070f40070280400c0708000a81c0a01007120200000670280411c2003c7f001c0a36c0400c20074007
  | 7, 8, 12 => 0x29170100301c4b001cbe0280400c070000570280400c079e420001c0a010a901c0f0180570280400c3203c4b001c0a010032f4bc0000570280400c07080002edc0a010070803b1fc0072c00301caf03c37001c7217804174070800f70100301c202c437001c0a0100303c1dc0c00702804370030801d001c0a0100301c200b4b770280401c4b00006099c0a0112e1e0200ec007
  | 7, 8, 13 => 0x1c80a0100301c20155c0a010070ac0f0000670280400c0740800099c0a010070f44b0000670280400c203741d001c0a010070803b00134702804084070ac0f001c0a010033b0070e80070280400c0708305001c0a0100301c3a0800b7028b00104401c0f001c0a0100708066c1000702804110070802d001c0400c078302003c1f70280401c200b661001c0400c0708037000b27
  | 7, 8, 14 => 0x280400c0705420001c0a0100301c20ab80070282200c070804a001c0a01003224200002670288d00c0703c4b001c0a0103a0801d0000670280400c07082ad001c0a010033080f0000570280401c2040400019c0a010030088103c0070280401c4203c00015c0400c07300370000571c80a0100301c20429c0a010037e4070800070000a0100301c5c00183c0280301c0f070007
  | 7, 8, 15 => 0xf00a0940400c07001c0a45c0401c201fc00755c72010070800f0ddc0a0100301d020f40070280400c0703f08001c0a010320800f1fc0070280400c8a0801d001c0a0111e0800f0000671c80a0100301c2008dc04c1c070800fc180070280400c0708082001ccd0280400c0703c007028030803b0741c001c720282200c070800f70288400c890800f001c0a36c0301c20070007
  | 7, 9, 0 => 0x292e234780800f001c720100301c200b4377010ce01c2003c37001c0a0100301cc7000057028690100708000019c0a01003224200f40070280400c071204b001c0a010070827d1fc0070280400c070830c001c0a011240800f0184170280400c2307400015c0a01007080000191f70280400c0712ce0001c0a010070801f0183071c80a0100301c20c2dc0a010030800fc2b097
  | 7, 9, 1 => 0x280400cec03c1d001c0ac400400c070800070280400d250801d001c0a0102101c0f12c0070288d01c2003c7f001c0a0100301c20c3c0070280400c2003c1d02dc0a0100301d1c12c00702804c380712020001c0a0100301c20c340076800400c0708037001c0400c0710c200b40070280400c930801d001c0a0100703c560000670100301d5f03c37015c0a4140400c07080007
  | 7, 9, 2 => 0x100301c0f0dc06015c0a0112901c3a0800670280400c070e4cb001c0a010070807f380007028070e82007000019c0a0100301c20c54007c51cb0100301c2003dc9600c070800fc4c0070280301c203741c001c0a01003a082003c0070280401c0f12c00019c0a0100301c20c480071c80a0100301d0d081c0a0100301cca0000570280400f110800f001c0a0100332407000057
  | 7, 9, 3 => 0x280401c2003f17001c0a00c0708c1c0000570280401c2003d20001c0a010070811c1fc0070280400c3a12c1d001c0a0100301d0112c0070280400c470802d001c0a0100301c3a0011570280400c2c2040f001c0401c201987f0dc0070280401c20000060d9c0a00c07228200700071c80a0104401c2003dc0ac580400c070800070280339c2003c000d1c0a01007120201fc007
  | 7, 9, 4 => 0x2f80400c0708037001c0400c430800f00041727c0a0100301c20099c0400cbd080bc0dc00755c0a010070803b001c0a01007081210000670280401c3a45820001c0a01003c602003c0070280400c070808c001c0a0100712c7f0002670280401c200b41f019c0a0100301ccc0000570288400c070e820001c0a010032242003c007
  | 8, 0, 0 => 0x280400c07c682003c0081780400c070800f0dc0080280400c070800f0024d8028043700301c2003c0080280400c070800f770008029380100301c200002682940a0100301c200ec0080280400c07228200f40080280400c07ad42003c0080280400f1901c2003c0080280400c070800f79c0080100301c2005c0f0dc0080280400c2003c3b074008028db0100301c2003c008028042580301c200ec0080280401c2003c1d1fc008
  | 8, 0, 1 => 0xa010030803d0740070000a0100301c3a0800070280301c2003c3b0700080280401c2003cb41fc0080000a01007080000183070280401c3a0800f0000680280400c070831b0b40080280400c0739c2003c0080280400c5d01c2003c008029380100301c200f40080280415c0301c0f0000580280400c5d01c203980080280400cbd0800f0740080000a010030801d0002670280400d5601c2e03c0080280400c070e848080008
  | 8, 0, 2 => 0x280400c072982003c00802803490071f42003c0080280400c0724c2003c0080280400d2401c200f40080280400c070800fbe80080280400c071840f0000580280400e5801c2003c008028250100301c200ec00802a550100301c0f0000580280400c0708c0f0000580280400c07c702003c0080000a0100301c205882670280401c2003c00019e280280400c072282003c0080000a0100703c4b1fc0070280400d2401c20000268
  | 8, 0, 3 => 0x100301c2003c3700005802804258070800f0000680280301c2003c1cc7800848c0a0100301c200b40080280400c3301c2000026816c0400c070800f0dc008028032f4070800f070008029380100301c2003c0080280400c07080af0b4008000720280400c070803b70000a00c070801c0002670280400c070803b12c0080280400c074942003c008028044b80301c200002680100301c2003c7f0dc0080280400f1d01c2003c008
  | 8, 0, 4 => 0x280400c070824103c008028046540301c3a0800080280400c07c802003c0080280400c3301c200f40080280400c070802d07400802825010032f4070800080000a00c070803d0700071780a0100301c20328008028044b80301c200f40081c80a0100301c2003cf580280400c070e82000041802804c7c0301c2003c0080000a010070802d0000670000a010030800f074007029380100339c2003c0080000a2640400c07080007
  | 8, 0, 5 => 0x280400c070800fbc00080280400c070e8200003683c80a010030f82003c0080105700c070800f0dc0086d00a0100301c2003c0080280400c07081620ec008028110100301c0f000058bb80a0940400c070800080000a0100301c202680070280400c07054200b40080280301c2003c1c3800080280400d2401c2003c0083c80400c071842003c0080280400c070e80f12c0080280400c070832103c0082940a010070800f000068
  | 8, 0, 6 => 0x1c80a0100301c202bc0f80009f0280400c0708000702804654030800f07400802804c8c0301c200b4008028042580301c0f12c0080000a010b600c0703c007028044a40301c200ec0080280400c070800007c2680000a00c070800f0700070280400c2003c1d00041802b220100301c2003c008028044b80301c2003c0080280401c3a0800f1fc0080280400dee01c2003c0083340a0100301c2003c0081780400c5d01c2003c008
  | 8, 0, 7 => 0x2804258070800f1fc0081c80a0100301c2003c1d80280400c070800f0000b8000720280401c2003c0670280401c2003c4b0000682940a0100301c0f12c0080280400c070800f9640080280400c070803d0001f80000a0940400c070800070100301c610800f0dc0080000a0100301c2d12c00702825010070800f0000681c9230280400c070800f80280400c070800f75c00848c0a0100301c201280080280400f2401c2003c008
  | 8, 0, 8 => 0x280400c070800f000d680440400c070800f0dc0080280400c0703c3b000058028250100301c200004180280400c3e0802e03c0080280400c070800f0001f80280400c070800fa38008028251a40400c070800080280400d5b01c2003c0082940a010070800f1fc0080280400c0757c203740080299500c070800f070008028250100301d130800080000a010070802d1fc0070280301c2003c1c0004180280400c070800f000958
  | 8, 0, 9 => 0x280400c070f8200f4008000720280400c0703c4b70280400c070803b000b280280400f2601c2003c0081c80a0100301c2003cb480280400f2501c2003c0080280400c070803b000348028250100301c0f12c00802804b080301c2003c0080280401c203900f000068028250119500c070800080280400c070082003c008028b00100301c200ec008028041100301c2003c0080280400c070f8200002680280401c205880f000068
  | 8, 0, 10 => 0x720280401c2003c7f70280401c2003c4b1fc0080280400c07c9c2003c0080000a0100301c3d000057028044b80301c202800080280400c07080c003c00802825010070800f1fc0080280400d7001c2003c0080280400c070800fae40082e00a0100301c3a0800080280400c070e8200b40080280400cbd01c0f000058ae80a010030800f0740080000a0100301c00014267028044a4070800f0000680280400c070800faa8008
  | 8, 0, 11 => 0x280400c070800f07c068028250100301c203880082e00a010030800f074008334720280400c0703c0080280400c2003c2d0740080000a0100301cc803c0070280400c070800f5f4008028042580301c200b4008029410100301c200002680280400c070b02003c0080280400c075880f12c0080280401c205880f1f00080280400c075880f158008ca40a0100301c2003c0080280400c070800fca00086380a0100301c2003c008
  | 8, 0, 12 => 0xa2c00301caf03c0070000a0100301c202c40071c80a0100301c3a0800f80280400c0757c200002680280401c2003c000d00680280400c071e020000268029fa0100301c2003c0080280401c205880f1fc0080280400c070832a03c0081c80a72c0400c070800f8028b0010070800f0000682940a0100301c200b40080000a0100301c0f0000570100301c2003c3b0dc008029410100301c200f4008028044a40301c0f12c008
  | 8, 0, 13 => 0xcb40a0100301c2003c0082e00a00c070800f0700080280400c070800001826802b2c0100301c2003c0080280301c2003c2d0700080280400c075a42003c0080280400c0757c200f40080280400c071e0200f40080281100c070f82003c008010032f4070800f0dc0080000400c0708037000267028044a4070800f1fc0080280400c07cac2003c0080280400d5601c3a0800080000a0100301c20000b270280401c2003c00018de8
  | 8, 0, 14 => 0x28046540301c0f0000582e00a0940400c070800080280400c070803d0000681c80a0109600c070800f8028250100301c200b4008028042d80301c2003c008001571c80a010070800f7029470100301c2003c0080280400c0703c001040588e8720280400c070800f80000400c070803d0dc0070280400c070800fb9000802a5a0100301c2003c008029410100301c2003c0080100301c2003c379a80080280400c07a5c2003c008
  | 8, 0, 15 => 0x280400c0757c2003c0083c80a0100301c200ec0080280400c07080170f40081c8a50280400c070800f80280400c071e02003c0080280400c0703c4b0003480280400d560800f0740080280400c070803bcb8008c500a0100301c2003c0080000a0100301d5f03c0570280400d2401d9703c008000720280400c070802d70000a010ce01c2003c007028b00100301c0f12c0080280400c070802d12c0080280400c0708017000268
  | 8, 1, 0 => 0x280401c2003c7f0003480282501003118070800080280400c070803b0700080280415c0301c2003c0b80280400c070800f0000680000a01007080661fc0070280400c075f82003c008028b0010070800f1fc0081780a0100301c200f40080280400c2101c2003c008000b82580301c2003c0078a40a0100301c2003c0080000400c070800f0dc0070000a0100301c0f0180571780a2100301c2003c0081780a0100301c20000268
  | 8, 1, 1 => 0x28044a40301c200b40080280400c070807f0002681c80a0940400c070800f80280400c070803b0dc0080000a010071082003c0070280400c070e8202f00083c80a010031842003c0080000400c07080c00dc00702803558070800f07000827c720280400c070800f8029380100301c204280081c80a0123900c070800f81c80a0100301c3a080008000be0280400c070800070000a010032f4202f00070280400c07081620b4008
  | 8, 1, 2 => 0x16c0a0100301c200f40080000a0100301cc70800070280400c070803d1fc0080280400c070800f8740080119500c070800f0dc0080280400c07080000142680280400c070800fb580081780a0100301c2003c0080280400c07080810ec0080100301c2003c370004180282501003558070800081c80a0100301c2003c4b80100301c610800f0001f816c0a0100301c200002681c80a0100301d8d0800f80280400f2f01c2003c008
  | 8, 1, 3 => 0x2b320100301c2003c0080280415c0301c2000026802804c380301c2003c0080280400c070800f0021680280400c2003cbc0740080280400c070833103c0083c80a010070800f0000680280400c070803d0000580000a0100301c20328007029ab0940400c070800080000a01003324070800070280400c070800f1f00080100301c2003c3774800802804cc00301c2003c0080280400c070802e0ec0081c80a010030800f074008
  | 8, 1, 4 => 0x280400c070800f0013481c80a00c070800f070008028b00100301c200b400816c0a0100301c2003c0080280415c0301c200f40082e00a0100301c0f0000580000a0100301c203300070280400c0703c2d0000580280400c07ccc2003c0080280400c070800f1fc0080280401c2003c1c0000683c80a0100301c20404008028044b8031e02003c0080000a0100301c3a2d00070280400c070800fb040081c80a0100301c205880f8
  | 8, 1, 5 => 0xce00a0100301c200f40080280400d650800f0740081c80a0940400c07080008cdc0a0100301c2003c0080280301c2003cbc0700080280400c0703c4bcd80080280401c2003c37000068028250100301c2017c0080280400c07cd42003c00827c720280400c070800080280400c071842000026802804cd00301c2003c0080280400c070802d0003480280400c610802e03c0081c80a0112900c070800f80280400c0711c2003c008
  | 8, 1, 6 => 0x280400c070800fce8008029410100301c200c40080280400c0703c4b0700080280400c070800f0005580280401c200b80f0000680280415c0301c2003c0080280484c0301c2003c0080280400c070800f000a88028250100301c202f00080280400c5d01c200ec008ce40a0100301c2003c0080280400c07184200f40080280401c202040f0000682940a0100301c8103c0083c80a0100301c0f12c0080280400c070800f840008
  | 8, 1, 7 => 0x280400c070800fc4c0081c80a2c00400c070800f80280400c2003c1d5900080000a0100301c2035400702a550100301c2003c008028044f00301c0f000058ce00a0100301c2003c0080280400c070802303c00802804cf00301c2003c0080280400f3b01c2003c0080280400c070e8203d4008028110100301c20000268010034900710c2003c0080280400c070c82003c0083c80a010070800f1fc0080280400ea701c2003c008
  | 8, 1, 8 => 0x280401c2003c7f0dc00802804cf40301c2003c0080280400c070800f0180580000a010030803b0740070000a36c0400c070800072e00400c070800f0dc0080280401c2003c7f0700080003c0280400c0703c0070100301c2003c2d0dc00855c0a0100301c2003c0081c80a0100301c2003c348028110100301c200f40080280400d5601c0f000058029380100301c200ec0080280400c0703c4b0dc0080280400c071842003c008
  | 8, 1, 9 => 0xa00c070803b070007028044b80301c200ec008cfc0a0100301c2003c0080000a010070e8200000670280400c070800f61c0080000a0100301c20374007028110100301c2003c00802804174070800f00006848c0a0100301c3a0800080280401c202040f1fc0080280400c3e1e02003c0080280301c2003c1ccf80080280400e6801c2003c0080280400d2401c200ec0080000a010dc00c070800070280400c2003cf5074008
  | 8, 1, 10 => 0x2938010070800f0000680280400c202bc0f0740080280400c070e820208008028044a40301c3903c0081780a0105d01c2003c0080000a0100301c930800071c80a0100301c0f0000583c80a0100301c200b40080280400ed101c2003c0080280400d2401c2003c4180000a0100301c230000570000a0100301c8a080007d000a0100301c2003c0080280400c3301c200ec0080280400c070e8200740080280401c200b80f1fc008
  | 8, 1, 11 => 0xa0100301c3a12c0070292e2340301c2003c0082e00a0100301c203300080280400ed701c2003c0080280400c070802d0700080280400c5d01c0f12c0080280400cbd01c200002680280401c2003c7fc100080000a0102003c1d0000670280400c0703cbc0000580000a010033b00703c00748c0a010030800f0740080280401e3f0800f1fc0080000a0100301d2508000701003558070800f0dc0080000a0100301c2003c0b7
  | 8, 1, 12 => 0xa0112901c2003c0670000a010070e8201fc007029380100301c0f12c0080000a01c2003c1c000067028044b8070800f000068028b00100301c8103c0080280400c07080810b400802804174070800f1fc00848c0a00c070800f0700080280400c070802d0dc0080000a00c070801c3800070280400c070803b0001f8028044b8071e02003c0080280400cbd01c200f400802804490070800f0000680280400c070800f000b78
  | 8, 1, 13 => 0x280401c2003c7fbe8008029170100301c2003c0080000a0940401c200000670000a2100301c2003c0070280400cbd01c2003c0080000a0100301c200002670000a0100303c4b0740070280400c070802e0b40080000a0100301c0f0011570280401c2003c000182680280400c2003cb40740081c8f20280400c070800f848c0a0940400c070800080280301c2003c1d0700080280400c3f01c2003c008028040cc070800f000068
  | 8, 1, 14 => 0x280400dc001c2003c0080100301c2003cbc0dc0080000a00c071f42003c00702804d040301c2003c008bb80a0100301c2003c0080000a0100301c200f40070280400d2401c0f12c0081c80a0100301c2003c1c802938010070800f1fc0080900a0100301c2003c0080280401c2003c3d0000680280400c070800f6f00081c80400c070800f0dc008028250100301c200740080280400c070800f7d00080280400c070800fc78008
  | 8, 1, 15 => 0x28046540301c2000026802804490070800f1fc0080280400c3301c0f12c0080280401c2003c0007c0680280400c07080001042680000a00c0703c4b070007028044b80301c0f12c0080280400c0710c2003c0080280400c071202003c0081c80a0100301c2003c378000cd1c80a0100301c0f70280301c2003cb4070008d080a0100301c2003c0085b00a0100301c2003c0080000a0102003c1d1fc0070280400c070f8200ec008
  | 8, 2, 0 => 0x28044b8070800f1fc008029270100301c2003c008028046540301c200f40081c80a0100301c200b80f80280400c0703cf500005802b440100301c2003c0080280400c070803d0004180000a0940400c0712c0070000a010035582e03c00702804d0c0301c2003c0080000a0100301c2003c0070000a0100301c20398007028250100301c202d00080280400c0703c4b0002681c80a0100301c202040f80000a0100301c3b000057
  | 8, 2, 1 => 0x280400c0744c2003c008029410100301c200ec0080280400c070800007d1f80280401c2003c7f0002680280400c070800fa180081780a0100301c2003cb780280400c3a0800f0740080100301c2003c37002858028990100301c3a080008028040cc070800f1fc008028042580301c3a0800080280400c070805803c0080000a01c2003c7f0700070000a0100339c2003c0070280400c5d01c200b40080280400c0703c3d12c008
  | 8, 2, 2 => 0x2804258030800f074008029380100301c200b400802b470100301c2003c008028046540301c2003c0080280401c3e0800f0000680280301c2003c1cd180080280400c070800f0004180280400c0703c4b0001f80280400c2003c1d0030980280401c2003c3d1fc008028690100301c2003c00802a7b010030800f0740082940a0100301c3a080008d140a0100301c200002680000a0100301c203000070000a0940401c201fc007
  | 8, 2, 3 => 0x37c0a0100301c2003c0080000a0100703c00018057000f2010031842003c0070280400c070800f0003680000a0100301c202000070280401c2003c7f0001f80280456c070800f1fc0080280400c070800f9c40080000a010030802d0740070280400cec01c2003c00848c0a0100301c0f0000580280301c3a0800f0700080280400c0757c200ec00802804d200301c2003c0080280400c071e0200ec00802941010030c82003c008
  | 8, 2, 4 => 0xa0940301c203d40070280400c0703c4bca00080000a5043301c2003c007000720280400c070e820702804d2c0301c2003c0080100301c2003cf50dc008d140a0100301c2003c0080280400c07d282003c0080280400d2401c200b40080280400c070803b0000680280400f4901c2003c0081c80a01003174070800f8028250100301c3a0800080280400c0703c1d0000580000400c070803b0dc0072940a010030800f074008
  | 8, 2, 5 => 0x28990940400c070800080280400f2401c200b40081c80a4e00400c070800f80280400c2003c1d9e80082940a00c070800f0700080280401c2003c000191980280400c070834c03c0080280400c3301c200b400802941010070800f0000680000a00c070802d0700070000a0100301d69080007028044b80301c200b40080280400c070f80f12c0080000a0100301c202800070280400c611e02003c0080280400c07080170ec008
  | 8, 2, 6 => 0x2e00a0100301c200f40080280400c070800f0022480280401c3e0800f1fc0082940a0940400c07080008000720280400c2003c1d702804d380301c2003c008ae80a0100301c2003c0080280400c2003c4b0740080280400c070e8205880080280400c070800f0011580280400f4d01c2003c0080000a0105701c1703c00702825010030800f0740080280400d240800f0004182e00a0100301c200002681780a0100301c200ec008
  | 8, 2, 7 => 0x280400c070802d0001f80282500c070800f070008d440a0100301c2003c0080100301c2003c1d0dc0080000a0100703c7f0000570000401c2003c370000670280400c070835003c0081c80a0100301c209800f8028044a40301c3a0800081c80a01003490070800f848c0400c070800f0dc0080280401c2003d7d1fc0080280401d5f0800f000068d3c0a0100301c2003c0080100301c202bc0f0dc0080280401c780800f000068
  | 8, 2, 8 => 0x28044a00301c2003c0082e00a0100301c2003c0081c80a010030cc070800f80280400c070800fc04008000720280301c2003c1c70280400f5201c2003c0081c80a0112e00c070800f80280301c2003c4b07000816c0a0100301c200ec0080280400c205880f0740080000a010030082003c007334720280400c070800f8000a50100301c8103c0070280400c070803b1fc0080000a0100301d7e080007029410100301c0f12c008
  | 8, 2, 9 => 0xd500a0100301c2003c0081780a010070800f0000680280400c0757c0f12c0080280400c071e00f12c0080280400f5301c2003c00802941010070800f1fc0080280400c074a82003c0080280400d5601c200002680000a0100301c200c400700072028250100301c207028044a4030800f074008028250100301c2012c0081c80a0100301c2003c2680009f1c80a0100301c2070280401c2005c0f0000680280400c070803b000058
  | 8, 2, 10 => 0x280401c780800f1fc0080280400c4601c2003c0080280400c070e8200003480280400c0703c4b0000680280301c2003c1cd540080280301c205880f070008028b00100301c3a0800080280400d5601c200f40080000400c0703c4b0dc007029630100301c2003c0080280415c0301c200ec0080000a0100301c2032c0070280400c070e80f0000580100301c2003cb40dc0080130700c070800f0dc0081c80a0100301c2003c3d8
  | 8, 2, 11 => 0x280400d5601c2003c008028250112900c070800080280401c2003c7f0000680280400c070800f568008028042580301c0f000058028044f00301c2003c0080280400c07184200ec0080280400f5601c2003c0080000401c2003c7f0dc0070292900c070800f0700081c80a0100301c2003c1f8028250100301c205880080280400c070f8200b40080000a0100301d9703c0070280401d5f0800f1fc0080000a010030b02003c007
  | 8, 2, 12 => 0x1c80a010035c0070800f81c80a0100301c20000268d640a0100301c2003c0080280400c3e0800f0004180280401c2005c0f1fc008d600a0100301c2003c0080280401c2003c000180582940a0100301c0f0000580280400c2003c1d000348028045200301c2003c00802b570100301c2003c0081780a0100301c0f12c008028b0010030800f0740080000a0100301c2d00005716c0a010070800f000068028992c00400c07080008
  | 8, 2, 13 => 0x28b000c070800f0700083c80a0100301d0203c0081c80a0100301c3e0800f80280415c070800f0000680280400c075ac2003c0080005e0105d01c2003c0070280401c2003c00018a880100301c3a0800f0dc008029410100301c200b40081c80a0100301c200f4008028110100301c200ec0081780a010070800f1fc008638720280400c070800f80000a0100301c205e4007029ab0100301c2003c0080000a044030f82003c007
  | 8, 2, 14 => 0x280401c610800f0000680280400c0757c200b4008000720280400c0703c0570280400c071e0200b40080000a0100301c2008c007028b00940400c070800080000a0880301c2003c007028250100301c0f00005816c0a0100301c0f12c008028590100301c2003c0080280400c2f01c2003c0080000a0100301c204280070000a0100301c200005570280400c0703c4b1fc00802b5a0100301c2003c0080280400c0708000018308
  | 8, 2, 15 => 0xa0100301d0d0800070280400c070800f0035b80280401c2003c7f0013480280400c070802d00006816c0a010070800f1fc0080291a0100301c2003c0080000400c070802d0dc0074e0040d40301c2003c00802811010031842003c0080280400c0703c4b5e40085240a0100301c2003c0081c80a0100301c2003c0081780a0105701c2003c0080280400c070800fbac0080109600c070800f0dc0080280400c070800f17c008
  | 8, 3, 0 => 0xbec0a0100301c2003c0080280400c070800f1a000802811010070800f0000680280400c070806603c0080286f0100301c200002680000a0104401c2003c0070280400c07080170b40083c80a0100301c3a0800080280400c075880f0000581c80a5040400c070800f80000a0100301c2003cb770280400c0778c2003c0080280415c0301c0f12c0080280401c2003c7f00005802ac30100301c2003c0082940400c070800f0dc008
  | 8, 3, 1 => 0x280400c070800fd780080280400cbd01c200ec0080280400c070800f00285848c0400c070800f0001f80940400c070800f0dc0080280400c075942003c0081c80a0100301d5f0800f81c80a0100301c780800f80280400c070e820070008c50720280400c070800f8028044a40301c0f000058d740a0100301c2003c0081780a0100301c200b40080280400c071840f12c0080280415c070800f1fc00802804d700301c20000268
  | 8, 3, 2 => 0x100301c2003c37b8400848c0a0100301c2003c1f80280400c2003c1d070008028110100301c0f12c0080286f0100301c2003c0080280301c2003c1c0036281c80a0100301c2003c0680280401c610800f1fc008d840a0100301c2003c0080280400c070e8200dc0080000400c0710c2003c0070280400f6001c2003c0083c80a010030800f074008000720100301c2003c37702804d7c0301c2003c0080100301c2003c4b0dc008
  | 8, 3, 3 => 0x280400f6401c2003c0081c85e0280400c070800f83c80a00c070800f070008028b00100301c0f0000580280400c070802d0000580100301c205880f0dc0080280400c072242003c0080000a010070800f07c0670280400c070800f0026f80280400c070800fcf80080000a0100311c2003c00702804d700301c2003c00816c0a0100301c200b40080280400c07d8c2003c0080280400c070802d1fc0081c80a0100301c2005c0f8
  | 8, 3, 4 => 0x280400c200b80f074008028b00105700c0703c0080280415c0301c200b400802b660100301c2003c00848c0a0100301c200002680293800c070800f0003480280400c07080af0002683c80a0940400c070800080112900c070800f0dc0080280400c202040f07400802811010070800f1fc0080000a0100301c200ec00702804d940301c2003c0080280400c0703c000d00580280401c2003c3b0000680280400c2003c1d0dc008
  | 8, 3, 5 => 0x280400c070803b0004181c80a0100301c2003c7f80000a010070803d0000670280400c070836803c0080900a010070800f0000680280301c2003c1c0dc0080280400c070800fc6c0080280400c070819403c0080280400c070800fd9c0080000a45c0400c0708000748c0a0100301c200f40080000a010030c82003c0070280400c070801d0002680280400c07080af0f4008028042f4070800f0000680000a0100708000018267
  | 8, 3, 6 => 0xa0100301c203800071c80a0100301c2003c058028250100301c200dc0081c80a0100301c2003d98802b690100301c2003c0080280400c0703c3b12c0080280400c5d01c3a0800080280400c070819e0f4008028046540301c200ec0080280400c07184200b40080280301c202040f0700080000a2340301c2003c0070280400c2003f0a07400801003b88070800f0dc0081c85b0280400c070800f80280400c070803d074008
  | 8, 3, 7 => 0xa010070800f0000670000a0100301c4b0002670280400c070800f6980080100301c2003c370003480000a0102101c2003c0070280400f6c01c2003c0080000a0100301c204700070280400c070800fdac00802b6a0100301c2003c0080280401d5f0805803c008000000280401c0f0180562c00400c070800f0dc00848c0a0100301c2003c008028250100301c202040080000a0100301c480800070280301c200b80f070008
  | 8, 3, 8 => 0x280400c070800fdb80080280400ca901c2003c008028110100301c200b40080280400c5d0800f074008029380100301c3a0800080280400c070800f6780080280400c610800f0004180280400c070e8a60800080280400c070800f0740080280400c070e8930800081c80a0105700c070800f80280415c0301c2013c008028250100301c200b80080280400cbd01c0f12c00802b6d0100301c2003c0080280401c2003c3b1fc008
  | 8, 3, 9 => 0x55c720280400c070800f80280401c2003c000184180000a1a40400c070800070280400d2401c3a080008028040d40301c2003c0080000a010034902003c4170000a0100301c200011f71c80a0100301c610800f8028042f4070800f1fc0080000a010070807f0002670280400c070800f2080080000a010030e8200740070000a0100301c204040070280400c070542003c0080000a0100301c2b03c0070000a0100301c3d12c007
  | 8, 3, 10 => 0x28044b80301c3a08000874c0400c070800f0dc0080000a0100301c0f12c0070000a010070800f1f00073c80a0100301c0f00005802803174070800f0700080280400cce01c2003c00802b6f0100301c2003c00802938010030800f07400802804654070800f0000686d00a0100301c3a0800080000a0100301c0f15800702804c8c0301c2003c00802804c1c0301c2003c0080000a010070803d1fc0070109600c070800f0001f8
  | 8, 3, 11 => 0x2b700100301c2003c0080280400c07080661fc0080000a010070800f1fc0070280400d240800f0740081c80a0440400c070800f80280400c070800f2300080280400c0703c1c0000580000a0112e1e02003c007028046680301c2003c0080000a0100301c200003670280400c070e82000026837c0a010070800f0000680280400c209040f0740080282501003174070800080280400c3301c3a0800080000a00c070e820070007
  | 8, 3, 12 => 0x28254e00400c070800080280400c330800f0740080280400c071082003c0080000a00c2003c1d070007028044b8030800f074008028046540301c0f12c0080280400d2401c202680080280400c0703c370000580280400c0703c4b0004182e00a0100301c200ec00802927010070800f1fc0080000a010070800f0013470280400c070e8200f40080293800c070800f0700080280400f7101c200002680280400c070800fb7c008
  | 8, 3, 13 => 0x2b730100301c2003c0082940a0100301c200002680280401c2003c00018308028042580301c200f40080000a0a40400c070800070280401c2003c7f00041802803490070800f0700080000a0940400c200740070280400c070e8200001f80280400cbd01c200b4008029cb0100301c2003c0080280401c2003c7f4980080280400c070800f0037280280400c2003c1d0002680280400c070800fd18008028042580301c20000268
  | 8, 3, 14 => 0x1c80a0100301c2003c3b80100301c2003c1c0dc0080280301c2003c1c0002680280400c070800f0030980280400f7101c2003c0080292e00c070800f0700082940a0100301c200f400802a7b0100301c2003c0080282501003490070800080280400c07dd42003c0083c80400c070800f0dc0080280400c2003c3d07400802804654070800f1fc0080280400c07dd02003c0080000a0100301c200003070280400c070e82003c008
  | 8, 3, 15 => 0xdd80a0100301c2003c0080000a0100301c200b40070000a010070800f0180572e00a010070800f0000680280301c2003c3d070008028250100301c2000026802804b08030800f0740080280401c2003c2d0000680100301c2003c37c18008028990100301c2003c0080280400d5601c200ec0080000a0940301c20070007001570280401c2003c007028250112e00c070800080280400c2003c1d0001f88e80a0100301c2003c008
  | 8, 4, 0 => 0x280301c2003c1c0001f8000720280400c070803d70280400c070803d12c0080280400c2003c1dae400802b770100301c2003c0080280400c5d01c0f0000580100301c202040f0dc008028250100301c200f400852c0a0100301c2003c0081c80a010032f4070800f81780a0100301c8303c008000720280400c070802672940a0100301c2003c0080280400c070f83a0800080280400c070804b0002680280400c0703c4b001158
  | 8, 4, 1 => 0x280400f7a01c200f40080280400c0703c2d12c0080280400c070837903c008028046540301c200b40080280400c3e0800f0740080280400c070816200026827c0a0100301c2003c00802804de00301c2003c008029380100301cc803c008028250100301c200001f80000a01003118070800070280400c070802d0004180280400c078302003c0080280400c070800f0010380100301c200b80f0dc0080000a0100301c3a000057
  | 8, 4, 2 => 0x280400c070800f7a80080000a0100303c1d00005702804558070800f0000680100301c2003de70dc008028044a40301c200002681c80a0100301c200ec008029410100301c3a080008000720280400c070800f70280400c07081620f40080000a0100301c2013c0070280400c07a5c3a0800080000a0100301c201280070280400c076342003c008029380100301c0f000058028250100301c2003c0082e00a0100301c0f12c008
  | 8, 4, 3 => 0x280400c070803b1a00081c80a0100301c2003c4180280400c070816203c00801003174070800f0dc0081780a010032242003c0080280400c070e95f0800080280400c071e03a08000802a470100301c2003c0080280400f7a01c2003c0080280400c070800fb840080280400d2401c0f000058028044a40301c200f40082e00a010070800f1fc0080280401c2003c2d1fc0082940a0100301c202000080100301eb50800f0dc008
  | 8, 4, 4 => 0x280400c0703c0001426848c0a0880301c2003c0080280400c070e8200000680280400c070800f001f180280400f7b01c2003c0080280400c3301c0f00005802938010ce01c2003c0081c80a0119500c070800f80000a0100301d6b0800070000a00c0703c1c000057028044b80301c0f0000580000400c070e8200dc0070280400dee01c0f0000580280400cbd01c202f00080280400c07080e403c00802941010030800f074008
  | 8, 4, 5 => 0x280400c0703c3d0000580280400d5f0800f0740084e00400c070800f0dc008df00a0100301c2003c0080280400c780800f0740080005b0100301c200b40070280400c07080000d02680280400c070803bd78008001230100301c2003c1f70000a0940400c070000570000a1640400c07080007028b00100301c200002680280400d5601c0f12c0080280400c070800f7dc0080100301c2003c37ad0008028044a40301c2003c008
  | 8, 4, 6 => 0x280400ee201c2003c0080280401c2003cbc0000680280400c2003c1d9000080280400c2003c1d0000681780a0100301c3a08000802804558070800f1fc0080280400c070803d0003480000a0100301c4b5e40070291a010070800f0000680000400c2003c1d0dc0070294100c070800f0700080280401c2003c7f568008028b00100301c200f40081c80a010070800f000068000240280401c2003c0070000a0100301c2017c007
  | 8, 4, 7 => 0x2804c380301c3a0800080280400c077f42003c0080280301d5f0800f0700080280301c780800f0700080280400c2005c0f0740082940a010030082003c0082e00a0100301c200b4008029470940400c070800080280400c0703c0007c05801003490070800f0dc0080280401de30800f00006802a5a0940400c070800080280401c2003c7f8f800802804df80301c2003c008029410940400c07080008df40a0100301c2003c008
  | 8, 4, 8 => 0x280400c070800f000de802804490071082003c0080280400c070800f000b28028250100301d5f0800080000a4e00301c2003c3470000a0119501c200f4007010030cc070800f0dc008028250100301c780800081780a010030800f0740080280480c0301c2003c0080000301c2003c1c0dc0070112e00c070800f0dc0080000a0100301c201a00070280400c070800fdfc0080000a0100301c20198007028b00100301c2003c008
  | 8, 4, 9 => 0x280400f8201c2003c0080100301c2003c3d0dc0080280301c2005c0f070008028250100301c200000680280400c0703cbc12c0080280400f8101c2003c0080280400c070800fe00008000250100301c200dc0070000a0100301c3903c00716c0a0100301c3a0800080100301c2003c37000268028044a40301c2003c0680280400c070e8201fc0081c80a0100301c0f12c0080280301c2003c1c0000680000a010070805803c007
  | 8, 4, 10 => 0x2b830100301c2003c0080280415c0301c3a0800080280401c2003cbc1fc0080280400c2003c1d1fc0080000a1bc0400c070800070280400c070800f0017780280400c070e9310800081c8b80280400c070800f848c0a0100311c2003c0081c80a0100301c2003c2d81780a00c070800f070008028250100301c2005c0080280400c2003c1db040080280400c070f80f0000580280400c070800f0020481c80a010070800f1fc008
  | 8, 4, 11 => 0x2804e1c0301c2003c00802804e180301c2003c0080000a010070803b0000670280401c201980f1fc008e140a0100301c2003c00848c0a0100301c200ec0080280400f8401c2003c0080280400c0731c200002680280400c2003c1d0000581780a0940400c070800080280400c07080af0ec008029d30100301c2003c0080100301c2003c370001f8028b0010035580703c00816c0a010030800f0740080280400d5601c200b4008
  | 8, 4, 12 => 0x28590100301c200b4008028250100301c201fc0080280301c2003c1c0000580280400c070801c000268029410100301c0f0000583c80a0100301c200f40080100301c203000f0dc00816c0a00c070800f0700080280415c030800f0740080280301c2003c7f0700080280401c2003cf5000068000040d40301c2003c0070280400c071843a0800083c80a0100301c200002680280400c070803b074008bec0a010070800f1fc008
  | 8, 4, 13 => 0x1c80a0100301c200b40080280400c071e00f000058028110100301c3a0800080280400c07080370002680280400c610800f074008028250100301c2000005882c0a0100301c2003c0080280400c070803d0700080280400c0731c2003c0080100301c3e0800f0dc0081c80a01003558070800f855c720280401c2003c0080280400e6801c3a080008028049780301c2003c00816c0a0940400c070800080280400c070800f003628
  | 8, 4, 14 => 0x8a40a0100301c0f00005848c0a010070800f0000680000a0100301c8303c0070000400c0703c370000570280400c070803d0dc0080280400c070803be240080280401c202bc0f00006848c0a0102101c2003c0080280400c07080810002683c80a0100301c2003c008028044a40301c2032c00802804e200301c2003c0080285700c070800f0700080280400cc901c2003c0080280400c0757c0f0000580000a0100301c3b12c007
  | 8, 4, 15 => 0x2811010030800f07400802b8b0100301c2003c0080280301c610800f0700080280400c0703c4bd9c008028250100301c2000055848c0a0100301c2b03c0080280401c2003c1d0000680000a010070803b1fc0078600a0100301c2003c0080280400c07080810f40080280400c070803b2300080280400c070802e000268028250105700c070800080280400c0703c00018058e280a0100301c2003c0080280400c0703cf512c008
  | 8, 5, 0 => 0x280415c0301c1703c0080280400c8b01c2003c0081780a0100301c0f0000580280400c070800fe300080000a0100301c202080072e00a2580301c2003c0080280400c070800f0dc008028250100301c61080008000cd0280400c0703c0070000a0100301c150800075040400c070800f0dc0080280400c070800fc180080280401c2003cf51fc0080294100c3301c2003c0080280400c070802e0f4008028042a4070800f000068
  | 8, 5, 1 => 0x280400c5d01c20000268e380a0100301c2003c008e340a0100301c2003c008028b0010030b02003c0080280400c0703c4b0740080280400c07080c00dc0080100301d5f0800f0dc0080000a0100703c4b0000670281100c070800f070008029b30100301c2003c0080100301c780800f0dc0081c80a0100301c2003cbc8028db0100301c200f40080280400c070e8200ec0080280401c2003cb400006848c0a0100301c0f12c008
  | 8, 5, 2 => 0x280400c5d01c200f400816c0a0100301c0f0000580000a0100301c202300070280400c078fc2003c0080000a010032242003c0070280400cbd01c3a0800080280400c070800fc280080280400c0703c7f0000580100301c2003c370000680000a0100301d0203c00748c0a010070800f1fc008028110940400c070800080280400c07080d503c0080280400c0703c4bdb80080280401c202bc0f1fc008
  | 9, 0, 0 => 0x280400c071e02003c008029410100301c2003c0080000a0100301c0f0000570280400c070f82003c0080280400c070800f0001f80280400c070800f0f40080000a0940400c070800070280400c070800f0002680280400c3301c2003c0080000a00c070800f070007028044b80301c2003c0080280400d2401c2003c0080000a010030800f074007029380100301c2003c0080000a0100301c3a0800070280400c5d01c2003c008
  | 9, 0, 1 => 0xa0100301c2003c0070000a0100301c200f40070280400cbd01c2003c0080000a0100301c200002670280400c070800f0ec008028110100301c2003c0080280400c071842003c0080280415c0301c2003c0080280400c070800f00005816c0a0100301c2003c0080280400c070800f1fc0081780a0100301c2003c0080280400c070801703c0080280400c070800f0000680000400c070800f0dc0070280400c0757c2003c008
  | 9, 0, 2 => 0xa010070800f1fc0070000a0100301c0f12c0070280400c070800f2d00080280400c070800f0740080000a010070800f00006748c0a0100301c2003c0080280400c07080af03c0080280400c070800f3d40080000a0100301c200ec0070280400c070800f2f00081c80a0100301c2003c0080280400d5601c2003c0082e00a0100301c2003c0080280400c070800f0b4008028046540301c2003c0080280400c070800f000418
  | 9, 0, 3 => 0x280400c070802e03c0080280400c070808103c0080280400c070800f0dc0080280400c070800f0700083c80a0100301c2003c0080280400c070800f000348028b00100301c2003c008028044a40301c2003c0080280400c070816203c008000720280400c070800f70280400c070800f12c008028250100301c2003c0082940a0100301c2003c0080000a0100301c200b4007028042580301c2003c0080280400c070e82003c008
  | 10, 0, 0 => 0xa0100301c2003c007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 54
  | 6 => 64
  | 7 => 74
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
  | 0, 0 => 0x38f8ff03e00f0000fe3f3fc3f03f000003fff0000000000000000000f0f01f8fc000000000000fc000fffc00003fff00003fffc03f000003fff03fc0ffc03ffc3038f8f000000f0000fe3f3c03300000000000003f3cfdfcc0000fffffffffffffc000000000000
  | 0, 1 => 0xe00e6cccb9c6cb332cd72b32aa00000f0f01f8fc000000000000fc0e6000000003ffffdfec00000000000001f803f00fdc03c30303f00f0f3ffffc000000000000fffff000000003fffffffc00000000000039fe03c00f1803c303fc0e6000000003fffcd7280000
  | 0, 2 => 0x1f803c00f1803c30300000f0f39fefc000000000000e00e6f0f01f8fff3efdfefc33303f000003fff000000000000000000000039fe0000000000000000000f0f01f8fc000000000000ff8f8ffffe00f3ffffe3f3ffff00000fff01f8fc00000003fc3c
  | 0, 3 => 0xfffff00000000000000000000000000f0f39fefc000000000000fc70700fc1ff0ffff01c0c03c003fff0003ffffc000ffffc00030000000039c60000000000000000000f0f01f8ff300cd4000000e00e600001f803f32fdf2bc303fc000fffc00003fff00003fffc
  | 0, 4 => 0xf0f01f8fc000000000000e00e6cccb9c6c8000000000000fc0e6ffff9c6cbfffcd72bfffefc0fffffc000ffffffffffffffe00e6fcfb9feff332cd72b32aafc000fffc00003fff00000000003f000003fff03fc0ffc00000000000f0f01f8ffc3cf1bcfc333
  | 0, 5 => 0x38f8000000003c3cffbfc000000000f000000f0000f03c3c033e00e6000000003332cd728000000000ff00000f0000f03c3fc3f00000f0f01f8ffc3cf1bcc00000000000039c600000000000000fff19fffc63937fff328d7fffdfc0ff0f0c1f803c03f1833c30f
  | 0, 6 => 0xffffffffc00000003ffffe00e6fcfb9fefc000000000000fffff000000003fff000000000fc000fffc0000000000000000000000000000003fc000003ffc003800ff03e0000000fe003fc3fe0000cccb9c603332cd40332aa0000000039c600000000000000
  | 0, 7 => 0x38000003e0003fc0fe003ffc300000ff000000000000003fc3c0000000039c603300cd4033282fffff0f0fe0703ffffffffffff1ff19333463934ccd328d4cd55e00e6fcfb9fefff3efdfeff3bb00000f0f01f8ffc00f1803c303fffff000000003fffffffc0000
  | 0, 8 => 0x38f8ff03e00f0000fe3f000000000000039c603fc0cd403ffc2000e0ff03800f0000fc3e3fc3f03f000003fff03ffcfffcfffc3fffff000000000000fe3f0000003f000003fff00000fe003fc03038f8ff03e00f0000000000000000000003fff03fc0cd403ffc3
  | 0, 9 => 0xc0c39c6cb330cd70b32a200000f0f39feff300cd4033282038e0ff03e00c0000fe323fc3f0000000039fe03fc0fdc03ffc3fffff0f0fe07003c30e4303ccce00e6cccb9c6cb332cd7280000007f8ff001fff3fc001ff003fc0000000039fe03f00fdc03f383
  | 0, 10 => 0x3f00f0f3fffffffcfffcffff300000f0f01f8ff030c130b0222fc0e6ffff9c6c800000000000003f00fffc000fffc0ffc00003c03ff8ff03e00f0000fe3f3fc3f00000f0f01f8ff000c1003020200000c0c39c6c800000000000000000f0f01f8ffffcfdfcffff3
  | 0, 11 => 0x3f19000063934000328d40001fffff0003fff03ffffffffffc303f00000000003fc0ffc00000000000f0f01f8fff3cfdfcfc333fffffcccb9c6cbffffffff32aa00000f0f39feffffcfdfcffff3fc0e6fffc00003fffcd72bfffc03f000003fff03c00f1803c303
  | 0, 12 => 0xf0f01f8fc00000003c333fc0ffffff9c6ff33fcd7ff32befc000ffff9fefc0000000000000000000039c603ffffffffffff000e0cc039c6c0000cc323302ae00e600039c603332cd7280000038f8000000000000fe3f00000e00e6fc03800f3f3efdfeff03b
  | 0, 13 => 0xfc0e6ffff9c6cbfff00003fffc1c7e1cc37839c4ccdccb27316ae00e60000000000000000000000000000039fe03fc0cd403ffc2e00e6fcfb9fefc0000000000000000000039fe00000000000000fc0e6000000003fffcd728000003f00000063900cc032800cd41
  | 0, 14 => 0xfc0e6fffc00000000000000000ffffffffc639ffffffffffffff0000000039fe03fc0f1803ffc3e00e6fcfb9fefff32fdf2bf3ab1c01933379c63730dcd4d7329600000000000003ffffffffffff00000f0f01f8fc000f0003c003ffffffffc639fc000000000000
  | 0, 15 => 0xfc0fffffc000fc03f003fc003cfc707ff03e00f3fff01c0ffc3ffc000fffc0000000000003fc3c03f000003fff03300cd4033282fc000fffc00000000ffffc00030000000039fe03300cd4033282000e0ff039c6c3fc0cd723fffe038000003e0000000fe003fc03
  | 1, 0 => 0xfc000ffff9c6000000000000001ff19030460103fffffffffffffc0e6fffc1f8fc000000000000fc000000000003fff00003ffc00000000001f803c3cf1bcfc3031ff190304601000c1020100c4400000000000003c3cf1bcc0000e00e6c0c01c0cb332cd72b0222
  | 1, 1 => 0x3f000000639000000000000000000000039fe03fc000003ffc000000ff0000003fc000003fffc1ff19000000000ccd328d400000000000001f803fc0f1803ffc300000f0f39fefff3cfdfcff3b3038f80003e0000000fe3f3fc03fc0ff0f0c00003ffffffffffff
  | 1, 2 => 0xff000000000000003fc3cfc000000000003fff000000000ffffffffc00000000000000000038f8fc03800f0000fe3f3f03be00e6000000003f3efdfec0000e00e6f0f01f8ff332cd7280000fc0fffffc000fffc0ffc03ffc3038f800fc1ff0c000fe3f003c0
  | 1, 3 => 0xe00e6cccb9c6cbffffffffffff00000ffffffffffffffffc0000ff80700ffe000c03ffe00ffc03e00e6c0c01c0cb332cd7280000e3fe6fcfbffffc000000000000e00e6cccb9c6c8000cc323302afc0e6ffff9feffffffdfeffffffc0e6ffff9fefc000000000000
  | 1, 4 => 0xe38fe000000003f3effffc0000000e0fc03800f0000fc3e3f03bffffff0f01f8ffffffffffc33303f19000060103fffffffffffffffff0f0fe07000c3020303cccfffff000000000000000000000e00e6333463937332cd728cd55000e0cc039c6c3300cd72332aa
  | 1, 5 => 0xf0f000003c3c00003c330fc0e6ffff9feffc3cf1bcfc333fc0fffffc000fffffffffffffffc000ffff9c603fff00003fffc00000f0f01f8ffffcfdfcfc333fc0e6f0f01f8ffffffdfefc33303ff8ff03ffff0000fe3f3fc3f038000003e0000000000000000
  | 1, 6 => 0xfffff0003fff0000000000000000000f0f01f8ffffcf1bcffff31ff19f3f47f9fcccd328d4cd5500000c0c01c0cb030c130b0222fc0e6000000003fff0000000001ff19333463934000000000000ffffffffc639fccff32bfccd7dfc000fffc1f8ffffff1bcfffff
  | 1, 7 => 0x39fe03f00fdc03f3831ff19333463937ffffffffffffe38feffcbfc6fb332ff7fbfebf000e0cc03800c0000cc323302afc0ffffff9c6fc00000000000003ffff0f3e0703c3c0e433c3300000000001f800000000000000ffffffffc00003fffffffffffc
  | 1, 8 => 0xe00e6fcfb9feffc3cf1bcfc33303f19000063937ffffffffffff00000f0f01f8ffc3cc130bc33200000f0f39feffc3cf1bcfc3330000000039c603fc0fd403ffc3038f8f000000f0000fe3f000000000000001f803fc0fdc03ffc3e00e6fffffffff332cd72bffff
  | 1, 9 => 0xfffff0f0fe07003ff0e7fc3cfc03f000003fff03fc000003ffc000000f0f01f8ffffffffffffffe00e6ccc800003332cd72b32a8e00e6cccb9c6cb300cd4033282e00e600039c603332cd72b3282e00e6ffcb9c6cb332cd72bfebe00000f0f01f8ffc3c00003c330
  | 1, 10 => 0xfc0ffffff9c6ffffffffffffffe3fe6cccbfffc8000000000000fc0e6ffff9c6cb332cd72b32aa00707ff001ff0c00001c0ffc3cfc0000003ffffffff000000003e00e6cccb9c6c8000000000000038f80003e0000000fe3f00000e00e6cccb9c6c8ccd328d4cd55
  | 1, 11 => 0xfffff0003fff03fffffffc000003f00000000000000000000000e00e6cccb9c6cb030c130b0222e00e6cccb9c6cbff2cd72bffeafc000ffff9c603fffcd403fffe00000f0f01f8ffc3cf1bcfc33300000fff01f8fc00000000000000000f0f01f8ffc0000003c300
  | 1, 12 => 0x38f8ff03e00f000000003fc3c00000000000003300cd40000000000000039fe03300cd4033282e3fe6cccbfffcb332cd72b32aa1ff19f3f47f9fc00000000000000000f0f01c0cbc3cc130bc332e00e6fcfb9fefff00fdc03f383000e600039c6c8000cd7280002
  | 1, 13 => 0xf0f01f8fc3c30e4303cccfc000000000003ffffdfcc0000e00e6000000003f3efdfec000000000fff01f8ffc3cf1bcfff3ffc0e6ffff9fefffffcd72bfffefc707f00c007f03c3f07c3c0f3e00e6f0f01f8fc0000000000000000000039c603000c10030202
  | 1, 14 => 0x3f000003fff0003f003fc003c03800ff03e000000000003fc3ce0000ccc8000033320000332a81ff19030460100ccd328d4cd5500000f0f01f8ffc00f18000000fffffff03e00f3fffffffffc3f03f19ffffffffc00002013fffffc70700fc1ff0c000fe3f3fc3f
  | 1, 15 => 0xfc0e6000000003ffff1bcc0000000000f0fe0703c3cf1bcc3ccc0000000039c603330cd70b3282fc0e6ffff9c6cbc3cc130bc332e0000cccb9c6033320000332a800000f0f01f8fffc000003ffc01ff19c3c47c1cb0f1c331b0e66ffffffffc601fc03f023fc003c
  | 2, 0 => 0x38f8ff03e00f3fff01c0c03c0fc000000000003fff000000000fc0e6ffff9fefffff00003fffce00e6cccb9c6cb332cd72b32aafffffff03e00f000000000000000000f000000f3c3cf1bcfc033e00e6cc03800c3332cd72b302ae00e6000000003332cd7280000
  | 2, 1 => 0xfffff00000000000000003fffffc0e6fffc00003ffffdfeffffc1ff19f3f47f9ffcfdf3bdfcf770000000001f803c00f1803c30300000ff00000f000000003fc3ce00e6cccb9c6cb3320000332a800000f0f01f8fc00000003c03000000f000000f0000000000000
  | 2, 2 => 0xfc0e6cccb9c6cbfffcd72b32aa03f000003fff03f00fdc03f383fffff0f0fe0700000000000000038000003fc603fc0ff403ffc3000e0ff03800c0000cc323fc3e00000000000000000000000000fc0ff0003fff0003f003ffffc3000ff0000000fffc0003ffffc0
  | 2, 3 => 0xe00e6000000000000000000000038f8ff03e00f0000fe3f3fc3f00000c0c39c6cb300cd40332821ff19ffffffffcccd328d7fffffc000ffff9fe03ffffdc03fffffff00fffffff03fff00003fffc00000000000000000000000000e00e6cccb9c6c8000000000000
  | 2, 4 => 0xfc0fffffc000fffff003fffffcfc000fffc0000003f00000003ce00e6cccb9c6cbf3efdfef32aafffffffffffffc000fe3f3fc3ffffffffffffffffffffffc0000e3f19ccc863937332328d732a900000c0c39c6cb030c130b0222fc0fffffc000fc3ff0e7fc3cfc
  | 2, 5 => 0xfc0e6ffff9fecbffffdf2bffff03ff8ff03ffff3fc0ffff3fffffffff0f0fe07003020c420308803f00000063903fc0ffc03ffc3fc0e6f0f01c0cbfffcd72bc332fffffffffffffc00000003fc3cfffffffffffffffc0ffc03ffc303f00000000003ffcfffcc0000
  | 2, 6 => 0x3fc0cd403ffc0e00e6ccff9ffcf332cd72b33eafff19fffc00003fff328d7fffcfc0fffffc000fc000000000000fc0e6ffff9fefff3efdfeff3bb00000fffffffff300cd403ffffe0000fcf800003f3e00003f3b8fffff000000003fffffffc0003
  | 2, 7 => 0xfc0ff00000000333fcd7fc000000000f0f01f8ffffffffffc333e00e6cccbfffcb332cd72bffeb03f00f0f3ffffffc0ffc03ffc3038f8ff03e0000000fe3f3fc3ffc0e6ffff9c6cbfffcd72bfffc03f000000601000c0020000c40fffffffffffffffff00003fffc
  | 2, 8 => 0xfffe6fffffffcbffffff2bffff03f18330063930cc0328d0cd5500000fffc1f8ffc3cf1bcffffffc0e6ffff9c6cbffffdfeffffe1ff190304639340c1328d40c4500000f0f01f8ffc3cf1bcffffffff00fffffff03fffffc03fffffc0e6000000003332cd7280000
  | 2, 9 => 0xe00e6fffb9fefff3efdfefffbfe00e600c81c60b332cd7280280fc7070ffffff0ffff01c0c3fccfc000ffff9c603300cd4033282fc70700fc1ff0fffffffffffff03f000003fff03ffcfffcffff3fffff0003e0003fffffffffc03fffff0003fff03fc0ffc03ffc3
  | 2, 10 => 0x3f000003fff03ffffffffffff038f8fff3ff8ffc3cffbffff3f038f8ff03e00f0000cc323fc3e00000f0f01f8ffc3cf1bcfc33303f19f0f07f9ffc3cf3bdfc333e00e6cccb9fec80000000000000000000039c600000cc00330020000000039c600000cd4000002
  | 2, 11 => 0xffffffffffffffc3cf1bcfc333fc0fffffc000fc03fffffc003ffc70700fc1ff0ffff01c0c0000e00e6ffcb9c6c8000000000000ff8ffffffe00fc03ffe3fffc3f000f8ff00000f0000003f0003c038000003e0000000fe003fc03fc0fffffc000fc032003280028
  | 2, 12 => 0x39c603300cd403fe82e00e60c0b80600000000000000fc707f0fc1ffffffff1fcfc3f30000000f01f80fc3c0180c0300fc000000000003ffff1bcc0000ffffffffffffff332cd72b32aa038f8ff03e00f0000fe3f3fc3cfff00000000003ffffffcc0000
  | 2, 13 => 0xf0f01f8ff030c1308000003f000003fff03fc0cd403ffc2fc000fffc000fffff00003fffc00000fffffffffffffffffffffe00e6cccb9fecbf32fdf2bf3abfc0ffffff9c6ff332cd72b32aae00e6fccb9c6fb332fd7ebf2bbfffffffffe00f0000000000000
  | 2, 14 => 0xff8f8ffffe00f000000000000003f000003fff03fc0f1803ffc3fffff000000003fffffc000000fff00fffc63903fff32803fffdfc0ffffff9c6fc03f003fc003ce00e6f0f01f8ffc3cf1bcfc3330000000039c603332cd72b32aa00000000000003fc0ffc03ffc3
  | 2, 15 => 0xfc0e6cccb9c6c8000000000000e00e6fcfb9c6cbf3ecd72bf3bafffffffffffffc03f003fc003ce00e6f000000f3332fd7ebc03300000000000003ffcfffcffff3fc0fffffc000ff33fcd7fc003ce00e60c0b806003020c42030881ff19ffffffffc000000000000
  | 3, 0 => 0x1c701003403904ccd008040140e00e6cccb9c6cbffffffff32aafc0fffffc000fccff32bfccd7dfc0e6ccff9c6cbfffcd72b33ea0000000001f803c3cf1bcc0000e000600cb9c60b332cd40b3282038f8ff00000f0000fe3f3fc3ffc0fffffc000ffc3ff1bfc003c
  | 3, 1 => 0xe00e6fffffffffffffffffffff038f8ff03e00f3ffffffffffff00000000000000000fe3f3fc3ffffff000000003fffcd7280000000e0fcf39fefff3cfdfeff3bb00000f0f39c603f3ccd403f3b2e0000fcfb9fe03f3efdc03f3bbe00e6cccb9c6cb332ff7fbfebf
  | 3, 2 => 0xf0f01f8fc000f03c3c033fc0e60f0f806003c30c4203ccce3fe6cccbfffcbff2fff2bffebffffffffffffffc00f1803c30300000f0f39c6cbffccd70bfff2e00e6000000003ff2cd72bffc0fc0e6fffc00003fff00003fffc03fff0003fff00000ffffc0003
  | 3, 3 => 0x1ff19330060030ccd328d4cc15ffffffffffffff300cd4033282e00e6000000003fffffffc0000fc0e6ffff9c603fffcd72bfffefc70700fc1ff0ffff0000003c003ff80003fff03fc0ffff3ffc3fffff000000000cff32bfc000000000000000003332cd72b32aa
  | 3, 4 => 0xf0f01f8ffffff1bcfffff0000000000000003f003fc003cfc0e6ffff80603fff0c423fffcfffff0f0fe07000000e0303c0cfc0e600039c603fffcd72bffc203f00000063903fc032803ffc1e0000fcfb9fefff3efdfcff3bbfc0e6ffffffffffffcd72bffff
  | 3, 5 => 0xfc0ffcccb9c6cb33fcd7ff32aa1ff19000063900ccd328d4cd41fc000ffff9c6cbfffcd70bfffe03f000003fff03000c10030202ff8fefffffc6fbfffff7fbffff00000ffffffffc000fffffffffe00e6fcfb9feffffefdfeffffbe00e6ffcb9c6c800000003fc3c
  | 3, 6 => 0xfffff0f0fe07000030e430000c03f000003fff03fc0ffff3ffff03f00f0f07f9ffcfcf3bcfcf73ffffffcfb9fefffffffffff3bbff8f8ffffe00f3fff00003fffce00e6fccb9c6f8000f03c3c0331ff193334601340cd020d40c541ff19333463934cc032800cd41
  | 3, 7 => 0xfc00000fc1f80ffff0180c03c000000f0039c6f3300fd7c3f2b303f19000063934ccd328d4cd55fc707000c007003c30040000c000000ff039c603300cd403febe00000f0f01f8ffc3cfffffc33300000f0f01f8ffc3cffbffff3f03f0000007f903cc0f3803cf43
  | 3, 8 => 0x3f000003fff00cc032803ffc300000ffffffffc00000003fffce00e6fcf800003f3efdfeff3b8e00e6ff0000003332cd72bfc3ce00e6fcfb9feffffffffffffff03f1900006010000002010000000000ff0000000000f0003fc3f038f8f0f01f8ffc3cffbffc333
  | 3, 9 => 0xf0f01f8ffffcfffcffff3fc0fffffc000fffff01ffc03fce00e6cccb9c6cb33fcd7ff32befc0e6ffff9c6cbffffffffffff00000000000003fffffffc0000e00e6fcf81f8fff3efdfeff3bbfffffffffffffc00300030000c03f00000000000cc0328000000
  | 3, 10 => 0xccd328d4cd55fffffcccbfffc80000000000001ff19000000000000000000000fc0ffffff9fefff3ffdffff3bffc000ffffffffffff00003ffff00000fffc0000000000003fffce00e6000000003ffffffffffffe00e6fcfb9fefc000fc3e3f03b
  | 3, 11 => 0x3f000003fff03fcdffcd7ffd703f000003e0003fc0ffc03ffc3e00e6f0f39fefff3efdfeff3b303fff0003e07000000e430000000000f000000f0000f03c3c033e00e6cccb9c6cbff2fff2bffebe00e6f0f000003f3ecd72bc33000000fffc1f8ffc3cf1bcfc33f
  | 3, 12 => 0xfffffffffffffc00000003ffff0000000039c603f00cd403f382e00e6fcfb9fefff3efdfefc3331ff1933346393400d328d4001503f00f0f3fffffc3cf1bcfc3330000000001f80000000000000003f000003fff00000fe000000000000fffc000ffffffffffffff
  | 3, 13 => 0x3f00fdc000000038f8fff3ff8fc000fe3f3fc3fe00e6fcfb9fefff3e00003f3b8e00e6cfcffc7cb332cd72b3eeefc000000000003fffcd4000000fc0ffffffffffc03f003ffffff03f000003fff03fffffc03ffffe00e6cccb9c6cbf3efdfeff3bb
  | 3, 14 => 0xfc7fffffc1fffffff01ffc03fce00e6ffcb9c6fb332fd7ebfebfe00e600039fe03f3efdfeff383000000000000003c30e4303ccce00e6000000003f32fdf280000038f8000000000000fe3f3c003038f8fff3ff8fc000000000000e00e6cccb9c6cbfffcd72bfffe
  | 3, 15 => 0xfc0e6ffff9c6cbfffc130bfffefc0e6ffff800c3fffcd72bfffefffffffffffffc000fe003fc030000000000000000000000000003f000003fff03ff2fff2bffebff800ffffe0003ffffe003ffff0000000039c603fc0ffc03ffc3fc0e6ff03800c3fffcd72bfc3e
  | 4, 0 => 0xe00e6fcfb9c6ff33ecd7ef32bafc0e6fcfb9feffffffdfeff3bb038f8ff0fe07f0000fe3f3fcffffffff0f01f8fc00000000000003f00f0f01f8ffffcfffcfc333038f8ff03e00f0000fe003fc3ffc0e60000000000000000000001ff19333463934c0c308c4c111
  | 4, 1 => 0x3f000003fff03fc001c0003c0e00e6cccb9c6c8032003280028038f8cc03e00c0000fe3f3fc2bfffffffffffffc000fe3f00000ffffff000000f3ffffffffc03300000000000003fc0cd400000000000f0f01f8ffc3ff1bffc33ffc0e6cfcf9c6cb3f3cd72b3eee
  | 4, 2 => 0x1ff19030460100000000000000fc000fffc1f8fc0000000000000000000039c603300cd4000000fc0e6ffff9feffffff1bcffffffffffffffffffffff000000000e00e6cccb9c6cb332fffff32abe00e6fcfb9feff332cd72bf3bb0000000000000000000003ffff
  | 4, 3 => 0x39c603300000033280fc7ff00fc1fffffff01ffc03c00070700001ff0c00001c0c0000000e600039c6c8000000000000fc0e6cccb9c6cbfff000000000e00ffcccb9c6ff332cd7ff32aafc70000fc1ff03fff01c0003c0fffffff03e00f3fffffffc0000
  | 4, 4 => 0xfff19fffc60103fff02013fffcfffff0f0fe07003c3000003ccc000e6000000000000cd7280000fff00fffffff00000000000000fc000ffff9feffffffdfcfffff1ff19333400000ccd328d4cd5403f000003fff03300000033280fc0fffffc000fc03f003ffffff
  | 4, 5 => 0xfffff0f0fe07003c00e4003cc003f000003fff03c00ff803ff03038f8ffffe00fc000fe3f3fc3ffc000fffc00003fffcd403fffc03ff80003ffff0000ffff000031ff193334639340c102010cd55ffffff0f01f8fffffffffc0000fffffffffffffc00000000003c
  | 4, 6 => 0x3f190003ffffc000328d40003000e600039fefc000fdfec0003038f8ff03e00f0000fe3f3fc0303f000003fff03fc3ffc33ffcf03f000003fff0000000003fc0003f000003fff03ffffffffffc303f000000639000003280000010000000039c603f00fdc033282
  | 4, 7 => 0xfc0fffffc1f8ffc3ff1bffc33f00000f0f0000fc03c003cc0030fc0ffffff9c6fffffcd7fffffee00e6ccc8000cb332cd7280028fc0fffffffffff33fcd7fffffffc000fffc00003ffffffffffff00000000000003fff00003fffc0000000039c603fc0cd4033282
  | 4, 8 => 0xffffffffc00003fff00003fffc00000ffffffffffff01c0fffff03f000003fff03fc00000000000000000039c603fc000003ffc0e00e6fcfb9c6c8000000000000fff00ffffffffc000000000000fc7e7ccff9ffcffffcdf2f33eae000600c81c60b332014080280
  | 4, 9 => 0x3f000003fff00000cc0033002fc000fffc00003fff01c0ffffcfffffcccb9c6c8000000000000fc0e7ccff9c6cf33fcd72f32aa03f000003fff03c00f18000000038ffff03e00fc000fe3fffc3ffc0e6ffff9c6cb33fcd72b32befc70700f01f80ffff01c0c0300
  | 4, 10 => 0xe00e6cccb9fecb332cd72b32aa03800ff03e00f0000fe3c3fc3ffc000fffc1f8fffff00003fffcfc70700001ff03fff01c0c03c0e00e6fcfb9fefff3efdfec0000038f8ffffe00f0000fe3f3fffffff19fffc63937fff00003fffc00000ff03e00f000000003fc3f
  | 4, 11 => 0xfc0e6ffff9c6cbfc0cd403ffc203f00ff03fff03fc0ffc03fffffc70700fc1ff0ffff01c0ffffffc000fffc00003fff00003ffff03f19000063934000000000000fffffffffffffffffcd72bfffe0000000fc1ff0c0000000003c0fffff000000003fc0ffc000000
  | 4, 12 => 0x39fe03c00f1803c303fffffff03ffff000000000000003fff0000639fc00032bfc000100000f0f01f8fff3efdfeff3bbfc0e6fffc1c0cbfffcd72bfffee00e6000000003f3ecd728000003f000003fff03300cd400000000000000000003c3cf1bcfc333
  | 4, 13 => 0x3ff8ff03ffff0000000000000fc0e6fffc1f8ffffffdfefffff03f000003fff0000000003ffc31ff190304601003c30e4303cccfc70700fc1ff0ffffffffc03c300000cccb9c6c80000000332aafffff0003e07003c30e4303cc0e38fefffbffefff3efffffffbf
  | 4, 14 => 0xe00e6ccfb9fecff3ecdf2f33aafff19fffc63934000000000000000e0fc039fef3f00fdfe3f3bb00000ffffffffc00000003fc3ffc0e6fffc00003332cd7280000e00e6ffff9c6cb332cd72bfffefc0ff0f0c0000000300030000c03f000003fff03fc0ffc03c303
  | 4, 15 => 0xfc00000039c603fffcd403328203ff8000000003ffcffffc0000e00feffcb9c6fb332cd7fb32be00000f0fc1ffffc3cf1bcfc3f3fc707fffc1ff0ffff01c0ffffcfc00000fc00003fff0000003c0000e6f0f39feffc3cfdfefc333fffff000000003ffffe3f00000
  | 5, 0 => 0xe00e6ffcbfc6fb332cd72bfebf000ff0000000fc000003fc000000000ffffffffc00000000000003fff0003ffffc000fe3f000031ff19000000003cfdf3bdc000003fffff03e00f0000ffffffc3ffc007fffc0000ffff0000ffffcfc0e6cccb9c6cbffffdfef32aa
  | 5, 1 => 0xe00e6fcfb9fefff3ef1bcff3bb0000033346393400000000cd5500000f0f01f8ffcfdf3bdfcf77e00e6cccb9feff332fdfef32ab03f000003fff03c0000003c30003f00303063934ccc328c4cd511ff19333463934000320d0cc150000000039c603300fd403f283
  | 5, 2 => 0xfffffffffffffff3efdfeff3bb03f000003fff03fc0fffffffc3e00e6000000003c3cf1bcc000003f000003fff03fc0fe003ffc3fffff000fe07003c30e43000c000000f0f01f8ffffff1fcfc3f303f000003fff03c3cf1bcc0000fc0e6ffff9c6cbfffcd7280000
  | 5, 3 => 0xffffffffc639fc03f32bfc003de00e6cccb9c6cbc3cf1bcc0000e00e6ffffffffff3efdfefffffe00e6fccb9c6f800000000000000000f0f01f8fc03c003cc0030fc0e6ffff9c6c8000cc323fc3efc0e6ffff9c6cbfffcd403fffefffff000000003ffff1bcc0000
  | 5, 4 => 0xfffffff03e00f0000fe3f3fc3f03f000003fff03fc0ffc03ffff000000003fff03300cd403ffc3e00e6fcfb9feffc3cfdbeff33bfc0e6000000003fff000000000fffff000000003332ff7f80000e00e6cccb9c6cbfc000003ffc0e00e6ffffffffc000000000000
  | 5, 5 => 0xe00e60000000003020c4200000e00e6ffffffffc00000003ffffe00e6fffffffff332cd72b32aae00e6cccb9c6cb3f3cf73b3eeee00e6000000003332fd7e80000fc00700fc0000c03f0000c0000e00e6cccb9fecbff2fdf2bffebfc0e6ffff9c6fbffffd7ebffff
  | 5, 6 => 0x3806003000c4003080e00e6000000000000cc320000000000fffffffffc3cf1bcfffff00000f0f01f8fc00000003c333fffff000000003fc0ffff00000e00e6cccbfffff332cd72b32abfffff000000003c3cffbfc000003f19333463934000328d4cd55
  | 5, 7 => 0x38f8ff03e00f0000fe3f3ffff1ff19033463904ccd028140d4403f000003fff03fffffc0fffc31ff19333463934ccd328d400001ff190000000000c1020100000fffff00fc1ff0ffffffffc03c0fc707000000003fff01c0c00001ff19003463934ccd328d40141
  | 5, 8 => 0x39c603f3cfdfcf3282e00e6cccb9fecbc00f1803c303fffff000000003fffffffc03c0038f8ff03e00f0000f03c3fc3ffc000fffc000f3ffff03c3fffffff0700fffff0ffffffc0fffc30070000001ff03fc001c0003c0ffffff0f3ffffc000000000000
  | 5, 9 => 0x3ff8fff3ffffc00000000000003f19000063934000ffffc0003ffffffffffff000000000000001ff19303003834ccd328d4c111fc0fffffc000fc03f00000003cffffffffc601fc0ff023fc0c7ce00e6000000003332cd7280000fc0ffcfcf9c6cb333cd73b32ae
  | 5, 10 => 0xfffffffffffffffc000003ffc000000000000003fff01c0c03c003f000003fff03fc0ffc0332821ff19f0f01f8ffcfdf3bdfc333fc0fffffc000fc03c003cc0030fffff0f0c601000c3020300c4cfffffffffffffffc0ffc000000e00e6000000003ff2cd7280000
  | 5, 11 => 0xfc707ffffffffffff01c0fffff038f8ff03e00f0000000000000e00e6cccb9c6cb332cd72bffff038f8ff03e00f0000ffffffc3ffc0e6ffff9c6cbfffcc323fffefffff0f0fe07003c30e430000003f000003fff03fc0ffc03ffc003f000003fff00000f0003c003
  | 5, 12 => 0x1ff190f0fe07000c1020103cccfffff00fffff0ffff0fc3c03c0e00e6fcfb9fefff3cfdfcff3b3000000f0fe0700000000003ccc03f0000001f803fc0ffc03ffc3038f8ffffffffc000fe3f3ffff00000ff03e00f000000003fc3ffc0fffffc000fc00300030003c
  | 5, 13 => 0xe00e6cccb9c6cbfffcdf2f33eafffffffff9c6cbfffffffffffe03f000003fff03300ff403fe830000000039c603300cd403328200000fffc000fc00000000003ce00e600039c600000000000000fc707fffc1fffffff01c0c03fc038f8f003e00f0000fe3f3fc33
  | 5, 14 => 0xffffffffc1f8fc000000000000e00e60000000033320000000001ff19f3f47f9ffc3cf1bcfc33300000000000003ffffffffffc303fff0003ffffc000ffffc0000fc0fffffc000fc03f003fc0000e00e6cccb9c6cb33201408028000000000000000000ffffc0003
  | 5, 15 => 0x38f8ff03e00f0000fe3f3c033e00e6fcf39f8fff3efdfeff33b03f000003fff03fc0ffc03fc03e00e6cccb9c6c80000000332aaffffffffc000fffffffffc003cfc0ff00000000003f003fc00001ff19ffffffffc0c102013ffff00000cccb9c6cb300cd40332aa
  | 6, 0 => 0x3f00ffffffffffc0ffc03ffff000000003fff0000000003ffc3e00e6fcfb9c6cbc3c00003c330e00e6ccc8000c803200328002800000f0f01f8ffc3c0180c030003f19ffffffffc000328d7ffff1c01933340003400d000d40014fff19000000003fff328d40000
  | 6, 1 => 0x3f19000000000000328d40000e3fe6fcfbfffffffefffeffffb1ff00333463900ccd32800cd55e00e6ffff9c6ff332cd72b32bee00e6000000003332cd72b32aafffffffffffffffff01c0c03c0fc70700fc1ff0c000000000000fffff0f03e00003c30e4303c0c
  | 6, 2 => 0xfc0fffffc000fc000003f0003c1ff19000000003fffffffc0000fc0e6ffff9feff332cd72b32aafffff000000003ffffffffffff000000003ffffc0000000000031ff19333463934ccd00000cd54038f8ff03e00f0000fe3f3302afc0e0ffff9c6c3fffcd723fffe
  | 6, 3 => 0x3ff8fff3fffffffcfffffffff03fff000000000000ffffc000003800f0f3ff8ffc3cffbcfff33038f8ff03e00f0000fe003fc03ffffffffffffff332cd7280000038f8cc03800c0000fe3f3302ae38fecccb9c6cb332ff7fb32aa03fffff03e07f0000fe7f3fc3f
  | 6, 4 => 0xffffff0f01f8ffc3cf1bcfc333e38e6cccbfc6cb332ff72bfeab038f8ffc3fc0fb030ff3fbfe3fe38feff03e00f3332ff7fbfc3fe3fe60003fff03ff2fff2bffc3fff00fffffffffffffffcfffffffffffffffffffc3cf1bcc0000e0000fcf81f8fff3ef1bcff3bb
  | 6, 5 => 0x38f8fff3e00f3c3cfe3f3ff3f00000303003834c0c308c4c111ffffffffc00003fffffffc0000fc000f0f01f8ffffff1bcfc333fc000fffc1f8ffc3cf1bcfc333fffffffffffffc000f03c3c033fffff000000003ffffffffffc0fffff0000000003c30e4300000
  | 6, 6 => 0xfffffff03ffff3fffffffffffffc0000f0c000003c3000003ccc03800000000000000fe000000003ff8ff03ffff3fc0ffc03ffc303800f003e00f0000fe3c3fc33fff00fffc00003fffffc03fffc038f8ff03e00f0000f03c3c03303ff8ff03e00f3fc0ffff3fc3f
  | 6, 7 => 0xffffffffffffffffffffffffc3038f80003e00f0000fe3f0000303f00f003ffff3fc0fffc3fff3038f8ff03e00f3fc0fe3f3ffffffffffffffffff332ff7fbfebf038f8ff03e00f0000cc323302affffff0f3ffffffffffffffff3fffff00039c603ffffffff3282
  | 6, 8 => 0xff8f8ffffff8fffffffbffffff03f000003fff00000ffc000003fffffcccb9c6cbfffffffc0000ff8f8fffc00003ffffe3f3fffc03f00c0c3fffcbff0fff0bffe3ffffffffc1f8fffffffffffffffff00fffffff03fc0ffc03ffc3fffffffffffffffffffffffc3f
  | 6, 9 => 0xfffffffcbfc6fbfffffffffebfffffffffffffffff2fff2bffeb03f0000039c603fc0ffc033282ffffffffffffffc3c00003c33003ff8000000003fc0ffff00000038f8ff0000000000fe3f3fc3ce38fe000000003332ff7f80000e3fe6cccb9c6cbff2fff2b32aa
  | 6, 10 => 0xffffffffffffffffff1bcfffffe38f8ffcbe00f3332fe3f3febf0000000001f8fc000f1bcc0003fffffc0c01c0cbffffffff0222ffffffffffffffc3cffbffff3f038f8ff03ff8f3c00ffbf3ff3ffffffcccbfffcbffffffffffebfffff000000003c3cf1bcc0000
  | 6, 11 => 0xffffffffffffffffcfffcffff303818330060030000320d0cc15ffffffffffff03ffffffffffffe3fe6cccbfffcbfc0ffc03ffc3e38feffcbfc6f8000000000000ff8f8000000003ffffe3f00000fffff00001f803ffffffffc303ffffffffffffffffffffff32aa
  | 6, 12 => 0x3f000003e07003c00e4003cc0ffff8ffffffff3fffffff3ffff03f00f0f3fff03ffcffc03fff3038000003fc603300ff403fe83038f8fff3ff8ffc3cf1bcfc33303fff0003ffffc000000000000fffffff0000003fffffffffc3c03f0000001f803fc0ffc03c303
  | 6, 13 => 0xfff000003fff03fffffc03ffc3038f80f03e00000000e0303c0cfc000fffc1c0cbfffc130bfffe03f000003e0003fc0ffc03fc03ffffffffffffff030c130b0222fc000fffc00003ffff1bcffffcfc0e0ffff800c3fffcc323fffee38feffcbfc6fb332cd72b32aa
  | 6, 14 => 0xfff00000000003fffffc000000fffffffffffffffffffffffffc038e0cc03e00c0000fe323fc2b000e0fcf39f8ffc3cfdbeff33bfc000fffc1f803ffff1803ffff038f8000000000000000000000e38feffcbfc6f8000fe3f3fc3fffffffffffffffffffe3f3ffff
  | 6, 15 => 0xfffff000000003332cd7280000e3f00cccbfff03ff2ffc03ffebffffff0f000003ffffffffc330ffffffff3ff8ffffffffffff3f038f8ff03e00f3c3cffbfffc3f038f8ff03fc6f3300ff7f3febffffffcccb9c6cb332cd72b32aafffffffffffffffc0ffff3ffff
  | 7, 0 => 0x3fe0cc03fffc3fc0fff23ffebe3ffeffcbffffbff2ffffbfffffffffcc03800c3ffffffff302aff8f8ffffe00f0000fe3f3fc3fff8f8ff03e00f3ffffe3f3fc3f038000003ff803c00ff803ff0303f00000000003fc0ffc03ffc0fffffffffffffc000cc323302a
  | 7, 1 => 0xffffffffffffffffffffffc333fffffccc800003ffffffff32a8ffffffffffffff3320000332a8fffffffffffffffffffc03fffffffffffffe00f3ffffffffffff1c000333400000ccd00000cd54e3fe6000000003ff2fff280000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x4b8f8ff03e48f1557fe3f3fc3f93f44555ffff52a80a9c02abc32522bf0f0bf8fe828a1a8e8303fe490fffd49303fff56173fffc93f44555ffff53fc0ffc03ffc34b8f8fa02a48f1557fe3f3d43fa5b6fa0a2124aff3cfdfcd5030fffffffffffffeaa8a9e8eabc3
  | 0, 1 => 0xe09e6cccb9c6cb332cd72b32aab7f6ff5ffffffeaa8a9e8eabc3fffffaaa2124affffffffd543c81b445052bfc53f00fdc03d303b7f6ff5ffffffeaa8a9e8eabc3fffffaaa2124affffffffd543c93f44555ffff53e80f9c03ebc3fffffaaa2124affffffffd543c
  | 0, 2 => 0x12005050bf853c00f1803c303b7f6ff5ffffffeaa8a9e8eabc3e5beff8f2bfcfff3efdfefd33bb7f6ff5ffffffeaa8a9e8eabc393f44555ffff52a80a9c02abc3a5b6ff0f2bfcfea28a9e8e8303ffcf8ffffedbf3ffffe3f3ffff6f2bbfff1ff8ffd7ff7bffff3f
  | 0, 3 => 0xfffffaaa2124aeaa8a9e8c0000a5b6ff4fbbfefea28a9e8ea383b470700fc1b70eaa801c0c03c001b6f0002b6cfc000a9e8c000392d44555fdd742a8089402abc2a5b6ff0f2bfcffb28ede8f9303e1be6d8d2bfcdbf32fdf2bd32bfedd4ffff59703fffdf573fffc
  | 0, 4 => 0xb762bf5fdffbfeaa8a1a8eabc3e09e6cccb9c6ca2208960a2282fedf6ffffdd7cbfffdf77bfffe6c0bbaaa0000ad57f563fd543ce5beffcfbbfeffb3aedfafb3abfe490fffd49303fff56173fffc93f44555ffff53fc0ffc03ffc32522bf0f0bf8ffc3cf1bcfc333
  | 0, 5 => 0x6fafbaaa2120afd7fffbfd543c01028f000a48f1414f03c3c033e09e688821048b332cd72910284b0b8ff01e48f1557f63f3fc3f2522bf0f0bf8ffc3cf1bcfc333a0966c4cb9c6ca2208960a2282ff699fffd6bb37fff769f7fffd492905a50bf853c03f1833c30f
  | 0, 6 => 0x555dedb5000000002abc3e5beffcfbbfefea28a9e8ea383fffffaaa2124affffffffd543cfe490fffd49302aa800002abc092400555d49303fc056003ffc04b8d0ff03e4851557fe173fc3fe09c4cccb9c643332cd52332aa80944444b9c642200894022282
  | 0, 7 => 0x93c40555fedb53fc0fe003ffc34a090ff014000155756173fc3c80944444b9c643300cd4033282dadd40f0f407017d75e5717cfc1f619333463934ccd328d4cd55e5beffcfbbfefff3efdfeff3bb2522bf0f0bf8ffc28f1a8fc303fffffffff5b7affffffffffffc
  | 0, 8 => 0x4b8f8ff03e48f1557fe3f3fc3f92d44555fdd743fc0df403ffc24b8f8ff03e48f1557fe3f3fc3fb7f6ff5fffffffffcfffcffff3fffffaaa2124affffffffd543c93f44555ffff53fc0ffc03ffc34b8f8ff03e48f0000a8282a80392d44555ffdf53fc0df403ffc3
  | 0, 9 => 0xa0966c4cb9c6cb330cd70b32a2a5b6ff4fbbfeffb28ede8fb3834b8f0ff03e48d1557fe373fc3f93f44555ffff53fc0ffc03ffc3dadd40f0f407003c30e4303ccce09e6cccb9c6cb332cd72b32aad87bcaa5c1b7a2a9701ff003fc81b44545bbfe53f00fdc03f383
  | 0, 10 => 0xb7f6ff5fffffffffcfffcffff32522bf0f0bf8ff838e1b8f8323fedf6ffffdd7caaa88960aabc293f44000212403fc0ffc015400dbffcff03f6cf3fd7ffff3fc3f2522bf0f0bf8ff828e1a8f8303a0966c4cb9c6ca2208960a2282b7f6ff5fffffffffcfffcffff3
  | 0, 11 => 0x1209000022834000208840001ffffffffffffffffffffffffff93f44000212403fc0ffc015400a5b6ff0f2bfcfff3cfdfcfd333fffffeeeb9e6efffffffff76beb7f6ff5fffffffffcfffcffff3fedf6ffff5978bfffdf77bfffc93f44555ffff53e80f9c03ebc3
  | 0, 12 => 0x2522bf0f0bf8fe828a1a8e8303ec9ffeeeb9c6ef33fcd7ff32befffffffffffffeaa8a9e8eabc380944444b9c643757df57376bec09e4cc4b9c6c3312cd72332aae09e6cccb9c6cb332cd72b32aa4b8f8aa02000a1557fe3f1543ce5beffca3b6cfff3efdfeff03b
  | 0, 13 => 0xfedf6ffffdd7cbfffdf77bfffe54ee1cc37871c599accb27316ae5befa8a2124aea28a9e8c000093f44555ffff53fc0ffc03ffc3f7feffdffffffeaa8a9e8eabc381b44545bbfe52a00a9c02a383fedf6aaa21048bfffdf779543c13600111463910cc032800cd41
  | 0, 14 => 0xfedf6ffff5978aaa88960aabc07f6bbbbb4639bddff76bfddd7d93f44555ffff53fc0ffc03ffc3e5beffcfbbfefff3afdfaff3ab8c95d666b9c66730dcd4d732960000000000000155756171543c2522bf0f0bf8ffc28f1a8fc3037f6bbbbb4639bc8a820a8c8941
  | 0, 15 => 0x6c0bbaaa0000ac03f003fc003cb470755a1f6c5eaa801c0ea803fe490fffd49303fff56173fffc93f44555ffff53b80edc03bbc3fe490fffd49302aa800002abc093f44555ffff53b80edc03bbc3dadf4ff5fdd7c3fd7df773fffe038405503e4851540fe003fc03
  | 1, 0 => 0xfedd4ffffdd742aa889402abc21a4100304401015d7561715c7cfffffffffffffeaa8a9e8eabc3fe490fffd49303fff56173fffc2522bf0f0bf8ffc3cf1bcfc3331a4100304401000c1020100c442522ba0a0120afc3cf1bcd4030e09e6c8c29c4cb332cd72b122a
  | 1, 1 => 0x1360011146391088020800894193f44555ffff53fc0ffc03ffc3da490ff5d49303fd756173fffc1f619222002024ccd328d4441493600555dffb53fc0f7803ffc3a5b6ff4fbbfefff3cfdfcff3b34b8f8ff03e48f1557fe3f3fc3f480900a000000155756171543c
  | 1, 2 => 0xda490ff5d49303fd756173fffcfe490aaa000003fff56171543cfffffffff5b7aeaa8a9e8eabc04b8f8fe03a48f1557fe3f3f43fe5befa8a2124aff3efdfed5038e5beff8f2bfcffb3aedfaf932b6c0bbaaa0000ad5685628d54004b8f8aa5e093a1557fe3f157fc
  | 1, 3 => 0xe09e6cccb9c6cb777df77b76be00000555dedb5155756173ffff2784355a3e485d568fe00ffc03e09e6c8c29c4cb332cd72b122af7feffdffffffeaa8a9e8eabc3e09e6cccb9c6cb332cd72b32aafffffffffffffffffffffffffffffffffffffffeaa8a9e8eabc3
  | 1, 4 => 0xefbffaaa2124aff7fffffd543c418e8fc03a48f1516fc3e3f03bffffffaf2bfcffffffffffd73f0000000000000155756171543c5a4900f0d403000c3020302cccfffffaaa2124affffffffd543ce09e6999671d9b332cd7299969c09e4cc4b9c6c3312cd72332aa
  | 1, 5 => 0x24000f0f009003c3c50143c330ffffffffffffffebcf9fcfebf3480900a000000155756171543cfedd4ffffdd743fffdf573fffeb7f6ff0f2bfcffffcfffcfd733ffffffaf2bfcffffffffffd73fdbffcff5fffff3fd7ffff3ffff038405503e4850000a8002a803
  | 1, 6 => 0xfffffffffffffeaa8a9e8eabc3b762bf5fdffbffffcf7bcffff33f63bf3f4ff9fecedb3adecf5720022c0c09c0cb030c130b0222fffffaaa2124affffffffd543c1f6193334639348882088489417f6bbbbb4639bccff32bfccd7dff6bbfffdffbffffff7bffffff
  | 1, 7 => 0x93f44555ffff53f80fdc03fbc31f619333463935ddf769f5dd7deb9feffcbfcefb777ff7fbfebf408e0cc03840c1112cc323302aec9ffeeeb9c6ee2288968e228224944f0f209403c3c58543c3302522bf0f0bf8fe828a1a8e8303fffffffff5b7affffffffffffc
  | 1, 8 => 0xe5beffcfbbfeffe3cf9fcfe3b301209000022835557769f5543d2522bf0f0bf8ffc3cf1bcfc333a5b6ff4fbbfeffe3cf9fcfe3b393d44555ffdf53fc0ff403ffc34b8f8fa02a48f1557fe3f3d43f93f44555ffff53fc0ffc03ffc3e09e6dddffdfdb332cd72bbbeb
  | 1, 9 => 0xdadd40f0f407003d70e5703cfc93f44555ffff53fc0ffc03ffc32522bf0f0bf8ffd7ff7bffd73fe09e6cccb1868b332cd72b32a8e09e6cccb9c6cb320cd60b3282e09e6cccb9c6cb332cd72b32aaea9f6ffcbdc6cb777df77bfebe2522bf0f0bf8ffc3cf1bcfc333
  | 1, 10 => 0xec9ffeeeb9c6ef77fdf7ff76bef3fe6dddffffdaaa0a9e0aabc3fedf6ffffdd7cbbbacd72bbbea4a397ff015240d55757d7ffc3cfe490aaa0a4853fff56171543fe5befeceb9e6eea28a9e8e22824b8f8ff03e48f1557fe3f3fc3fe09e6cccb9c6ca6659b65a6696
  | 1, 11 => 0xffffffffffffffffffffffffff93f44000212402a80a9c000000e09e6cccb9c6cb230c970b22a2f2de6dddfdd7cbff2df72bffeafedd4ffffdd743fffdf573fffea5b6ff0f2bfcffe3cf9fcfc3336f2bbfff1ff8fe828a1a8eab032522bf0f0bf8ffc28f1a8fc303
  | 1, 12 => 0x4b8f8ff03e48f1557fe3f3fc3f80944000210403300cd401100081b44545bbfe53b00edc03b383f3fe6dddffffdbbb2edf2bbbeb3f63bf3f4ff9fe8a8a1a8e8b4324022f0f09d0cbc3cd134bc332e5beffcfbbfefff28fde8ff383009660002944c8000896080002
  | 1, 13 => 0x2522bf0f0bf8fe96ba7abe970ffffffaaa2124affffffffd543cefbffaaa2124aff7fffffd543c6f2bbfff1ff8ffd7ff7bffff3fffffffffffffffffffffffffff9152cf00ca4ff1694f07c3c0f3e5beff8f2bfcfea28a9e8e830380944444b9c643200c94032282
  | 1, 14 => 0x93f44555ffff52a97a9d72abff4b8d0ff03e4851557fe173fc3fe0080ccc9082033324412332a81a4100304401004c5120504c542522bf0f0bf8ffc28f1a8fc303fffffffa3f6cfffffffffffc3f00000555dedb5000000002abc3b470700fc1b70ffff57d7d57fc
  | 1, 15 => 0xfffffaaa2124affffffffd543c2522ba5ad523afc3cf1bcd68f0a0966c4cb9c6cb330cd70b32a2fedf6ffffdd7cbebcd974bebf2e09c4cccb9c643332cd52332aab762bf5fdffbfffe8f7a8fffc33a432c3c4dc1cb0f1c331b0e666c0bbaaa0000ac03f003fc003c
  | 2, 0 => 0x4b8f8ff03e48f0000a8282a803fe490fffd49303fff56173fffcfffffffffffffffffffffffffff2de6dddfdd7cbbb2cd72bbbeafffffffa3f6cfeaa8a9e8ea8032522bf0a0b68ffc3cf1bcfc033e09e6cc83944cb332cd72b302ae5befa8a2124afb3aedfad1028
  | 2, 1 => 0xfffffaaa2124aeaa8a9e8c0000fffffffff5b7affffffffffffc3f63bf3f4ff9ffcfdf3bdfcf772522bf0f0bf8ffc28f1a8fc3034b0b8ff01e48f1557f63f3fc3fe09e6cccb9c6cb332cd72b32aa2522bf0f0bf8ffc3cf1bcfc3332522bf0a0b68fe828a1a8e8003
  | 2, 2 => 0xfedf6eeeb9c6cbfffdf77b76be93f44555ffff53f80fdc03fbc3dadd40f0f407002800840028c093d44555ffdf53fc0ff403ffc34a8f0ff03c40c1557de373fc3e809440002104022008940000006c0bbfffdedbfc03f003feabff9242b555d493affc05628fffc0
  | 2, 3 => 0xe09e688821048a220896080000dbcf8ff5fedbf3fd7fe3f3ffffa0966c4cb9c6cb320cd60b32821f619777defb74ccd328d6efd7fffd4fffffff53fffffd73fffffffd4fffffff53fffffd73ffff92400555d49302a8000002abc0f2de6dddfdd7caaa08960aabc2
  | 2, 4 => 0xfe4bbfffd493affff563fffffc6c090aaa00000003f00170003ce5befeceb9e6eff3efdfef72baffffffffffffffffffffffffffffffffffffffffffffffffffffe1289ccc92aa37332649a732a9a0966c4cb9c6cb230c970b22a26c0bbaaa0000ac17f063fc143c
  | 2, 5 => 0xffff6fffffffdbffffff7bffffdbffcff5fffff3fd7ffff3ffffdadd40f0f407003820c42038c813600111463911dc076801dd41fedf6faf29d4cbfffdf77bd73efffffffffffffffffffffffffffffffffffffffffe8ffe8fffc3b7f6fa0a2124afffcfffcd5430
  | 2, 6 => 0x92d44555f59703fc0df403ffc0e09e6ccdf9d7cb332cd72b33eaff699fffd4b327fff769f7fffc6c0bbaaa0000ac0280028c0000fffffffffffffffbefdfeffbfb80944555ffdf53300cd403bbc3e4080fcf909203f3e54163f3b8fffffaaa2124affffffffd543c
  | 2, 7 => 0xec9ffaaa2104af33fcd7fd103c2522bf0f0bf8ffd7ff7bffd73fe09e6dddffdfdb332cd72bbbebb7f6ff5ffffffffe8ffe8fffc34b8f8ff03e48f1557fe3f3fc3ffedf6ffffdd7cbfffdf77bfffe124000104401000c0020000c40ffffffffffffffffffffffffff
  | 2, 8 => 0xffff6fffffffdbffffff7bffff1b618331463930cc5328d0cd552522bf5fdffbffc3cf1bcfebf3fffffffffdf7effffffffffffe1b6190304629340c1228940c452522bf0f0bf8ffc3cf1bcfc333fffd4fffffff53fffffd73fffffedf6aaa21048bbbacd7291028
  | 2, 9 => 0xefbfffffbffefff7ffffffffbfe09e688ca1868b332cd72912a8b470705fd5b70eaa801c0c2bc0fedd4ffffdd743ba8cd403bbc2b470700fc1b70ffff57d7d57fc93f44555ffff53fd4ffd43fff3fffffffa3f6cfffffffffffc3ffffffffffffffffe8ffe8fffc3
  | 2, 10 => 0x93f44555ffff53fd7ffd73ffff6fafbfff3ff8ffd7fffbffff3f4b8f8ff03e48f1557fe3f3fc3fb762bf5fdffbffebcf1bcfebf32522bf0f0bf8ffc3cf1bcfc333e1be6dcdbbfedaa20a9e0aa38380944444b9c643300cd403328200944000294440000894000002
  | 2, 11 => 0xffffffffffffffebcf9fcfebf36c0bbaaa0000ac03f003fc003cb470700fc1b70eaa801c0c03c0ea9f6ffcbdc6ca2208960aaa826f8fbffa3e48fd57ffe3fffc3f480b8aa00000a0017003f0003c4b8d0ff03e4851557fe173fc3f6c0bbaaa0000ac03a003ac0028
  | 2, 12 => 0x82944554bdc643740df403fe82c09c40c0b00600200084002080b572ff0fcbffffebcf1fcfc3f32420300f01b00e8280180c0300ff6bbaaa0120afffff7bfd543cffffffffffffffbbaedfafbbeb4b8f8ff03e48f1557fe3f3fc3ffffffaaa2124affffffffd543c
  | 2, 13 => 0x2522bf0f0bf8ff838e1b8f832393f44555ffff53fc0ffc03ffc3fe490fffd49303fff56173fffc00000555dedb5155756173ffffe1be6dcdbbfedbf32fdf2bf3abec9ffeeeb9c6ef33acd7af32aae19eefccbbcefb736fd7ebf2bbfffffffffffffeaa8a9e8eabc3
  | 2, 14 => 0xffcf8ffffedbf2aa8a8282abc393f44555ffff53fc0ffc03ffc3fffffaaa2124affffffffd543cff690fffd6bb13fff76973fffdec9ffeeeb9c6ee23f897fe22bee5beff8f2bfcffe3cf9fcfc33380944444b9c643312cd52332aa00000000000001540560015400
  | 2, 15 => 0xfedf6eeeb9c6caaa88960a2282e49e6fcfb9d6cbf3edd76bf3bafffffffffffffeabfa9ffeabffe19eef882b4cfb736fd7ebd03b00000000000001554561415430ec9ffaaa2104af33fcd7fd103cc09c40c0b006003020c42030881f619777defb7488820886abc3
  | 3, 0 => 0x14601003403104888008040140e09e6cccb9c6cb777df77b76be6c0bbaaa0000ac47f123fc443cf4de6ccff9d7cbbbacd72b33ea2522bf0f0bf8ffc3cf1bcfc333a094644cb9c64b320cd40b32824b8f8ff03e48f1557fe3f3fc3f6d2bbaaa0120afc3ff1bfd403c
  | 3, 1 => 0xe09e6dddffdfdb777df77bffff4b8f8ff03e48f1557fe3f3fc3f0000000000000155756171543cfffffaaa2124affffffffd543ce5beffcfbbfefff3efdfeff3bba4944f4fb9d643f3cdd543f3b2e5bc4fcfbbfe53f3efdd63f3bbe09e6cccb9c6cb777df77b76be
  | 3, 2 => 0x2522bf0f0bf8ffc3cf1bcfc333dadd40f0f407003c30e4303cccf3fe6dddffffdbff2fff2bffebffffffffffffffea8f9e8febc3b6d66f5ffdd7cbffcdf74bfff2f2de6dddf5978bff2df72bffe8fedf6ffff5978bfffdf77bfffc01b6f0002b6cfc000a9e8c0003
  | 3, 3 => 0x1f619332062834ccd328d4cc15ffffffffffffffba8ede8fbbc3e09e688821048b777df779543cfedf6ffffdd7cbfffdf77bfffeb470700fc1b70eaa801c0c03c0dbffcff5fffff3fd7ffff3ffff7f6bbaaa0020accff32bfc443c00000000000001112441211028
  | 3, 4 => 0x2522bf0f0bf8ffd7ff7bffd73f0000000000000001700170003cfedd4ffff49703fff5e573fffcdadd40f0f407003c30e4303cccfedf6ffffdd7cbfffdf77bfffe93600555d6bb13fc076803ffc1e5beffcfbbfefff3efdfeff3bbfedf6fffffdfdbfffdf77bffff
  | 3, 5 => 0xec9ffeeeb9c6ef33fcd7ff32be1f619333463934ccd328d4cd55fedf6ffffdd7cbfffdf77bfffe93f44555ffff53a80e9c03abc3ffdfefffffdffbfffff7fbffff00000555dedb5000000002abc3f7feffdfffffffffefffeffffbea9f6ffcbdc6cb777df77bfebe
  | 3, 6 => 0x489d40a020040000308430000c93f44555ffff53fd7ffd73ffff3762bf1f4ff9ffcfcf3bcfcf73ffffffefbbfefffffffffff7bfffcf8ffffedbf3ffffe3f3ffffe19eefccbbcefb634f97cbe2b31e4192324401240cd020d40c541f619333463934cc832884cd41
  | 3, 7 => 0xb460300fc1b30eaa80180c03c08196cf44bbcef3714fd7c3f2b301209000022834445328d4441590504000c007002800040000c0ca9d4ff4bdc643757df573febe2522bf0f0bf8ffc3cf1bcfc3332522bf0f0bf8ffd7ff7bffd73f136005154ff953cc0f3803cf43
  | 3, 8 => 0x13600555defb50cc032802efc300000555dedb5000000002abc3e5beffcfb1b6aff3efdfeff3b8ea9f6ff835048b777df77bfc3ce5beffcfbbfefff7fffffff7bf000000000000000000000000004b090ff01e4851557f6173fc3f6fafbfaf2bf8ffd7fffbffd73f
  | 3, 9 => 0x2522bf0f0bf8ffd7cf7bcfd7336c0bbaaa0000ac03f003fc003ce09e6cccb9c6cb337cd77b32befedf6ffffdd7cbfffdf77bfffe0000000000000155756171543ce5beffcfbbfefff3efdfeff3bbfffffffffffffeaaba9ebeabcf13600000002000cc0328004400
  | 3, 10 => 0x445120504414fffffffffffffeaa8a9e8eabc31f619222002024888208840000edbfffefbbfefff3ffdffff3bffe490fffdedb53fff56173ffff00000555d4930000000002abc0e09e688821048b777df779543ce5beffcfbbfefff3efdfeff3bb
  | 3, 11 => 0x93f44555ffff53fc5ffc53ffd793f44555ffff53fc0ffc03ffc3e5beffcfbbfefff3efdfeff3bb009440002004000000840000004b0b8fa00a48f1557f63f3d43fe09e6cccb9c6cb772df72b76aae49e6f8f21948bf3edd76bd3382522bf0f0bf8ffc3cf1bcfc333
  | 3, 12 => 0xfffffffffffffeaa8a9e8eabc380944545b9d643f00dd403f382e5beffcfbbfefff3efdfeff3bb0d21922202283400d208d40015b7f6ff5fffffffebcf9fcfebf3012005050bf852800a1802830393f44555ffff53fc0ffc03ffc30000000000000155756171543c
  | 3, 13 => 0x81b44000212403f00fdc0150006fafbfff3ff8ffd7fffbffff3fe5beffcfbbfefff3efdfeff3bbe09e6cdcfdc7cb332cd72b3aeafedd4aaa210403fffdf571543c6c0bbfffdedbfc03f003feabff93f44555ffff53fd7ffd73ffffe09e6cccb9c6cb736dd76b72ba
  | 3, 14 => 0xfc7bfaafc1b7aeabf01ffc03fceb9feffcbfcefb777ff7fbfebfe5beffcfbbfefff3efdfeff3bb0000000000000014306030140ce1be688821248bf32fdf2950284b8f8fa02a48f1557fe3f3d43f6fafbfff3ff8fe828a9a8eab03e09e6cccb9c6cb777df77b76be
  | 3, 15 => 0xfedf6ffffdd7cbfffdf77bfffefedf6ffffdd7cbfffdf77bfffefffffffffffffffe8ffe8fffc32522ba0a0120ae828a1a8c000093f44555ffff53fd2ffd23ffebffcd0ffffedb53ffffe173ffff80944444b9c643740df4037682fedf6ffa3d44cbfffdf77bfc3e
  | 4, 0 => 0xe49efeceb9c6ef33ecd7ef32baffffffefbbfefffffffffff7bf4b8f8ff0fe4bf1557fe3f3fcffffffffaf2bfcfeaa8a9e8e8303b7f6ff0f2bfcffffcfffcfd7334b8f8ff03e48f1557fe3f3fc3ffedf6aaa21048aaa88960800001f619333463934c8c308c4c951
  | 4, 1 => 0x93f44555ffff52a80a9c02abc3e09e6cccb9c6ca2328972a22aa4b8f8ff03e48f1557fe3f3fc3fffffffffffffffffffffffffffffffffaa2b6cffffffffffd43f92d44000210403fc0df40154002522bf0f0bf8ffc3ff1bffc33ffadf6cfcfdc7cb3f3cf73b3eee
  | 4, 2 => 0x1a410030440100080000000840ff6bbfffdffbfeaa8a1a8eabc380944444b9c643300cd4033282ffffffffffffffffffffffffffffffffffffffffffffffffffffe09e6cccb9c6cb332cd72b32aae09e6dcdbbdedb332cd72bb3ab00000000000000000000000000
  | 4, 3 => 0x80944444b9c643300cd4033282b472f00fc1b7aeaa801e8c03c00030700001240c00001c0c0000009660002944c8000896080002fedf6eeeb9c6cbfffdf77b76bee09efcccb9c6ef332cd7af32aab470400fc1b702aa801c0003c0fffffffa3f6cfffffffffffc3f
  | 4, 4 => 0xfe490fffd49303fff56173fffcdadd40f0f407003c30e4303ccc00966000210488000896080000fffd4fffffff52aa8a9c02abc3ffffffffffffffffffffffffff1f619333443124ccd328d4cd5493f44555ffff53b80edc03bbc36c0bbaaa0000ac03f003fc003c
  | 4, 5 => 0xdadd40f0f407003c00e4003cc093f44555ffff53fc0ffc03ffc34b8f8ff03e48f1557fe3f3fc3ffedd4ffff59703fffdf573fffc01b6c0002b6cf0000a9e8000031a4101314619100c1020108d45ffffffaf2bfcffffffffffd73ffffffffffffffeaa8a9e8eabc3
  | 4, 6 => 0x12090000a687400020884000301b6f0002b6cfc000a9e8c00034b8f8ff03e48f1557fe3f3fc3f93f44555ffff53fc3ffc33ffcf93f44555ffff53fc0ffc03ffc393f44555ffff53fd7ffd73ffff0120000002281000020800000181b44444b9e643f00fdc037282
  | 4, 7 => 0x6d2bbfaf0bf8ffc3ff1bffc33f2402ba0a0000ac03c003cc0030fedffffffdd7effffdf7fffffee09e688821048b332cd7291028ec9fffffffdfff33fcd7ffbbfffe490fffd49303fff56173fffc0000000000000155756171543c92d44444b9c643fc0df4037682
  | 4, 8 => 0xfffffffff5b7affffffffffffc00000555dedb5000000002abc393f44555ffff53fc0ffc03ffc392d44555fdd743fc0df403ffc2e49e6fcfb9d6caa288960aa382fffffffffffffeaa8a9e8eabc3f4fe7ccff9f7cfbbacdf2f33eaa010600c81860a220014080280
  | 4, 9 => 0x93f44555ffff53b80edc03bbc3fe490fffd49303fff56173fffcfffffeeeb9e6eeaa8a9e8e2282e49e7cceb9c6cf33acd72f32aa93f44555ffff53e80f9c03ebc34b8fbff03e48fd557fe3fffc3fec9f6eeeb9c6cb33fcd77b32beb470700f01b40eaa801c0c0300
  | 4, 10 => 0xe1be6dcdbbfedbb32edf2bb3ab4b8f8ff03e48f1557fe3f3fc3fff6bbfffdffbffffff7bffffffb470700fc1b70eaa801c0c03c0e5beffcfbbfefff3efdfeff3bb4b8f8ff5fedbf1557fe3f3ffffff699fffd6bb37fff769f7fffd4a090ff01e485155756173fc3f
  | 4, 11 => 0xfedf6ffffdd7cbfe8df60bffc2dbfd4ff5ffff53fd7ffd73ffffb470700fc1b70eaa801c0c03c0fe490fffd49303fff56173fffc01209000022834000208840001ffffffffffffffffffffffffff00000005c093000000000003c0fffffaaa2124affe8ffe8d5400
  | 4, 12 => 0x81b44545bbfe53e00f9c03e383fffffffffffffeaa8a9e8eabc30122b0000228bc00020a8c00012522bf0f0bf8ffd3ef5befd33bfedf6ffffdd7cbfffdf77bfffee49e6a8a21048bf3edd769503893f44555ffff53b80edc03bbc300000000000001414501414030
  | 4, 13 => 0xdbffcff5fffff2a80a9e82abc3ffffffffffffffffffffffffff93f44555ffff52a80a9c02abc31a4100304401001c3060301c4cb470700fc1b70eaa801c0c03c00000044498c240000000022282dadd40f0f407003c30e4303cccefbfffffbffefff7ffffffffbf
  | 4, 14 => 0xe4be7ccfb9f6cfb3acdf2f33aaff699fffd6bb36aa820886abc1c1becfc5bbfef3f16fdfe3f3bb00000555dedb5000000002abc3fedf6ffff5978bbbacd72bbbe8e09e6dddfdd7cb332cd72bbbea480900a000000000300030000c93f44555ffff53fc0ffc03ffc3
  | 4, 15 => 0xfedd4eeeb9c643fffdf57376befffffaaa2124affffffffd543ce89feeecb9c6eb337cd7fb32be2522bf0fcbfbffc3cf1bcfc3f3fe797fffd5b70ffff57d7ffffcb440000fc09302aa80000003c025b6ff0f2bfcffc3cf9fcfc333fffffaaa2124affffffffd543c
  | 5, 0 => 0xe09e6ddcbfcedb332cd72bbaab0002b0000000ac0000028c000000000555dedb5000000002abc301b6f0002b6cfc000a9e8c00033f63ba2a0120afcfdf3bdd44344bbffff03f6cfd557ffffffc3ffe493fffd4930ffff5617ffffcfffffeeeb9e6efffffffff76be
  | 5, 1 => 0xe5beffcfbbfefff3efdfeff3bb000001114619100000000089412522bf0f0bf8ffc7df3bdfc737e1befcccbbeeff332edfaf32ab93f44555ffff53e80f9c03ebc317609313463934ccc328c4cd511f619333463934ccd328d4cd5581944544bbce53700fd403f283
  | 5, 2 => 0xfffffffffffffffbefdfeffbfb93f44555ffff53fc0ffc03ffc3e5befa8a2124afe3cf9fcd403093f44555ffff53fc0ffc03ffc390d44000e007002800840000c02522bf0f0bf8ffc3cf1bcfc333b7f6ff5fffffffebcf9fcfebf3fedf6ffffdd7cbfffdf77bfffe
  | 5, 3 => 0x6d2bbaaa0228bc03f20bfc003de5befeceb9e6efe3cf9fcf62b2e5beffdffffffff3efdfeffbfbe19eefccbbcefa220a968aa2832522bf0f0bf8fe83ca1bce8333fedf6ffffdd7cbfffdf77bfffefedf6ffffdd7cbfffdf77bfffefffffaaa2124affffffffd543c
  | 5, 4 => 0xfffffffa3f6cfffffffffffc3f93f44555ffff53fc0ffc03ffc380944555ffdf53300cd403bbc3e5beffcfbbfefff3efdfeff3bbfedf6aaa21048bfffdf779543cfffffaaa2124affffffffd543cf2de6dddfdd7cbfe0df60bffc2e09e6dddffdfda2208960aabc3
  | 5, 5 => 0xc09c40802004003020c4201008e09e6dddffdfda2208960aabc3e09e6dddffdfdb332cd72bbbebe09e6cccb9c6cb373cf73b36aee19eea882104ab736fd7e950382400300a00000c0280000c0000f3fe6dddffffdbff2fff2bffebffdfefffffdffbfffff7fbffff
  | 5, 6 => 0x80944040b006003000c4003080e09e688821048b332cd72910282522bf5fdffbffc3cf1bcfebf3000005050ad850000000028303fffffaaa2124affffffffd543ce09e6cccbbcedb332cd72b32abfffffaaa2124affffffffd543c01209111463934000208848941
  | 5, 7 => 0x4b8f8ff03e48f1557fe3f3fc3f1e6110334431048c9028140d4493f44555ffff53fc0ffc03ffc31f619333463934ccd328d4cd551a4100200000000c1020100404fffffaafe1b7affffffffd57fcb470700a01240eaa801c0c000015609003423934888208840141
  | 5, 8 => 0xa5b6fe4eb9e6eff3cfdfcf72b2e1be6dcdbbfedbe20f9e0be383fffffaaa2124affffffffd543c4b8f8ff03e48f1557fe3f3fc3fff4b8fffdedbf3ffff63f3ffffb7f4755fffff5ffe8ffc0fffc390704005c1b702a8001c0003c0fffffffffffffeaa8a9e8eabc3
  | 5, 9 => 0xfffffffffffffeaa8a9e8eabc301209000022834000208840001fffffffffffffeaa8a9e8eabc31f619323023834ccd328d4c5156c0bbaaa0000ac03f003fc003c7e4bbaba4401ac0ff023fc0c7cea9f6aa821048b777df779543ce89f6cecb9c6cb333cd73b32ae
  | 5, 10 => 0xfffffffffffffffe8ffe8fffc30000000000000000000000000093f44555ffff53fc0ffc03ffc33f63bf2f0bf8ffcfdf3bdfc7376c0bbaaa0000ac03c003cc00305a4900b04401000c3020300c4cfffffffffffffffe8ffe8fffc3f2de688821048bff2df7295428
  | 5, 11 => 0xb470755fdfff5eaa801c0eabc34b8f8ff03e48f1557fe3f3fc3fe09e6cccb9c6cb332cd72b32aa4b8f8ff03e48f1557fe3f3fc3ffedf6ffffdd7cbfffdf77bfffedadd40f0f407003c30e4303ccc93f44555ffff53fc0ffc03ffc393f44555ffff53e80f9c03ebc3
  | 5, 12 => 0x1a410070d403000c1020102cc4b4f4700fe1b70eaa809c0c03c0e5beffcfbbfefff3cfdfcff3b300000050d403000000000028c093f44555ffff53fc0ffc03ffc34b8f8ff5fedbf1557fe3f3ffff000005501e485000000002a803480900a000000000300030000c
  | 5, 13 => 0xe09e6cccb9c6cb332cd72b32aafffffffffdf7effffffffffffe93f44555ffff53fc0ffc03ffc392d44555fdd743b80cd403bbc200000000000000000000000000e09e6cccb9c6ca2208960a2282b470700fc1b70eaa801c0c03c04b8f8ff03e48f1557fe3f3fc3f
  | 5, 14 => 0xfffffffffffffeaa8a9e8eabc3e09e688821048b332cd72910283f63bf3f4ff9ffcbcf1bcfcb730000000000000155756171543c01b6f0002b6cfc000a9e8c00036c0bbaaa0000ac03f003fc003ce09e6cccb9c6ca2208960a228200000000000000000000000000
  | 5, 15 => 0x4b8f8ff03e48f1557fe3f3fc3fe5beffcf3bfcfff3efdfeff33b93f44555ffff53fc0ffc03ffc3e09e6cccb9c6ca2208960a2282fffffaaa2124affffffffd543c6c0bbaaa0000ac03f003fc003c1a410575dedb500c102012afc780944444b9c643300cd4033282
  | 6, 0 => 0x93f44555ffff53fc0ffc03ffc300000555dedb5000000002abc3e49e6fcfb9d6cbe3cd974be3b2600a28880000880320032800282522bf0f0bf8fe828a1a8e830301209555defb7400020886abc30c01922200002400d000d40014ff699aaa002027fff769f5543c
  | 6, 1 => 0x1209000002024000208840000f7feffdfffffffffefffeffffb1f610333463910ccd32850cd55e09e6cccb9c6cb332cd72b32aae09e688821048b332cd7291028fffffffffffffeaa8a9e8eabc3b470700fc1b70eaa801c0c03c0dadd40f03404003c30e4303c0c
  | 6, 2 => 0x6c0bbaaa0000ac03f003fc003c1f619222002025ddf769f5543cffffffffffffffbbaedfafbbebfffffaaa2124affffffffd543c000000000a48500000000000031f619333463934ccd328d4cd554b8f8ff03e48f1557fe3f3fc3ffedf4ffffdd7c3fffdf773fffe
  | 6, 3 => 0xffffffffffffffffffffffffff01b6f0002124ac000a9e8c000027a6bf5f3ff8ffd7cffbcfff334b8f8ff03e48f1540fe283fc03ffffffffffffffbbaedfafbbeb4b8f8ee03840e1557fe3f3743eeb9feeecb9c6eb777ff7fb76be4b9fcff03e4cf1557fe7f3fc3f
  | 6, 4 => 0xffffffaf2bfcffebcf9fcfc333e39e6ddcbfcedb772ff72bfeab6b8faffc3fc8fb577ff3fbfe3feb9feff83f4cfb777ff7fbfc3ff3fe6dddffffdbff2fff2bffebffffffffffffffffffffffffffffffffffffffffebcf9fcfebf3e52abfcf9bfafff3ef5beff3bb
  | 6, 5 => 0x6f8f8fff3ed8f3d7ffe3f3ff3f05209303023834c0c308c4c111fffffffff5b7affffffffffffcff6bbfaf0bf8ffffff7bffd73fff6bbfffdffbffebcf1bcfebf3ffffffffffffffebcf9fcfebf3fffffffff5b7affffffffffffcdadd40a02004003c30e430140c
  | 6, 6 => 0xffffffffffffffffffffffffffda4900f0d403003c3060303ccc03840000200001540fe0015400dbffcff5fffff3fc0ffe83ffc303868f503e48f1554fe3c3fc33fffd4ffff5b703fffffd73fffc4b8f8ff03e48f1414f83c3e833dbffcff03f6cf3fd7ffff3fc3f
  | 6, 7 => 0xffffffffffffffffffffffffff018680002a48f0000a8280000393f6cf55fffff3fd4fffc3fff3dbcf8ff5fedbf3fd7fe3f3ffffffffffffffffffffffffffffff4b8f8ff03e48f1112ec3a3b82bfffffffffffffffffffffffffffffffeeeb9e6efffffffff76be
  | 6, 8 => 0xffefbffffffbfffffffbffffff01b440002b6c50000a9c000003fffffeeeb9e6efffffffff76beffcf8ffff493a3ffffe3f3fffcb3f66d5dffffdbff0fff0bffe3fffffffffffffffffffffffffffffd4fffffff53fe8ffc03ffc3ffffffffffffffffffffffffff
  | 6, 9 => 0xfffffffebfeefffffffffffebfffffffffffffffffafffafffeb93f44444b9e643fc0ffc037682ffffffffffffffebcf9fcfebf3dbffcaa02124a3fd7ffff1543c4b8f8ff03400a1557fe3f3fc3ceb9feaa82104ab777ff7f9543cf3fe6cccb9e6cbff2fff2b76aa
  | 6, 10 => 0xffffffffffffffffffffffffffeb8f8ffcbecaf3777fe3f3febf0122b0000b68fc000a1a8c0003fffffeae29e4efffffffff563effffffffffffffffffffffffff4baf8ff53ff8f3d57ffbf3ff3ffffffffffffffffffffffffffffffffaaa2124afebcf9fcd4030
  | 6, 11 => 0xffffffffffffffffcfffcffff30b018330060830445320d0cc15fffffffffffffffffffffffffff3fe6dddffffdbfe0ffe0bffc3eb9feffcbfcefa220a968aaa83ffcf8aaa2000a3ffffe3f1543cffffffaf2bfcffffffffffd73fffffffffffffffffffffffffff
  | 6, 12 => 0x92d44050f407003c00e4003cc0ffffcffffffff3fffffff3ffffb7f44f5fffff53ffcffd43fff383944554bfce53740ff403fe836fafbfff3ff8ffc3cf9bcfeb3301b6f0002b6cfc000a9e8c0003fffffffa3524affffffffffc3c93f445052bfc53fc0ffc03d703
  | 6, 13 => 0xfffd4fffffff53fffffd73ffff4a8d00f03400001430e0303c0cfe4b2fffddd3cbfffd737bfffe93f445503f6c53fc0ffc03fc03ffffffffffffffab8e9f8fabe3ff6bbfffd5b3afffff7bfffffcfecf0ffffcd3c3fffde373fffeeb9feffcbfcefb332ed7abbaab
  | 6, 14 => 0xfffd4aaa212403fffffd71543cffffffffffffffffffffffffff438e0dd03e48d1552fe323fc2b65aebfcf3bf8ffd3efdbeff33bff690fffdffb53ffff7973ffff4b8f8aa02000a0000a82800000eb9feffcbfcefb777ff7fbfebfffffffffffffffffffffffffff
  | 6, 15 => 0xfffffaaa2124afbbaedfad1028f3fc4dddffff53ff2ffd23ffebffffffaf21b4afffffffffd73cffffffff3ffcffffffffffff3f6fafbffa3f68ffd7fffbfffc3fcb9fcff4bfcef3757ff7f3febffffffeeeb9e6efbbaedfaf32aaffffffffffffffffffffffffff
  | 7, 0 => 0xd3fe4dd5ffffd3fd2fff23ffebfbffeffdfffffbff7ffffbfffffffffeea3964efffffffff743effcf8ffffedbf3ffffe3f3ffffffcf8ffa3e48f3ffffe3f3fc3f03a405553ff853d40ff803ff0393f44555f5b703fc0ffc03ffc0ffffffffffffffbbaedfafbbeb
  | 7, 1 => 0xfffffffffffffffffffffffffffffffeeeb1a6afffffffff76bcffffffffffffffbbaedfafbbebffffffffffffffffffffffffffffffffffffffffffffffffffff1e410333441100ccd12050cd54f3fe688821248bff2fff295428
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 104 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 104 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 911 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 911 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 911 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 911 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 13 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 35
  | 7 => 486
  | 8 => 272
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xf8b61f36f6a9e9c9f3edad27eeed92bbdea8297cdb595549dad2a9ded9ebdf16d5ec46e8d092ffeec135cbeab949fb49b3d7dc5caf0d3f48a4a0f46d9bcdf66199bff2b88cd3840a862de14b83e51be5817f80a1706a17e66ab66a1a6418abf6518f33ea4edc66f23b3b3a7e349bccf526bc730a1ad179b50f3adb9d0de5fb0709cb87f10302d9d0017201ca
  | 7, 0 => 0x2116864820e5525020cdd001202c095d1f88a60e1f4709081f46cf6b1ec9a6f71dd37b561d5ce7251d54a8761c9b82401bd03fd319f6988818780cfb1838238b1815c0da172286eb16d9da461677a176165ad6cc1634d81614cb53df14a7a4591467593813f08b1b13a9910b130cb9c81297dbf81268610c12344f2212210860120d0f3e11ed677b11cd5265101631ce1002ae950fd0eae90f682ec40f3ad1d20ce5b7c40c7697f70b20270b0b0790860ac65b250a8dbed60a27a3d7091783d607c4f17b06e2624606b831c8067b2e420644aa03060a6a3f0508f76c04f27c6e04bc78390469870f039d8bc803864bf00285c8da012c01f600ddacaa002bd691
  | 7, 1 => 0x3d459d153c5a87423c1d7d8b3b54e5a039b5888339a231d3398eef703926d0fb37cda43737230fee36fff84636e9b4de349c32e3343e2e1c3431acea341521d8330fd5ca32f7a626327e91ab32607e9c3202a67730fdb59830f8a76830cc821c2ff1a14d2fab20bf2e8bd2fe2e51cea52dc2dfc42db8c1c32d3c4e342d2626e52d1f897c2c6796e52bb7946e2ba14e5f2ae907422a52b62929a144a82879f2b52855876328370b7227b71d742795f4ba27531fb926cf67d326256a522616ccf425b09a142595279024e08d72249f76b324366fa923d66c0123bd7fd623b2bb5a23a126b023981680231f235d231151c2228d49a2221f48e1220049b521811b9d
  | 7, 2 => 0x58e63e39588dd5fc585f81d55829c5eb57b36da456c60c8356b5173b566fec935560122954bd3d465490727553f4d42853877f18536a91e2532dee8452ffcd5b52d7e4e851b27c0b511a28bf50d3f889508cb8124ff74e764fee32ef4f794c924f29e0d14f10b6a24e04f6154ddd2f934c76b6584c1affd44bf172314be2eb4c4bd606374bb054c54b7ab18f4a4638e349dd75b7494aa0a1487a7262485aadf0483e998a4756016c46a7880d4636f621449cab7f447f081143c02be142988a0f4238d4a842281bed421dfd1941c9edef411cef86407030ae406ff8b63fa462ac3f341a963f22e9563ed82e5f3e29e5f33e2400eb3e06d4c33d7fd1de3d79f0be
  | 7, 3 => 0x7b3c6fc47b2df68d7b256e8a7a7d51517a4dbe1a7a36134c79f6d08478e72dcc787d4dbb7827639378273e62749cf5a0744b2fc6740f8717739dd0d772ba791d728c1df77261ed7972562a0c722f1a6071b9222870c409cc709007b36fea429c6e0b1dfc6da735336d9071996d0f56f16b7f01cc6a77f3216a7398016a5d6d8d69745b966889e07367fe6ecb6770f19467506bad6710277566dbb401668d86cd663e1bf465cee4de64b2fce3640b0b2163e67dd563e0daa3638ebfe462ccf2c461f528b4617e618d60fd27c85fc444005f58cc9f5ee1b02f5ec9c80b5e7a48b85e542e935d2738d75c5f392f5c19f3645aa9b1995a9e3d9259b50b9859a76ea1
  | 7, 4 => 0xa49e2640a46037bda28f9fb3a20951b7a11191f4a0fd57dfa0ef8ea5a0b572eaa00a0aa49f3571869ee8402f9ec525f09ddb5bdd9db7aeba9d693aad9d5503c29d4acfdf9a3a2cdd9937aee3973c9ebe973c8cc797332a14970dbc3797033c9d96d95f6595ec4d4595c5ea9c95b92b569574a01094f64d12937bc7e4923e8a8f9085ce4d9066cae39004c8ca8faa386b8f0439188eac1c1c8e51afca8da82eed8d6196138c9120fe8c5bedf68b41cc588a6c67b389aaf21e89a81592890870db88bb8eed85d32e13846045eb84408b8683f258eb82f8317e82bdd06b81ab1ba08146080f800163fe7f16c98d7ef40c837e1a41d17d6d98b07bad60697b694c66
  | 7, 5 => 0xc887f139c8024131c7e3b267c76e04fac6adc326c4a68e92c439c78cc438d050c412c2bac3f6374ac31e5a8dc2938dd3c244f79fc219a844c1816788c11c134cc0c41093c03691f8bf9eb5febe31eb63be28080dbd3559e1bd343ab3bd0f724abc6a13d8bbacd4a2ba28122bb99d2edcb7a087e6b7599c14b73af671b678c9cab5c738d6b5c72fceb3a760c3b398956eb28eac9cb288bb04b1bad7c1b14d27d4b1209a82affadb47af18598aae42d19aadb31973ac93430fac013418ab92c3c0ab658904aa66fef0aa2adcf2a9873909a8d2680fa8a488f4a890d603a84c7657a7d3d57ba7a34756a7732e94a76d6ab2a728727da668c145a5d11986a53e5d47
  | 7, 6 => 0xe804970ae7ce666ee702a89ee6d02b6de668c321e619fd63e5fdd998e59e1bbbe575d4bfe4ae07dde453c108e3d1af63e2989782e270f368e17f25fde11b01c6e0943642dfcc4edcdf9f142bdf7e4a35df752a01df358e02df005d97debbf3e3debad3e1ddac1979dc3ecb7bdc2f9540dc1e7956db89aee9db640746db57d808db4e918ddb126aabdaeafa2fd962ace9d8bcdf0bd83d9c09d71e4fb4d70629ebd7004d53d63069a2d53a5323d4f9c91cd3e96be5d3a96ad8d39c51fed3014440d1d9204fd09a36e9cffe75a4cfd87c68ceb9b6ddce183ed9cdb5eb8acd221a8cccf611f9cc76e58bcbc0b069ca8e7499ca6dabcfca0578e5c9c41893c8894caf
  | 7, 7 => 0xffa51c9effa0ef7eff8e117aff17005dfef5b678fe2600bafd9c6aa0fd5d2f32fcef2995fb762a92fb48ea22f9dc8960f9db25caf926833ff88b93dff8181159f72cb833f5fe56ccf5aa601df4d3bca8f323f456f29d48ebf0ffa549f0efa983efc8a02fef5c2ec5ef005496eda1b045ec3446d8ebf8ab0bebcdba36ebc13645eb5b6847eb51c987eab87239ea43a18aea27aeb4e888e5d8
  | 8, 0 => 0x3f2081f13ef803273d4653de3cecc7523b7a38d33a909cad378e462f375cae673674907335758c3a353ad8eb343d60ba31e4c1ee31cd2cc22eada9342dbc729b2b6edaf12a9d954d299e18fb298a64c928c93b4a281f543524ebbc0223ba19b02337f35b227957f71aea0a4d19cec221191da0511795e897166637bb165c071915d593211583786213d5d67113753dcd134c04e312859ef011f56dd811984aaf113370610fccaf800f3fa5900f1efb710ebc67fb0e0eabe20dd52f760c0d30c80a944c7d0a7c280e0a318f15089092cb0833f081074f616d060e4837053879fc04d926380455b2390373a72902aad2c502364b0c01dbcf0800e490f200e34df1
  | 8, 1 => 0x7a73dcc578684b4e77e7dc9d769239d8762e800a7583527674c2d76b74b531aa748f851c73f5bfea73ce2ab6737eae2a712eded371246430701cc08b6ffad12e6fdfd4706fdeeb236dbc6b376c7230226be756ea6be59fe46ba28d866a43e06668cac957687be4eb6673a3f364fe0ced62c0d36d61ea5a3f60e2837260b4fdac5d9313835b03cc9f5a9e160e586cdc5d5843cc1457071c3856cab36255eec6f455ca6f1f53af9a6d53a138d5536d36bc53064a7251e8ca485146eedb50a5f51e4d654bd94ceeee9e4b68370a4999d4f8493fdda94732c7a146710d204518904744bce07c426ce24241bedf3841579f7d4127055141063c8740c7e7073f3c6838
  | 8, 2 => 0xbeaa9bedbd803bb0bbec2fc5bb57e24fba84f501b8d96746b8c5c946b87c35b6b54ee1f2b5416367b2f317fab1c03c6db074c118aec60e88ad8c860fad2b887fab2c30bbaa8f5ebaaa179779a9167427a570bcdca445f1fca3bc95ada390573ea31aba409f1e214a9ea809f79e87d3649db428559d88b8ae9c5f7a039c2db8489b53d3019a2e810c96d0746a95cf9faa95a5e40293ed392e92e93b1e9222e7708f50254b8ed83cbc8ebfc4d98e6174548dbb17a38cf5db518cbc55858c564a1f8bfe1f158a80765f8a5c0031878bfb7786ca8c498552cf17847d64f584515c6283f51b858162dfe37df89e587d7af2fe7ba151157b9511f57b71e4607b42f736
  | 8, 3 => 0xf3481209f2d294c6f27bd459f11ca230f110d2ecf0cb414af09436cef08bbb4af023cf4bee40ed3bed407379eb937f53ea6b2033ea52f08fe9b0e5b2e87f2d23e682d354e2a438f4e1f7d916e04b7191def13f23dec9a6b6dd4e61d9d9ce1a0cd98aad38d8a178c2d85ec19bd714b7dfd3803890d33ae6d7d2ffd68cd2e7ae7fd2cc32a8d20732cdd170931fd12c9509d0a58c92d037d80ccfa4eee7cf539ec1cd087d4bcbf8a2e1cb56f0a8cad798a1ca247a61c8d4d1d4c7b2b977c749d4ecc6961c3bc57106b6c319c056c30c1d85c2f82f95c28895cfc2838668c25b793ec23db30dc1905420c13ca045c11ea7c2c0b1d38bc0847af0bf932072bf203be4
  | 8, 4 => 0xff4ee851fbb07c3ffb7dff07faea3f8cfad91c3efa8ae9a3fa551912f9cf5244f98822def83aaf27f6288c93f60d202bf4ea3e47f4d53b27f4062968f3b5d1ab
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x9410094100941009410094100941009410094100941009410094100941009410094100941009410094100941009410094100941009410094100941009410094100941009410094100941009410094100
  | 6, 1 => 0x941000000194100
  | 7, 0 => 0x200000000010000200001000010000200001000020000000001000020000000001000010000100001000000000094100000010000100000000010000100001000000000200000000020000100001
  | 7, 1 => 0x200001000010000100000000029410000002000010000100000000000000200002000010000100002000000000000001000020000100001000000000294100000000000100002000010000100001
  | 7, 2 => 0x1000010000000002000010000100002000010000100000000010000100001000010000000000000000000000001941000000000001000000000000001000020000200001000010000100001
  | 7, 3 => 0x1000000000100001000020000200001000000000100001000010000200001000000000000001000010000100000000010000000002000000000100001000010000100000000010000000001
  | 7, 4 => 0x200002000000000100002000020000000002000029410000002941000000100001000009410000001000010000100001000009410000002000000000100001000020000100000000000000100001
  | 7, 5 => 0x1000020000200002000000000200000000009410000002000010000000002000020000200000000000000000000000000000100001000000000000000000020000100001000000000000000
  | 7, 6 => 0x1000010000000002941000000000001000010000100001000000000000001000010000100001000010000100001000010000200002000010000100001000020000100000000020000100002
  | 7, 7 => 0x100001941000000000000000000000000001000010000200000000010000000000000000000100000000000000200001000000000100002000000000100001000010000100002000000000000002
  | 7, 8 => 0x100000000020000100000000010000200001000010000100000000010000100001000010000200002000010000100000000000000200000000020000100001000000000100001000010000100000
  | 7, 9 => 0x200001000000000100001000000000200001000010000000001000019410000001000010000100001000000000294100000010000000002000010000000000000000000200001
  | 7, 10 => 0x10000000000000000000100001000010000100001000000000100000000000000000001000010000000001941000000100001000000000000002000010000200001000020000100002
  | 7, 11 => 0x1000010000000000000000000194100000010000100002000020000200000000010000000002000010000100001000010000000001000010000000001000010000100001000010000100002
  | 7, 12 => 0x100001000010000000001000020000000001000010000200000000010000000001000020000100002000000000100000000010000200000000010000100000000010000000001000000000000001
  | 7, 13 => 0x100002941000000100002000020000000000000020000000000000010000100001000020000000001000010000100002000010000200000000000000100000000010000000001000010000100001
  | 7, 14 => 0x200000000010000100001000029410000002000009410000000000010000000002000000000094100000010000094100000020000000001000010000200001000010000000000000010000100001
  | 7, 15 => 0x10000000002000000000100000
  | 8, 0 => 0x100001000020000100001000020000000002000000000000000000010000000001000010000000002000020000000000000000000000001000010000000002000010000000000000020000100001
  | 8, 1 => 0x1000000000000002000020000000001000010000100001000000000200001000010000100002000000000200001000020000100001000000000000002000010000200002000000000100002
  | 8, 2 => 0x100002000020000100002000000000200001000000000200002000020000100002000020000100002000000000000001000000000000000000010000100002000020000200000000010000100002
  | 8, 3 => 0x200002000000000000001000010000000000000010000000001000020000200002000010000100000000010000100002000000000200002000000000200001000010000100001000000000100001
  | 8, 4 => 0x100000000010000100000000000000100001000020000000002000010000000002000010000100002000020000100000000010000100001000010000000000000010000000002000010000200001
  | 8, 5 => 0x100000000020000000002000000000100000000020000200001000010000000001000010000100001000020000000002000020000000002000000000100000000000000000001000000000000000
  | 8, 6 => 0x1000020000000002000010000000001000000000000002000010000200001000000000200001000010000100002000020000000001000020000000002000020000000002000000000000001
  | 8, 7 => 0x10000000001000020000200001000010000200000000000000100001000020000000000000010000000001000010000200000000010000100001000000000000000000010000200002
  | 8, 8 => 0x100002000000000000002000000000000002000010000000002000010000100001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_125 roots_125 7 s ws hint
  | 1 => checkCutEntry dom_126 roots_126 7 s ws hint
  | 2 => checkCutEntry dom_111 roots_111 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 20 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 14 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 0 = true)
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
private theorem z6_432 : ∀ i, 432 ≤ i → i < 446 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 432 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 446 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split z6_112 (range_split z6_128 z6_144)) (range_split (range_split z6_160 z6_176) (range_split z6_192 z6_208)))) (range_split (range_split (range_split z6_224 (range_split z6_240 z6_256)) (range_split (range_split z6_272 z6_288) (range_split z6_304 z6_320))) (range_split (range_split z6_336 (range_split z6_352 z6_368)) (range_split (range_split z6_384 z6_400) (range_split z6_416 z6_432)))))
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
private theorem z7_1952 : ∀ i, 1952 ≤ i → i < 1968 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1952 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1968 : ∀ i, 1968 ≤ i → i < 1984 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1968 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1984 : ∀ i, 1984 ≤ i → i < 2000 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1984 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2000 : ∀ i, 2000 ≤ i → i < 2016 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2000 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2016 : ∀ i, 2016 ≤ i → i < 2032 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2016 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2032 : ∀ i, 2032 ≤ i → i < 2048 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2032 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2048 : ∀ i, 2048 ≤ i → i < 2064 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2048 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2064 : ∀ i, 2064 ≤ i → i < 2080 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2064 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2080 : ∀ i, 2080 ≤ i → i < 2096 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2080 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2096 : ∀ i, 2096 ≤ i → i < 2112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2096 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2112 : ∀ i, 2112 ≤ i → i < 2128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2128 : ∀ i, 2128 ≤ i → i < 2144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2144 : ∀ i, 2144 ≤ i → i < 2160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2160 : ∀ i, 2160 ≤ i → i < 2176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2176 : ∀ i, 2176 ≤ i → i < 2192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2192 : ∀ i, 2192 ≤ i → i < 2208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2208 : ∀ i, 2208 ≤ i → i < 2224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2224 : ∀ i, 2224 ≤ i → i < 2240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2240 : ∀ i, 2240 ≤ i → i < 2256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2256 : ∀ i, 2256 ≤ i → i < 2272 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2272 : ∀ i, 2272 ≤ i → i < 2288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2288 : ∀ i, 2288 ≤ i → i < 2304 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2304 : ∀ i, 2304 ≤ i → i < 2320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2320 : ∀ i, 2320 ≤ i → i < 2336 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2336 : ∀ i, 2336 ≤ i → i < 2352 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2352 : ∀ i, 2352 ≤ i → i < 2368 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2368 : ∀ i, 2368 ≤ i → i < 2382 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 2368 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 2382 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)) (range_split (range_split z7_208 z7_224) (range_split z7_240 (range_split z7_256 z7_272))))) (range_split (range_split (range_split (range_split z7_288 z7_304) (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 (range_split z7_400 z7_416)))) (range_split (range_split (range_split z7_432 z7_448) (range_split z7_464 (range_split z7_480 z7_496))) (range_split (range_split z7_512 z7_528) (range_split z7_544 (range_split z7_560 z7_576)))))) (range_split (range_split (range_split (range_split (range_split z7_592 z7_608) (range_split z7_624 z7_640)) (range_split (range_split z7_656 z7_672) (range_split z7_688 (range_split z7_704 z7_720)))) (range_split (range_split (range_split z7_736 z7_752) (range_split z7_768 z7_784)) (range_split (range_split z7_800 z7_816) (range_split z7_832 (range_split z7_848 z7_864))))) (range_split (range_split (range_split (range_split z7_880 z7_896) (range_split z7_912 z7_928)) (range_split (range_split z7_944 z7_960) (range_split z7_976 (range_split z7_992 z7_1008)))) (range_split (range_split (range_split z7_1024 z7_1040) (range_split z7_1056 (range_split z7_1072 z7_1088))) (range_split (range_split z7_1104 z7_1120) (range_split z7_1136 (range_split z7_1152 z7_1168))))))) (range_split (range_split (range_split (range_split (range_split (range_split z7_1184 z7_1200) (range_split z7_1216 z7_1232)) (range_split (range_split z7_1248 z7_1264) (range_split z7_1280 (range_split z7_1296 z7_1312)))) (range_split (range_split (range_split z7_1328 z7_1344) (range_split z7_1360 z7_1376)) (range_split (range_split z7_1392 z7_1408) (range_split z7_1424 (range_split z7_1440 z7_1456))))) (range_split (range_split (range_split (range_split z7_1472 z7_1488) (range_split z7_1504 z7_1520)) (range_split (range_split z7_1536 z7_1552) (range_split z7_1568 (range_split z7_1584 z7_1600)))) (range_split (range_split (range_split z7_1616 z7_1632) (range_split z7_1648 (range_split z7_1664 z7_1680))) (range_split (range_split z7_1696 z7_1712) (range_split z7_1728 (range_split z7_1744 z7_1760)))))) (range_split (range_split (range_split (range_split (range_split z7_1776 z7_1792) (range_split z7_1808 z7_1824)) (range_split (range_split z7_1840 z7_1856) (range_split z7_1872 (range_split z7_1888 z7_1904)))) (range_split (range_split (range_split z7_1920 z7_1936) (range_split z7_1952 (range_split z7_1968 z7_1984))) (range_split (range_split z7_2000 z7_2016) (range_split z7_2032 (range_split z7_2048 z7_2064))))) (range_split (range_split (range_split (range_split z7_2080 z7_2096) (range_split z7_2112 z7_2128)) (range_split (range_split z7_2144 z7_2160) (range_split z7_2176 (range_split z7_2192 z7_2208)))) (range_split (range_split (range_split z7_2224 z7_2240) (range_split z7_2256 (range_split z7_2272 z7_2288))) (range_split (range_split z7_2304 z7_2320) (range_split z7_2336 (range_split z7_2352 z7_2368))))))))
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
private theorem z8_832 : ∀ i, 832 ≤ i → i < 848 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_848 : ∀ i, 848 ≤ i → i < 864 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_864 : ∀ i, 864 ≤ i → i < 880 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_880 : ∀ i, 880 ≤ i → i < 896 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_896 : ∀ i, 896 ≤ i → i < 912 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_912 : ∀ i, 912 ≤ i → i < 928 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_928 : ∀ i, 928 ≤ i → i < 944 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_944 : ∀ i, 944 ≤ i → i < 960 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_960 : ∀ i, 960 ≤ i → i < 976 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_976 : ∀ i, 976 ≤ i → i < 992 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_992 : ∀ i, 992 ≤ i → i < 1008 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1312 : ∀ i, 1312 ≤ i → i < 1327 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 15 1312 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 1327 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 z8_96) (range_split z8_112 (range_split z8_128 z8_144)))) (range_split (range_split (range_split z8_160 z8_176) (range_split z8_192 (range_split z8_208 z8_224))) (range_split (range_split z8_240 z8_256) (range_split z8_272 (range_split z8_288 z8_304))))) (range_split (range_split (range_split (range_split z8_320 z8_336) (range_split z8_352 (range_split z8_368 z8_384))) (range_split (range_split z8_400 z8_416) (range_split z8_432 (range_split z8_448 z8_464)))) (range_split (range_split (range_split z8_480 z8_496) (range_split z8_512 (range_split z8_528 z8_544))) (range_split (range_split z8_560 (range_split z8_576 z8_592)) (range_split z8_608 (range_split z8_624 z8_640)))))) (range_split (range_split (range_split (range_split (range_split z8_656 z8_672) (range_split z8_688 (range_split z8_704 z8_720))) (range_split (range_split z8_736 z8_752) (range_split z8_768 (range_split z8_784 z8_800)))) (range_split (range_split (range_split z8_816 z8_832) (range_split z8_848 (range_split z8_864 z8_880))) (range_split (range_split z8_896 (range_split z8_912 z8_928)) (range_split z8_944 (range_split z8_960 z8_976))))) (range_split (range_split (range_split (range_split z8_992 z8_1008) (range_split z8_1024 (range_split z8_1040 z8_1056))) (range_split (range_split z8_1072 z8_1088) (range_split z8_1104 (range_split z8_1120 z8_1136)))) (range_split (range_split (range_split z8_1152 z8_1168) (range_split z8_1184 (range_split z8_1200 z8_1216))) (range_split (range_split z8_1232 (range_split z8_1248 z8_1264)) (range_split z8_1280 (range_split z8_1296 z8_1312)))))))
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
private theorem z9_48 : ∀ i, 48 ≤ i → i < 64 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 64 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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

def target (x : Fin 7 → Bool) : Bool := (340266441188454730376515334035436732416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [5, 9]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [4, 11]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [6, 14]⟩, ⟨.and, [3, 15]⟩, ⟨.or, [10, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_100978__k11_aux

theorem PEqualNP.Outside.V_meta_100978__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340266441188454730376515334035436732416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340266441188454730376515334035436732416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_100978__k11_aux.upper, PEqualNP.Outside.V_meta_100978__k11_aux.lower⟩
