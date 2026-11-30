import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_101445__k11_aux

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

def dom_112 : Nat := 0x10001000100010001000100010001
def goal_112 : Nat := 0xffffffffffff0000ffff000000000000ffffffffffff0000ffff000000000000
def roots_112 : List Nat := [xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xfffff000f0000000fffff000f0000000fffff000f0000000fffff000f0000000
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_92 : Nat := 0x111111110000000011111111
def goal_92 : Nat := 0xffffff00ffffff00f0000000f0000000ffffff00ffffff00f0000000f0000000
def roots_92 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_120 : Nat := 0x1010101010101010101010101010101
def goal_120 : Nat := 0xffffffffffffff00ffff000000000000ffffffffffffff00ffff000000000000
def roots_120 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_108 : Nat := 0x1111000011110000111100001111
def goal_108 : Nat := 0xffffffffff00ff00f000f00000000000ffffffffff00ff00f000f00000000000
def roots_108 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_107 : Nat := 0xf0f00000f0f00000f0f00000f0f
def goal_107 : Nat := 0xffffffffff00ff008800880000000000ffffffffff00ff008800880000000000
def roots_107 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xffffffffffffff00fffff000f0000000ffffffffffffff00fffff000f0000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xfffff800f0000000fffff800f0000000fffff800f0000000fffff800f0000000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xffffffffff00ff00f800f80000000000ffffffffff00ff00f800f80000000000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffffffffffff00ffff880000000000ffffffffffffff00ffff880000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffffffffff00fffff800f0000000ffffffffffffff00fffff800f0000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_112
def pairsG : List (Nat × Nat) := [(16, 48), (16, 80), (32, 48), (32, 96), (64, 80), (64, 96)]
def r1sG : List Nat := [16, 16, 32, 32, 64, 64]
def r2sG : List Nat := [48, 80, 48, 96, 80, 96]
def mpG : Nat := 0x3f
def pool6G : List Nat := [35254171619376]
def xsM : List Nat := roots_112.map (· &&& dom_112)
def goalM : Nat := goal_112 &&& dom_112
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xca5d4b37
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x4000400000000000400040000000200000002000000020000000200010001000100010000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 113 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc0f0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2d5fa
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_112 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_112 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_112 == dom_112) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_112 goalM u ys) : RunD dom_112 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_112 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_112 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_112 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_112 roots_112 goal_112 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_112 goal_112 := by
    have h0 : isConstB dom_112 goal_112 = false := by decide +kernel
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

end S_112

theorem low_112 : Lower dom_112 roots_112 goal_112 4 := S_112.noCircuit

namespace S_60
def pairsG : List (Nat × Nat) := [(12, 28), (12, 44), (16, 48), (20, 28), (20, 52), (24, 28), (24, 56), (32, 48), (36, 44), (36, 52), (40, 44), (40, 56)]
def r1sG : List Nat := [12, 12, 16, 20, 20, 24, 24, 32, 36, 36, 40, 40]
def r2sG : List Nat := [28, 44, 48, 28, 52, 28, 56, 48, 44, 52, 44, 56]
def mpG : Nat := 0xfff
def pool6G : List Nat := [39668522163248]
def xsM : List Nat := roots_60.map (· &&& dom_60)
def goalM : Nat := goal_60 &&& dom_60
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe5991ea5
  | 4, 0 => 0x729331ec
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x11001100110011008080808080808084444444400000002222000022220001000100010001000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x4634
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 61 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc6331bf8007c003
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd6b73bfd6afd52b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_60 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_60 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_60 == dom_60) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_60 goalM u ys) : RunD dom_60 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_60 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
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
  scr dom_60 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_60 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_60 roots_60 goal_60 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_60 goal_60 := by
    have h0 : isConstB dom_60 goal_60 = false := by decide +kernel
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

end S_60

theorem low_60 : Lower dom_60 roots_60 goal_60 5 := S_60.noCircuit

namespace S_92
def pairsG : List (Nat × Nat) := [(8, 72), (12, 28), (12, 76), (16, 80), (20, 28), (20, 84), (24, 28), (24, 88), (64, 72), (64, 80), (68, 76), (68, 84)]
def r1sG : List Nat := [8, 12, 12, 16, 20, 20, 24, 24, 64, 64, 68, 68]
def r2sG : List Nat := [72, 28, 76, 80, 28, 84, 28, 88, 72, 80, 76, 84]
def mpG : Nat := 0xfff
def pool6G : List Nat := [74818667696200, 74852893214800]
def xsM : List Nat := roots_92.map (· &&& dom_92)
def goalM : Nat := goal_92 &&& dom_92
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x6fe31625
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x888800000000000088880004400440000000000440044020202020000000002020202111111110000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 93 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_92 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_92 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_92 == dom_92) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_92 goalM u ys) : RunD dom_92 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_92 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_92 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_92 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_92 roots_92 goal_92 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_92 goal_92 := by
    have h0 : isConstB dom_92 goal_92 = false := by decide +kernel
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

end S_92

theorem low_92 : Lower dom_92 roots_92 goal_92 5 := S_92.noCircuit

theorem low_120 : Lower dom_120 roots_120 goal_120 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x1000100010001000100010001000100, 64, 72)] (by decide +kernel) (by decide +kernel) low_112

def isoMv_108 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]
theorem low_108 : Lower dom_108 roots_108 goal_108 5 :=
  lower_iso isoMv_108 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_92

namespace S_107
def pairsG : List (Nat × Nat) := [(8, 72), (9, 73), (10, 74), (11, 43), (11, 75), (32, 96), (33, 97), (34, 98), (35, 43), (35, 99), (40, 104), (41, 43), (41, 105), (42, 43), (42, 106), (64, 72), (64, 96), (65, 73), (65, 97), (66, 74), (66, 98), (67, 75), (67, 99)]
def r1sG : List Nat := [8, 9, 10, 11, 11, 32, 33, 34, 35, 35, 40, 41, 41, 42, 42, 64, 64, 65, 65, 66, 66, 67, 67]
def r2sG : List Nat := [72, 73, 74, 43, 75, 96, 97, 98, 43, 99, 104, 43, 105, 43, 106, 72, 96, 73, 97, 74, 98, 75, 99]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [73715113746504, 73817790302304]
def xsM : List Nat := roots_107.map (· &&& dom_107)
def goalM : Nat := goal_107 &&& dom_107
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xede960cf
  | 5, 0 => 0xd9cde658
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c00000c0c00000c0c00000c0ca0a00000a0a00000a0a00000a0af0f0000000000000f0f00000000f0000000f0000000f0000000f00808000008080000080800000808f0f00000f0f0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x35605
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 108 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3c31ce661b5a00ffc001f07f0018c7f8000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3c35ce663b5aaaffd0abf47f0158c7fd6f7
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_107 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_107 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_107 == dom_107) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_107 goalM u ys) : RunD dom_107 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_107 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_107 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_107 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_107 roots_107 goal_107 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_107 goal_107 := by
    have h0 : isConstB dom_107 goal_107 = false := by decide +kernel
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

end S_107

theorem low_107 : Lower dom_107 roots_107 goal_107 6 := S_107.noCircuit

namespace S_124
def pairsG : List (Nat × Nat) := [(8, 72), (12, 28), (12, 44), (12, 76), (16, 48), (16, 80), (20, 28), (20, 52), (20, 84), (24, 28), (24, 56), (24, 88), (32, 48), (32, 96), (36, 44), (36, 52), (36, 100), (40, 44), (40, 56), (40, 104), (64, 72), (64, 80), (64, 96), (68, 76), (68, 84), (68, 100)]
def r1sG : List Nat := [8, 12, 12, 12, 16, 16, 20, 20, 20, 24, 24, 24, 32, 32, 36, 36, 36, 40, 40, 40, 64, 64, 64, 68, 68, 68]
def r2sG : List Nat := [72, 28, 44, 76, 48, 80, 28, 52, 84, 28, 56, 88, 48, 96, 44, 52, 100, 44, 56, 104, 72, 80, 96, 76, 84, 100]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [44083748543536, 74818667696200, 39669465108528, 44032409219116, 26440492658716, 74921613740128, 74939196268616, 74852893214800, 74870207303752]
def xsM : List Nat := roots_124.map (· &&& dom_124)
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
  | 4 => 1
  | 5 => 16
  | 6 => 13
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x6ce061a6
  | 5, 0 => 0xff632df8f1ef41e7eef3e66ae437da23e3bfbfd9dd4c30499a3fbf438c103d35791f1d803b3f08a7385e86f0315971842d0f86991f157dbd1c0d250110d8fe70
  | 6, 0 => 0xfb8367b0b2968124965ff8fb93649d7e883076ed778ef09b6946ba645ad908d94b9781ec3c43986231c9f37f119737c00db77178
  | 7, 0 => 0xdb77178
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8888888888888888808080808080808000000000000000044444444444444462002200220022002200220022002201010101010101010101010101010101088888888000000008888888800000004400440044004400400040004000400000022220000222200002222000022231111111111111110000000000000000
  | 0, 1 => 0x88008800880088008800880088008800000000000000004040404040404062222200222222002222220022222201000100010001000100010001000100088888888888888888000800080008004444000044440000444400004444000020202020202020202020202020202020000000111111110000000011111111
  | 0, 2 => 0x1111101011111010111110101111101088888888888888888888888800000004444444444004400444444444400440222222222222222222002200220022011111111111100001111111111110000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x188204
  | 5, 0, 0 => 0x80d4560180323c20500d477814001a84040186a23d403515c0500cac0814061a8ac500daa6014032a420500d4558140351c4050186a2a540520500500ca7081406194815
  | 6, 0, 0 => 0x20351480600d4548140329020500d453814061a8a451d145201803511e051a8a7201a6351480690d4520186a89480600d45601403514805
  | 7, 0, 0 => 0x3514805
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 34
  | 6 => 34
  | 7 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 125 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc707380fffff038383f81c1ce03fc00000000efffc03ff00000
  | 0, 1 => 0xfc7c7c00e3e310383ffc00000efc00038000ff01f8f8c7f00fff
  | 0, 2 => 0x381cffefffc0000ffe0fff8383c0ffff0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfefafbc06d6d6279393f83c3ce93fd2509a4a4fb6d8037f92929
  | 0, 1 => 0xd86c6c00414106fb7ffc82424efedadbd249ff21f0f0c5b00b6b
  | 0, 2 => 0x3a7dffeffff6f6dffedfffdbdbf6ffff6
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 21 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 21 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 21 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 21 then wireAt i else 0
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
  | 4 => 4
  | 5 => 27
  | 6 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe437da239131be9585eb46175eb0df98
  | 5, 0 => 0xf659a890b2d7cb2eb2968124abac457ea7c4694ca29de3aa965ff8fb93649d7e89c9ce7c883076ed7f56b2a66e9183f56d2680ac6946ba6466a035dd506d08fd4ce633f748b1317c472cee5b40c29dba3e355b3322985b70119737c00e25ca100ddda2f30db771780c27e135
  | 6, 0 => 0xd90ba31bc5d17dfbc241b641ac58bc789fa424458a5c0a7c7c1450977b4358bf7a0aec7f4ba4db76320eceb017e96d68
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x20000300000000080000c0100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 19 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x40
  | 5, 0 => 0xca31575b44a8912822d2
  | 6, 0 => 0x46ab534e9
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_60 roots_60 5 s ws hint
  | 1 => checkCutEntry dom_112 roots_112 4 s ws hint
  | 2 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 3 => checkCutEntry dom_92 roots_92 5 s ws hint
  | 4 => checkCutEntry dom_108 roots_108 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_124 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_112 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_92 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_108 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_124 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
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
private theorem z5 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 13 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 0 = true)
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
  scr dom_124 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_124 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_124 roots_124 goal_124 8 := by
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

theorem low_124 : Lower dom_124 roots_124 goal_124 8 := S_124.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(11, 43), (12, 28), (12, 44), (13, 29), (13, 45), (14, 30), (14, 46), (15, 31), (15, 47), (16, 48), (17, 49), (18, 50), (19, 51), (20, 28), (20, 52), (21, 29), (21, 53), (22, 30), (22, 54), (23, 31), (23, 55), (24, 28), (24, 56), (25, 29), (25, 57), (26, 30), (26, 58), (27, 31), (27, 59), (32, 48), (33, 49), (34, 50), (35, 43), (35, 51), (36, 44), (36, 52), (37, 45), (37, 53), (38, 46), (38, 54), (39, 47), (39, 55), (40, 44), (40, 56), (41, 43), (41, 45), (41, 57), (42, 43), (42, 46), (42, 58)]
def r1sG : List Nat := [11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 18, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 32, 33, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 41, 42, 42, 42]
def r2sG : List Nat := [43, 28, 44, 29, 45, 30, 46, 31, 47, 48, 49, 50, 51, 28, 52, 29, 53, 30, 54, 31, 55, 28, 56, 29, 57, 30, 58, 31, 59, 48, 49, 50, 43, 51, 44, 52, 45, 53, 46, 54, 47, 55, 44, 56, 43, 45, 57, 43, 46, 58]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [42979992280112, 29751929221148, 42997305323563, 45144857058348, 25353849155612, 40772378241840, 41876185619760]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 1
  | 5 => 8
  | 6 => 8
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x5771a092
  | 5, 0 => 0xc0fca175b2421f90a97a192b4a9b5fe94297db5528bf9ca718b0989c04c03267
  | 6, 0 => 0xf61649e1ee12c54dd43a869fbe1564d1b03b1c5f5dbd09884dcf06ac49134c5c
  | 7, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xccccccccccccccccff00ff00ff00ff0088888888888888880000ffff0000ffffffffffff00000000ffff0000ffff0000f800f800f800f800f0f0f0f0f0f0f0f0
  | 0, 1 => 0xffffaaaaffffaaaaf8f8f8f8f8f8f8f8f000f000f000f000ffff8888ffff888800ff00ff00ff00ff00000000ffffffff0f0f0f0f0f0f0f0ffa00fa00fa00fa00
  | 0, 2 => 0xfcfcfcfcfcfcfcfcaaaaaaaaaaaaaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x188204
  | 5, 0, 0 => 0x188ce028c4669546c1180a3100ab511805528c462a5462400ea3300a45
  | 6, 0, 0 => 0x1880782d84601e0a6188c782580311805519807811862334f06188d104186f118076
  | 7, 0, 0 => 0x62300f06
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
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
  | 0, 0 => 0xe0f0e78786787fc001fe001ff00c0c60604607ffffe00001fffffff8000000000001ffffe0000000600007fc03fc001fe1fe
  | 0, 1 => 0x1cccd7ffffe6403ff181ff1ff00000000007f803031fffff8100fff807ff80000001fffffffff00fff8078047000198001ff
  | 0, 2 => 0xe0ffe787fe7fc733359999599
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe4f0e78786787fd551feaa1ff24c0c60604605b55500000155fffffd5557d564aaafffffeaa6d5546aaa87fd27fc0abfe1fe
  | 0, 1 => 0xbeeeffffffeedb7ff1abff1ff495502aaa87fadbabffffffab00aab8055780000000aaaa0aab600fd5007805f5551baaa1ff
  | 0, 2 => 0xedffe7affe7fcf33359999599
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 18 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 18 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 18 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 18 then wireAt i else 0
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
  | 4 => 1
  | 5 => 6
  | 6 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xa22a07fe
  | 5, 0 => 0xaa1cad71961bfd44693fb06d5f8348ec4e34ce1611c4020c
  | 6, 0 => 0x7319db9a69904ec969742fbe3e51fe3b154a7685
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x40100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 19 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x3d
  | 6, 0 => 0x1f
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_60 roots_60 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 1 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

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
private theorem z5 : ∀ i, 0 ≤ i → i < 8 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 0 = true)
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
    [(0xaaaa0000aaaa0000aaaa0000aaaa, 42, 43), (0xcccc0000cccc0000cccc0000cccc, 41, 43)] (by decide +kernel) (by decide +kernel) low_108

namespace S_123
def pairsG : List (Nat × Nat) := [(8, 72), (9, 73), (10, 74), (11, 43), (11, 75), (16, 48), (16, 80), (17, 49), (17, 81), (18, 50), (18, 82), (19, 51), (19, 83), (24, 56), (24, 88), (25, 57), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (32, 48), (32, 96), (33, 49), (33, 97), (34, 50), (34, 98), (35, 43), (35, 51), (35, 99), (40, 56), (40, 104), (41, 43), (41, 57), (41, 105), (42, 43), (42, 58), (42, 106), (64, 72), (64, 80), (64, 96), (65, 73), (65, 81), (65, 97), (66, 74), (66, 82), (66, 98), (67, 75), (67, 83), (67, 99)]
def r1sG : List Nat := [8, 9, 10, 11, 11, 16, 16, 17, 17, 18, 18, 19, 19, 24, 24, 25, 25, 26, 26, 27, 27, 32, 32, 33, 33, 34, 34, 35, 35, 35, 40, 40, 41, 41, 41, 42, 42, 42, 64, 64, 64, 65, 65, 65, 66, 66, 66, 67, 67, 67]
def r2sG : List Nat := [72, 73, 74, 43, 75, 48, 80, 49, 81, 50, 82, 51, 83, 56, 88, 57, 89, 58, 90, 59, 91, 48, 96, 49, 97, 50, 98, 43, 51, 99, 56, 104, 43, 57, 105, 43, 58, 106, 72, 80, 96, 73, 81, 97, 74, 82, 98, 75, 83, 99]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [38565641736240, 73843962765384, 73818060632160, 73783935774800, 38600001472555, 45188481504048, 46292287967536]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 5 => 3
  | 6 => 4
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xfb5c8ea6eeb2e12b7ae0c8df
  | 6, 0 => 0xd717d1f48519e59a569c0c2d04401c8f
  | 7, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0f0f0ff0f0f0f000000000f0f0f0f00000000f0f0f0f0f0f0f0f0808080808080808f0f00000f0f00000f0f00000f0f0000f000f000f000f000f000f000f000f00808080808080808080808080808080800000000f0f0f0f000000000f0f0f0ff0f0f0f0f0f0f0f0000000000000000
  | 0, 1 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0ca0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x764325643505432105
  | 6, 0, 0 => 0x7643a86064320543a81066439806
  | 7, 0, 0 => 0x643a806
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
  | 0, 0 => 0xfffffffffc003fffe00000fff00e06060600000001fffe0000ff007f807f800038181818fff00007fffffffc000000000
  | 0, 1 => 0x3f0383e1e1e1cfffe0f87878738e073999999a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6d6aaaaaa2493fffeaaaa8fffb6f575757d249252bfffe0249ff207f807f8009381818186db000055555fffe4a5555557
  | 0, 1 => 0x3f0393e1e1e1cffff6fd7d7d7f8e0f3999999a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 11 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 11 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 11 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 11 then wireAt i else 0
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
  | 4 => 1
  | 5 => 9
  | 6 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x36b18360
  | 5, 0 => 0xf15ec343eb1a1275d7c05a15cbce39e28c43e7dc78b7af8e6629a6725998a0d73301f9ec
  | 6, 0 => 0xcd1a06919f9a649660d528e8595bf14b530637b941e4e9c03553e4252020335500801e3f
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x400006008100000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 19 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x1a684
  | 6, 0 => 0x3fa3a
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_112 roots_112 4 s ws hint
  | 1 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 2 => checkCutEntry dom_107 roots_107 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_112 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_107 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_123 == dom_123) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_123 goalM u ys) : RunD dom_123 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_123 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

namespace S_127
def pairsG : List (Nat × Nat) := [(8, 72), (9, 73), (10, 74), (11, 43), (11, 75), (12, 28), (12, 44), (12, 76), (13, 29), (13, 45), (13, 77), (14, 30), (14, 46), (14, 78), (15, 31), (15, 47), (15, 79), (16, 48), (16, 80), (17, 49), (17, 81), (18, 50), (18, 82), (19, 51), (19, 83), (20, 28), (20, 52), (20, 84), (21, 29), (21, 53), (21, 85), (22, 30), (22, 54), (22, 86), (23, 31), (23, 55), (23, 87), (24, 28), (24, 56), (24, 88), (25, 29), (25, 57), (25, 89), (26, 30), (26, 58), (26, 90), (27, 31), (27, 59), (27, 91), (32, 48), (32, 96), (33, 49), (33, 97), (34, 50), (34, 98), (35, 43), (35, 51), (35, 99), (36, 44), (36, 52), (36, 100), (37, 45), (37, 53), (37, 101), (38, 46), (38, 54), (38, 102), (39, 47), (39, 55), (39, 103), (40, 44), (40, 56), (40, 104), (41, 43), (41, 45), (41, 57), (41, 105), (42, 43), (42, 46), (42, 58), (42, 106), (64, 72), (64, 80), (64, 96), (65, 73), (65, 81), (65, 97), (66, 74), (66, 82), (66, 98), (67, 75), (67, 83), (67, 99), (68, 76), (68, 84), (68, 100), (69, 77), (69, 85), (69, 101), (70, 78), (70, 86), (70, 102), (71, 79), (71, 87), (71, 103)]
def r1sG : List Nat := [8, 9, 10, 11, 11, 12, 12, 12, 13, 13, 13, 14, 14, 14, 15, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 20, 21, 21, 21, 22, 22, 22, 23, 23, 23, 24, 24, 24, 25, 25, 25, 26, 26, 26, 27, 27, 27, 32, 32, 33, 33, 34, 34, 35, 35, 35, 36, 36, 36, 37, 37, 37, 38, 38, 38, 39, 39, 39, 40, 40, 40, 41, 41, 41, 41, 42, 42, 42, 42, 64, 64, 64, 65, 65, 65, 66, 66, 66, 67, 67, 67, 68, 68, 68, 69, 69, 69, 70, 70, 70, 71, 71, 71]
def r2sG : List Nat := [72, 73, 74, 43, 75, 28, 44, 76, 29, 45, 77, 30, 46, 78, 31, 47, 79, 48, 80, 49, 81, 50, 82, 51, 83, 28, 52, 84, 29, 53, 85, 30, 54, 86, 31, 55, 87, 28, 56, 88, 29, 57, 89, 30, 58, 90, 31, 59, 91, 48, 96, 49, 97, 50, 98, 43, 51, 99, 44, 52, 100, 45, 53, 101, 46, 54, 102, 47, 55, 103, 44, 56, 104, 43, 45, 57, 105, 43, 46, 58, 106, 72, 80, 96, 73, 81, 97, 74, 82, 98, 75, 83, 99, 76, 84, 100, 77, 85, 101, 78, 86, 102, 79, 87, 103]
def mpG : Nat := 0x1ffffffffffffffffffffffffff
def pool6G : List Nat := [78164363331664, 46244367708204, 76043056786248, 41877128696112, 42997305323563, 73783634566217, 78233083856992, 29751945998364, 42946575484971, 45187605470256, 25354388391964, 78233285120096, 75922524754504, 71644606114912, 78164770435152, 45170424752944, 77146859725128, 45385576636488, 78130407223368, 78130407235656, 29751899074588, 38564765899824, 75956750338896, 78130137813064, 78181543200848, 78233287012448, 75974064362056, 46274232130864, 16557554740040, 29751929221148, 77077870891336, 41893365488944, 75974064427848, 71575886634064]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 3
  | 5 => 53
  | 6 => 372
  | 7 => 587
  | 8 => 269
  | 9 => 27
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xec54834f47d323ad0b3d3912
  | 5, 0 => 0xfef72235fd283d36f4911bbeea4f9a11d5a14e74bfe890e0bbdd0b4bbb8b7e11aeec0c2cae58e054ac9c86c99d84c7879abba323998ed6ca9958f87298d504d1963dca6b8e350f7e8b53f98f899584f57a23b0da79425f1c791ebc4d770d5bf676f19c0775f110f174671fe1742534ae6f83bb87689b443e654be5e164c0ce0f635921335c7553f551d4e9fd4bfcbcda4bef15c749a68dbb3dc3fffe37b2781e332843ed30e1d3b92f003a862027c3e116c3137113e883280f12860d0e8fae5c0d10a3200c0234930b22a92a0abdaab90248d0cc
  | 6, 0 => 0x189c37bf1873ced117f6bf5a17c8057d17a5e5931796723b1776878216c6093515b36c9915027e5214183f9b13a863f51356d26f1333a4d21327ef021291d7d1128f765f1172e7e8115b1124115aaef610be9eb0108faf450fc237070f346f110f22ec170ef74f6d0e7ad2cc0e726ee20e6454b60dd59ea10dc17a350db0d6b00d7edafc0d3c4dc50cd6922f0b614d5f0a2173b108f1243408d8eb9e08a9e750086ad76708442f1107f5066b073903b206ca1af90666a80e0653f99705f08c2705e975c705de803605a3d0b805a2b9270565a44305526560044391e303d1a9a603d156a202d8922202d69ca502893ea4028910bc01e771a30048e03d00110494
  | 6, 1 => 0x486780df47a1059b478c6b6c46fcbf69465afdc9460e732c45b7732c456385d84437465c43fb714743a0ecf74359a44642f1c1dd41f3742b41a185cf410dd4fc3ff9e58f3f27bd6e3e01427f3d24c53d3ce0411d3c382ea03a3ec73a39d721a5396fb98f3967b72e3727ca9935ccccbd34e2b16833c202b63384a9e831a98b9d313457f02f58c8882f497d6f2ec7c1db2d6b80ad2d2c26c32d15a8ad2c5033c32b9b33c32ae4568f2a42bc15298e5f1a26f5830826cbd15924406de62429213d230b72d422f4e5da21f55a66205361ec1f3fcbad1f3dbc761d5450501cfb5ba41bf8e1431bc94fdb1b5e94031b37f6591ac95f001a7cd46319044a0918f1a2bb
  | 6, 2 => 0x778648af767ff38475de268374ea375a72d4cf8e727852b9716f195f7048b7087041bc1e6f252da76c5f97066c51a6b46c35e58b6bf8ddb86bebdab36b38ab5769b836866960e8e468f864b267d1983466f5fce365ae136064ad1c1a6474eb046390c5f5630021d662ebd06e62ccc5a2628e3999610e7c4d60b018055ecd94875e823cdd5c3cea3e5b464f86595f928d59452d6a58bdc58c589ac6b95833980a57dec7475642973d55ff93bf55ebf40855a0ca3c54b9946153ed54a453c6fec2537482e651e8190d51c1d5b4510f4c7450b3ce7550a16b75508778e84fe5abe74f8babb14d4789c14d3a86bc4bc46dae4b28ed164a4c87ba4a456dc84907f96d
  | 6, 3 => 0xa7b849a8a7aed9d4a75de8eea5fafd68a57fc75aa4152067a268727ba25d7ceaa221b5dba1e98b30a1e0b8d0a191bb92a06069959fb41b4a9f2ba6ee9f1dd4739cac30cc9a9286dc9a4ceeff999a00529948d7f998fe8b22982c49829730842996a5106095711aca94106e28940503fe93a28112924139db91e17f2a90fcddcb8f97cb638f4663428efa0aff8d74f95a8cdb9e198cb6adc68ca2d7618c97e1d08c5c1ac18bbd3e278b35b97889ac8f9c88698a7d87c17132873f806a84a7c8c7837f35bc81b175cd816699487ee132257eb0fcc77d683b717c7b9ec17c10e0437bc3af407ba7b9a67ae8ac5b7aa083e37a5d0d6679cdfffa78c52787788a9fb7
  | 6, 4 => 0xd740da82d713d7e3d6ebf679d69f0d81d4b43300d3a6c74dd3923d86d2a630f3d20463f2d155cadbcfdeda37cfb5fb99cf5fbfd2cbf77c3fc9ab2377c84ee511c8442944c82e1f66c7ab28fdc68e2827c6812522c60f3ce5c527cc1ac4311b51c399a2b7c38daf21c15786ecc0e08f98c0d309d2bf92c55bbe5696f4bde12c33bddcfae5bc7e22c2bc5d7f45bc03e232bbb49b56b9dfa7ccb96b6d0db7afdf19b7a47ee3b75756acb7485bb4b6fbd117b645ee5fb5280888b4e138dcb49cf647b4470231b3530ffbb2c1c21fb2b657f5b0d6c669b0c88d0db03abf7ab000a053afb107adadaee4a2abad1725ab0d6eb8a9ae4774a97ccb6fa8fe82eda7d0a267
  | 6, 5 => 0xffbc1db6fc7399b7fc270601fbad4ccefb0b7fcdfafe564ffafb540bf9770817f916b186f8aa90f6f7db6427f6c0563cf66be7acf62014d0f556173ff3de2268f2c193f1f1e4db82f064871bf05e60fcf037b112efc2ba1aeea16bb3ee8af9ceee842bbdee7784f6ee230413ed06759cea79ce1ae9419b35e8e51c14e879b4f3e7463a1fe73821d0e704dad0e7003908e6cb846ee57ab669e5649b20e482b7bce41e8176e3d4722ae23f0318e1720deadf91e38fdef52de9debf538edcfbf8d7dc5a2bd6db69505ada803f33d9b8229a
  | 7, 0 => 0x174d791117434828163d2d17162a77ff159a4f2c1562840b15617a86155a339813271eb912ffe99e12b5d2ba12b45afd12365c3b1229593611925abc1160b51910820ec2106f59aa1066cc861010acfc10037fff0fd288970f5e0e0a0e9ae28d0e6fa2b50e5da48e0e150fb00d783e9d0cf7b12d0c5c95930bd4b01b0b9faaee0b65848b0b37ca880b167eba0b13f5e90a8a9ccb0a227f6c09e8b8d7099de71f097a662109784a480926aba6090bc32608a01360089a90f10894085a07bd204806ab7aa806477c6805c8a861054191a105382aab0526db6004cf7e7604ce16a204c9b6e7032ae22402b3099f029c587201c0909e01065a0200da18f000a61875
  | 7, 1 => 0x2bf013192bba257a2b6f5f9a2b573dc52b51879f2ab777dc2ab607552a695e6029f043fa29e099c429aa786a29930643296d424328e4b49528a2635c2738bc4926c2cb662634f4c42626f4be25592b362545fcbf24e5ae9b24bdefa0245a37a024257b6f23daaaca237b0ade235a288022ac019f22946f262239875a222c9cde21dbb7672123624f20d6c96220cd21e82071e4951ffdbfd21ffa28eb1f6981191ed15e401e9f194b1e65ae7a1e58ab751e43cd461e2708db1e1abb6a1dafb77b1d9fdef11d5aa8681d37d14b1b7c5a1d1b556d811b072cbb1affa3c11aa375521a22b07619ba782319a7c30b19178609188ddd571861f38c1854f08717ed51a6
  | 7, 2 => 0x40da66de405ec533400ed1ea3f8e76613f674cd43e96e1f93e663c503dbcd7213d87793c3d6d90453cdabede3cd85cd23c5132e83c510c743c2e3a943bb7bdcc3b989cbb3b3278ee3b1ec6503b177dd93aa8be943a06c17839ae620139ac2e7f395d73d2390bed35390150a33900f7a438c5309538b4c6063874dcce37fee34e3739d10e3718513936ed0eab36e0fd77363a718b361f61a735fff72035fecd08352f1c3334dbcbf6348371cc347ab70e33aaa6273388e363334258af328fbb58328181fc31b6299731b3a37731b13d95317052813131f05630f2eb1130298b252ff2521d2f60af922ecfc43c2e8cb5ee2e2df73b2dd4e77b2d2026de2cc663a7
  | 7, 3 => 0x5d1790475bdd282b5b7117895a17fa7659e3cce559e265be5907a1d558a4eb685849e33e580c7d575776848c5750afdc57060b9056e7dcee56bc9d1656a348ca56175d48559e62a2554b3275538fa9a8535a915c51f3d5ae515785b5514aed3b505042a84f2321da4dfad1664debd66e4dc50b7b4d9f4bd14d85250c4ca5505f4c6223fa4bdf2ff94b6418664aea7ceb4aa167104a07da0049fd1e33496638ed4950925948f312d648efb4554891edbb48471d1647a0ee0a4776b23b46e0c10945ea104045b1edcd4575c7ca4546a41044955f56447d266443f750b643aee96d434e2aa4430ab454428bfec14284482441ff797741ded95a41c196ce417fc094
  | 7, 4 => 0x7bf7a0887bf4613e7b2ffd067b0634c17acfa6757a9ac9937a7e42057a5ea19079a869e779945916785892b878015f6d7767927f7614394b75b75f8774e94e5574198ff672b0edcf71f0a601718ced177123b9ed711f1ab2705a60a27043eebd703d20ac7002b88b6f3ef7616ecd3cef6e9d2a606e6c0d696e3cf1986e1912456cfae10c6ccbae7c6c959c486c27a52b6ba070b36b9a979e6afa90246a4a42076a32a9e269b55df0690bc89c68b92df76884795d6869fb9b65fb578f65f2120964f7605e64825b116440391263f7f80763f6989a63a10d95638aa695637da39063355dcf604e9e315f7e4f5f5de5ef405dca229c5daa32935d7a3f7a5d31a2e1
  | 7, 5 => 0x9248a434922dcc25921a454c91cdb0f4917cc61590dbe106909417779033c7bb8fc3ac9c8fa7031e8f1653088ef542b48e29ea4f8dd51f808d33527f8d1a424e8cee458f8c4661908bdbb1c18ad8f9228aaa192389f3052f89ccbaf589650eab894d1442894afc11893bd15c88c341aa88a92f108866b1e7881f9cfd880cee86875cc5a7875bae1686e9adc2861738af848f919484028cb283a9f0568308235581e6b1c681d1ce6c8183339f8150ff19814e4b04811d48d48101c06780cdf858809451947f84038f7f63ac617ea05d967e4cf1817e2c8ea67e242a547dd13eab7d8ac0877d6eff287d29b9957cc816e97c9ae9587c61ad377c18b0d47bf91c57
  | 7, 6 => 0xb26d73bab111bd77b0d173beaf3fb279af24759caee51bb2ae1a1d90ad78508fac9d4b7eaba5f90caaf7b587aa9bbfecaa660666a85a55eaa82b1c4ca81662a2a8001fc6a77495a1a72b462fa644337aa5f962d5a59aca27a500c3e0a2b3e0a9a29f3795a1ed163fa1eacb51a148fe50a0bdd156a0ab460e9fb367a39f65e3899f1b55269f0e52219dc1abde9cf0eb489c8253ef9c35c9529bdb0d8c9b6c9f549b0d9c679af40fa29ad9fd089a552cae9a46f8719980fa6c995eda82994f672a991dcefd98d08ace98b01f7f980d49d597b90737972ba97397202e209709e6af96bb734195d1348a94d624d2947bf3cf941f5a6293b112c7932bd14993140613
  | 7, 7 => 0xd6728c40d5a64993d4ee1634d4cc5370d3a10dfcd39f22dad369a546d24e403bd144a0a0d13bd951cffd9ebccf1e4a73cf007eb0ce1f6b34cd3fe4c5cd0f64cfccbc77c0cc057ca9caa5df9cca05ff7fc9eeb17ac9c4ed31c945605bc915c9b2c8b5b458c87af868c70ba9e1c6c83384c6291ea8c58ef2b9c537b917c4aab6ccc441be48c40efb67c391be6cc30a9482c21c826dc15850b5c0ff2c16c0e0b25dc0e01290c0c02312c03fd925bfa91e87bf70ee5cbf027e85be3f3643bde9e6a2bce3de44bcdb1d34bb8c01ebbae3e8a0b9ab14e4b9a56399b9671c2db86a9f2fb796c3c5b59fe3d2b4d3ed3bb49a1db1b3f850b0b379cc48b362808cb350a861
  | 7, 8 => 0xf93f3d9ef931b453f81300cbf7716ffdf75392bff5f0c100f5a84b9df5710f41f509ab1cf48dc47df3f58140f33f15abf29d48aaf2105c51eed712c4ee465d36ee0a9ba3edb1d2a7ecf1a046ece67a42ec4ae229eb712b75ead25687eab159a1ea8458e2ea0c19c1e98a8d23e8ba2248e7e72bfae767084fe744e62fe667160fe62ddff3e5e4398de5d8cf63e4e71ac0e485ba91e3eb047be35a96c8e2c330a1e2a2270fe27a0b8ee2690cf4e09d2e7fe03b31ccdfdd4bbcdf98f785df8a884bdf7d8546df086da2de409382de2fe626dc8dce9edc57c43cdb142462dafe2259dadac116d9ec8cf9d9953c97d9575986d8bf6087d7b888aed7a4e8f7d6f6f7a6
  | 7, 9 => 0xfe512ee1fc70c121fc5978d2fc160255fc057249fb86f4e9fb5096d4fa292f47f9b09f95f9a39c90f9968cfb
  | 8, 0 => 0x3c9cdd8f3b6409d33b5e58883b20111c39a40a0839575b63394fb8b43842a06a3758d8c135ca05f635becfe03532c13735099d5034ee810e332bc41231b1172130f8a7682fed1c872dba14ed2d9095e52d5eedfb2cfa0dc62c6d94d32c54b4db2a134ad928e43b1e28cac30b26c7b76424582c8423d0a8532276c64522643afd211ed87820d44a151f074e8b1d2594431cad04911c92f1f71aa6076c1a897fbd1a69146e17f479d3168f19c1166078f41634e8be14e4c63813c22d421312c72d1297dbf810cf47f7105fae6e0fe2df3e0fb213a20f4b63b70e5087eb0cb7b4050b0609310b006cfe0a1fa6d60570b7a904e2615e039fa6b50286ed47007ff022
  | 8, 1 => 0x6f3bee466e9f6f316d2938e66ccea5ed6c3d4dd16bc50eb06af6840369a020e9692144766810f87c66ecf7c466a00faf65bf9eef65a3f96a64d3b5036256236e6151ec7461437d3a5fe8db155e46c38d5e10b92b5ccd19515b4e31865b104e755a78557658afec955863acf8582b812f555817c955229a3553945c0352f4ce4052307e3351b693ab513d32d84fd860234ef8d9b44ec859be4c5ed48b4c39fd774b846afa4b7de2204b7767f548c49ed04881287347e213974747e7a845c7f056454ab35b44832c87438943f4431145a44299077f41f8ce1441621376413f3aa64129e34b40bb7374401a289b3fa2db913f5b16513ef727893ee651823d44f6da
  | 8, 2 => 0xaf056e46aba938e9a990779ba8d9d6f5a69ea38aa693bdeea676e48fa6132c8fa35d48d6a2dc573ea22ad984a1227608a0580e3aa01ea3699fdffdca9dbed3489bdba5659a1ae87b973ed327971b78fa971a6f7593ef512a913b183990ccaa0190541a4f903a07b59016997d8e158a828d0644538b313f378b0f80e88a98fbfa8a59084f88c0da1086dc950e86870b9184800e6c84554d618389f4fc8379858d800a23d07e29b6107dbe67387be224367bb465297b6994847b4f81ea790c87ae77a9b5ef7761408c7719c824762e030575ae762f74e40e3c74a1af3c74006843734612e3733149587289c442728000f8726fb1a8709007b36ffad4406f73aa56
  | 8, 3 => 0xed538c8decc7db07eb6e52dfe86b9dcae7ab06f8e5439b84e4ee52bee267e2dce2079320df632782df333469deea97d0ded08536de1a2cf5dc3c4b8bdb9cc1d4db6181a4db38da10da970d0fd92f797bd909a4cbd8bf007fd8233b4ed7575791d5489e97d513864bd303e22ad2093797cf7e006acf5840c0cd9824e8cca371dacbd296edcaa8a944ca4e20e1ca2c5e1dc567de5cc4c3a943c42f1e97c3b68ee5c39c7c4bc397ce49c2935bcdc217ba22c1c7c6d9c01f313fc010bcfdbe9151c1bdfb7090bceb6dddbc61b383bb892955ba7e2584b8a6039ab816bc4ab7f3667ab6ec6992b6e81122b63c66bbb5092934b36f1e86b3294770b31cb028b2eae545
  | 8, 4 => 0xffdd1f43ff8a339afe1aa226fc53be82fb615ed6fa2e214ff9ba545cf7cd2e3af7705476f5d284e5f2d80fa1eeeb9debee4e9137
  | 9, 0 => 0xf7e6f7f4f4ea3e47f1b3c92fe227e5b4d54d50f2cd3d5fe9c2f82f95b777c4cfaa83b7fa8e70a8f47be7163e6e80cff66c79d2d14d8b8bdc3d421e4436c21e2330be63352a92cbe4158a5a4a1467593812859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000ff00f000ff00f000f800f000f8000000ffff0000ffff0000ffff0000ffffff00ff00ff00ff00ff00ff00ff00ff00ffffffff00000000f8f8f8f800000000ffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000f0f00000ff00ff00ff00ff00f800f800f800f800ffffffffffffffff0000000000000000
  | 0, 1 => 0xfffffffffffffffff8f8f8f8f8f8f8f8ffff00000000ffffffff00000000fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f088888888888888888888888888888888000007070f0f0f0f000007070f0f0f0fffff888800000000ffff888800000000ffff0000ffff0000ffff0000ffff0000fffffffffffffffff000f000f000f000
  | 0, 2 => 0xff00ff00ff00ff00ff00ff00ff00ffffffffffffff0000f000f000f0000000f0f0fffff0f0fffff0f0f8f8f0f0f8f8fffff888f000f000fffff888f000f000ffffffffffffffffffff888800000000f000f000f000f000f000f000f000f000000000000f0f0f0f070707070f0f0f0ffffffffffffffffffffffffff0f0f0f0
  | 0, 3 => 0xff00ff00ff00ff008800880088008800000000000000ffff000000000000ffffffffffffffff0000ffffffffffff0000fffffffffffffffffffff0f0f0f0f0f0ffffffffffffffffffff000000000000f8f8f8f800000000f8f8f8f800000000000000000f0f0f0f000000000f0f0f0ffffffffff0f0f0f0f8f8f8f8f0f0f0f0
  | 0, 4 => 0xf8fff8fff0f0f0f0f8fff8fff0f0f0f0ff0000ffff0000ffff0000ffff0000ffffffffffffffffff8888888888888888fffff8f8f0f0f0f0fffff8f8f0f0f0f000000000ffffffff00000000ffffffffffffffffffffffffffff888888888888fffffffff000f000f888f888f000f000ffffff00ffffff00ffff8800ffff8800
  | 0, 5 => 0xffffff00ffffff00ffffff00ffffff00ffffffffffffffffff000000ff0000000000000000000000fffffffffffffffffffffffff0f0f0f0fffffffff0f0f0f0ffffffff00000000fffff8f800000000fffffffffffffffff0f0f0f0f0f0f0f000000000000000000000ffffffffffff88008800ff00ff0088008800ff00ff00
  | 0, 6 => 0xff00ff00ff00ff07ff07ff07ff07ffffffff00ffffff008888880088888800ff00ff00ff00ff00ff00ff00f000f000ff00ff00ff00ff00ff00f800ff00f800ffffffff00000000f888f88800000000ff00ff0000ff00ffff00ff0000ff00ffffffffffff00ff00ffffffffff00ff00ffffffffffffffffff00ff0000000000
  | 0, 7 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fff00ff0000000000ff00ff000000000007070707070707070707070707070707ffff888888888888ffff888888888888ffff0000ffff0000f0f00000f0f00000ffffffffffffffffffff0000ffff000000000000000000000f0f0f0f0f0f0f0ffffffffffffffffffffff8f8f0f0f0f0
  | 0, 8 => 0xff00ff00ff00ff00fa00fa00fa00fa00ccccccccccccccccccccccccccccccccf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f888ff88ff88ff88ff88ff88ff88ff88fffffffffffffffffff0f0f0f0f000f000ffff000000000000ffff000000000000ffff8888ffff8888ffff8888ffff888800000000000000007777777777777777
  | 0, 9 => 0xc8c8c8c8fafafafac8c8c8c8fafafafafcfca8a8fcfca8a8fcfca8a8fcfca8a8ffffff00ffffff00cccccc00cccccc00aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf0f0f0f0f0f0f0f0f0fff0fff0fff0fff800f800f800f800f800f800f800f80000007777000077770000777700007777f0f0f0fff0f0f0fff0f0f0fff0f0f0ff
  | 0, 10 => 0xf0f0f0f0f0f0fffff0f0f0f0f0f0ffffffffffff00000000fffffafa00000000ff00ff00ff00ff00fc00fc00fc00fc00fffffcfcfffffcfcffffa8a8ffffa8a8ffffffffffff0000ffff8888ffff0000fffffffffffffffffffff8f8fffff8f80f0f0f0f0f000f000f0f0f0f0f000f000000ffff0000ffff0000888800008888
  | 0, 11 => 0xfffff0f0f0f0f0f0fffff0f0f0f0f0f0ffffff00ff00ff00ffffff00ff00ff008888888888ff88ff8888888888ff88ffffffffff88888888f8f8f8f8888888880f000f000f000f000f000f000f000f00ffffffffffffffffffff8888ffff8888fcfcfcfcfcfcfcfca8a8a8a8a8a8a8a8ffffaaaaffffaaaaffffaaaaffffaaaa
  | 0, 12 => 0xff00ff00ff00ff03ff03ff03ff03fffffffafafffffafafcfcf8f8fcfcf8f8888888ff888888ff888888ff888888fff0f0f000f0f0f000f0f0f000f0f0f000f0f0f0f0f0f00000f0f0f0f0f0f00000fffff800fffff800fffff800fffff800ffffccccffffccccaaaa8888aaaa8888f0fff0fff0fff0fff0fff0fff0fff0ff
  | 0, 13 => 0xff000000ff000000ff000000ff000000000000ff000000ff000000ff000000ff0000000000000000070707070707070788888888ffffffff88888888fffffffff0f0f0f0f0f0f0f0f000f000f000f000cc00cc00ff00ff00cc00cc00ff00ff00fafac8c8fafac8c8fafac8c8fafac8c8ffffff00ffffff00ffffaa00ffffaa00
  | 0, 14 => 0xffffffff000000008888888800000000fffffffffffffffff800f800f800f800fffff8f8fffff8f8fffff8f8fffff8f8ccffccffccffccff88aa88aa88aa88aaf0f0f080f0f0f080f0f0f080f0f0f080fffffffffffffffffcfcfcfcfcfcfcfcfffffffffffffffff888f888f888f888f0f0f0f0f000f000f0f0f0f0f000f000
  | 0, 15 => 0xff00ff00ff00ff00ff00fa00ff00fa00ff00ff00ff00ff00f000f000f000f00088ff88ff0000000088ff88ff00000000ff888888ff888888ff888888ff888888fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffffffffffffffffffffffff00000000ff008800ff008800ff008800ff008800fafafafafafafafac8c8c8c8c8c8c8c8
  | 1, 0 => 0xffffff00ffffff00f0f0f000f0f0f000fffffffff0f0f0f0fcfcfcfcf0f0f0f0fafafafafafafafafafafafafafafafaccff88aaccff88aaccff88aaccff88aaf0fff0fff0f0f0f0f0fff0fff0f0f0f0fffffffffffffffffcfca8a8fcfca8a8ffffffffffffffffffffccccccccccccfffffffffffffffff0f0f000f0f0f000
  | 1, 1 => 0xffffffff00000000f0f0f0f000000000fffffffffffffffff8f8f8f8000000000000000000ff00ff0000000000ff00ffffffffffffff0000f0f0f0f0f0f00000ffff8888ffff8888f8f88888f8f88888ffffffffffff0000ff00ff00ff000000f0fff0f0f0fff0f0f0fff0f0f0fff0f000000000000000000000777700007777
  | 1, 2 => 0x88ff88ff8888888888ff88ff88888888ffffaaaaffffaaaafcfca8a8fcfca8a8fffffffffffffffffff0fff0fff0fff0ff88ff88ff88ff88f888f888f888f88888888888ff88ff8888888888ff88ff88ffffffffff00ff00f0f0f0f0f000f000fffffafaf0f0f0f0fffffafaf0f0f0f0888888888f8f8f8f888888888f8f8f8f
  | 1, 3 => 0xffffffffffffffffff008800ff008800f0f0f0f0f0f0f0f0f080f080f080f080fffffffffffffffffffff0f0fffff0f0fffffffffffffffff0f0f0f0f0f00000aaaaaaaaffffffff88888888ccccccccaaaa8888ffffccccaaaa8888ffffccccffffccccffffccccffffccccffffccccff00ff00ff00ff00aa00aa00aa00aa00
  | 1, 4 => 0xfff0fff0fff0ffff0f0f0f0f0f08080f0f0f0f0f0f0808088888888ffff888888888888ffff8888888888888888888888ff88ff88ff88ffffffffffffffffffccccccccccccccccff00ff00ff00ff00cc00cc00cc00cc00888888888888ffff888888888888ffff88ff888888ff888888ff888888ff8888
  | 1, 5 => 0xffffffffffffffffff888888ff888888ffffffffffffffff0f000f000f000f00888888888888888888888888fffffffffffff8f8ffff0000fffff8f8ffff0000ffffff00ffff0000ffffff00ffff0000000000ff00ff00ff000000ff00ff00ff000007070000070700000707000007070f0f0f0f0f0f00000f0f0f0f0f0f0000
  | 1, 6 => 0x555555555555555500005555000055550000555500005555ffffffffffffffffff00ff00ff00ff00fa00fa00fa00fa00fa00fa00fa00fa0005050505050505050505050505050505f0f0f0f0f0fff0fff0f0f0f0f0fff0ff0f0f0f000f0f0f000f0f0f000f0f0f000f0f0f0f0f0f0f0f0f000f000f000f00
  | 1, 7 => 0xccccccccffffffffccccccccffffffffaaaaaaaaafafafafaaaaaaaaafafafaffffffcfcfffffcfcfffffcfcfffffcfcffffffffffffffffaaaaaaaaaaaaaaaaffffffff00000000cccccccc00000000fffffffffffffffffaaafaaafaaafaaaccffccffccffccffccffccffccffccffffffaaaa00000000ffffaaaa00000000
  | 1, 8 => 0xfffffffffffffffffafafafafafafafaffffcccc00000000ffffcccc00000000ffffaaaaaaaaaaaaffffaaaaaaaaaaaaccccccccffffccccccccccccffffccccccccccccccccccccccccccccfffffffffc00fc00fc00fc00fc00fc00fc00fc00aaaaaaaaffaaffaaaaaaaaaaffaaffaaffffffffffffffffffffaaaaaaaaaaaa
  | 1, 9 => 0xffffccccccccccccffffccccccccccccffaaaaaaffaaaaaaffaaaaaaffaaaaaafafafafa00000000fafafafa00000000ffffffffffffffffffffccccffffccccffffffffffffff00ffffffffffffff0003030303030303030303030303030303aaaaaaaaffffffffaaaaaaaaffffffff00000000000000003333333333333333
  | 1, 10 => 0xfffffffffffffffffffffcfcfffffcfcffffff00ffffff00ffffcc00ffffcc00fffffafafffffafafffffafafffffafafcfcfcfc00000000fcfcfcfc00000000fffffff0fffffff0fffffff0fffffff0fffff0f0fffff0f0fffff0f0fffff0f0ffffffffffff0000ffffaaaaffff0000ffccccccffccccccffccccccffcccccc
  | 1, 11 => 0xff00aa00ff00aa00ff00aa00ff00aa000000ffff0000ffff0000aaaa0000aaaaffffffffffffffffff00cc00ff00cc00ffffffff00000000aaaaaaaa00000000ffffffffffffffffffffaaaa00000000ffffaaaaffffaaaafafaaaaafafaaaaa00003333000033330000333300003333000000000000000000ff00ff00ff00ff
  | 1, 12 => 0x55550000555500000000ff00ff0000000000ff00ff00fff0fff0fff0fff0fff0fff0fff0fff0aaffaaffaaffaaffaaffaaffaaffaaff00ff000000ff000000ff000000ff0000fffffcfcffff0000fffffcfcffff0000fffffffff0f0f0f0fafafafaf0f0f0f0fffffffffffffffffafafafa00000000
  | 1, 13 => 0xccccccffccccccffccccccffccccccffaaffaaff00000000aaffaaff0000000000000000000000000505050505050505ffffffffaaaaaaaafafafafaaaaaaaaaffffff88ffffff88ffffff88ffffff88ccccccccccffccffccccccccccffccffaaaaaaaaaaaaaaaaaaffaaffaaffaaffffffffffffffffffffffffffffff0000
  | 1, 14 => 0xffff000000000000ffff00000000aaffaaaaaaffaaaaaaffaaaaaaffaaaaffffffff00000000fcfcfcfc00000000ffffffffffffffffffffaaaaffffaaaaff00ff00ff000000ff00ff00ff000000ffffffffffffffffffaaaaaaffaaaaaaffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0
  | 1, 15 => 0xffff000000000000ffff000000000505000005050000050500000505f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0ffffffffff000000ffffffffff000000fffffffffffffffffc00fc00fc00fc0000000000000000000000ffff0000ffffffaaffaaffaaffaafaaafaaafaaafaaaaaffaaffaaaaaaaaaaffaaffaaaaaaaa
  | 2, 0 => 0xff00ff0000000000ff00ff00000000ffffffffffff8888ffffffffffff8888ffffffffffffffffffffffffff00ff00fffffc00fffffc00fffffc00fffffc00fffffffff8f8f8f8fffffffff8f8f8f8aaaaaaaaaaaaffffaaaaaaaaaaaaffff000000000000000000000000fffffffffffffffffff0fff0fffffffffff0fff0
  | 2, 1 => 0xfffffffffafafafafffffffffafafafaffffffccffffffccffffffccffffffccffffffffffffffffffffffffaaaaaaaaffffffffffffffffffaaffaaffaaffaaffffffffffffaaaaffffffffffffaaaaffffffffffffffffff88ff88ff88ff880000ff000000ff000000ff000000ff00ffffffffffffffffffffffff88888888
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x181c0c00401014080040180802004
  | 5, 0, 0 => 0x40120502001400030907c0c0050006c0a0d060794001d0e06c0a0c5000240a1a0c80140003048602e005018240a160600180003028540c0050000c2809028014061304814240060000c1205088014001001824020050000c0405078014000e02834180050000c1205058014060a0481410006
  | 5, 0, 1 => 0xc5e2e150314002d0189012055000b45809028694001d0d814540c5000ac1205150014001d02834182950002424281180140003008340c0050000c12270b8014000313034180050007436050689540003120242e00500024241f118014001d1106c0a0d50000c12051080143a03100141a006
  | 5, 0, 2 => 0x74360d0605d4002c028680c0050000c4009090014002c01824020050000c12121b00140003048d41e005000c41230150314000304804100050000c12341500140609028cc1000600024022a1180140009190341800500024020d1180140031048c01a2550000c0a180300140003008a80c005
  | 5, 0, 3 => 0x304804760050000c5e3a040314000304804720050000c70090280140003048a86e005
  | 6, 0, 0 => 0xb012052288c00c00048141a49118018000304814900c0030000a0c1f818460060000c1205180344ac000491c544611801800030291454060030000609151102e0060000c12052183000c1d018240a0d0f801c001d2103418170030006241048f81a0060000c1205200fc00c00188247c0d128018002c018240a3d003000063c0481454006
  | 6, 0, 1 => 0xca6090283400c00048a818171180180003290240a0d003000060902830a20060000c0a0d0314000c000182436051503180003048041a2500300012050693c46006000b40609228342ec00018141a400300180009029381a230030000609238208c0060000c12122693000c00018240a0d060a58000304814960c00300006090292854006
  | 6, 0, 2 => 0x16812050688c00c001690412050688d80003178e8240c003000120506964460060000cb0092a83400c00018240a570600180000018901205002800ac09028a88c0060000c12080605c00c001680c12050691180003090302e06003000064104814720060000caa0d2601800c000800c120507801800032a0240a0d003000002c0481434005
  | 6, 0, 3 => 0xb43a420283418c00018240a611f80180009190348c4c00300012600605c460060000cbe090605c00c00018240a301503180003290240a2a0030000620048141a0060000c120f0685c00c001680cbc090683180031048f8540c003000060902834ba0060e80c12052503400e000190412052d8018000304814b82a003000060902894b6006
  | 6, 0, 4 => 0xb40609029a41ac00048148a2a11801800033402424460030000609078a82e0060000c122a2619c00c0018824602a231318000304814543d0030000609029981a0060000c12050699400c00018240a6412801800032c024aa2a0030000609028b8540c6000240a630608c00c0017824240c11801800032a8a898060030000662048141a006
  | 6, 0, 5 => 0xc0a251f81800c000e86c0a0d060018000302834d80600300006093911c1a006000b4065f0481418c0004848181711801800092a83498230030000609029c4100060000c0a700601800c00019bc1a0c3700180003048141a6d0030000609029b07e006000240a0d2008c00c00018bc126b060018002d01814240c03300012123513046006
  | 6, 0, 6 => 0xc0a0d3b81800c003d00c12050403180009029e41a230030000605069e00c006000240a0d3088c00c00018bc124a068018000304814ee3f0030000609029d81a0060000c82091505c00c0001824e4471500180075048141a230030000609069d02e0060000c1205151b400c000190412053980180003050240a2a003000062f1703418006
  | 6, 0, 7 => 0xc406092503400c0001824fe2a230018002d01824183f0bb00006053f0300c0060000c12053189400c00018bc12121280180003048149c2a0030000609069f42e006000b406093e0141ac000190412600b801800030481454490030000609300942e006000b412050903046c7a018240a4a06801c001d0d8348c4c0bb00006093d91c54006
  | 6, 0, 8 => 0xc14090284800c0001824360d0605d8000304814022a003000060902a190a0060000c120d4205c00c001680c12050d03580041048147e230030001205128fc460060000c12830605c00c001680c1a0c0b81980003228342e06003000060902a081a00600075021b0283498c0004814e00c118018000304815000c003000063c048342e006
  | 6, 0, 9 => 0xc12054603000c00018240a450c8018000304815162a0030000641048482e006018240a8a0683000e000182424250b80180009028a8d8230030005a03179bc1a0c6000b006750481400c00208141a06118018000304a24181700300062091803418006000141a250308c00c00018240a0d4400180003048150e0c0030000605069100c006
  | 6, 0, 10 => 0xc0a080601800c0001a4412053d801800030483072170030000a2a06018460060000c120506a4000c0004814fc0c118018002d018240a4a06b000200902a3c180060000c12050912400c001680c0a450681980003048151c0d003000123e068311a006000b40609069102ec00018248e461c8018002d018240a600630005a031e0240a0d6
  | 6, 0, 11 => 0xc12351503000c00019041205380018000304814e02500300006750481454006000b462091f03418c00048141a44118018000304815282a0030000605078340c0060000cb4090284800c001680c82090284980009028352623003000001d0d8141a0c50000c12011503400c00168241a0c0b88d80009228342e23003000060902a4818006
  | 6, 0, 12 => 0xb4060902830b6c00168240a450688d80003048352e17003000062f1d0208c4c60000c1205228e400c00018240a961500180003050241a170030005a03048141a3d60000c12053c8a800c00018240a1806801800030283c54060030008405068303c00600074f43a0283418c00018252a7e0600180003048141e7e0030001205091b046006
  | 6, 0, 13 => 0x6090907c00a00018240a9c06001800090283c1a23003000120506a6c46006000380a0d2313000c001680c1205320318002c018248a1700300006090685c920060000c183f0b81800c00018240a2a3600180009028353423003000060909030dc006000240a080608c00c0002848180611801800034c824249800300006090284880006
  | 6, 0, 14 => 0xc120506a8400c00018240a1230801800030483540170030001205078a8460060000cb4090685c00c00018141a1f030018002d01904120d0bb0002003048148a0060000c12054f83400c0001814340d0300180003029ac18060030000641028a80c0060000c12054f09400c001680c14090283580003208240a7e003000069d028ec18006
  | 6, 0, 15 => 0x24f8050688c00c000e9080a0d1280180003069102e06003000120506a94460060000c0a600601800c0001978120d128018002d1600c120522b0005a03048141a496000b40605060fc0cc031d0240a4a06801c0609028588c4c003800120d3605c460060000c120506a9000c000e86c0a0d5193180003092889806003000063a04814100c6
  | 6, 1, 0 => 0xb40609300302ec000181424250300180009029ac18230030008209028a8460060e80c12053f03000e00068302e0611801800030481454440030000624048141a006000b006090283c00c00018241a400b8018000304814246c003000120c1f85c460060000c12451505c00c0001814940d03001800030e0240a0c0030000641048154c006
  | 6, 1, 1 => 0x2424a22608c00c000197c1205128018000304814247700300006090283150006000bcde0d0608c00c000e9080a2a060018001b028348c4c0f300012050687c46006000c47c0d0601800c00168240a0d3608d8002d018240a630630005a0317824240c60000cbc091503000c00018240a0c538018001d0e06c0a4626300006410481410006
  | 6, 1, 2 => 0xc120d062a800c0004814940d1180180003110240a0d0030005a05068300c236000148a0d0308c00c0004834881711801800030e0243605063000120530030460060000c120d3085c00c00018141839030018000001824020d0028000605068f40c006000b41205060fc46c00018240a0d548018000317824e00c0030000675048342e006
  | 6, 1, 3 => 0xc82091f85c00c1d018bc820506801c000301014540c0030000609128fc2e0060000c120d3605c00c001680cea090283583a0304814100c00380082090284846006000240a121288c00c000182812051f80180003559040a0d00300006090281054006000240a0d1408c00c000000c1201150014002d01824240c0bb00006050616c0c006
  | 6, 1, 4 => 0xb40609029c018c0001824f805150018000304834ee170030000613048141a0060000c120506ab400c0001888121b02835800090283072230030000609028fc92006000240a0d1e88c00c000190412053580180003560240a0d00300006410685c0c0060000c1a250b81800c000000c12050c0014002d018240a7906b000062f049f818006
  | 6, 1, 5 => 0x240a640608c00c00018240a6012801800030481418b1003000062a0605c0c0060000c1205062c000c00018255e0506801800032d0240a3f0030005a03208240a3f6000b4060902834d8c00018240a0c570018002c018240a4a003074063a02848180070000c5e6f0689400c001600c0a450300180003130348c4c00300012050616c46006
  | 6, 1, 6 => 0x241a250b88c00c00018241e011500180003178b85446263000062f378a8180060000cc00c0b81800c000e86c0a2a231318000304815640c00300006090d8141a256000240a6c1f88c00c000e8141a46260a580003048141e39003000065a028340c006000b40641028340cc00018240a1a1500180003208240a600030000609078041a006
  | 6, 1, 7 => 0xc1205078ec00c00018bc12080600180005069b00c2300300082090685c46006
  | 7, 0, 0 => 0xc12055d0208c007000241ab92605c4600700000064104814240060000d7009069182e007000b4060902918985b7000000609028484a0060000c1205232dc7e007000740609028a8180070000c0a8506a8c0c0070000c1285151182e0070000c1205091196c00700000120d0605c460060000d6a05068300c0070000d2209028348c0070e80c12055a0348c008000b40609028348cb37
  | 7, 0, 1 => 0xc121223130dc0070000c120506b0c980070000c125515034980070000c5e0961034980070000c0a0d232dc0c007000240a082313046007000240a0d23304460070000c1205078344a00700014244626018460070000062091f034180060000d80090d8141a467000241abf2605c46007000c40609068302e0070000c1205069197c0070000d7a0902835780070000c12055d9307e007
  | 7, 0, 2 => 0xc1205233247e0070000cb009230fc2e007000240a0d26320460070000d320902a14540070000c12c7238348c0070000cb00902835760070000d8c09029307e007000b406c5048141a467000b40609029908c4c70000c1205068311a0070000c8c4c1f85c0c0070000c0a0d5d9300c007000240a125193046007001e8063a048141a0c70016012050911846007000240a0d6213046007
  | 7, 0, 3 => 0xc1aa32605c0c007000c4060961034980070000c0a0d233240c0070000cb00d2305c0c0070000d9809029307e0070032c0609028341800700000060902830720060000cb009029c81a0070000c1205092fc980070000c0a72069300c0070000d3a051d91898007000000609028347a006000b4062f048141a0c70000c5e09029141a0070000c12a3260fc2e007000240a0d2632846007
  | 7, 0, 4 => 0xc0a72151300c0070000da209028348c0070000c12d0028a8980070000c1205391f8980070000d9805069300c007000b406b8048141a4670000d9e09028a8980070000c12c7238a88c00700000060902830b60060000c120506a8d920070000cb00906a8c2e007000240a0d5113046007000259c050691846007000005a09028341823600000120522834460060000d320902b341a007
  | 7, 0, 5 => 0x1e80641048141a0070000da60902834180070000c7409028208c4c7000b4060902b341a467000256a050683046007000150a0d23018460070000cb009029c8540070000da409068302e007000b4120506afc982370000c1205060fc46007000b46203048141a0c7000c40609029141a0070000d8c090283578007000b00605068300c007002f4120506930460070000d9858048141a007
  | 7, 0, 6 => 0x6090911930006000b40658048148c3f70000dac0902834980070000daa09069182e0070000c0a7b151300c007000b40609028341817700074060902848180070000c0a0d06018460070000d320902af07e007000b40605231307e067000240a8506a8c4600700000060902990180060000cea09029141a0070000d3209151302e0070000c5e6f06a8c980070000c0ad4069300c007
  | 7, 0, 7 => 0xb40658028348c0670000c120d2305d6c0070000c12056d0a88c0070000c12056a035780070000c125506a8c980070000c380902918980070000c12053028c980070000c120542835b20070000c120506831b00070000d320506af00c0070000c1205428357e0070000cb009029808c007000b406093d8349817700000060a048141a0060000dae0902834980070000c0a60231300c007
  | 7, 0, 8 => 0x348c4c0b818460070000c0a3e068300c0070000c121b02835464c7000240a7206930460070000cbc0902834180070000c7409028307e0070000c0a0d23019bc0070000c0a0d232600c0070000c12056e834980070000c12053d835b8007000000641048342e0060000db609028348c007000000609068942e006000000609238348c0060000d3209301302e007000248c4c1f85c46007
  | 7, 0, 9 => 0xdc40902834980070000c1205708348c0070000c7405068300c0070000c1205231314e0070000d3a0902834180070000c1205700348c007000b406093011898177000241aa32605c46007000b406d2048141a0c700160120d2305c46007000c4f4090283418007000240a6b2313046007000b4060902b7c1a467000b4060902b081a4c70000dae09028a8980070e80c12053f11898008
  | 7, 0, 10 => 0x74840515118980070000c0a2a068300c007000b406d5048141a467000000609029381a0060000c120d0605dc600700330120506930460070000c1242028344a007002641205260fc46007000c47c0d231300c007000005803048148a006000b406090298c8c4c70000006090283492006000000605060fc0c006000b4062f048488c4c7000000609238a88c0060000cbc091511898007
  | 7, 0, 11 => 0xd3a09028a818007000000609150302e006000240a0d0601846007000240a2a2332446007002640a0d26018460070000d320902835c80070000dca05068300c0070000c12052313150007000240a7b06b2446007000bcde0d2313046007000c4123e06a8c98007000b012050683046007000240a7215130460070000c122a233902e0070000c120d5f9302e007000c4b0091f0348c007
  | 7, 0, 12 => 0x240a60231304600700000065a048141a0060000c0a0d232cc0c0070000c0a46260e40c007000005a03208240a0d600000060902834b2006000240a7b15130460070000c1205151f8180070000c120506919d2007003a006090283418007000b41205231307e2370000d3209091302e0070000c120506919ce007000240a0d0608dcc00700264b0090283446007000b40609028348cb67
  | 7, 0, 13 => 0xcb00902918b60070000c1242028a818007000b406090911898177000000609300302e006000b4b009028348c2370000c0a462616c0c0070000c120d23131540070000c120506ba8980070000d320902ad01a0070000c120506a8d660070000c1295028341800700264120506af046007000b40a0d231300c2370000cb0090291872007000b40609028348ce470000c38090d8148c4c7
  | 7, 0, 14 => 0x6090291454006000e8120506830460070e80c120504118980080000c1295028a818007001e806090284818007000b40609028357e4c70000c120509119b80070000c5e09028307e007000c40609029c0180070000c12051513194007000001205069b0460060000006090298c18006000740609068302e00700000062f04848180060000c120551930b60070000c82095a8141a007
  | 7, 0, 15 => 0x25ca0506830460070000d7a09028a8980070000c5e093f118980070000006090283480006000240a2a06830460070000c120506919da0070000d3209428342e0070000c04051511898007000b4069904814244c70000c1205760a88c007000001205060fc460060000c12b5029ac180070000c5e05068300c0070000d8a0902835460070000c12053228c980070000dd641048141a007
  | 7, 1, 0 => 0xc12053d8356e0070000c120515119da0070e80c120506a8898008000240a46260e4460070000d9e09069302e007000141abf2601846007000b43a03048141a0c7000740609029141a007000c40605068300c007000000609090302e006000240a122332446007000240abf260fc460070000c120d233b82e007000240a6f0683046007000c40609028307e007000000a0d0601846006
  | 7, 1, 1 => 0xc1205078a81a007000240a0d5faf0460070000c5e3a02834180070000c0aa3260fc0c0070000c1205068940c0070e80c12b502834180080000c1205231315c007000000675048141a0060e80c740509118980080000c0a0d0605c0c007000b00641048141a007000240a462616c46007000b40609029c08c4c7000b00609028344a00700160120506afc460070007406090298c18007
  | 7, 1, 2 => 0xde20902834180070000c12051511992007000240a6423130460070000d8c09028a898007000000609029e41a006003c0060902834180070000c120523131620070000c54462605c0c0070000c1205231316000700000060902834c20060000c82090283446007000b40699048150a0d70000c120506894460070000c120506bbc980070000cf60d2605c0c0070000c12050913190007
  | 7, 1, 3 => 0xc12056f83546007000b40609680141a4c70000c5e6f15118980070000d3209029f8980070000cc0462605c0c007000b00609028a8180070000c1205079141a0070000c120d233702e00700074f40902834180070000c120559118980070000c0ac2069300c0070e80c120579834180080000c127b06af02e007000005a0304814240c6000bc120506830460070000c12f2028348c007
  | 7, 1, 4 => 0xc1205230fd6c0070000d32580481454007000240a0d35130460070000c12056a0a8980070000c1260519302e0070000c5e0904118980070000c12b502848180070000c1205150300c0070000c12057a8a898007000000609029c0180060000d3205151300c0070000d98f4048141a0070000c8209028f81a007001e80609068302e0070000de809029ec1a0070000c12051f0344a007
  | 7, 1, 5 => 0xc12052411898007000148c4c1f818460070000c120d233d82e0070000c8209028a81a00700074840d231302e007000b406053d83498067000000641048147e006000000609028947e006000c4120506830460070000c823a048141a0070000c12056103578007000b4069904834981770000c120531a8c9800700000060902834d80060000c5e090928c980070000c12051503046007
  | 7, 1, 6 => 0x24f60d2605c460070000c0a0d233900c0070000c12057c8a88c007000240aa3260fc460070000c121b028a88c4c70000c120d233e02e0070000c120506a8d6c007000000641028340c0060000c0a0d06019ee0070000c8209728141a0070000c1205378344a007000000605068940c0060000c12e5028344a007000240a0d0605c460070000c120506918982970000c12052591898007
  | 7, 1, 7 => 0xc12052b918980070000d320906b902e007001e80609029141a00700000060902834ee0060000d8c0902848980070000c1208231302e007000141aa326018460070000c24462605c0c0070000c120506a8dc80070000c12053931c1a0070000c120506831f40070002454462605c460070000c12051f0a8180070000cb441048141a0070000cb409028344a0070000c120523130a2007
  | 7, 1, 8 => 0xcb009028357e007000000609029f81800600348120506830460070000c120539130720070000d98090284898007000240adf06918460070000c120d263202e007000240ac20693046007000b4065e048348c4c7000c4123e15118980070000c1242068302e0070000c5e095a834180070000c12057d834980070000c1212519302e0070000c120506830320070000c5e3a0911898007
  | 7, 1, 9 => 0x5a030483418176000000609228342e0060000d320902820980070000c1205170a88c4c7000240a632313046007000bc1212231304600700264120515130460070000c1205378a818007000b4060906919c8177000000605150300c0060000c12e5028a818007000b43a42028348c4c70000c12053931c5400700024c0462605c460070000cbe09231302e0070000c1205180a88c4c7
  | 7, 1, 10 => 0xd8c0902a141a00700000120506894460060000c12b5068302e0070000d32090284978007000b4060509118980670000006090283488006000240a0d232d846007000b412053d83498237000740609028307e0070000c12053db1c540070000c5e41048141a0070000c5e09028344a0070000c12050903046007000c406095a834180070000c12053d93072007003f006090283418007
  | 7, 1, 11 => 0xcea41048141a00700074360506918980070000c12053828c98007000003a420283418006000b4065f048148c4c70002424462605c46007000c40641048141a007000c40609028344a0070000cde0d23130dc00700000065e0483418006000240a0d2339046007000b40609210141a0c70000c120506919fc007000740605068300c0070000c12057ea8c980070000082090283446006
  | 7, 1, 12 => 0xc12b5029141a0070000d3209028356e0070000006090282018006000000605090300c0060000d560902834180070000012051503046006000b006d204814180070000c1272069302e007000240a0d0608dfe0070000c12050683072007000005a03048148a0d60000c8209028342e0070000c1205068942e0070000c5e09028a8180070000c5e2e06918980070000c74090284818007
  | 7, 1, 13 => 0xda409028344a00700000065f0481418006000b00609068302e0070000c1272151302e0070000006090283c1a0060000c121b02834180070000d02090283498007001e80609028208c4c70e80c5e0902834180080000d9809069302e0070000c12051503072007000c40609028a8180070000c1205068320200700400060902834180070000c1205238a88c00700074063a0283418007
  | 7, 1, 14 => 0x6090283c54006000240a7023130460070000c1205150ec180070000e080902834980070000c12d002835780070000c120d0605c46007000b40609231307e1770040c0609029141a0070000c0a7e231300c0070000d3258048342e00700074120506830460070000c120d0605c0c0070000c1205150302e0070000c1205068303c0070000c12050691a04007000b412050911898237
  | 7, 1, 15 => 0xda409028a8180070000c120543918980070000c12056f8a88c0070000c1205610a8980070000c121b06918981770000c120517034180070000c5e09028481800700264120542834460070000c1283231302e007001e80609028307e0070000c12051803418007004180641048141a007000b4060d231302e067000400609028341800700414060902834180070e8c406090283418008
  | 7, 2, 0 => 0xc120522834460070000cbc0906a8c98007000b406992c0240a0d7000000609060fc2e006000b4060902834180670000c7409068302e0070000c120d0605e0e007018240a8a06918980080000006093e0141a006000b4062f378348c4c70000012050903046006000b45803048141a0c7000400609028a8180070000c1289231302e007000c412300691898007001e80605068300c007
  | 7, 2, 1 => 0x4012054791898007000000609029ac1800600000064104814540060000c120506830dc007000247c0d231311a00700000060d0605c0c0060000c120d51b902e0070000c1205151196c00700074840506a8c980070000d32090283530007000b40609029808c4c70000c122a068302e0070000c120546118980070000c1a467205c0c007000c406090284818007000b406090283418237
  | 7, 2, 2 => 0x3a1b028348c4c6000b4120d231302e2370000c12054911898007000b40609028f81a0c70000cb43a048141a0070000c0a08231300c007000000609028343e0060000c1246260e42e0070000c12051523c180070000c5e09029901800700014544626018460070000c120515119c80070000c0a0d0601a12007000240a7e2313046007000000609028681a006004200609028344a007
  | 7, 2, 3 => 0xc12351511898007000000609069102e0060000c130a028344a0070000cbe0902a8c980070000006090298018006000c4062f0483418007001e81205068304600700000063c048141a0060000cb0090283594007000b462091f0348c4c7000005a0304814183f6000740641048141a007000740609028344a0070000c7409029141a00700000062f37834180060000c0a12519300c007
  | 7, 2, 4 => 0x6090d8141a0c60000c5e09068302e007001080a0d231303c00700074f43a028348c4c70000c12b5028307e0070000c12953f11898007000000609029281a006000b40609029bc1a0c7000005a030283418066000000605228340c006000b40609728141a0c7
  | 8, 0, 0 => 0x609680141a4c0038000609028348c4c7d0020000001b3c12050693000e00018240a3e15118980080000c1205390a81a4c00400216032c0240a0d23002000001680c1205428348ce0000000060902848180060000c0a0d231300cf7004000f4034c8240a0d2600200009028348c4c0b88c010000000d320902a141a0070000da409028348cbc0040006209028348c4c11802000030481454462608c01000018240a7b0693046008
  | 8, 0, 1 => 0x3f00609028348c4c004000002d018241a462605dc00000196012051511800e00018240a6f15118980080000006051511898060038000609728145446260020000001814f60d2601800e000000c12053f1189800700348120506918982300400000034c8241a4c0b801c0003049081a462605c01000018256a05428348c0080000c5e095a8348c4c0040000609028348c4c0c80200003660e812050693001000018e812053d83498008
  | 8, 0, 2 => 0x3a42028348c4c0038000609029c81aa326002000001680d32090283498e000e80c120506a8c9800800000065e048348c4c0038000609860141a465e0020001d01960120506918010001680c1242028348c4c800074060506918980600400006095a8348c4c0b802000003d00c12050683000e000000c120506919b800700074060902918983f004000000304814f60d5e001c00030481424462608c010001880c12b50691898008
  | 8, 0, 3 => 0x60509118980600380006ab048141a4626002000000481454462608c00e001600da40902918980080000daa58048141a460040000009029ec1a4c11801c0009028348c4c11bfc0100001b30120506a8c980080000c1205069189839004000069904ad40a0d26002000000000c120d0605c00c00018bc120515118980080000c7409028488c4c0040000009028348cc911801c0003178240a7b06930010000000c120d233902e007
  | 8, 0, 4 => 0xb006090691898170040000003048141a4c65001c0000018240a0d2632000e0001824360506918980080e80c5e09028348c4c0048000609028a88c4c1c80200031018240a2a23130010000000c124202834180070000c12050691899010040020003048141a462600200000018240a125193000e000e80c74050691898008000c40609029ec1a4c00400000032c0240a1223001c010d018240a0d232f0010000000c12050411898007
  | 8, 0, 5 => 0xb00699048141a4c0040000609028c01a46260020000001af412050693000e000800c12050691898008004140609028348c4c0040746203048141a46260024000304814543b23130010000000c120506a889800700000002d018240a0d063000060906918981711802000000000c12052283400c000e8240a0d23130460080000c120d231302e060040000609028a88c4c0b80200003048141a4626078010000000cbe090291898007
  | 8, 0, 6 => 0xc40609028488c4c0040005a03048141a462608e00000018248c4c1f85c00e001680c120506918980680000c7409069189817004000060906918981783802000000481424462608c00e00168b00609028348c4c8000400609028a88c4c004000f403028348c4c03002000034c8240a0d2608c0100001b48120515118980080000c1205170348c4c004000062f0481424462600200000018256a050683000e003d00c1205231307e008
  | 8, 0, 7 => 0xd3209028a81a4c0040005a03048147c0d231320000001b3012050693000e000000d3209029307e0070000c12051523c8c4c004000062f04814c84626002000034c8e812050693001000018141a462601a1200800000060906a8c98170038000003048141a4664801c000001b1812050693000e00018240a0d23130dc0080000d3209028f81a4c004000000306918981703001c0000018240a720693000e0001824540d231302e008
  | 8, 0, 8 => 0xc4062f048348c4c004000f409028348c4c1180200000018240a7b1513000e000000c12050683046007000005a03048148c4c1fb80000034c960120506801c0003049080a0d51930010000000c12056a034980070000d7a09029ec1a4c0040000003048141a0c03001c000001a640a0d2601800e0001c39320902834980080000d3209728141a4c0040000003179bc1a4626001c00001600c12050683000e000000c1205390a898007
  | 8, 0, 9 => 0xc4060906918981700400000031d0240a0d06001c000304814e47b06930010000e80c12051511898008000740609029ec1a4c004000000906918981711801c0000018240a3e0683000e0001ad40a0d231300c0080000006090d8141a46263800062f048348c4c0b8020000304ad40a46260fc010001680c1205378348c4c8000000699048141abc003800002d018141a4626019c002d01825ca0506918990000000c12053011898007
  | 8, 0, 10 => 0x60902918985b003800002d048141a462608dc003101a64120506930010006580c120506918980080000006090291898390038005a03178240a0d23132000004c8240a0d2608c00e000000c12053783418007000000003028341806003000000304b940a0d06001c0003048141a4626234010003d00c7409028348c4c8000000609028a81a0c0038000031048f81a4626001c000317a6412050693001000000000609028307e006
  | 8, 0, 11 => 0x90283418230030000609028348c4c6c00200003048141aa32608c010000000c5e090283418007000b40609028348c4c0bc000060902835464c030020001d018240a122313001000018141a462601846008000b0060902835464c00400006d3048141a4626002000095a8141a462608c0100001b48120d231302e0080000c1205231307e230040005a31018240a0d231320002c018141a46260180100001a641205069302e008
  | 8, 0, 12 => 0x60902a8c983f0038000605150348c4c0300200003048348c4c0bb8c010000000c1205068302e007000000605231307e06003800063a028348c4c030020010f018240a85069180100001a74120506918980080000c12051f035464c0040005a03690240a0d23132000313d0240a0d2313001000000c4060902834180070000c0a3e069189806004000065e048141a46260020007a018240a7b0693001000018e81205231307e008
  | 8, 0, 13 => 0x6d2048141a0c00380006094a8141a462600200000018240adf0691800e000000c120561034980070000c1205151f88c4c004001d003048141a46260020000304814de0d51930010000000c0a0d519300c0070000c12e502835464c004000120506918982373002000034e8240a2a23130010000000c122a231302e007000240a0d231300c2300400006e5028348c4c030020000001824f60d2605c00e00160240a0d2313046008
  | 8, 0, 14 => 0xde858048141a46004000000001904120506801800000000c12050689400c00000240a46260fc460070000c12b5029ac8c4c004000062f028348c4c0300200000018240a0d232d800e001d0240a0d23130460080000c1295028a88c4c004000f4030481424462600200003178240a46260fc010001880c12053811898008000740609069189817004000000317824244626001c0003049080a2a23130010000000c1260231302e007
  | 8, 0, 15 => 0xe80c12b5028348c4c0048000000018240a2a0600180003028348c4c0b818010001880c120506a8c980080007406090298c8c4c0040005a1d018240a0d2313200031018141a462601801000000240a0d51930460070000006090911898170038001205378348c4c1180200031018240a46260fc01000000141a46260184600700025ca050691898230040000003048141a4672001c0003178240a0d519300100004814540d2313046008
  | 8, 1, 0 => 0x18256a0509118980080000c1205151189806004000f403048348c4c0b8020002c018240a2a23130010000e9e812050691898008000003a03048141a0c003874060902bcc1a4626002400001680c12050911898e00178240a0d23130460080000de209028348c4c004001e003048141a462600200003048141aa32605c01000018bc74050691898008
  | 9, 0, 0 => 0xc120515118980070000c12053d8349800701b4812050691898008018240a0d231302e0081880c12050691898008000240a0d2313046007018bc120506918980080000c120506a8c980070000cb009028348c007018240a6f06918980080000c0a0d231300c00701825ca050691898008018240a2a06918980080000c1205231307e007018e812050691898008018240a3e0691898008
  | 9, 0, 1 => 0x18240a0d2313046008018240a0d231300c0081600c120506918980080000006090283418006018256a050691898008000b40609028348c4c701824840506918980080000c120d231302e0073d00c120506918980080000c120509118980070e80c12050691898008
  | 10, 0, 0 => 0xc12050691898007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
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
  | 0, 0 => 0xfffc7fffffffffffff800000007fffc000003ff800003ffc00003fffe000000003fff80000000000000000000ffffffff000000000000000000000000000007ff80000000000000000000380000003fff1fffffe00000000000000000000
  | 0, 1 => 0xffffff001fffc0e00fffc0fffc7fffff80000000000000007ffffffc000007ff800003ffc03ffc1c01c0000380381c01c0181c018000fffffe0003ffff000ff000f800000000e00e0000000000000000000000000003fffffffc0001fffffe0000000000000001ffe0
  | 0, 2 => 0xffffff001fffff000fffff0000000000000000000000000000003fffffc007fff00003ffc03fff00000000038038000000001ffe0ffffff001c01c000000000000000000000000000000000007ff80003fffff8000ffffc003fc003ffffffffffffffe001ffe01ffe0
  | 0, 3 => 0xe0000000e00c7fffff80000000000000007fffc000003fffffffffffffffc0001fffffe003ffc00001ffe01ffe0ffffff00000000000000000000000000000fffe00000000000000003ffc00000003ffc003fc003fffe000003fff80001ffe01ffe0
  | 0, 4 => 0xfff000001fffff000fff00fff07fffff800ffffffff8000000003fffffc00700703803803038031ffe000003fff80001ffe01ffe0ffffff00000000ffffffffffffffffff800e00e070070060700600000000070070000000003ffc000000000000001ffffffffc018
  | 0, 5 => 0xffe00000ffffffffffffffffff800000007ff8000000000000003ffffffffffffffffffffffe001fffffffe001ffe01ffe0000000001fffc00000000000007fffff800fff000007ff807ff80000003fffffffffffffffffffe00000000000001ffe00001ffff
  | 0, 6 => 0xffffffffffffff1fffffff0003800000000000007007006070060000003ff80000000000003ffc000000000000001ffe00001fff8000000001c01c00000000000007ffffffff000000007ffff80000000003ffffffffffc00003ffffffffffffc00000000000000000
  | 0, 7 => 0xfffffe001fffff000ff000f8000007ff0000000000000000000007ffff8000fc7fc000fc000fc01c0000380381c01c0181c01800000000000000000fff0000007fffff800000007fffffff80000000003ff8007ffffc003fc003ffffffe003fff80001ffe01ffe0
  | 0, 8 => 0xf000000e3800000fffd7e07e0780fc0f87e07e0787e073fff800007fff03803fff03fff1fffffe003fffffc01fffffc018ffffff001ffe0000000000fff000000000000000000000000000380380000700703ffffffff8030000001ffc7fc7e3fe3fe7e3fe7
  | 0, 9 => 0xfffe38001f81c0e38fffccfffd71c700000e38e07e07fff871c60000003c0000003f03f03c3f039c71c701e38e399c71c7199c71afff000001fffff000ffffffff000000000000000700000007ffe07fc7ffff8ff8fc000000007fcffffffe003ffffe001ffe01ffe0
  | 0, 10 => 0xffffff001ffe00000fff00ffff800000078fffe60000000000000000003c0000003f0000003fff9ffff800038e381ffffffffc718000000001c01c0ffffffff00007fffff800fffe07ffffffffffe0000003ff8007ffffc00000003ffffffe0038038000000001c018
  | 0, 11 => 0xfff000001ffe00000fff00fff00000007ff000007ff800007fffffffffc00700703803fffff8031c01c00003fff81c01c0181c018000000ffe00000fff00000000fffffff800e00e07ffffffff0063ffff000071c7038038e3038e31c71c701e38e399ffffffffc71a
  | 0, 12 => 0xffffff0fffffff03ffffff0001ffff1c000fffe07e07fff87ffe3fffffc007fffff80380303803000000000000000001ffe01ffe0000000001ffe00000fff000000000000000000007ffffffffffe3f03f00007007038e38e3338031fffffe003ffffe001fffffffe0
  | 0, 13 => 0xfff0000000007fffff800fffff8000000000000000003ff8000fc7fc000fc000ffffffe00380381fffffffffffffff0000000000000000000fff0000000780000007ff800007fffff03800007e07038e3fff33f0300000001e000001ffffffffc71a
  | 0, 14 => 0x1c01c00000000000007fffff80000000700000007ffe3fff800007fff03fffffffffff1fffffe0038e399c01c7199c018e00000001c0000000fff00fff07ffffff80ffff87e07fff87fff3fffffc0070070380380303fff0000000003ffc0000000001ffe0
  | 0, 15 => 0xf000000fff00000fffd00000000000000000000007ff80000000007ffffc000000000001c01c0000380381fffc0181c018ffffc0f01ffff0fc0ffff0fffe7fffffffffffff800000000000000000000000003ffc000038031fffc70003f0381c01f8181f818
  | 1, 0 => 0xfff00fff07ff800780ffff80007ff807ff83fff8e03c7fff338e3fff33fff5c71c700038e399f81fffffc018fff000001fffff000fff00fff07fffff800e38e07e07fff871c63ffffffc07e07c3f03f03c3f039fffffe00000000001ffe01ffe0
  | 1, 1 => 0x1ffe000000000000007fffff800fffe00000000000003fffffc00000000003ffffc0000000000003ffc00001ffe000000e00e00001c01c0e00fffc0e00c0000007ff000007ff8000000003ffc000007ff800003fffffffc0000001ffc7fc7e000000003fe7
  | 1, 2 => 0xe00e00001fffffe00e00c0e00c71c71c000e38e07e07fff871c63fffffffffff803fffffc03ffffc01c0000380381c01c0181fff8e00e00001c01c0fffe00c0ffff800000000fff00000000007ff83ffc0003c7fff30003ffc03ffc1c01ffe00380381fffc01ffc01f
  | 1, 3 => 0xffffff00000000fff00000e00c7ff800000e0000000700007ff83fffffc007ff803ffffffffffc1fffffe003ffc00001ffe000000ffffff001c01c0fc0fc0f0fc0e7e07e0000e00e07ffffffffe073f03f03c07e07c3fffffffff0380000001e000001c7000001c71a
  | 1, 4 => 0xffffffffffffffff000ff00000000fff000007ff807000380380000700703ffffffff8031c01c00003fffffc01fffffc018fffffff01f81f0fc0fc0f0fc0e000000780000007e0000007e073fffffc0070070380380303ffffc01c0000380381c01fffffc018
  | 1, 5 => 0xffffff001c01c0fffe00c0e00c7ffffffff000007ff800000007f80380000700703fffffffffffe000000003fff81fffffffe0000000000ffe00000ffffffff00007fffff800fffff8007ffff800000007ffff8000fc00000000000e000001ffc003ffffe001fe0000
  | 1, 6 => 0xf0e38e331c71c7331c728e38e3f871c719800000000e397ffffffff800003ffc00003fffe0000001e000001c7000001fffa0001c7f0e000331c7000330002ffffff800fff000007fffffff80000003ff800003ffc003fc003e001fffffc00001ffe00000001f
  | 1, 7 => 0xfffffff01f81f0fffffffffffff1c7ff878e38e67fff1c7ff1c7fffff03c07fffc3fffffffffff9fffffe1e38e399c71c7199c71a000000f01f81f00000000000007fffff878e38e671c71c667ffebffffffc07ffffff03ffffff0380000001e38e398000000000000
  | 1, 8 => 0xffffff0f1fffcce38fffccfffd000000780fc0f800000000000038e38e03c71c7338e38e3338e35f81f81e03f03e1fffffffff81cfc0fc0f01f81f0ffffffffffff800000780000007e0000007fff38e38e03c71c733fff8e333fffffffffe1e38e399c71c7199c71a
  | 1, 9 => 0xfc0fc0f01f81f0fc0fc0f0fc0e71c71c078e38e67fff1c6671c680000003c7fff30000000000001ffffffe03f03e1fffffffff81c000000ffffffffffffffffffff80001f87f0000781f800078000ffffffc3c71c733fffffffffffe0000001fc0fc1e07e07e1e07e3
  | 1, 10 => 0xfffffff01ffff0fffffffffffe000000780000007ffffffffe073fff8e03c7fff33fffffffffff4000001e03fffe0000000000000fff000fffffe00fffffffffffffff800000fff007ffffffffff800000003c71c733fffffffc0001f81f81e03f03e1ffff81e1f81c
  | 1, 11 => 0xf000000fff00000e38d7fffff878e38e60000000071c6bffffffc0000003ffc00003f0380000001e38e398000000000000ffffff0f1c71cc00000000000071c71c078e38e671c7ffe671c680fc0fc3f81f83c000000000fc6000000003ffffe001ffffe0000
  | 1, 12 => 0xf0e38e33000000001c72800000000000007ff800007ffffffc003fffff803fffffc03fffffffffe1e3fffffc71fffffc71a00000000000000000fffff0000000000780ffff87fffffff80003ffc0003c7fff30003ffc03ffc1fffffe1e3fff98000000000000
  | 1, 13 => 0xfffffff01ffffffc0fc0f0fc0e000000078fffff8000000000000000003c38000cc71c000cc000bc71c701e3fff99c71c7199c71ae00e00fffc01c0fffffffffffffffffff80fc0f87e07fffffe0738e38e03c7fffff8e3fffff8e35fffffffffffffffffffffe0000
  | 1, 14 => 0xffffffff00000000000071c71c078e38e671c7fffff1c68000003c07fffc0000000000001fffffe1e38e399ffffffffc71a000000ffe00000fff0000000007fffff878e38e67fff1c6671c6bffffffff800003ffffffffffffffe001ffffffffffffffffffe0
  | 1, 15 => 0xffffffff00000000e3f87000198000000000017ffc000007e0000003f0003ffc0000001ffffffffffe000000000fffffff0000000fc000000fffe0000007fffffff800000007ffff8e38e03c71c7338e38e333fff5c71c701e3fffffc71c7199c71a
  | 2, 0 => 0x1fffff0000000000007007007ffffffffffffffff0063ffffffffffffffffc00003fffe000001e0000001fffffffffffcfffe00ffffffffe00fffc0fffc7fffff878e38e671c71c667fffc00000000000003ffffffffffffffe001fffffffffffffe01ffff
  | 2, 1 => 0xfffe38ffffffffe38fffccfffd7e07e07fffc0f87ffffffffffffffffffffffffff8e38e3338e35fffffffff8e399fffc7199ffffe38e38ffffffffffffffffe38d7ffffffffe00e07fff00607fffc000003ff80000000000003ffffffffffffffffffc01c0181c018
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x249249bba4924024924900ffffdb6db6dddb6db5000000006db7c924927ff924903ffc92403ffff249249777fffd4800924809248924924ffffffff4924925549242492492224924affffffff92480924926ee924903db492403ffffffffff11249255249249552497
  | 0, 1 => 0xffffffbbbfffeaf6dfffeaffff924924a224924aa492492ac925fffc00088fff800927ffc03ffc1c01c0022380381c01c0181c0180007ff8880002a924000aa000bc004002aae92eaa492492aa002124924911249257fffffffc9241ffffff556db6556db6db55fff7
  | 0, 2 => 0xdb6db6001b6dbf000db6ff00006db6db555b6d955b6db6d536d83ffedb6eefffda8927ffc03ffff493000eefb6faadb6db6abffe8ffffffdddf6dffdb6db6ffd24f92480011124900124924807ff80001b6d110000566d8002fc002fffffffffffffffffffffffffff
  | 0, 3 => 0x24924999840040f2420000f24f92492480000000000000004925f6db6dbfffffffffffffffdb6d1ffffffddffff7ffffffffffff7ffffffccdb6dbfdb6db6ff924bc92400199fffe02002492024920001b6c00000002490002a8002ffff249777fffd4c93ffe81ffe8
  | 0, 4 => 0xfff924333fffff649fff55fff4492492222924957ff9248012483fffffe667927abc93c93abc93ffff000eeffffaadb7ffeabffe86db6db00000000b6db6daab6dbffffffeeefb6fffdb7db7ff927edb6492eefb6fa992592503ffd0db6db7bb9a49abffffffffedbf
  | 0, 5 => 0x6db6dbffedb6d5ffffffffffffffffffe66924957ffdb6d55b6dc000001ddb6db55b6db6d55b6d1fff249fffffffedb7ffeabffe8924924ffffffff4924925549247fffffd55fff955b6fffd57ffdc000000cc92490092492401b6d049249222080081eda49201edbf
  | 0, 6 => 0xdb6db6445b6dbf092db6ff000036db6dccc60060792792757927c924927ff924903ffc92403fffe492493ffc92481ffe49201ffff924924bbbedbea4004004049242492497ff249202494925524922db6db7ffffffffffdb6d57ffffffffffffedb6d5b6d24955b6df
  | 0, 7 => 0xfffddc001ffdb6000ff000f8000007ff2492024900000249200007ff330000fc6d8000fc000fc01c00aaba4babd25d25abc01849249200092400b6dfffaa24907fffffe66db6dfffffffffdb6dc00000155000355248001540011ffffffffffffffffffffffffff
  | 0, 8 => 0x249249bfa49240f7d24900fffffe07e0788fc0f87e07e0787e073fff800ccffff03927fff03fff1f6df6c223edbffc01f6dffc018ffffffaabfff2ab6dfffaafffb8000002224924aa492492a80003a4ba4955749757ffffffff9270000000ccc36c2a1b61b62a1b60
  | 0, 9 => 0xfdbe18311f81c0e69fedc8fedd75d740298ebae87e4ffff873ce1b6db6fe6360343f93f93ebf93fc71c703e38e399c71c7199c71afff000223ffe95249fff55fff012490019924920724924807ffe05b45b6aa8b68a8000000006d8ffff248447ffe54493ffe01ffe0
  | 0, 10 => 0xfff249223ffe00249fff00fffbc924927fffffffa492492aa4920924927ee924903fb492403ffffffffa5aebefbebffffffffefbcdb6db6dddf6dffffffffff64947fffffffffffffffffffffffffc002db7770007ff6d800154003f6db6db332c92d400000001a49f
  | 0, 11 => 0xfff000667ffe956dbfff55fff0124924fff6db6afffb6daafffffa4ba4844700703803c93ab8031e49e49777fffd5c01d2581d258000249ddc00040db600000000fffffffeeefb6fffffffffffb6ffffff024c79e783c23cf383cf39d75d74bebaebbbffffffffcf3a
  | 0, 12 => 0xdb6db6045b6dbf012db6ff00007fff5d3d9fffec7f6ffffd7ffebc93c90447927ab803803038030db6000445b6c00493ffe01ffe0db6000223ffe00249fff006db036db493bb6db6afffffffffffe3f4bf4a54788793cf3cf3bbc239fffb6c447fff7e493fffffffe0
  | 0, 13 => 0x44400000fff24900249049249200092495000000000000000000111000054248000540001db7db622380381edbedbd5edbffff0002236da00249b6d00fff0124924f88240207f6924807f6fff4b840d47e97139e7fff33f270db6db7bf9a69abffffffffefbf
  | 0, 14 => 0x924924999e49ea4004004040047fffffdddb6db57b6db6d57fffffffa49ddffff57fffffffffff1fedfed223cd3dde01e69dde01cedb000223db600249fff00fff07ffffffddffffd7f6ffffd7fffffffffeeefb6fabdb7db7abffff6da000447ffc00492db601ffe0
  | 0, 15 => 0x249249ffe49240fff24900ffff924924d55249005b6924807ffde492490447db7fd001249550011c01c00aab80381fffc9381c938ffffc0f33ffff0fc9ffff0fffe7fffffffffffffedb6db7fedb7c80080155100103ffc924039271fffc70723f9391cc1fc991fc9a
  | 1, 0 => 0x6db6dbaaadb600b6dfffaafffbfffc927ddffffd364fffa87ffa3fff8e0fcffff339e7fff33fff5d65d64a23acbbbf81fedffc818fff924223fffbf249fff55fff07fffffedcfbefd7f6ffffd7befffffffff77fb7fffdbfdbfff93fffffff557ffe556dbfff55fff7
  | 1, 1 => 0x924924aabfff2a0004920049207fffffdddffff56926db756db7d24924800000000002492a80001b6db6d557ffe556dbfff54db60e92e92111d25c0f6dfffeae49c6db6db7ffb6db57ffdb6d536da3ffd24888fffa54927fffffffc000000044412400000000001240
  | 1, 2 => 0xf24f24111f6dffe00e92d5e00c75d75d2d8ebaec7f6ffffd73cebfffffffffffdabfffffeabffffc93c9377792781edbc9381ffffe49e49111c01c0f6de49c0f6dfdb6db6d55fff955b6b6d807ffdfffe081fdffff75b6fffd57ffd1c01db622380381e49c01d5c01f
  | 1, 3 => 0xffffffddd6496afffb6daaf6dffff800111f6d00124fb6807ff83ffffffbbfffeffffffffffffefffffff557ffe556dbfff55fff7efbefb191c41c8f64f64eaf64ff697690a8e10e27befbef77a4f3f4bf4bd57e97d7fffffffff2784924933f082081e7841001e79f
  | 1, 4 => 0x554924d54924925500047db000111fff00124fff8076d83a4ba4844700703db7db7ab9271c01c00223a4babc01d25abc018fffffff99fc9fafe4fe4fafe4f924924fcc240207f2120007f27f9279244470070380380303c93fd25d24223a4babc01f6dffc018
  | 1, 5 => 0xffffffddde49eaffff6deaf6dfffffffeee924b56db492554927f80380044700703927927039271b6d924eeffffabfffffffedb68492492ffedb6d5ffffffff6db46db6db0009249500049255000000005b6220000a800000000000e001b6dbb8003ffb6c001fe0008
  | 1, 6 => 0x606186110c30c3110c300a28a2d0514511000000000c317ffffffffdb6dabffedb6abfffe4924107e492481cf249201fffa0001c7c0c00033186000330002fffa49111fff00124fffd57ff80001b6f770003576d8003fc003e001fffbb8002d5b6c00154001f
  | 1, 7 => 0xfdbfdbf11f81f0fedfedfafedff1c77d8f8e38e679e71c7771c7fffff4bddffffd7fffffffffff9ffffff3f3cf3dde79e79dde79f924924f99fc9fa4804805048047fffffdfdf7df77befbef77fffffdbfdbc47fb7fff03fdbfff039041040bebaebba924924aa8208
  | 1, 8 => 0xffffffbfbfffeef7dfffeeffffc804807aafd2faa492492aa40238e38e17d75d777aebaeb778e35fa5fa5e23f03e1fdbfdbf5f93cfc0fc0f11f81f0fc9fc9f0fc9e124920799249207e4924807fff39e79e47c71c733df79e733df7fffffffbfbefbfff7df7dffe79f
  | 1, 9 => 0xfc0fc0f55fa5f5fd2fd2f5fc0e71c71c2fae38e67fff3ce673cea492080fcffff31041249112491fffffffbbfdbfffffffffffdbfffffffffffffffffffffffffff80001f8660000781b000078000fbefbec7c71c733df7df7bbdf7e0000000cc06c0a0360360a0360
  | 1, 10 => 0xffffffffffffffffffffffffffb6db6dfee6d26affffffffff6fffffae9fdffff77fffffffffff5249201e67fffe0900924a09248fff6dbfffffed5fffffffffffffffa49333fff4afffffffffff836db6db7f7df7fffffffffd9651f81f81eabf03e1ffff93e1f93c
  | 1, 11 => 0x2082085f441040fff24900e79d5b6db6cdcb2cb50000000069a7ffffffff75b25abffedb6abfb7f2492493f3cf3dc820820888208ffffffdfdf7dffdb6db6ffd34ff5d75d0f8ebae67beffff773ce80b40b42a816828000000000d860000000012492a000924aa0000
  | 1, 12 => 0x20208200000000000820124924800000005b6924805b6dfffc927fffff903fffffc03fffff7df7c3e3efbffc71f7dffc71a49249200092495000db6ff00006db6c97bbffffaffffffffb6da3ffe492feffffb9967ffd13ffd1ffffff7f7fffdda69b6dddb6df
  | 1, 13 => 0xfe4fe4f11fc9fafc0fc0f0fc0e4924920f8fbeffa082492aa082000000101000044208000440001e79e797f7fffddc71d7599d75aedbedbfffdb7d5fffffffffffffe97e9788fc0f87e07f27d7e0738e38e07c75d7778e3aeb778e35ffffffffffffffffffffffffff
  | 1, 14 => 0x924924bbb6db6a00000000492475d75d0f8ebaeef1c7df7ff1c6a492493eeffffe9201249412491ffffffbfbefbffffffffffefbf000000ffe49240fff249006db47fffffefef3cf77fffbef77befffffffffffffffffffffffffffffffb6dffffffffffffffffffe8
  | 1, 15 => 0x49249200000000b6db6daa24900000a2c04000110000000000017ffc00088ff6800927fb403ffc1249249ffffffffffedb6aadb68fffffffbb6db6afedb6daaffff8000001992492000000000249239e79e6fef3cf33df79e733ffffe79e783e3efbffc71d75bbc71a
  | 2, 0 => 0x924924001b6dbf0004925500007db7db7ffffffffffffffff6de3fffffffffffffffffffffffffedb6da5eedb6dabfffffffffffcffff24ffffffffedbfffd5fffc73cf3c8f8e38e671c71c6679e7c00000000000000924924009241fff6dbfffffffffffffeabffff
  | 2, 1 => 0xffff3cffffffffefbfffddfffd7edfedffffdbfafffffffffffffffffffffffffffefbefbffefbffffffffffdf7ddfffefbddfffffbefbeffffffffffffffffefbd7fffffffff6df57fffb6f57fffc924926ee924900000000036dbffffffffffffffff6df6dfff6df
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 105 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 105 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 272 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 272 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 272 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 272 then wireAt i else 0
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
  | 4 => 2
  | 5 => 68
  | 6 => 907
  | 7 => 1501
  | 8 => 630
  | 9 => 27
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd041269ea897b638
  | 5, 0 => 0xe6d6da50e1f716a9e071f297dfb19af4dfa3891addb0a34fdc9fbf99db69505ad916e69bd815976ed5a128f5d1223cabcbf77c3fcb015921c59b6fcbc15786ecbeef7004bdee6ba2bd987a6aad64b822a846d8eca7d2df50a747ac1ca22fd2fda2020592a0acc73f96e17505955d1a1b8eeee1778aa6828a8557319b8436275b7ecbeba578002c0671b353e26c51a6b46b511b9e69ccc43c69c89d326147c0dc5c95808e564f2067546e87ba4d5434a944c5d5a04264d8c040313f503e6c19493dd4c88d3661107c35f76c513554018531e509702c2ee2792ab40c32291163f7258edad824aaa8ec21197db61e13711514c2bcfa0fc237070ea236bf026829bf
  | 5, 1 => 0xf8f450a9f7c83a92ebe7553deb81f6c7
  | 6, 0 => 0x1099bfb810591da6101efd130f6732400f41b4830f3813660e5d615e0dd0a1e10daac4780d45d7ba0d3a9a2a0d294aa20d24bc520d0e64890cf48d000cb7b4050c9febdc0c9db4bc0bed24db0bda01e70ba442af0aee2d0a09bb93ca09936b7808e5d9ee08c57ed508a93661084082b50836f620080ef68707fae19b07efa62307dc9dab07db334a0717e34a0699c9c9065fbd25065054100636b03006366b8c059efa37056a8f6705220cd504ef8031049479be045094e8041daba603f873eb03e66460035bda6f033c78b302bf9df502823740024113da0236d213022d101402200d0f01fd056d01dd052301b316ea018b67dd0185147b01616d23013b3499
  | 6, 1 => 0x1df0fe841da913511da0ce641d77c9261d3bd0931d38c0521d3236461cdd7e641c6b1cdc1c6ac8581c4e70da1c3d90141bd6a9a81ba1e3591ba1b8451b8ddc0c1b03a3331aa84e051a81f3db1a80d9191a7905a31a3e59c21a22b07619bc2e6e19b228fa19aaaadc1994d0331966e1151937a8c118c8b725189a69f4188f34ba18894d1418792c7c187676a2183f91e017f86f32178ef59d1756b9c816e0c53516b8d68a16b62c4516ab316316545d691635af8815dc5ead158c861b156224d814f57b4d149fd65a14833b6d14656c991452d02913d9206112bb584d1273cb6611d4b480119564fd1195203c1147f98c113ae45c113491f910d11ae7109ebe31
  | 6, 2 => 0x2dc7049b2d6ea3ec2d5e20ca2d45fb2d2d0899452cb77e5a2ca67cb02c9cef772c5c186f2c2abb132c168bb82bda9e992bd108bf2b7907b32b5b05132b3b52f42b1442022b0421482aeab2002aa2ddd82a1a8063299f610e28e4b49528e0fd32288c250b288389e327a3027526f74afb2695032d260832e825e0652525a92bdd257f6a9d24fe15e924fdaf6d24e8873124c4789b24538e0c24336ae123c182a423acf11d23985f60233b4ce32324eae02301e8df2281a701227dd52f222eeaf02191c7fd2163161721514621209eaf1420646ae12046f4d32000dd921ff19ae71fd20a931fac36e91f64f9e21f4fee881f42f7941e344ad11e2eed261dfab035
  | 6, 3 => 0x3be7f6433bcc5ebe3bca9f273b3ea9273adbd05b3ac3b1033a530c3c39c626b5397b23b938efadb938ee789738cdec8e3874dcce3866a42d3769a6e83716e13b37162be4370ed81a36af048f366ddfa93630667d3618fd0635becfe035b73601358cf3ae3567803c355c855a353307c1350892ae34d7bef5345429e33439d4bb340dfc6034081899337a3b7333283b5d327c379a3207311d31e5804d31d624f131a6d0643174dfcd31538a743128eafb310e6f0530c85e1e30b58cb6307bd381307548283049213030467433300955902fea24322fd634af2f1dc3a52ecfc43c2e7ab3bc2e71ab422e6318362e3029a42e1070ed2df69c0c2de2e8d62dd4e77b
  | 6, 4 => 0x4cc9eb4f4c0f74c14bf53c5f4b846afa4b7767f54b62a6b44b1a5e664b1749c34aea7ceb4ad313b04a8b5bb64a825cb64a78098a4a34750b48bed0204850b505477f68674721e06147123ca34710c32f46fccaca46b0402d468fa78345c3d9ca45b1edcd45a70c7c44c9d26044955f5643d8645243bc372643af69e0438e6dea438ba98b43700707432b25e1431dae1a4304e20342e4bed841fc2ca341b62137419ae7154196a3d9417562534130bf064077547040431bf4400e2a913fa7a1a63f77b4483f64404f3ee37a883e6940b33e5d8ae03d84c8f83d542f743d44294e3d192cd33d0b26143d0110483ce316213cac042c3ca270473c5fb3673c5770e7
  | 6, 5 => 0x5d5161795d477eca5d4503815cb55f645bf6b7925bf53f165b8974e45b5f04185b35c1e45ae666185a5bf79959d332be59d22da759ce8c5d599ed12b597504fa5910660458f0c0fb5864b5cc584d19bd584345da58269505580c350657b0c8bf577e9b2f5754c5fd574b98ab5735ffac56d649a256748bf4563ef60255a19039557d8496556d3cc055696f0d5464133e543bf524542edbcd54170f5253a185af538912ec5285f1e55258c4285244d9de51cabb7c51585f3c512f9cd650a9b13c5051e3204fdd63bb4fae50b84f40bed34f3554a94f33bbce4f2ed5bd4f1d1bb74f0f4ec34ee781004e0be06d4dfad1664da45db64d9f4bd14d36fec54cdea5dc
  | 6, 6 => 0x70ac0132707c0f736fce79006f5b05336f0e7ec46f0cf4b56eb06af06e8360a66dcfdf6e6db99aa26d1e15306cfe61126ce6535c6c9f88616c9e3d336c9ca6e86c66dd3a6b8ff9d36afbd6916a8d98b36a5a487d6a4a044368a48e956819b3f667db222967aab22267a0b12266f1615566c3cf3266a4d6b866628959664b452965d0571565c2172665a74c2a6583cc786571838364b7efc964afce32646d39ee645fbd13641ace3e63f007d263b00b9862aa29d7622003d461ad2db9612a7e876126e627609a29ac604b86d86047f7d0604413c2601dfd165fb7695e5fb4b9e25f3b2cdb5eab39865e47d87a5e29083f5e26d7a25e1a99d95e08de1f5d7661b7
  | 6, 7 => 0x882c979987bce2e386d8defd86c72eb085996bb78551b8238472a7a883a9e33f83555c0e834bd75c83097fb382d0c8268283f0ce81f7dcd681f32b5581dad5698171d6a1811dc0a8811d48d480c74ec4805e81b08007adf87fde4d627fb729ae7f2337ab7ebdffcc7e3f81ac7e16b0a07dd097527d8ca2467d7be5dd7d634a377c8ea9db7c7da8aa7c03d1807bad127e7b8fe9177b1f974e7aa80b897aa2adde7a6e70ed79fcef5779d8420379c25b7179b946847954291878bdc5d17883819e780e5a8877cc2573776e742d76f112ac769e6ed0767f129d76372dc87516238874f9eb9c73b0e9427329ecfd72c8461e72c7cc89723b300271b31eb77123b9ed
  | 6, 8 => 0x99b7a00e98d08ace988995fa98713504983da3999814109097c8b76c978a7c8197783c50976f4e7e9748290a97316cc196a1f378969a40e3967bb1e996748a0f962fb09795bc6fc995537fcf94e677ef94da105893c5a5ea938f9eb2936336fd93436ccd930080e79236d1e991e0f0c0917646bf913fb2299126c82c90ec83f990b016ff90a21040907a004d906736f790541a4f8fb5fc758fab71608f17f2528efee7dc8eb25d3f8e981cfa8e8280bc8e009da08df8b9f28d2769118d1f94948caca0d68ca9aac18bff713e8bfd8e598bf362358b4ad7258a98fbfa89d1e1828917033e8906f5b188dccb2788a4560f888be67b888abc9e885523978844c977
  | 6, 9 => 0xaa2949fbaa0c47d9a9fc2b1ca9c1ba80a9bb4a79a9a49932a9526694a88ebfcda86b32f6a85647d5a850a6d5a82a5386a81662a2a7968b72a71dcc7ba6eb8317a6c24527a6878e5fa68250c3a5f5bd71a5dbc40aa59aca27a591433fa58a32f4a517a725a4f739dda4edac6ba4bf63bca4b6ed68a44abfaea3e97adda3c1ad1aa39d43dca3951e4ea38483e7a214b2d6a1d16214a1a2ca99a182c09aa161af9fa0bc88afa08c2960a07590089fd3c0399f328e169f1875979e68899b9e5c01d79e4b23749e44b44f9df561b39de225879dcadcf79dc070509dbab32d9db800c79d3eb6529c81eb499c6da6479bb3883e9b55c81e9a97e4879a5e49eb9a3cec15
  | 6, 10 => 0xbf73e28ebf4ad309bee43e71be821096bde2eb9bbd686629bd1fefc3bce36795bc71c447bc15e6f4bbf6cc67bb8d0de7bb8c01ebbb257143bab34785ba80ecc2b8563aafb7bfcea6b78d08bdb73b58afb7274ab9b6ffd5cdb6eece12b6ce9da1b646b714b63b2b22b4f82930b4ac3d2cb46840a1b439ff2cb4226ec1b3fb2946b3f4dcfcb3502bb7b2d89049b299ac8db2679a1ab2148af4b20b51b9b1e9608eb1dd2fc5b1b2af90b15c3f72b140b3a6b100be66b0e825e0b0b50b75b056ffc7b0138164af8363a4af335110af0e7313af089259af056e46adef3ffcadd9abaaac91ed7aac7d637cabf02079aba5f90cab28781eab0bb431aaca58e6aab64c2a
  | 6, 11 => 0xd1db820ed1cd08c3d1bd9ebed1b39a74d189e440d1865d1bd105e954d0f24e56d02a9878cfbea556cf275730cce102f4ccbc77c0cc9e4324cc4c0126cbdd53ddcbbc8e83cb8529e9cb68fba6cb2eb773caa7eb52ca7af238c9a2a8dcc99b4c1ac8c0c13dc82480c8c77cfe18c7243320c714d787c6fc7d8ec6c78c2bc66ea9bfc6129648c5e8d72bc5aae023c516ec7ac5160646c5046d64c4f5df55c4baa419c4ab83f3c40efb67c39f0062c39c4a99c38a79b3c389ae65c3747fbcc36565c6c2d1eb76c288dc06c24e97d3c23ffc91c21c826dc1ea343fc14f5d5fc118535ac10c6dd6c0f2ef11c0de1bf5c0c606cdc0c5ed4fbfa90f53bf8dbd7cbf85a9d8
  | 6, 12 => 0xe521abd6e4ffa733e4d5f7c4e47fded5e4632b14e32bb12ce235e291e20ee3b0e142732ae12db691e0f15088e0afbb48e0769675e02e6694df63bb8cdf48fc6dded4176fde5360e8ddec724add9eca22dd1ea28adc8d2745dc68fe3bdc072110dbf37c0edb45e1b7db38da10db255866db0b20efdadc8794da970d0fda5473c0da301a6fda2158f1d9e39c3cd9db793ed9cf80cad9649b7cd92b00e0d7a51e86d772ce28d7193015d710e930d6d208f0d6752535d6747361d6642276d635c75dd62f96e6d5c9109fd58dc9e5d54a407cd537dd35d533d084d4d96b6fd42d047ed3708292d32e0143d2c8d65bd2c86947d2be05b4d231ca1cd217f859d1e67cf0
  | 6, 13 => 0xfc180b09fbf7f895fbf6fa0efbcf8522fbcb806cfb3e7b3cfb2a363afab87507fab02947fa0c665bfa01a82df931b453f83e0236f762233df75392bff5c23d27f5724bdaf55268cbf54fbc22f4ffb9b3f4e4f5bcf47a5e70f46890eaf35f861ef2db67f9f2d180c8f2495b6df241e0cbf21fc6f0f1cc9bacf18a1ef3f179bd3ef052c3e7f02a8d63efd54961ee0a9ba3ed8f7ed4ecc7db07ecb90a7aecac50beec7b78c0ec6774faec64a89bec3d8be8ebe3791cebd3572debb7a7bfeb8dcc78eb3994abeae24614e9c60cdde9452bb0e8a4789ee88e7175e7e80720e79bd5d1e789ee26e7754e3fe72d2c3fe6be8169e5e84171e5e59d31e5d8cf63e578e022
  | 6, 14 => 0xffbea347ff22ea57fe512ee1fdc8ba34fd9e1b01fd047fa0fcff3826fcd32996fc9f1359fc7dfc51fc501e19
  | 7, 0 => 0x846faa10842130f08188a6807eecbc507c0ec45079d593f079c812a07778738075d156e074f7bec074e8b360728576d06fab42906d0221406c6ce2806a5887306931115062b9c970617843905f4b6be05bb124b05936841058fd273058821c30581c80d05433d8904fa963a04f27c6e04c274a204ac5bae03ecff4803e62a9203a899880390d2f9036ac1880350798602d6b59702b0a35702af43b6029cf2ff02884e510285c8da02637dd702553d4c0245c754022df5300217769f020c792f01d9bbc601c3b16d01c0a2e701701e9d016fc4d701626240014ad0480123e4ff00e7463600dc2c9a00a4a32e008d077d008cadbf0076f4bb00662668002483ea
  | 7, 1 => 0xdf55ab60dd501a00dce8b570db699dc0dac57240da8d0900d9fcfca0d65691d0d5877940d44cb490d1c85c60d03cc140cf334f70cefce3c0ce5a85b0cd2b54b0cc4a3cd0c902a490c88f8110c8712ea0c51f0e90c3c827c0c2e3c4b0bd989630bb538790baad0170ba74abb0b6f40850b4e86960b3f861f0b3ce6620b35b8ad0b089b010b0786ce0af91c830aec1de60aeb891c0ae799f30abd4dfe0a91bd830a5779500a5040dd0a4c4fb20a448bfe0a43b18d0a35e04f0a3338700a1ce84e0a106d070a0fe5490a0e18860a0cd57a0a05f65d09d4292b09d2ed6a0975d7d2095ced4b0909518d08c7817008c5f60d08a9fb460891d3ec0881f9480878cb86
  | 7, 2 => 0x1522edd215192c5f14e84c74149703f3148ced4a1479277d14675938143d22131413c7f61399e5af1380f38d1363aba6136081361351cfd3134c178f134b066a1333ac36132f3bae1320877213070f6812e3be4f12dfbd1b12a578e8129bdb401296e734128de7e81280c4e8125e64191250a6cc124bce50124b489e123acfc012344f2212275c791212a1f6120d0f3e11cf74ed11baf47f11a83f7a1164664f112ebfc4111ba5e110d0e74110c37a9c10b7f35f10811720106c2987106b68c2105b5a6710315fad10215d4f101ff8e10fe8f2f00fb2c18e0f950e8e0f5e160e0f2202050ed1cef50e8b8cce0e6595c50e226fa30e1cc3380e07e7d70e04d67c
  | 7, 3 => 0x1b6db82a1b5778881afada881ad7126d1ad317441ad056141acd78dd1abe4abf1ab7357b1a897fbd1a5bc94b1a42a17d1a05dbac19f6988819edad7f196f8b131961319d193bb1251931313f192b82211928436d19011df918f07d3e18c81684189b57901892be9a1874ded0186bea86185335d21823ad11181e95df181305c3180efdfb180bc52117f82e6017d1ff4b17c116be17a9e89a179d473a179a8b2e179a1aaa175f864b174672a61735268417252f9516f6858416e9801916d5435716a2df84169c19ab166030cc165860701652a297165248d916459f9215fc2c4415d0503915c9631715ac4bf5158b7e6f158a5a4a1585e0cc15383f8b15236625
  | 7, 4 => 0x240f7bce23e859a223d89a07239e6b4b234ab62723468ca1233bb58923265059232277eb2317e8d4231042d72303c0fb22e832252270a70b222e29c82217890721c524e82179fbd52175bda5213c928e2139ea6621168648211296dd20d39a8e20cc771a2091723720796914207819f82069a9e6205b4efb2014f6c6200418631f989a2d1f83d1e61f732c101f4709081f384a711f13ed181efd96b61edc11f81eb6a00e1e545d791e502afe1e17f8ef1e1458bc1de50b0d1dc348491dad68741d5524821d2d173c1cc6e9941cb242451c9097a41c717e891c2a8a851c1b4f211c0c404f1bf5e1041bd03b821bceb5171bc4decf1bbbfe191ba25f9e1b890c55
  | 7, 5 => 0x2ce16d0d2ccc94c92cbc7aba2cbc209e2c9b14692c8f927f2c8965cb2c2992942c1e15492c17689d2c09cb8b2bfb0b422bcb58562bb5200b2b92157d2b743f682b2197e62ad765462acad5e52a854b062a6e6cd02a6c56e02a6230c02a167d8b29ffda8d29ee3a5929ecfe6d29e3487529ca4f04294f806128d669cb28be2971287b3a1628727a44285383022814a99327f85c1027dea4c327dc4247275d7f382757f5d627458afa274327e326e631ac26cf67d326ca7fd826b77d202686edaf267f7473267858ab266ae661264359e625f6fac725ce221c25c807b925bd3eec25bb388b258c272124d8ab9624a7126b249c34ac2490f63624800e68241bc256
  | 7, 6 => 0x3429b5c133ca805633b070ed33a7fd0033a2557d339b8a6f33929853338cd1a7336ab85e3315346132ce76dc32607e9c325632be3253bb39320ff4b631fa49f931ee417431d1db6931b1172131a1089d3189e8f93167acb7314d2f3731400f6730fd7c3030fc9c9530e7574830c1874830be633530b7f1f03090a2653021806130166e863000c3ad300085fa2ff925e82fd4f5c42fca65242fbbd4e52fb12da92f7295872f6d5e252f5671e32f014c3f2ef4493a2edc79862ed162632eae806b2e8bd2fe2e709da62e60f2aa2e36586b2e2d98992e1cd4c82e0e63d32de207d32ddaec752d72c6fd2d6f83b42d5eedfb2d3c4e342d1c51b62d13142b2cfc5ec3
  | 7, 7 => 0x3b41eb9b3b4132bd3b36326b3b1f020e3aef7cbf3ab396b03ab1f0823aaac2103a502f023a4a0f4f3a486f223a36f2fc3a333ad639baf75f3992385c39919f963988666439573dc03945fdac393dc047393070e1391b5b1f390fcfdc390ef41a38e9f4c438ab1dfb389ff052385a0a403846089137ffac0337e4618837de64ef37dc438737dc1a51375c31ee3750ea2537364ba43730aaf536f6c20a36c9134d36bd191836b75df036806cdb3670e3b3362f45003621359035f7e62935f7c69d35cbbfa835a094a8359c24f33598203d35775a993522192e34ff7c9134fde58b34ee810e34eb0cba34b1ebf234addf4b34a4bb4b348d50cd34493fb9343c79b9
  | 7, 8 => 0x477f1ed34763d51246dcc42c46b3dec646aed44446533b7a464c773146343317462bf6934612e8ec45d6044a45c9e80e45c7f05645a0c6f84596d49d4590dffd4563981445553f884535d5bd44ed688244902830448c9cec44834c9844557dd643f8f18043f3925543c02be14387f5ca431aa30e42d1484942c0cfc542608009421425934210592f4194240f413e9ec74125f0f240ddf0d540af43b240a2844f409158dc40615e6b40195f75400f8be33ffaff393fc3ead43fbaa9753f5f7c4b3f4384b93f2abd0b3f1c9a9c3f0ca2f23ef8de9c3ecaee313ea6790c3e16d9033d44f6da3d30a39d3d27aa493d0073ef3bdd2c653b8770e43b70ac343b61e9e6
  | 7, 9 => 0x5235187252185da452132faf5172d670515f63465156c23f513cafa551294449510786b550e5c09e50a3966b50677d8e5040bc4b502bd5374fc893494fb79e304f8217a04f4a9ac84f464ae14f39f9bc4eec97a34ee7563d4ed009f34ec45ac74e6076a44e2939474e08ec434e070daf4e04f6154df9a1684dd0041a4dcac5734daf738d4da350874d9065bf4d3e1ed84d21f0954ce7ac624cdeec904cdea5dc4ccfb0684c44d0584c19d8044c03835e4bd6a0ed4bc468224babc4824b9ba3ea4b915ac24afd6da549dd75b749c3820049af2347497468f2495c0d1a4935f30748f03d5148c3ef1c48b5d9e74843f1aa4842a79c48279eae4819e61147a1cc1a
  | 7, 10 => 0x5d205de45cc82cfa5c6f06355c40e5725c240b335bf9ce315be5a1115bb92f6e5bb1851f5b8875b95b30b8b05b2251ec5a7aa1765a44c58d5a11f8265a0cd1305a04f2b759e5781759ddbbe259cead105923bb4d590a8ab558f9c31958ae9e8f5882c5a258261b2357eebc4c57d72cc257d6bebd57ba370e57b36da45742835757258dd656e763b256d9f2ca56b3e7e056769f8f5624604d5621a623560dd10855e5f96d55a41e6f557fd9225525312454dae5b85493695a548864335476faa3543b8d5a543918b753f4f34053be990553ab03fa5386e24f536a91e253560f42533f520a531d996652f4068052d75bf052c8439f52bede4352ab4345524f5a0b
  | 7, 11 => 0x67672dde66ecf7c466ab5bb8669afce26686066f6680963266667cac662ec62465392d3d6510b8e264fdcb2864e4a61b64c7305b644d64b363fa3f9b63e729b463e0daa3638fa49f637fdd1c6379f60a6368eba16301437562fe977f62fb681962d2300862aa4577625362f7622276fa6204a61d618665d9615a61ae6147bfd9612fa23b61200dca6101f15c60c1d931604c65d25ffb23d25fc647715fbe19a35fab53705fa4a91b5f7e8fdd5f57bf115f50fd6f5ed797795ed23b835ea340ce5e9884db5e84028c5e7703d75e3de3f75e3451565e2372055e21f32a5e0501665df6eca45dc555465d9ce0895d92546e5d7c42285d6883d35d6382c95d448e25
  | 7, 12 => 0x7100ae0270b0c74f703626aa700816366fe2cc036fce7b9a6f73aa566f61db3a6f4873c36f14064c6f12fad86e94f3716e80cff66e5d3adc6e41797c6e295eb96e2069e96df680d76d9deb9a6d7583aa6d2938e66d2332576cf2899a6cc13a4b6c8b00e06c79d2d16c6e740e6c423db46c1225276bfb4b7e6bd0b19e6bcf08f76b9f93876b9d61c06b956cd36b8d1dea6b7f01cc6b78dcaa6b5988376afe209f6aeacc3e6a8fa54c6a5d6d8d6a24b61069ddd47969dc7ee569d17f0b69d17bfd69ad892a698111ae69673a6568da22de6889f7aa6881d343687efcc86861f1276810f87c6809bf0f67d40c3f67c2474e67b0a71a67ad94e7679e922067681402
  | 7, 13 => 0x7a33575079fecb8879d3a5e379cd94e079314a9d7928ffe1790c87ae7904585c78ee77ba78b02f9c788f0fd978860f8278804a33787a557c784d66bc77db0f0f77c92e3977533602770b5dba76d1e14e76c9cbc8769aab27768812b4767f722f7679e2cb766847387664c19b763e52c0762e030576275971762185d97613468f760bd124760736467596029f755b6da475524612750150c874a16c397468dbe87443ad3373d0fb9473c139c973ae720373a931b173659362733aa885733149587330a1ff73168f6572f0c8e172eacb3472e74c5472bf372772af610e729d746372562a0c723f3309721be5d971e38252718bcff37180024e716ac3be7107e648
  | 7, 14 => 0x84890f1c847892e48470c927845a8e8b8425e5d083e6050383bdb7d783b60a8a83a250198395fa12835fada382f8a7a782c6b67682a48f0e82524c1482433bf581b3e3d8813abf1b8130016b812d36fe8124295780fa3ff280b9fb4580637ef5805082fa800a23d07fee75a57feaedc87f6747c67f570ff07f31ec2f7f16c98d7efc0dc87ebd748f7e89b94e7e6e4f727e4f30bb7e476e5d7e3cd5d47e36f1407e0913087de201937dd0fff87da4d4247d8657957d84755b7d7330017d4adfec7d4034927d05f17a7cef37ee7ced29cc7c8bd1457bf5e21c7bcd01297b6a45d07b205a2c7b0d64677afef4557ae26ca67a9564a57a8ccb757a75ae2b7a6a8365
  | 7, 15 => 0x901c17b58ff34ee78f6383548f42a3bd8f338dec8f12e6b88f0fd9888ef38f198e70a8f48e1301d68e1283ac8de4625f8ddba2ff8db7dae48d2d2d998cd964bb8c977c688c4f20c68c3f7de58c36d43f8c27b2438bd8e1a98bd8affb8bd4864e8bb65ea58ba70fb18b15c9ff8aa5ebc28a964eb88a6c67b389f977a489dd9e5d897f8563896c9c9e896ab4c8892ff27389005f2788d0d83988a31bfe881e2a8c880948ff87ef607b87df54e787b2204c87a08018877d3a36874c44de86b339ff86ab8a5a868b433b865a398886545a7c864f6fe98647fd828644defa8622a2d9860989d78596548985756bae85277654850915e685056fa584f56da284a63bd9
  | 7, 16 => 0x9b1fd6049b11dea19b0e5f319ada8c219a8aa2919a3a2cdd9a323d8799f4c6ba99d1576499c2e0bf99beb85e99b0484c992f8a6398e48e94987ee8d7981a16b39815cd3297e5b0e497c0d07d9791fc0b9764ab62974d20ec96bc2fda9678e93f9605f6a395e59d6495d7360a95b6a311958b308f9574eb519506cb2f94c42b2494b95f9b94a76d7194a3122a9439a8659433ea8c9426e78793e5cbe993ca376593a79cad936a6f3e9360cf6392824f8b9274313992505ada92274851921ce18291e1f5f691e15be491a1805b91755c6c914b7fad913ddb9f913136f29110daea910cf41090faa97290f08700908f69f19067aa9890610a17903d23ea90243caa
  | 7, 17 => 0xa5bfecb8a57a8174a56544aca5299a9fa4eac4faa4dddfcfa4baddcea44afd1ea3e230dda39e86e1a2ff17c2a2d4b0bba2ccd645a2c037e9a2991fa6a27d7ca1a2100302a2046c54a1995f28a0c97d86a0a55ab7a0731584a054c9bfa045b5dfa03f6afb9fd0e7a39fc07b8f9fa6a5c79f8954a89f73dc8d9f6208409f01d6f19ef1b5419ee8402f9eb271419e9673539e9036949e65b5139e65b1059e5494c79e0e98239dc117a99d9de3c39d7630939d46d0fb9d1992939d1992669d0d0ebd9cf5ca789cdd02ca9cc227399cbc98229cb58dde9c8f7fe39c833c3a9c34ba409bf0e3339bdba5659bb745719bb3cc369b7a60479b70da9a9b6e75a39b464ee4
  | 7, 18 => 0xb30c7f63b2ff64dbb2df2d80b28623cfb27b28f8b26e81a5b21e64d6b1c80ab8b1c24a7fb10de5aeb0b93c27b0a79bf3b00e470faf9e9e62af125e0eaeb9cc74aeaf1e9dae98a93cae5f719fae19c34dade1cdefadca82f7adc0bf04adac159dad5428b2ace5c93aaca461a7ac92ea60ac5bd2c7ac2d09c9ab7b0b0dab60585bab4a57d0aaf3757eaa99f221aa8ebce7aa59f037a9f41e6da9d234e8a9b5e602a9a8db96a976ade1a959a536a93f929ca93de178a922a3b8a8b12aa8a884c648a880d6b7a84df81ca84a0719a8389af6a81e885ca7e5240ca78de538a73d3a72a6d67604a6b6a45ca6a17c20a651fbc7a644a55aa641fffca620dd3fa60711ad
  | 7, 19 => 0xbf9eaa8ebf5c7acabee0b8f1beb5bb55be3d9a8dbe140749be13ee54be1065d6bd837349bd3adb21bcf0e149bcdce5bcbcd53f5bbcb7c169bc8cd5b6bc87c101bba71e6fbb892955bb5c7852bb3418a8bb30c93fbb24627ebb08f23ebaf5f67dbac9d606bab1a4afba1050b3ba0870b9b9a4f6d3b95c7f5eb946eba0b9388b3db8a61ab1b89a4bd5b79c3501b79612a4b7913a1fb777c4cfb773576eb745e89db7411473b71603e4b6fca314b6ac08d8b665f7e0b63d3effb5e2d962b5c10d88b59682bdb5333062b5139045b4b74a9ab4523142b44a7f75b4445ac6b444491eb4272e5cb3b2566cb3a34628b39f40f0b39cec44b380f91eb37d6ce8b3394c39
  | 7, 20 => 0xd0e7caacd0b4d660d0a0df07d044bc4cd02f862bcfee0903cfb0fed3cfa462b7cf63b767cf5840c0cf12f356ce568438ce442986ce303a49ce1955c1cdff90abcdba5bf5cd8225cfcd3d5fe9cceda9dbcca371dacc493475cc41be99cc32ff64cbac56eacbac0d68cb8487dacb161a95cade76e0ca83fb01ca4e20e1ca2c5f04c9f725a9c9d3eb7ec996f30fc97a315fc899b818c861f688c6e9eeedc67ed741c6603408c5fce653c5e41ea5c5915941c53d2625c4e38b49c49d066ac47541b2c439c78cc39891ccc3171db2c2b010e7c277d0b9c25757ebc242df56c1df61dcc18604b2c1609695c10ff2eac0c41093c0be579cc0923fa5c041c7fec005ea49
  | 7, 21 => 0xe06310b9e048e963dfe4638fdfb324b3df378cb0df2f56a6de1a2cf5de0dcec1dd7e9b76dd1ea28add17f907dd0aa8ffdc9f5b07dc80cb99dbc2816ddba9b9bfdb8b2296db691560db57c61adb38da10db20dfa7daa17dadda5fb1e0da222d67d9c529f5d969bdaed9657497d94f15a6d94a5681d90dbaecd90c5cb6d90399e1d8f87f4dd8d29febd8acaa62d8774c02d7d57f01d76d371cd74b9fccd72631afd720df28d685be2cd61d082dd60d5617d6076318d5d00441d58f0a27d53de5ddd5031ffbd48c7846d44b26c6d43ee6d4d411b917d36da9fcd2bc2dadd2abcf64d27dc9bcd21a60acd1dfbb6fd1b441cdd1672bbdd14d1923d10f2d3ad0e8f49c
  | 7, 22 => 0xf279b75bf264f621f21d5f56f20f11fff18fb9f8f0187fb4efc08131ef943bb5ef75e9e4ef728f91ef6b6f41eeee7681ee9f484bee5db8d9ee587d50ee573222ee4252e7ee2a3fbaee208f78edf7eeb4edef69a9edddb51dedd8915dedc4ae98ed145c1aed07d82fecd9773decd4cacfec10b77aebd75426ebb72cc2eb28e637eab93b33ea450069ea2caaf5e9ece863e9e99897e9b050ece986cc0de97db2a0e963a711e8e4a77be8cd68dee8c6a878e7f6cbebe7ce510ce711d468e6e36db4e6b284cee668c321e618f7a6e618b202e5d3c32de5370262e47acfcce463942de3e115d3e3d0f1e1e3c547c2e3b71794e36622a8e227e5b4e0f4334de0eab664
  | 7, 23 => 0xffa3d970fd957a82fc9c3ac3fa7a216afa76bac0fa3c768dfa1c2c42f9b8ef71f98989f6f8bae7d6f8aa079bf85763bff7b4edd8f770fe1df74ad84df7289ff9f6b2e08bf6af565ff686d2f8f662c999f662653ef655c694f61c3aa2f5a6ed2ef4ad077ef49dc54cf4574d34f3f424f1f3e87e3b
  | 8, 0 => 0x10fb98ac1023c85f100673930f0eb80d0ea2ab780e8b8cce0e1ba54d0e0815b50df8ccb50ddbe2190d1f0d050d0d0f390ca67d530c96cc030c8c6ab90c773f860c5d09e50c0d30c80bfe0a830b0c56a20aefa66c0adca4e30ab35a530aa809520a7b81a90a6e173a0a165c04095975070958a75709362f25090539cd089092cb085d45d508132e7707db97c8072f7f9a06eb5efe069910f8068a02260681adb4065071920637c2e405dedabf05133d1404f0cf2c04d9263804782a160455b23904281831040b579703976f44030b9f2e02dfb56302364b0c0207384501dbcf08018e46f801203cb5011ae94c00e34df100ddf2a30028e6e600274461000825aa
  | 8, 1 => 0x23d4433c23c8f7f1237cdf752374e49923511c7e233af72222e2f89f227c5c6322722fb3212b6303209f67772075887420413c61202a4f9d1fdcceb81f7a0c981f598dcd1ee09f861e6e8b4f1e1533201dedaf2f1d6cc1251d29cf891c4f9d401c4f95081c4397801c0e35fb1bcaf10e1b3c369e1b1e971e1afe09451a8bf4d21a19358c19cec221198c7073194af0fa191da05119056fde18d249fc1884162217d0b1b817beeb92179e92531795e89717583170175364fb165c071915ecdf7b1519c45214f6021314eae917149d5878143b447a1416aabb13e03d4013d5d671139e092c1398ef5013172ba7127e084312034bf411aa665d113370611130462f
  | 8, 2 => 0x3670394336650291360b263135fd664935a63ddb35758c3a3539ee0d351f28e73517af4534f24128346df122346d47b6340a2dc33380ffa7330faf9232d3b47832c6f131326090e2322fe9df321af59831623378315b8c38315793512fd2b83c2ee480802ecb0af82d964cd22d894d6e2d3e919c2d194d4a2c3f58a52b745f432b6edaf12b61d0852b57d14a2b1250252adb030f2ad765462a8c93c12a709c152a6571862a4b17672a0de9f829cf964b29c1469029a94a66299e18fb298a64c92946da27292cd5a02770017727561ea92629e4ba26279be22603f20d256d6e30254a64ef252c39f924b67c90247c3e7f24792cd82417f12f2406283b23d8dc0a
  | 8, 3 => 0x4b8bd0864982a83a491ea3b24875c71448729a874827f46a47af64b847aa86504795521e4719203d462e36a1460f732745db1672455d472e455186bb446905d644618ebc43cc67174273a13c423aaae84210a9cf41f4466341ee016441bedf3841579f7d40fbaa5140cb005240656172404f1c0b401c24794005044c3ff68f7c3f465bba3f3c68383ea9d6383e95daab3e8e344a3e70b6583e050c1e3d79f0be3d4653de3d421e443d156d413ceb48163cc3a4413c82caf53c6a999e3bec44403ae7e4113ae53f653a9b4ae03a909cad3a639c7939b58883399a377a394f0793392c4c5d38b5980337db8c59379bce51378e462f375cae6737480a6e36703f89
  | 8, 4 => 0x63e0daa3638ebfe4630cd1b062e4a824619d587e61705634611f4c9560e283726035215e5f2c42f95f0070025ed797795ec4e5225e39d9dc5d2251fb5d220a4f5d10b1c75cd9d4965c5a729c5c2d37a15be0a0df5b642e405abc8ed05ab1743c5aaf22835a659f51598a107858d9d417583fe4dd57b36da456f6dacc56bc14ea5624840a55802c595566f34b55432b3054c439e754b27511547a381d53af9a6d536d36bc52d9dbb352bb119b52877815526dcb4f5259d3f6520cb61851fdb13b5169f3c25146eedb511cac5650cbe84550af687a4ff6b4164fb656414f47666b4f3dc68f4f2eb7bd4f23b3f54dc8e0544d654bd94d1f0d0a4c976bcf4beff093
  | 8, 5 => 0x7432ac4a73f2d57473f1f2d173d6544573c806ee739aba4d733f0d8f730253f472e6624272e473be72de8bd97265fc27724d3479724be98d722baf25712eded371246430700d6a296ffb47d66ff842d26fe334a96f96aa0c6f18262b6e6463096def1a866ddf9bf86dc9ac696db8b9526d9049156d7021b16ce1db266caaddd26ca5b7746c7230226c64739d6c3fb0cc6c21c35c6be59fe46ba28d866b6945db6ad2bbe86aad1ab56a865dcd69df9086698745fb696c7d4d68cac957686b79bd6865a01267d1ec9567c38335679d2e7c670c27f966ef4261668c0c92668492776660b8af6633c4bb661c891c659bd6d46589e6d0657e3cb1650d018564e8453c
  | 8, 6 => 0x9247594f92251e769117501e9073265d904481bd8fd5b8278f2bc7448cf5db518ca08ee28c7642ed8c39ef2c8c1c3a878bd5dd3d8af104c38aebb8cd8abc432d8a80765f8a31c075890870db887fc317878f7c00873abcfc86f6d09985618e7785096e7584515c62843c7a358429fe23834f7863832de15682fcaaae82f60cfb8245fc6c80bf2f29800163fe7fd0a08c7f4e6f717f3218677ee6df907d8efbe07d6c23487cc55b347c9d6db97b71e4607b0410d47a73dcc57a72d5957a55ec8979eed83c79e4cdcf796de2c7789c2ad678684b4e781bbe88781b5a2d775fe21d770394487656ba3b765248257610422375f5044775e3473375a338447433b9e7
  | 8, 7 => 0xafe6373aaf18598aaed3962eae42d19aae0840e0ade478c5adbaaf93adb40031ad8cfad3acf61d51ac905a35ac857047ac36fad4abd6dc81abb3b26eabb18747aba72f48ab8343f3aa8f5ebaaa0ea173a9aa8a22a9873909a9167427a8a06769a7da70eca787170ba7451c10a6cdad9ba5131d6fa503ab16a4df4548a32a8da4a2856c09a0c063089f7083209f665d639e7fde839e6b37349d9b0b2d9d7dd3be9d74f3089d5b548d9c702a6a9c2db8489b35b8879af4a6149ae477109a89a54c9a24df7599563c299953801d98dd79eb98a02c3398204296980b9786973ed5bb971b0b0c9709a12296bfd52d9609484e95f6170295ccbce595a5e4029575775e
  | 8, 8 => 0xd33a43c5d220727dd170931fd0a58c92d0a04b2ccfa4cb5dcee4c0d7ced9bcdfce88a557cdfdc547cdaa8891cce12fcccba16045cb82b72ccb22ca65c93813c2c8b37184c8056c20c78ef939c77f12c8c74fc98cc749d4ecc5abd254c5a4c6f9c51ebd74c5046d64c401c7bcc3c94e1ec35f9b58c25b793ec24a4dcbc1a17268c13ca045c0b1d38bc068b8e9bef6fdbcbe46a967bd930d4dbd29a123bc2f8825bc234ea6bbec2fc5bbe65413bb73ec4ebb4b2d4bbaf6b536bad4500ebac7e909ba6412eab917cd8fb91526ddb77b7096b7304f88b6b87180b5295263b523ad4db3a73663b359fd8cb270e6dfb1b9b89cb1835a13b12b8a76b0ba412eb011af5c
  | 8, 9 => 0xff27f417fea82cddfd4ed672fbb7c077fb8c9ad2faea3f8cfa0c665bf9073b8ff8213c27f7e6f7f4f6ba45b7f6b1a46cf65a6128f5fca222f589f083f4ea3e47ef56e089ee43f5cfed87fde6ec06ed34e98d012ee9699c09e8a34a82e7d9c208e7b46f4be6c9add1e6b6c017e60659a2e5b3348ae548998ee48b24f7e3db6be9e37423f2e234d57ce1b418c1e1424fc0e05891e7e02ff8c6dff6d8e6dfed4645dfdc66f4df7e4a35df2178c2dd82e64bdcdb46dbdc400327dbed03a1da67937eda3bba91d8a058a1d7dd553cd66298f4d64c5e49d422d79e
  | 9, 0 => 0xdec9a6b6cbc2a3a1c439c78cbe137c31b2f317faac905a35a31aba40a11191f49983301d9222e770904481bd7b9511f56992b6f763e0daa35c4f4d0e586cdc5d475dbbe84328eb013dd5d1c131caa44b2efa42272eaf1240227957f71acd78dd19d9378515d5932113753dcd
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x192051000001103880000649904000004406200000242010016011038c00b00881460000304402000002460100000c1018800000000000e8515011300000a80890000000000018aa2a02260151324c83006e9302018127558100c0d906c0806069c654403026e132201818015110080c0000000010000000000000182071000000010041c000008020a00000000044e2b220181000c00288000000000002d515011300
  | 1 => 0xc07100000c531080000ac08040600100162030002407100001591008080048814400001000a200002322010180151100800000a80c4000004802200000244210000098514808000b08040400254112000002405100000910088000042908400003200620000080051010000002840000a010a400001000a203002302010100141320800002001c400003500a20000080091018001230480000640804060010012202
  | 2 => 0x1a20510000012018800002000c400003240e200001020310000040038808000100c400002140a20000024641000001102880000868804060000006100000a807100000d100880000a018a400001440a200000140710000098100808000000000a000080e2000010a01100000d821480c000b022400001040a20000004051000015132080000488804000025440202000a2011000009403880000c22024060036440202
  | 3 => 0x12203100000850388000064880400001440e200000800710180018154808004c2824040004881200000820710000054028800002a0044000006840202002806490000085100800006a0224000010050200001b04090180195100808006281440000044c820000122071000009910080c0000190200004500a2000018a011000014014480000201a040000000401000000c051000014d10080c00a4880406002100e200
  | 4 => 0x308609010001a10080c00648804060000000003003006290100099100824000890840000044c92000019001100000c831080c004c02a40400100162020028a64100000d810080c0009188400003541120000000200848018021480c006800c400000000e1000019220101000d5100808006281c400002040e20000182051000000024440000848804040000012100000aa0890000094018800004a022400003440e200
  | 5 => 0x24209000015010080c006880c4000021406200000a203100000123248000000004200001400e2000021220101800d0028800000018020000324062000000008880000d0008800006a00c4000030411200001a220100000c4028800004c0aa4040014440200000a00510000011314800004082240000044c020000022201000018041480c000890a40000434402020008208900000c510080000001082000016015202
  | 6 => 0x2a88100000324408000018220400000c5102000000108180000514408000001c204000005110000000408800000021040800002022060000012103000000000100000100408000018a200000004010300000620818000020440c00001a2200000001210200000050810000032040c00000142060000016102001920110000011310800000000001200048c5200000006088000040320800000910a4000031406200
  | 7 => 0x1902010100108100808008a880404004304020300000a08810010c100808000000c2040053040203000000a8810000001840c0000188200000014010300000428800000005840c000020a206000000e10300000820810000014040000001a0200000014410300000208800000021440c00001922000000080102
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x100
  | 5, 0 => 0x81309041211030101100f010e08010d010c010b06010b0a0908070605040302
  | 5, 1 => 0xc0a080308101212190505121301180b0b041710121601150114050401011010
  | 5, 2 => 0xd1a0c12
  | 6, 0 => 0x2d2c2b2a1012292827052625122308081324212301220821011b201f1e1d1c1b
  | 6, 1 => 0x3b35063a203501283901123837041525360835340109011533123231302f132e
  | 6, 2 => 0x1a4c054b204a46134948472646454401050143084241403f273e2f3d04083c01
  | 6, 3 => 0x40457015655543105120953523f47040525133f5150014f014e01054a054d05
  | 6, 4 => 0x263622109385a01104e1c613c603e4a5f5e5d1d5c46055b155a0404594f0458
  | 6, 5 => 0x356e6d49096c55156b010825636a1510375e133c096369056840676605656413
  | 6, 6 => 0x80112751c751c050109053374732b7259133b052d0c4d5404017170403f046f
  | 6, 7 => 0x12090829012f4c01017c087b13357a1b1c082079636a3f7801774c7634560808
  | 6, 8 => 0x80b5d8225206a1c812f080808804f2b56467f0120191374015e01017e7d292b
  | 6, 9 => 0x4089083b0801884901093e3f0813083f2b0108870505082c86850884013b3f83
  | 6, 10 => 0x93314f01089205911e150a014770904737084c2137448f8e8d01018c378b8a2a
  | 6, 11 => 0x849319756155705752b96138f4d013b061b95081c0594055655010437490804
  | 6, 12 => 0x73079f72139e8f299d23359c019b5a859a04513b995e6a530112701e98117504
  | 6, 13 => 0x314c664c05a095210901080801010a08604f083a09040408057b057304727101
  | 6, 14 => 0x362d081312791ea6a5134704015d8f120412380112134f4fa449a304018fa2a1
  | 6, 15 => 0x130923542f0521a408052b4c155ea8631c288ca7200134622128047d56136e31
  | 6, 16 => 0x15e01124f27016173721293141b0515058b08359d5a4caa058fa9404f01211c
  | 6, 17 => 0x84214cae8f01ad7b0901056fac0a4d5108085109400809230166ab0562218f12
  | 6, 18 => 0x8fb1b05a6f01015d083f639659083631124faf0512380904041e3d010825725a
  | 6, 19 => 0x991320a27bb65601b5968f7b8c01b42605043eb30154043c4f1063018f3bb24e
  | 6, 20 => 0x59556098b3c04011e087b8c29b81301090440377b4f278e408f6e04b78b9c12
  | 6, 21 => 0x6a736c516a2b8fba2559040821b92f15351205a41b5e8b15052f341301011221
  | 6, 22 => 0x98bb72b1208940193053f12931284bc378f1223b301370159b1152008bb0105
  | 6, 23 => 0x3425372d1e05010501054004b30904046a128f12013e0908668fbe1d6abd6321
  | 6, 24 => 0x35121309053bc113440604341592490540136e0508a412203631c03812b96ebf
  | 6, 25 => 0x401e206e085a15c30a463c173a5e3109c221125a942f2156267208751231086a
  | 6, 26 => 0x1d0413c5941e933a160128128c0815093c1204018fc48f6e8f152a850409b33f
  | 6, 27 => 0x5c73863053b3d1e08080854498f351292554704c6088b010108638b23120825
  | 6, 28 => 0x6e09046662287508360920
  | 7, 0 => 0x7bcf092bc9ce16a10408c68c35cdcc01bd4d019c6a698ccb2aca012b3fc9c847
  | 7, 1 => 0x2d0904b3d334370864d2d1b5d008d04d89ca862ac54b4d0828547208cbb30884
  | 7, 2 => 0x860169d5b3058f1d5c010154014712314dd2ca2a013508d32a0805b001d4b3d0
  | 7, 3 => 0x150854019c0824342fda09d963d8d71264b972844cb3b31209accd0858d62304
  | 7, 4 => 0x804e14f1caedc01b3e09c35d3df7bde8c547615018408dd544c844ddc12db86
  | 7, 5 => 0x130408d84f080801d0d3b964b9491584e19c2f842fc5122a0154e204b94a2a25
  | 7, 6 => 0x2a2a0901465d3cd064ce56dc0854c854e4e34c64313bd28c014db3b308d00812
  | 7, 7 => 0x5eb94d47ce6908b923cae6cca1c53e086a2bd3d0014dcee5540822d29c4d6a75
  | 7, 8 => 0x8c12dfc55d3e8ccdb3b9ddd7090101854da29d5a63e7e24f3fd9b3b320d0051b
  | 7, 9 => 0x2a400804d26e018f0108c5543e1c0808b3d76904d0c52a01d0ce2ae85448c812
  | 7, 10 => 0x4d43844d9364088fc954ea0108e2c32a8401b30184d28c64541201c7644fe969
  | 7, 11 => 0x9c0808843415151264083b01b3cc1de8ebb9046401861f647e3ca1e80101be8c
  | 7, 12 => 0x8d0dc354d122a72d2d5b331d204490808e284c550a31269b3081bc508b3d435
  | 7, 13 => 0x41208b501047508d0e854082f150154123b5401b3ec8c15c38c15e84f12c54d
  | 7, 14 => 0x83cf01d1388c46e98c49ebd884014d1e54dd6408d2d2d21b8cb3bbb32ab9b308
  | 7, 15 => 0x3fe1088c4d64dfe78f012a138f01d24d4c084d050821b901e6d204e904c50136
  | 7, 16 => 0xe1d2dfd36412cdd02826a14de98cb9544f8cb9778f2a64d9d3c34d90ce082b01
  | 7, 17 => 0x619c0113d3d523c05408d209c5b3128f8c12d9095eed69aad4d0080408018c5d
  | 7, 18 => 0x4d546912c5127c2a121293d0d7ea13b98412c5862a08059c8cc92a5454ca98de
  | 7, 19 => 0x47b9d14d082ae3d23b54a112b313a10512d764085a20b354efeeb349c5d71264
  | 7, 20 => 0x862bcf525ed0372acc08d05464d08f12016405b34d08c58c4d5415c375014d56
  | 7, 21 => 0x9cc5f0108c4ded9084d085a1569150904e5561c698c8c12281b4def2a132a4d
  | 7, 22 => 0x891d3082a01c3ed014d08d949d304548c04d023d0f0ca5e40d001eb8c8f7d87
  | 7, 23 => 0x8c69841d09b3ed0108123cd9540501cc08b701158493e29cd2ea567b15690884
  | 7, 24 => 0x88604e1c5d815018493c586cdeb2dd2eb1201b308cbb9df8c7d01a5d054d3b9
  | 7, 25 => 0x1ecdd38cb308b354c808f1cb1eb5081d011220b9862aea122308dc8f0808b905
  | 7, 26 => 0xd1d2154dc9010184d25ae864a108d12a2ae3a112360108d6c53812c52ad24704
  | 7, 27 => 0xdd0520388f4d351c082a1e8c0404546ae9089c5401548ce559124f848c08de54
  | 7, 28 => 0x1c9042bd2c808d3cc544d54b34d846454563cb35407dc2680d42a13b98436cc
  | 7, 29 => 0xe3d44dc88aca66b937ccb92615126938b9a1d05e04e984542ac54d12129c0808
  | 7, 30 => 0x8f08e6e9c3cb4dc312c9c372211212080801d2e92a047244d4f1d084d709ca8c
  | 7, 31 => 0x4ca1da018c122a1225848c51c593e2bf84d2342a0884088cebed2ab90108c88f
  | 7, 32 => 0xefd8f2b931d204018484d020a2dcd08f8c0808c5b3ad37b409cc25d0082a8cec
  | 7, 33 => 0x4ddf6708d208082a4054ea8c6e0825018fd112018ff3b3b55a0a4fdc59065486
  | 7, 34 => 0x9c0808c8e7c85429e1053664c54d598c3864044d54ed04d22ad31ed0d801ed63
  | 7, 35 => 0xb9b36eb3b39cead084b9e56315d008b901b3156d86646e0884016409084dc58c
  | 7, 36 => 0x63754d058608a1f4d0ca2ae37337a14dd0c5082ae38fd28cba9cca54c5ec2640
  | 7, 37 => 0x4d01340184cbdad04dc3bc7b8c018c1bd7089c01dcb32dd34d84b3e6eac52ad2
  | 7, 38 => 0x8c2f08d2b93f01018c8c286408350501cf12e72031b32a08560901014dd2b9d2
  | 7, 39 => 0x42a0840f68c6ecb0446d0f57b2309b925540501e1084d69d2d008cd12d7042a
  | 7, 40 => 0x2a86b354723e8cc16a6354018405ed05088bd92108d72aeb3fcb2fc5eb645905
  | 7, 41 => 0xc50112d28c08d2b3d0ded2d408e2b3b364863bd1018cefca8fb9dd095a2aa18c
  | 7, 42 => 0x5afd02a2a843bc801e901e1344d08d262b9499c9c54b908e8b9a18f2ae3472d
  | 7, 43 => 0x466e125408c5548cd8d24de1cb052f84c53c010812210801c84d3515d29c755a
  | 7, 44 => 0x408d2eb8f056412e808d2e908d204dfd2c5019cd4d03c014d0101d7d9088c40
  | 7, 45 => 0xd2c8d0d2b98c4c6404018fca0108019c12a454cd648b010808ea01b3d2d27b01
  | 7, 46 => 0xd8125408c512058fd2f7011220ca2a8cd38f8cd0d2d2d10154552bc5d2
  | 8, 0 => 0x64d3d354b92a5408b3b3d386ed08d7c5b34d08a184088c2a08128c08b969cbd3
  | 8, 1 => 0x1088c2a15d008d30801a1dc2ad1e384e3088c08d8cd8c642a8408cab3121208
  | 8, 2 => 0xddc50401c5542add54d99c08d315d3c89c01d308cc089cc5e1cdb9d8eb540808
  | 8, 3 => 0xeb0108c56908b908e20854b3e39cce4d540808b3d39c018408d30808df4dd3d3
  | 8, 4 => 0x9c9c8cd386d22a8c150808692a08c508d38c84c354649cb38ceb08089c64b908
  | 8, 5 => 0x884c84dd808d3848cd36408849c08e1d3e8042a4dd10101c384848c08d30864
  | 8, 6 => 0xe9c59cd39cd4640808544dc308d39c084ded082ae208b3d301c9544d0808d3cc
  | 8, 7 => 0xb9b908b38ca12a86e3b94db30164d3cab308edcdd1b99cc5c5b9d5642a8604d3
  | 8, 8 => 0xd3e1c52a0808542ac55408d80112c3d3d32a9cd3b3d3a1542a54e3b3c554d9b3
  | 8, 9 => 0x808b38412cd2a08eb848cd3e1df08ead012ca9c08b9d94d699c64018c2ad39c
  | 8, 10 => 0x15c5d12aedd3c54d86d7d308d354c5d36401ebd354b309b98cea01ed01018408
  | 8, 11 => 0xd3d1089cd32a08c50854a12a08e3d3c5c508128cd3deb3548cb9d364d3e801b9
  | 8, 12 => 0xcb2a088c12849c08080812c5b9d354e92a69cc84c59cd301c39c08cb0808d8b9
  | 8, 13 => 0xe9e88c9c8412dcd44dc5d808c88cebd7c59cd39ccdc99ce8d308088408d764dc
  | 8, 14 => 0x9cd28cd39cd354cc9c4dd408e9cb9c08d39c9ce28cd0c89cd1d35409019c0854
  | 8, 15 => 0x54088c084dd7b301d3d2b984082a08b3ea019c080808c5c3dcd312b3d3d3c508
  | 8, 16 => 0xc5c59c08b9b3cbed9cc5b901d34dca01d3e10101d3d3d39c1201129c12d3c8d0
  | 8, 17 => 0xce12c5d9d3d38cb31212649c649c089cb3d4d30812c584d208082ad3089cc92a
  | 8, 18 => 0x64d2cd12ea4d019cd3e89c080109df9cd49c9c9cc564d9e10812c9cb9cb39cdf
  | 8, 19 => 0xd3ea084dccc508df128c015401d3d92acc9c4ddf019c
  | 9, 0 => 0x9c08080808d3080808089c08d3080808d308089c08d3d3089c0808
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 8 s ws hint
  | 1 => checkCutEntry dom_112 roots_112 4 s ws hint
  | 2 => checkCutEntry dom_123 roots_123 8 s ws hint
  | 3 => checkCutEntry dom_63 roots_63 8 s ws hint
  | 4 => checkCutEntry dom_108 roots_108 5 s ws hint
  | 5 => checkCutEntry dom_107 roots_107 6 s ws hint
  | 6 => checkCutEntry dom_92 roots_92 5 s ws hint
  | 7 => checkCutEntry dom_60 roots_60 5 s ws hint
  | 8 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 9 => checkCutEntry dom_111 roots_111 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 8 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_112 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_108 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_107 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_92 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_127 == dom_127) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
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
private theorem z5_48 : ∀ i, 48 ≤ i → i < 53 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 53 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48))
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
private theorem z6_368 : ∀ i, 368 ≤ i → i < 372 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 368 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 372 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176)))) (range_split (range_split (range_split z6_192 (range_split z6_208 z6_224)) (range_split z6_240 (range_split z6_256 z6_272))) (range_split (range_split z6_288 (range_split z6_304 z6_320)) (range_split z6_336 (range_split z6_352 z6_368)))))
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
private theorem z7_576 : ∀ i, 576 ≤ i → i < 587 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 11 576 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 587 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)) (range_split (range_split z7_208 z7_224) (range_split z7_240 (range_split z7_256 z7_272))))) (range_split (range_split (range_split (range_split z7_288 z7_304) (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 (range_split z7_400 z7_416)))) (range_split (range_split (range_split z7_432 z7_448) (range_split z7_464 (range_split z7_480 z7_496))) (range_split (range_split z7_512 z7_528) (range_split z7_544 (range_split z7_560 z7_576))))))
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
private theorem z8_256 : ∀ i, 256 ≤ i → i < 269 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 13 256 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 269 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112))) (range_split (range_split (range_split z8_128 z8_144) (range_split z8_160 z8_176)) (range_split (range_split z8_192 z8_208) (range_split z8_224 (range_split z8_240 z8_256)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 27 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 11 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 27 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 7 → Bool) : Bool := (340282366920938458759454859843766059008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [5, 4]⟩, ⟨.and, [3, 11]⟩, ⟨.and, [2, 12]⟩, ⟨.or, [10, 13]⟩, ⟨.or, [11, 3]⟩, ⟨.and, [6, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_101445__k11_aux

theorem PEqualNP.Outside.V_meta_101445__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938458759454859843766059008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938458759454859843766059008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_101445__k11_aux.upper, PEqualNP.Outside.V_meta_101445__k11_aux.lower⟩
