import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_112828__k11_aux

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

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xffffff00f00000000000000000000000ffffff00f00000000000000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xf0800000f0800000c0000000c0000000f0800000f0800000c0000000c0000000
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xffffaaaa808000000000000000000000ffffaaaa808000000000000000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffffaaf00000000000000000000000ffffffaaf00000000000000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffff00f0000000c0000000c0000000ffffff00f0000000c0000000c0000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffaaf0800000c0000000c0000000ffffffaaf0800000c0000000c0000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_124
def pairsG : List (Nat × Nat) := [(28, 92), (40, 104), (44, 108), (48, 112), (52, 116), (56, 120), (60, 124), (72, 104), (76, 92), (76, 108), (80, 112), (84, 92), (84, 116), (88, 92), (88, 120), (96, 104), (96, 112), (100, 108), (100, 116)]
def r1sG : List Nat := [28, 40, 44, 48, 52, 56, 60, 72, 76, 76, 80, 84, 84, 88, 88, 96, 96, 100, 100]
def r2sG : List Nat := [92, 104, 108, 112, 116, 120, 124, 104, 92, 108, 112, 92, 116, 92, 120, 104, 112, 108, 116]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [110278995636328, 110313221154928]
def xsM : List Nat := roots_124.map (· &&& dom_124)
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xdb77178
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x1111111100000000111111110000000088880000888800008888000088880004400440044004400440044004400440202020202020202020202020202020211111111111111110000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0x7807e0f8f218f9f0daafff80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7d6feafaf2baf9f1daafffff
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_124 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_124 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_124 == dom_124) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_124 goalM u ys) : RunD dom_124 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_124 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

namespace S_95
def pairsG : List (Nat × Nat) := [(14, 30), (15, 31), (22, 30), (23, 31), (23, 87), (26, 30), (27, 31), (28, 30), (28, 92), (29, 31), (29, 93), (71, 87), (76, 92), (77, 93), (78, 94), (79, 95), (83, 87), (84, 92), (85, 87), (85, 93), (86, 87), (86, 94), (88, 92), (89, 93), (90, 94), (91, 95)]
def r1sG : List Nat := [14, 15, 22, 23, 23, 26, 27, 28, 28, 29, 29, 71, 76, 77, 78, 79, 83, 84, 85, 85, 86, 86, 88, 89, 90, 91]
def r2sG : List Nat := [30, 31, 30, 31, 87, 30, 31, 30, 92, 31, 93, 87, 92, 93, 94, 95, 87, 92, 87, 93, 87, 94, 92, 93, 94, 95]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [31986053241886, 93583433997916]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xe43647d8
  | 6, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000ffff0000f0f0f0f000000000f0f0f0f0ff00ff0000000000ff00ff00f0f0000000000000f0f00000cccccccc00000000ccccccccaaaaaaaa00000000aaaaaaaaffffffff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x34a886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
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
  | 0, 0 => 0x3ff07fc0fbfe7fc0f7e30f81e7331c87fa36b96bfff800
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3fffffffffffffeaf7effffffff35caffa76b96bfffd10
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

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xcccccccccccccccc0000000000000000cccccccccccccccc, 62)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xcccccccccccccccc0000000000000000cccccccccccccccc, 62)]]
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

namespace S_119
def pairsG : List (Nat × Nat) := [(23, 87), (33, 97), (35, 99), (37, 101), (39, 103), (48, 112), (49, 113), (50, 114), (51, 115), (52, 116), (53, 117), (54, 118), (55, 119), (65, 97), (67, 99), (69, 101), (71, 87), (71, 103), (80, 112), (81, 113), (82, 114), (83, 87), (83, 115), (84, 116), (85, 87), (85, 117), (86, 87), (86, 118), (96, 97), (96, 112), (98, 99), (98, 114), (100, 101), (100, 116), (102, 103), (102, 118)]
def r1sG : List Nat := [23, 33, 35, 37, 39, 48, 49, 50, 51, 52, 53, 54, 55, 65, 67, 69, 71, 71, 80, 81, 82, 83, 83, 84, 85, 85, 86, 86, 96, 96, 98, 98, 100, 100, 102, 102]
def r2sG : List Nat := [87, 97, 99, 101, 103, 112, 113, 114, 115, 116, 117, 118, 119, 97, 99, 101, 87, 103, 112, 113, 114, 87, 115, 116, 87, 117, 87, 118, 97, 112, 99, 114, 101, 116, 103, 118]
def mpG : Nat := 0xfffffffff
def pool6G : List Nat := [112456577282145, 112507865227632]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x4114a7bd
  | 6, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f000f000f000f000f000f000f0cc00cc00cc00cc00cc00cc00cc00ccff00ff0000000000ff00ff00000000ff000000ff000000ff000000ff0000c000c000c000c000c000c000c000c0aa00aa00aa00aa00aa00aa00aa00aaff00ff00ff00ff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x23d486
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 120 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf0f839e19ccc735995ff0001ffe00ffc1fe1c0c0318110036bf55ffffffe000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf0fa39e19ccd735995ffadefffeaaffd1fe1c0d2318115576bf55ffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 36 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 36 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_119 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_119 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_119 == dom_119) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_119 goalM u ys) : RunD dom_119 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_119 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_119 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_119 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_119 roots_119 goal_119 7 := by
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

theorem low_119 : Lower dom_119 roots_119 goal_119 7 := S_119.noCircuit

theorem low_125 : Lower dom_125 roots_125 goal_125 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x22222222222222222222222222222222, 96, 97)] (by decide +kernel) (by decide +kernel) low_124

namespace S_126
def pairsG : List (Nat × Nat) := [(14, 30), (22, 30), (26, 30), (28, 30), (28, 92), (40, 104), (42, 106), (44, 108), (46, 62), (46, 110), (48, 112), (50, 114), (52, 116), (54, 62), (54, 118), (56, 120), (58, 62), (58, 122), (60, 62), (60, 124), (72, 104), (74, 106), (76, 92), (76, 108), (78, 94), (78, 110), (80, 112), (82, 114), (84, 92), (84, 116), (86, 94), (86, 118), (88, 92), (88, 120), (90, 94), (90, 122), (96, 104), (96, 112), (98, 106), (98, 114), (100, 108), (100, 116), (102, 110), (102, 118)]
def r1sG : List Nat := [14, 22, 26, 28, 28, 40, 42, 44, 46, 46, 48, 50, 52, 54, 54, 56, 58, 58, 60, 60, 72, 74, 76, 76, 78, 78, 80, 82, 84, 84, 86, 86, 88, 88, 90, 90, 96, 96, 98, 98, 100, 100, 102, 102]
def r2sG : List Nat := [30, 30, 30, 30, 92, 104, 106, 108, 62, 110, 112, 114, 116, 62, 118, 120, 62, 122, 62, 124, 104, 106, 92, 108, 94, 110, 112, 114, 92, 116, 94, 118, 92, 120, 94, 122, 104, 112, 106, 114, 108, 116, 110, 118]
def mpG : Nat := 0xfffffffffff
def pool6G : List Nat := [112486638317672, 112520863836272, 99214719608924, 59572915038238, 110209774263912]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 4 => 2
  | 5 => 3
  | 6 => 7
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x8c16c84c5ec87274
  | 5, 0 => 0xbfe59930929743580d52d3b5
  | 6, 0 => 0xef1d8f74c9dcc0d1989b570177c76deb5cca1e8f4900c2cb4121a499
  | 7, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaaaaaaaaa000000000000000155555555555555551111111111111112a802a802a802a802a802a802a802a8050505050505050504040404040404040aaaa0000aaaa0000aaaa0000aaaa000141414141414141414141414141414142a802a802a802a80220022002200220055555555000000000000000000000000
  | 0, 1 => 0x155540001555400015554000155542828282828282828282828282828282d050000050500000505000005050000000000000aaaaaaaa00000000aaaaaaaa00000000000000015555555555555556222222222222222222222222222222255555555000000005555555500000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x3540432104
  | 5, 0, 0 => 0x835475832175352605
  | 6, 0, 0 => 0x8529e768359d76835c9763529b763529706a8352968352676
  | 7, 0, 0 => 0x8352976
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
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
  | 0, 0 => 0xffffff00000ffffff36b4700f03ff83fdf00f3c0630300ffc0ffc1ef00f3cc739b00f03f30345ff000000000
  | 0, 1 => 0xff003f003e10ff0c338c64000f00c701a00ffff0001f000000fffffccccb236b47ff0000fffe0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffffadef0fffffffffff55f53ffa3fff05f3cd739faaffd4ffd1ff05f3cd739f55f53ffa3ffffaaebadee0
  | 0, 1 => 0x55002b002e00fa0c328c60a05f14d711f0055140001f0000005210fccccb276b4fffaaebfffe0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 44 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 44 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 15 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 15 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 15 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 15 then wireAt i else 0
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
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xd37497c9d208be0a3134806914e06d24
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_126 == dom_126) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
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
def pairsG : List (Nat × Nat) := [(14, 30), (15, 31), (22, 30), (23, 31), (23, 87), (26, 30), (27, 31), (28, 30), (28, 92), (29, 31), (29, 93), (33, 97), (35, 99), (37, 101), (39, 103), (40, 104), (41, 105), (42, 106), (43, 107), (44, 108), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 112), (49, 113), (50, 114), (51, 115), (52, 116), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 120), (57, 121), (58, 62), (58, 122), (59, 63), (59, 123), (60, 62), (60, 124), (61, 63), (61, 125), (65, 97), (67, 99), (69, 101), (71, 87), (71, 103), (72, 104), (73, 105), (74, 106), (75, 107), (76, 92), (76, 108), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (80, 112), (81, 113), (82, 114), (83, 87), (83, 115), (84, 92), (84, 116), (85, 87), (85, 93), (85, 117), (86, 87), (86, 94), (86, 118), (88, 92), (88, 120), (89, 93), (89, 121), (90, 94), (90, 122), (91, 95), (91, 123), (96, 97), (96, 104), (96, 112), (98, 99), (98, 106), (98, 114), (100, 101), (100, 108), (100, 116), (102, 103), (102, 110), (102, 118)]
def r1sG : List Nat := [14, 15, 22, 23, 23, 26, 27, 28, 28, 29, 29, 33, 35, 37, 39, 40, 41, 42, 43, 44, 45, 46, 46, 47, 47, 48, 49, 50, 51, 52, 53, 54, 54, 55, 55, 56, 57, 58, 58, 59, 59, 60, 60, 61, 61, 65, 67, 69, 71, 71, 72, 73, 74, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 81, 82, 83, 83, 84, 84, 85, 85, 85, 86, 86, 86, 88, 88, 89, 89, 90, 90, 91, 91, 96, 96, 96, 98, 98, 98, 100, 100, 100, 102, 102, 102]
def r2sG : List Nat := [30, 31, 30, 31, 87, 30, 31, 30, 92, 31, 93, 97, 99, 101, 103, 104, 105, 106, 107, 108, 109, 62, 110, 63, 111, 112, 113, 114, 115, 116, 117, 62, 118, 63, 119, 120, 121, 62, 122, 63, 123, 62, 124, 63, 125, 97, 99, 101, 87, 103, 104, 105, 106, 107, 92, 108, 93, 109, 94, 110, 95, 111, 112, 113, 114, 87, 115, 92, 116, 87, 93, 117, 87, 94, 118, 92, 120, 93, 121, 94, 122, 95, 123, 97, 104, 112, 99, 106, 114, 101, 108, 116, 103, 110, 118]
def mpG : Nat := 0x7fffffffffffffffffffffff
def pool6G : List Nat := [112456577282145, 31986053241886, 100318542981212, 112542359511408, 112348679332200, 93695741009495, 94899021046103, 110279012475240, 108144430117987, 87098432315735, 110317566893680, 93721409822300, 112382904852848, 60676722027550]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 1
  | 5 => 12
  | 6 => 372
  | 7 => 2118
  | 8 => 1042
  | 9 => 56
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x85664e8c
  | 5, 0 => 0xdaf7ad05c63df067b21d119fa2fe42969cd5bd49806840a6663f2dd0599da83d52c948620fd50233093236960681324b
  | 6, 0 => 0x2f20d97f2f0114162e0161142df886382db354082cadde0a2c8726fe2c5aabf92c14dabd2b21e4b52ad9b9172ad41a3f2a64b9bc2974b4cc29440a28280315b121fe232b21a8e2542182f9b22092ea8d204b9eb51f71afbb1e9dd8941df9138f1dd0dc391d09f74b1d07eda61c8bfb3f1c1ea4de1af4948819f1acd819a3e262193481df190488d7189ae13b17f6bf5a17f66e3217ec337017dea81e174c636315375ec513f9e9c20dfdc9e40d82173f0d579cc30cf95e9b0ce4ac8d0cc8dbb20bd7b5c90a92b6310a27e45f0a07895a09e56bda09110bf50830fee3076aa95e07343bc303eb20ac03e14aef03749f020350033201b1e65200ae39c700a68ee7
  | 6, 1 => 0x5908bed258e4630158182da457bd2a23579a9c4c568dcbf355031848549f9a57547bf2f553442b465341ad4c4f639cad4f11b9d84d79f2514cb50bb64c8e24dc4ba0b8154b3effd14b3649b94a6571d94a219f004a17c78c49dcd63648f8c6834899fabe4899abcc487fd16d476b05b1460f320444c6af30442f1a90441ee5034308efc8410af2424104482b40d44b243fcc7ed93f3198f13e484ac53dde15e73db75edb3daf0b163d24179f3c09f0f43a9979e93a2d39cd3a0ec7f4396c396d3952d10537e92c8d37e1ea7f3768f94a370f3d933701c371366fd6a2361139cf349714cf34522c7233bc32b633967753321afc303204159c3072fd112f89c148
  | 6, 2 => 0x906e38808ef7e3048e8cc4648cf978fa8cdb9e198c34b8438c1baec58b5d2d4d8a5eb35a898ac277890e09fe87b76a018798e0fa86546b5084e8e3e684cf7e6a849c2e2e836f92b4833fe95582687eb3821b9c4c80bf60e4808e603f7ff633497f54d1e87f005e967e23e54c7dba41357d6d85ff7b90f0857b4ad5dd78b7eb4b789afcba77359c47756cf26374fccd97741a191f737cadb972d606fd72b4e40871ba53cd70d9a7496f54b3406f0df9ae6f04cbd46de745366d6b42246d36c0376d31f0926c8a09586bb5c67a68ed620064fa8ce46158d84a610e22c360f35e2e5f1afc055f1012e05e48a2565c6681965bbe0abb5aca714159c9e3a9591270ca
  | 6, 3 => 0xc18e893ec11ed75ac0d2e96dbe20c351bc9598ebbc3774c2bc0dc81bbbbeb7fdbb847cacbb40ceb2b9ce5b2bb9a233f8b96108cfb920c377b889bfccb7d24ddcb763982cb4765bc3b36cc8c7b2066f8cb1c02771b1bafa67b17c37cdb12fcaf3b12d9ca6b0ad650ab06b4fc2af516600adf4fb33ad6b0265ad51f70cabec125dabaa37eba8f6d2ada812dd21a6fe7610a6a0978ba62a523ca5db1deca5c99a1da3e5e34aa34d8225a230cd539ff979299e0034b09ac1b0b29aa179349a53f5d399eb048d99a61c30999738e799923d1b992928ae98abcf9595c6eccf957922599578f82194aae60f94996240944bb6b992a81689927e76fc91acaa4690ec19bd
  | 6, 4 => 0xe0aa9c83e09a7b1ddf4548b4deaf9dcfde7f031ede650348ddb95492dd9c4589dc8b5b22dbcbd794dbb183dcdb8544fedb6a29ead95653bbd8746a21d7f7b120d66ff993d5ef9522d51d6943d4581d34d3fbc12cd3a342abd3965e2bd38780bcd3220a84d26286f6d207ab2cd12d4ba0d0fbd89bd0b7c383d0647908d03150d6d01f3af8cff4e830cfbb1bf6cf6d770bcf60239ecf54733ccf0844cecd77f19fcd67ac9fcd47c145cd34cb6bcd198198ccb4b489cb2effdacab14746c9b9f7a9c98b56cbc84ba81cc71397e5c639a8ebc6265df8c61cc5c6c5c306dcc53fc1b6c4edcd4ac46eebc3c405e489c3ad0fe4c2e69e0ec2ad72aec2730acec1f7b389
  | 6, 5 => 0xfffb1e41fff3eed3ffb3482effab988bfe652de6fe24a9defe1001fcfced093bfc1353b2fbde38dbfacd380efab5380cfa60571ff9bc2322f8f7ac82f891a674f880a269f86e75a2f817cd58f7b0dce2f700c706f65e8ad6f5d78a13f2aa0314f25565ebf1dad460f185ecf7f163e770f02e48acf01dc986ee93231aec261583eb8032e9ea946691ea8c2cd4e9324b30e81c9c59e7aaaf5ae7aa5112e7986e08e71fccffe7059627e704dad0e6e12b12e69a245be508611de4524261e2c2c947e28ecd30e233f7f9e0d0e7cae0bb4246
  | 7, 0 => 0x8a54ed6089a90f10894db8b0891d3ec080ed28007dca6b807ca5b8c07682a9a0752c675072f7f9a072b8fbc07269d8107059d9706eb86ba06ea8bbd06e6a5af06d3d5a706cb4f90067b72fa0679547206702c4b0630f1ee05f64e74059368410587632c0562d82e05566afd053c6ec70531292b052a474c05097b7404c274a2049854cd047e33be046c56c7045ad59203e5d37903da3af103d14905037b8987031d5df90313334203037fac030285c302f6ee5302d6b59702ccae8b02cb65c602c3a51a02b5072002af43b60298add00232ae4b0222263701db182601c4277f014b17eb00fd4d7500e3454100dcd76100c98b41009aa86a00957acb005db2ab
  | 7, 1 => 0x113ef7131129b4bb11113fdd10d0e7411090d4931019c3b40fd04d310fc21ad20fbcc5970fa412380f5e5ebb0f2ad1fc0f2360c70f00e8f20eda3acc0e9ae28d0e977a600e6fa2b50e64937e0e4113d60e3a65150e150fb00dcbec5d0dc3bf030d9595f80d69f8b30d46f84d0d37c6c30d1cb5990d05d0f30ced781e0ce706bd0cd582ae0ca660d80c51f0e90c451f2e0beef12f0bc4e2d70bb16cc90ba052fb0b7718610b5397580b4e86960a9a9b930a924d050a91bd830a8682730a61ec200a5779500a3ba75e0a35e04f0a15f3e709e8b8d709e815d909c352630990f8f6098f4acd0989009f0975d7d2091653d808ff05a508ec0ac908b4d95c08b20ca8
  | 7, 2 => 0x19233267190d62d619011df918fa936918ee90b718d47d7e188ddd57187ebe00187aa23a1874ded0185e48ea181c0ca3178314c91776e90c1775f570174d9cd01735e2c417291e9617219a4d170ddaac16db87d516a8bd281686e597166ec12816658c1a166030cc165b8a97165ad6cc162b3f27161db57d160187df15eb03f415c96317158ea45c152e337514e5f05114b6dbab14918ffc1488b2a114550642144725c4143cdd42142dcffa13db80c413cca60e13bb170513a92fb813a6942613870ab2137d159a13525e14134778851302902812a63424127fa476124ca79812373fbc12244500120d61b1120d0f3e11fd0d52119b4df511949130115b7150
  | 7, 3 => 0x2014f6c6200d1e752003596b1fd811c61fd4b6831fcdfbc71fc4db351fa8382e1f8031511f5c86281f3f09f71f39f1401f36eb691f0ebbb21efb0e661ebb6f221e22fe391e142fe71dff30a61df2033f1dc68fde1d4a22ce1d3c2d0e1d3020341d2196c81d1043301cf51ab41cd1546f1cbc460c1cb72b1e1caf01861ca7503e1c93e7991c92a7e71c8014c21c5f6c3a1c5bf2c51c1b4f211bf5e1041bea47711bd0ed661bbca6341ba487b41b7ea7731b7c88eb1b5a390f1b56186d1b1bdf051b10e6f41b0c98891aefe2661ae187861ace148f1abab8251a8af6b41a468bb51a3b5f241a35a33b1a2c8aec19e84f7f19a37236199b8946195e111b1931313f
  | 7, 4 => 0x268e3f46265d76572604191425fe02b425c8bcd825c4919625b64e9e259602d1258993a22580b18925615580255e07d7253bc92c251ff9a025157e1924dc2bde24a746b124a7126b248b05f62457c97324115f1d23f4142323daaaca23d7913623cde1d623cd57b723ad2b28239e1706237c27332378220f2372d72e236c03ce2351a01d233d998e233bb589231f235d231c17d7231151c222ee679722cbbd57229214d422853e7422776461226f8be62248501021e5623521af3d44219797bf21833ea12174f911216f5119215c99cb2121cb372119327220ec95f420ec656720d44a1520c57e8d20a3fdbf2095c482208cfc25207a4cda2040697c203fc949
  | 7, 5 => 0x2e2af0ab2e1146022e10974f2de1a7bd2dcef4e22da3ac5a2d94e5da2d920e5c2d46e0c92d4018832d36a8552cc663a72c4f9a012c4f87552c49b8e12be638e72bdcf09b2bc41b672bbf38c12b8f94382b895bc02b57f9062b3be98d2b2ee6b12b18875c2b03ffa72ae907422adea7142adb70112adb17f52abb391d2a974a332a6230c02a5c92ff2a23f4e029ffda8d29e3487529d9355529c0dace29adab60293a71f92931c02929018c1128ec610d28e7344628c82b4228c747de28b5cf0b28b34ca628ab0abf28a985ec28a03c07289969d028727a442831dca6282aaa3b27fd4f1127e88e05279ef905278bc274278b7ca52763609f2748aa8e274327e3
  | 7, 6 => 0x35fdbf3d35d77e8e35d2ac593582d567355481163547af6835182b3f3511e8b535001e8d34d99d8934c0a98034b1ebf2347ab70e34065d9933f944ca33a88a1d33a2557d338343ee335a973e33476c91332632b2331534613304734332f7c6e732ed397532bdc416328181fc327dfa05326a603732385ea931ac721c31aa84b73151dea3311bb3873104ac2530ea050630e893b330d324b630cdbf4d30c1874830c0c03f30b1fb2c3096061d3084f21b3076430230672346305d900f300cc5472ffe65202ff316df2fa77c282fa1bc442f9746aa2f8b44352f4f3ae72f3605002f01caf22effaede2ee83a8a2ea2529b2e5488252e30869a2e2d98992e2afef1
  | 7, 7 => 0x3ed3e4373e4b1ee13e2397c03e0d8eb23dfd546b3df1af803dcc738c3dcb5fbb3dbcd7213db5a0413d6d90453d45f12b3d3b064c3d2edc593d1524cf3cacf7b63c763adf3c1464d73c0ba7ee3ba5cbe53b8dcaae3b8a2cb03b4f2ebc3b0d46bc3b0164463af7f12a3aedfba13ad32eb03aa542783a801ce83a7944eb3a6dfa2b3a6ce1cb3a6769953a24e7783a15bdcf3a12801f39cae2fd39c4b5a9397fb775395d73d239319ee83927368d3918c5e2390150a338dddf433892a318387e76723878e26b386fe1ce386169bc3857cbab3852705d382d9bbf375921fe375008ca3734ec3337235dc3370cfcf836ae2358369a158a3683cf8d3652973f36205800
  | 7, 8 => 0x470d60ae47025da046ec3db946e3fac846dbfe3246982691466de16746532d6d465258e746401453461ee8004611317c460f320445f90d0d45cebaee45c6b7f84598f8e7459003fa4581bb16453dac4745117b4044e646a044b6707344b37bcb446036eb4434ab20441e1f684412fe8643d6326943c14207438791e1436738a24361a93f435ae090434e2aa44345535f431e5fe642e5da0542e4dc3642d04324428bfec1424d1e514234e40242308009422a4e4241d9dc8d41d6f37d41929f4341473f4b4128b8584080d437406ff8b6406732c9406011a84019330d3fed202b3fcdf0de3fa9d7153f73467a3f66c3a93f61959f3f2e5e1d3f0028873edde1f4
  | 7, 9 => 0x4daf738d4d9b1f0e4d8ff10f4d4a38974cdeec904cd089404cafc42b4ca055284c87408b4c76356f4c3be6884c37c6724c26d1e64c1cf3cc4c0f6bd24bf834c04bf21a1e4be9b81f4bd606374bb611254b9d19a84b8f52314b8e6f574b8ca2ce4b5b394b4b4b224f4b4903c74b1ddb444ae021dc4ad973d74ac5b9a74ab9876f4a9105ab4a8ba9614a77870c4a011a0449f3b1cf49dd75b749c3ddf94991c11b498c6bec496e2537496aa61e496804224955a030494dc8ea49489e2a493c112549356774491384b748e36a4a48a6f85548a0f85a4891a869484b38dc48471d16483e998a480663eb47f4ffc147c3045647b4076a47518ffe472df71a472c79c2
  | 7, 10 => 0x54df790654c5c3a154ac180854984cb35497707f547bf2f554758c555473c18d547039965465cdfe5462dc165442c47554319296542a9e3a5422d80d5410e65d53da855c53b74a9a539de95c536a91e25357a39c533f520a532dee84530a146a52fc013752f5349d52dad344529eb812529265b7527fbf775250e71d520bfec051ff04d851bceae6516870d5512e17d450da0ef250b7d3445094922c508d61295046c7b6503ee0055025c54b500498bf4fd735c54fc84a364f9b58fd4f55e7254f52bb704f475a144f18773d4ec64ed34eb8a3384ea905554e75fabb4e630dd84e4481e94e2ccf5f4e04f6154e04851c4ddf04e94db7fa7f4db3d8414db17852
  | 7, 11 => 0x5c8581a55c7829765c6681965c6039bc5c1a795b5c09abb45beec3b25bd404c65bd03aab5bc1c96e5bbbe13e5b1b5b295ad672cc5a9addfb5a87a3155a84ef8f5a5679105a4a07d05a3f1ea55a25d2055a04736659fde2ca59fc3d5a59c7dc1a59b2f5d359aaf6c459a76ea159936b9e598bd1275982fb38593190ac58fc3f3e5821f3d657efe95c57df5c5557a962d4578f333a57896fd057774306572a3662571ac8f057105f8756f7436b56d2f67356cf2e8f56b5173b56b3893556a978f556996fef566de424566cf69f56522feb562077c355eca32755e8acb955e5f96d55cc635b55be50ef55ab7c24559ae2435517ad0b5504e78254ff352254f15381
  | 7, 12 => 0x65a3f96a65a071736542147e64e4a61b64cfb05664bc79c5647e4f74647e3e526459876964010962632f3cb5631af7e9630a18df62f2ad8e62e9a1cf62d1bbfe6297adce626d87ad6236c44d61c4ca0961c4648d61b8fef361ab2e666181971b6176ff936101f15c6036b916602dc3725ff72cc25fe8db155fd8f5d75fd6473d5fbf91bb5fb94ce95f5fcfd65f57bf115f51283b5f4173ee5f3041385ef2d4775ee1b02f5ea905645e7a70745e48c9a45e3f459e5e2937315e21f32a5e1e9bf45e0501665dfd2e695dde03f45ddd22a35ddd122b5dd98a345dc21c285dbf7c615da43b845d85382e5d4a518f5d448e255d378f395d2df83f5cff864d5cbea734
  | 7, 13 => 0x6ddd75e16d97da976d83f4d96d79edae6d6340dd6cf638bd6cf31dd56cf2899a6cec92016c5f0b096c37439b6c15e9156bdbbe3f6b9178b06b828e3b6b7f01cc6b7eab7d6b3addbb6b12ba756b05c4486ac05b686a9942516a91573a6a785b596a5e80fa6a5d6d8d6a395ca76a0a68cd69fe468069fc764669fa57be69f72db069d17f0b69b07c0a6943cf8f68d99ab168ce3dc368c9207468ba7f1368afb552686020f8685310e868493ead6819581967f8662167e2179067d199da679e9220679d2e7c6782860066fc8cd366f2eb1466e9484066deb58466b9bbb666b227d96681a9d266645d63660fb0e36602c52a66028f3c65f834e665e8e1c765e403f7
  | 7, 14 => 0x75eb62dc75d6697375ae762f75a999bc7570a5497567283f75517b82754b7675751628f274ffc07c74bbd4ba743ee0ce7430d2da73fad5ba73a2ad45737cadb973405c56731dec597318b350730835df72f1848772e6cfca72bce2ca72b15712725cb80172378e61722e46e5722530ed71f0a60171ee1d6671c97196719899b9718d988e7188028c713999a571147d82710ab6ce70f06965709c0de6708c04e070607915705a60a2705255ab703e3a6a703d20ac702d52ec6fbcbc376f4ed3d16f0d31046edcaf6d6ed12c216eaed9536ea37a076e93a4626e7d88a06e6c0d696e3149cd6e2fbe2a6e295eb96e225e3e6e0474926debdad26dea74516de78ef0
  | 7, 15 => 0x7c8e66227c6b15987c5a822b7c4a36d27c315e367c049b887bfd909a7bf5e21c7be6b32d7bdf4c367bd4fcb57ba893367b9f24317b7c66037b7562417b6994847b4e07a07b35e3317b35cfc17b22aca07b2246947ad042277ab94d377aa2ea437a9ebdb07a9af9cf7a8277b17a43d3547a33cbf279f31e18799058d5798172cb795538f8791c75f37907e91678f976c478e6f50e78dfec1578bfb35978af36c17897571878875742787729be781d3cfb7814fb1477f5cd5477d838fe77c2d5b177b09080776d562d7756b3d07753c4ef77210dc97713c9a17708e95a76f5b2c976f2570576e0eed276ae62df76abe47e768628ac7654765276497d33762ce7f9
  | 7, 16 => 0x84554d618442f5cf841b593183fff40483fe0d7283bdb7d783b4ea1f83a310fb8395fa128373d6ac836a57f882eac36982c4879382b9ab5582a18ab28285c6918269d18282649a2082483f67823aeeab8215a080818950bd815e45788159c9f08141899c81123de180f9ab9280b0623380980f6f8090e31c80761e00806297bd8059dc058056f2548028538a801ede117fefb15a7fe1919c7fd1139b7f9565377f87c46d7f7777bf7f6a15a97f3c91207f1aac2e7f1091bf7f0d5c5f7ebd748f7eaf71887e4275977e36f1407e1cc0b37e0913087e014e3d7dd0fff87dbea5f77da3ab0a7d87add67d475ee27d3bc4377d2cd0197cd4ce537cd4847c7caee35a
  | 7, 17 => 0x8cdd274a8cd964bb8cafb00e8c492e8e8c0fcc978c09a78d8bf404708beeb5d78bee0bd78bec974f8bea85a18be6c0b38ba885288ba4d5568b46c07c8b41456d8ab1aaa88a666e7d8a516a6b8a4cadd08a0b97aa89da4aa789a49466898c180c8973e9a48951777289260e28890870db88f206c488eecc6488de689b88dc4f8288d88a2d88cdd0f988b0944588a5e1be8882b6378850a2258822531b880cee8687ef607b87e2d2c087d9d22387c77d85875cc5a7875bae16873f709d872c744a85ad787d859f425f8550838c854dafc385416ee3852758b68513cfbe84e4bebb84b54a5f84a2a973849a35be8496e31e84964c168490abad848f9194847892e4
  | 7, 18 => 0x93c53f13938090af9374e84893646bf09334d6a192d685dc92cbdb9a92b856d692addc8092a543ce926ace639267466c92581d029254013c9248a434924798619221ab10920fd1ec91c827d091b217d391ad297d919a97cf91945fd99162ab0991469563913362cd9113a2ba9110daea910f41c690fb7e4b90faa97290f0952e90e847ba90e37b6190da2e5190ab7929906cc8fd8ff611ae8fd9e90b8fcb74758f9568fc8f5a87fa8f5371058f4736618f2c7f6c8f212ce38f156fc48ef7e3048eea1bbb8ebddac68e3dd48c8e24fbd48e0bc07a8df3f5888deb1aab8dcb43fc8dc931fe8da56d178d9476078d68e4fe8d581d288d44168d8d32f1478cec9596
  | 7, 19 => 0x9c8253ef9c1267809bab27c59b8fb2109b69b2ca9b680f909b4af1969b3bcf879b08f7629b0709fd9af693239ac529a09ab5ef7f9aa176529a9081629a90102d9a71029c9a552cae9a54f9609a2a8d2f9a1f04419a1ae87b99e19a3299d39a8b99c3a88c99a96ef6999572f6994f0535993a6305991a769d98dcbe0e98d7655998a645749886f9ef985889a89856b9959841accc98168caf9810e8aa979656a297457b0a971df7bf970a290297047a5c96ec295d96a88150965daa8995bd1dc29575994b95738f3a9564ff67955b5d46955a26cd9555e7ed952eabf5950e8f5a9508a48494a40e89949cb6d394750ca294640375946084ed93e2e59293da54a1
  | 7, 20 => 0xa401d783a40160d4a3fff08da3f275a7a3ea7307a39daa41a378b4b9a3406834a2f449c6a2d4b0bba2d128c4a2b19b44a2af6169a2754b28a2685d91a23c6f93a21f608aa21cf4aea21a931ba20951b7a1d567b1a1d49452a1af4b50a17419bfa12ecd69a117e473a0c6f477a0bfbf66a0801229a0761805a00816c69ffc2c029ffb52999f73db939f3780289f3403d49f2dd7079ef5815a9ee33ce79ed032089ecddde99e8267929e80a5b39e5b78069e5a14da9e5494c79e44d2389e0b91d79dede79d9de821ad9dd18bc79dbd96649d74c0369d56dcac9d4c36309d2587949d1ccf2c9d1992669d16f8909cf785229cc42ee09cbc98229cb2a2349ca0039b
  | 7, 21 => 0xac523555ac2d1129ac2c6002abef5dd6abbbaa1baba17a17ab88b128ab756085ab739c09ab392a54ab138f0baafa63baaa5056b2aa1d5a1ca9f31830a9efc862a9cc75e1a9c19100a98b533fa978411ba975b853a964a337a94deda7a93de178a92d2baba92d13a9a902be62a8a6c1d8a8331adda830697da82e5aaba825fb50a7d8b92da7ce4ed5a7beda6da7596435a75735b5a73adc65a71f7285a6d67604a6b712faa69dcc48a699e0a7a6971700a68c754fa67addbba6572dcea6478cf2a638dc61a5feb2c4a5ecd2b1a58839a3a551326ca5458070a5131d6fa4d55030a4cde5cda488fc3ea482d6dda468aa87a454e127a44f2b4aa447ae56a418a43d
  | 7, 22 => 0xb3b5714eb374fb76b35d4953b354ea9ab3339c52b303634bb2fe2291b2e6f780b2e488ceb2df2d80b2b73e45b2b65ccfb2789a5bb22352f7b2115aa0b1ea7882b1d39f3ab1c24a7fb12eba5eb12b8a76b11c225ab1108cb0b0b93c27b08b28f8b06b73f1b0512fabafbc9eafafa095e0af91e392af7c2f46af750a15af5c0aa0af586127af52cb6aaf30a67baf1f112caf1e1cf4af01c3a4aef18a41aec6dd05aec19b9faea20834ae996afaae4ba084ae46bcf3ae3b6e1fae322b3fae1cc239adf88a58ade460c9adc0bf04adb56631ad87244fad41f4dcad3a037dad172116acef2883acdda7dfacbd1471acabc3d2ac9d4b7eac8c4250ac5bd2c7ac564c50
  | 7, 23 => 0xbc0d280cbbe2090bbbc5da1cbbc3745abb89183abb7901bcbb70eca8bb45ae94bb3418a8bb1884c3bafc974ebace1b3bba7e2584ba50a5e2ba33ec5db9eb836cb9a69b0fb951b987b94cd0e8b9375b9fb9012b50b8ced7c7b8be81a0b89a4bd5b874fc83b84bc6d0b846c6edb819a5a7b7f81430b7ad1ebbb7abe818b7a1f54db77241e9b754e947b739b4d9b7303d0db72f2cf1b7071ed1b6eec95fb6c626e1b6c11026b6a0808bb68ef664b67811cdb6717681b65cdb69b623ac0bb5cf45d4b5c76baeb579a138b5663557b55bb435b5582c3eb54488cab530286ab51290e2b50de9bfb50cda0bb50a61c8b45d2689b44640cdb4098ec8b3e83fc9b3bfe351
  | 7, 24 => 0xc537b917c52c31b2c526a1a9c5186684c4e68957c4a1a0fac49a7072c4852277c47e3942c465a25dc4552337c43be9b6c427aa15c403ad38c3e25d53c39d3cfbc398714fc33a5035c3246cf4c2e848e7c2b93408c2313a80c22a08b0c222323fc1ef4465c1c6a856c1bd966dc18604b2c17e92afc16ef3c0c16ce0f6c1609695c155e733c1275bc5c0c27199c0ad0e6bc082a4b8c074a723c0747cebc05b6139c047c27ec03c5ecdbffe1095bfeb2b97bfb78c9abf9a88d3bf6b8354bf6b2baebf3fd4d6bf16cc31bea4e1c5be749380be642babbe4758f3bdefc212bde778f5bda6d551bd816734bd67066dbd339cbebca82f10bca59862bc53f60abc4b637f
  | 7, 25 => 0xcd7830fccd726d92cd679067cd3d5fe9cd274301ccf4def1ccf20270ccb985a7ccb4b489cc9c318dcc8bc1fbcc88d239cc669e25cc478247cbedf5bbcbc5e90bcb9fec7acb64243acb214f4fcb03894ccafb6ab6caf4fdf3cad384d9ca66c02bca4884d2ca39f20dca2bc237ca100e84c9f7080bc9e741a6c9e5c2adc9e3a425c9dbe0cfc952a32ec9497546c94813a0c945605bc8fa492ac8844109c86f33eac861f688c84f59bdc83e3575c81d73e1c80e3263c80901c9c802a480c7e261f9c7dde41ec7d6f5bac7adb006c77d6521c77b0414c74f970ac73b98b8c6e5d93ac6e1bd74c67ed741c639282cc5f41714c59cfdfec59b4121c56630fac5464492
  | 7, 26 => 0xd227c0c0d2218c4dd2053240d202a09cd1f2a976d1d9f268d1d9204fd1d4c5dad1d3c1d7d1a91410d1a4df00d1a4b4c8d168923cd160406fd144a0a0d130158dd12462ecd1105c85d10f5981d0f9b3c2d0de5f43d0af28cfd0a2f2ecd07d66ffd045cd86d038fc84d02833bad024ef3bd01640fcd0100f4bd008803ed001ffc4cfed7128cfeac9e9cfe00e55cfd519a2cfcce651cfc44362cfa4cb5dcf72b32dcf6c3629cf5d67b2cf4c4c6acf407144cf1008b0cf007eb0cefcf6b9ceec91bdcee16814ceb75b5dceaf5402ce860bb7ce85770ace849c83ce4fd9f5ce4e1258ce2a00c4ce143b7dce0af198cddc2cc9cdb60cafcd9d804ecd88a925cd886acd
  | 7, 27 => 0xd9b69e25d9adeb45d9a827dbd969bdaed944bbf7d92f797bd8c55910d8c02ba6d8726130d86c86d8d818a4a0d7b762f6d7a57b10d79fc674d78c4370d786c149d74fbb92d74b9fccd72631afd7244ef1d723b091d71006a7d6ecf6dfd6a942bbd682427ad66ff993d66a4724d659e249d6586272d654ba97d633f60ad616c134d606e056d600bbaed600ba5dd5d1d8d7d5b7f70fd5b222e2d58b596ad5723b89d46da0e1d43ee6d4d41d1132d40d082cd400d373d3e51f19d3bf3db6d39c51fed3984e2ad34fbd5ad3208cfbd30e7a80d30e61ebd2f72a3ed2c617f7d2b1965ad2a55aa0d28c1497d28a48fcd275bea4d25c038fd240b5b8d22da76ad229cd8f
  | 7, 28 => 0xe2e25028e2df367fe2a5312be293de15e24c7b7de243d4c0e23cc773e20e9720e18ef674e18d4dece13de105e13cfe9de10665c7e0f8803fe0e9f8b1e0bb4246e0a2eb0ae08b4e88e05786c3e02fe6a6e02ea024e01c9ac7e0119ff1dfd6b952df9914e2df7e4a35df293675deea97d0de5a3219de593c3dde50faa1de4894d4ddf25f6fdde397fcdda7b50cdd87a3d8dd6ea5dadd632c39dd455094dd4169eedd1f7e3fdd0b76a4dce44364dcda2a33dcae06e2dc9f5b07dc77b289dc3351e5dc185a64dbef145fdbbbd8b2dbb49797db80e385db6a29eadb2d59dedae8fa02daa84752da673c14da4d867dda49790bda39067eda1b9afdd9ec8cf9d9c529f5
  | 7, 29 => 0xe95de944e8f24772e8d49d57e8d3fd05e8a85c02e88de3d0e8773174e840195ae83f0724e83af8b5e8314373e7ff7344e7f9ecdfe7e61875e7d97a98e7d186bee7bf7392e7911db5e7889a4fe744fa7de744921ee732f98ce7241447e71e7143e6cc7cd7e694ae06e64d9b50e6249c66e619fd63e60c43b9e5fce83be5eb0704e5e32e60e5d9d306e5d3c32de5c79adee5abbc3ae592816be52c8fc6e5197575e5131811e4f7ceb8e4d7559fe4c54d9be485ba91e46f6aa2e4524261e43e99c8e43165f4e41c4841e40dfedee403b329e4002b32e3f14ce3e3d9d697e3d08cb2e3ba8fd6e37f4679e3784443e36562bde35afae6e329c42fe3179847e2ecde1b
  | 7, 30 => 0xf042d506f008d9a9efdfe170efd50b66ef6a708def2bee39ef17a210ef08c131ef03871eeefdf988eeefc172eed2b9b3eec41471eea62c6fee936416ee705504ee5c41c7ee199bd5ee0cd4b3ee0badebedb5ee6dedb4ffc6edb1d2a7eda63b9ded8889f2ed853575ed784389ed772186ed73e364ed5f8d4fecf5c8ddecdf4bdaecd6a87fecd489f7ecb0f16cec8f77e9ec86bf81ec8630b2ec6d1331ec4ee1c8ec4ed445ec327af5ec296628ec1a5c24ec1a55b1ebcdba36ebc656c8eba62559eba35667eb9773f1eb502601eaf38a52ead28c38eaa5bfdcea993233ea4dbb54ea2c7e8aea2a57a9e9deb414e9d6bf0ce9d2a346e988f496e984d8d0e96eb876
  | 7, 31 => 0xf7f60feef7f01294f7de9882f7b43823f7aedcd5f77516f9f6d85990f6be1b59f6ae2d55f6819ca5f64e45d9f60f50c3f5ff47bdf5ed20b0f5e03c05f5b17d47f590d538f57e62f9f51d45bdf51b9b1bf500ba11f4f61812f4e2068bf4dc82a0f4cee2faf4cad83af4a67251f4959a9af494a606f48dc47df486033af47d0dc4f47c8197f4694b06f447d024f4216b0bf40e2feef3e928d1f3e65ab9f3a93316f3667e36f35ad1cdf33ec79ef33dafdbf3127b3bf30616abf2f00546f2967310f264f621f2437fedf23d4da3f1f919cef1d24de6f1cff767f19ff405f199cb83f180fe26f14bf770f0e6f45bf0cbc6f1f0b3f493f0b3b958f087bb72f05a6807
  | 7, 32 => 0xff3a73d5ff3887e2ff0e5f39fef68ba2fef47c63feb054cefe91e2f5fe880d49fe6bb3f9fe6a0aaffe399fe7fe0a99f5fe0093cffde4860afdd85e3dfdc22a3efdac0e7dfd9c6aa0fd903369fd82303efd44abd8fd0a2d38fd0886c5fcdd15f5fca4eae2fc86c718fc792c06fc6ba056fc5978d2fc09642efbb3eaeffba02ad6fb9fd784fb763187fb21b90cfb0e9d19faa06856fa7f49d8fa6d2ca9fa4ff806fa3ba06dfa0434e2f9ff19d6f9deadd5f9dc8960f9c94e43f98c2f64f93ddf5df9335969f92ad7e5f915f022f905cab7f8e4b3acf8d54773f8d3c12bf8b68fc1f8aa079bf87c35dcf877473af874c9fbf8633169f8452433f82af933f8150662
  | 7, 33 => 0xffc34869ff8e117aff797c13ff7515ceff68985bff3d0c90
  | 8, 0 => 0x100673930fd78a7a0f5790440f43a3cf0f2555520ebf39420ea43b7c0e6e27760e0815b50dadfa5a0d82bce40d7d6c860cf90b1c0cd062b30c5d09e50c51f0e90c3965cf0bfe0a830b907baf0b0609310abeb7b10ab35a530a944c7d0a924d050a7c280e0a7b81a90a79ceff0a6e173a0a4627ff0a2c15650a1fa6d609de22d109c00ece07db97c807d6e69c073f88a0072f7f9a0703f3cf06f8520306e1b524064e1a2f0630f1ee05dedabf04c06354048b09aa0449746d03b7b653039fa6b50335e21d030b9f2e030285c302c61e3b02b2e7c0029f3d03021425eb01dbcf0801556713012c9525011ae94c00dcd76100c2c4c7009aa86a0028e6e600274461
  | 8, 1 => 0x1dca0a4a1d7eda631d6cc1251d29cf891cf51ab41cb620801ca7503e1c726da01c4397801bfa5e071bcad3701b7a5e6c1b5837d81b5611741b2c93f61b23c1681afe2ed51ac0a6871ab270b81a8a871e1a69146e1a468bb51a0a904719cec22119adf71319629407191da05119056fde18f6971718d249fc17e236e617beeb92179e925316fa6d0e168f19c116410bfc15ecdf7b15c9f8f41526407d14e4c63814d8760713e03d4013d5d67113b9b2991398ef5013741cbf13525e141344524f13172ba712afea60127e084312621fea12125046120d0f3e1203cd3d12034bf411f2fca411aa665d11a74fbc1149201a1134d98b10cf47f710bf0189100ddd37
  | 8, 2 => 0x2c07c3d52b7606152b61d0852b1fd4852b18875c2af013f42adb030f2a92cbe42a4383fa2a23fcd82a134ad92a03bd0c29cf964b299e18fb2946da27292cd5a028f77bf628e43b1e28e371b928d3e30728d33cda28c93b4a28b34ca6283e128927b71d74279ef905278bc2742770017727335ae826e82b0126404a90263c19f42629e4ba2617efd52603f20d25b8ea7e2591e646258b089325050bbd24b7414724adcced24582c8423d66c0123d4433c239cfdf3237cdf75230d28dd22cbe4a522a83ace227957f7224ab55921fceae321b11340211ed87820d53b2f20d44a15209f6777209a6c6e2073dbac1f714bb31f598dcd1ec5cdd51e7a9e281dedaf2f
  | 8, 3 => 0x3ac240543ab903833a5d6d8d394fb8b4392c4c5d3918c5e238bf936638b598033878e26b38334b8d379bce5137839df33758d8c13740a3f836c21e2336703f8936650291360b263135d77e8e35d682b2357b3705351f28e73517af4534fd8f9434b61b213415ef49340a2dc333fa8a6f33ec113e33c660013380ffa7326090e2321af5983209bee431f8b32431e4c1ee31aa84b7316461b030f8a76830ef0df930dfb2f830be633530672346304d10ac2fa0f73f2efb36e42efa42272ee480802ecb0af82e8161812e5ad0f42e33970b2df04a142de250752dc2dfc42d9c2f0a2d8fa4172d85324f2d3767d92d194d4a2d0125432ca599e42c54b4db2c11e667
  | 8, 4 => 0x4a225d604982a83a48f2133348ecdfec48c49ed048812873485d335648262bfc47b4076a47aa8650479eb2bf4750e8494747e7a84729fcca4719203d46a00c7e467d24f3462e36a1460f732745c4a49d4553225e455186bb454ab35b451c491b44fac76444a1f9124464ac9d44542e9c43ce3f714328eb01431145a44273a13c422334834210a9cf41dca50e41bedf38416b83fa4157e95441579f7d4129e34b411db98440fbaa5140c24e1740bb7374404bf1993fb6052e3f96d4a93f6bf1183f4c73e93f3c68383ed3e4373eb9d19d3ea9d6383e95daab3e8e344a3e70b6583d5b38783ceb48163c5b53ff3bef7fd43b860e3b3b7a38d33b6409d33b6203c2
  | 8, 5 => 0x5c09abb45be9bf4c5bc117205bbbe13e5b9c324c5b75e7395b104e755abc8ed05a85d80d5a659f515a3189ca59e3bf5459d44cdb5975dd8458afec9558627f1a5843cc145759a0dd5709eed656f6dacc56cab36256bc14ea55802c59555817c9551c322b54faa4b65497707f53af9a6d53ad0ab1536d36bc52f4ce4052c7434052b0a2c6529774c25288adbf5287781551e8ca4851b693ab5169f3c250f2b44d5024b8534fd860234fb656414f47666b4f402cf04f3dc68f4f23b3f54f18773d4ef8d9b44ea4dd984d8b8bdc4d54562f4d1f0d0a4d0926484c976bcf4c197ce34beff0934bb054c54b9d19a84b7de2204b1f15314b1a6c944ae9bb874a3e1242
  | 8, 6 => 0x69a020e96992b6f76990f250698745fb694327da68cac957686b79bd67fd978d67c38335679d2e7c66b9bbb666a00faf668492776633c4bb660fb0e365b7cff065a3f96a65a071736589e6d0655ad61765386bc5650d0185648b31c7640b0b216388f31c632f3cb562e4a824629d57ab6256236e623d59bb61cbcfb861c4ca0961aab76f6182ff096176ff93615cecf961437d3a6123ef4760de9ed75fe8db155faa0f485f42f66a5ee1b02f5ed814615ec4e5225e9179445e7a70745e76f40d5e46c38d5e2929975e10b92b5df314645d85382e5d7a95f95d2960755d2251fb5d220a4f5cf92bd15ccd19515c99a7b05c83f2055c6d87de5c2fe5c95c2d3143
  | 8, 7 => 0x7761408c771805597703944876f5200b7656ba3b76552a807646b1b376104223760a403575ae762f75a33844757c98e9757993917546e97a74b982d1744b2fc67433b9e77432ac4a742490e174202eff73f2d57473effae773d6544573c806ee739aba4d7349f80672f0848b723112c271e3484c712eded371246430710ab6ce709f29e0709007b3701382ee6fefbffa6fe334a96f96aa0c6efb5b9c6e9f6f316e2fbe2a6def1a866def14606ddf9bf86ddf391b6dc9ac696d7021b16ccba2d86c9dac1a6c7230226c6fb5386c3fb0cc6c2af9786c21c35c6be59fe46bdfc9916bc50eb06ba28d866b6945db6ab6de616aad1ab56a9ca6ba6a08f33d69f47773
  | 8, 8 => 0x85e9baae85ac8cf985096e7584a4eb09848e733984554d6183a2a3aa8379858d8335bccb82bdd06b82912c538269d182823aeeab81825f16814eb24380f8674380bf2f2980761e008059a2528028538a7f7777bf7f1aac2e7f1449e07eb1fcf27e66cd0b7e64327c7e439ce07e29b6107e29734e7e22d36f7dbe67387caee35a7cacc4a47c6b15987c6652a27c64df8a7c5b23ec7c35fc257be7163e7be224367be06ce07ba151157b71e4607b6994847b560a617b4f81ea7b34b1e67b0410d47adff66a7aa961167a915ed17a7d51517a74076c7a72d5957a5260d57a4a86af79fe75a079fcbc3979eed83c79eac4a4799058d5796de2c7789c2ad6781bbe88
  | 8, 9 => 0x943c37c0942285489403e07a93ef512a93ada7f293808039936e5d7d931d62d092e0a5cc92b76c1d9292db56925f47ca924c0e4492271bc392251e76916cbbed913ca0a890f3b9b090e558af90bb5efa90a7af9c906cc8fd9052b663904481bd9016997d8fe15a178f7e85b78e8a72468d8d8c8c8d3fc2168d1ef3018cf9d90f8cf5db518bfe1f158bf9ac1f8bf8ef468bd5dd3d8b313f378af104c38ac9c9408abc432d8ab1aaa88a80765f8a59084f8a4cadd08a31c0758a2c30a9891d8b7389162207890870db8900296988e0c85d88d988be887fc317887d9a7e8836d17687eccaff878f7c00873abcfc873a7812869920c38679d8ee863e8dca862c0e78
  | 8, 10 => 0xa443ceb6a4219285a3bc95ada2dc573ea2bcd0bba2856c09a2685d91a22ad984a21a931ba1f93924a1227608a0d911b6a0cdf1f5a0580e3aa01ea3699fdffdca9fb759849f7083209f665d639eb37de09e7fde839e6b37349ddc40279d99e6009d7dd3be9d5b548d9d4346a79d1eedb49d1ccf2c9cf57c319c8387569c702a6a9b6022589b3bcf879b2729919af4a6149ac5a49b9a74c3bf9a412a469a24df759a1f04419a1ae87b99f3538199e605dd99563c299953801d98e75f9c98d6290598cdf0cd98a02c33988a940b9856c76d9838f144980b9786976cea5a973ed5bb971b78fa971576b396c7ac3d96bfd52d96598bf095dafd75955b5d4694a40e89
  | 8, 11 => 0xb6b87180b6ad522db5f3d32ab54ee1f2b521d7e2b4c678f3b43e4dd5b398956eb38bd90ab36f1e86b34acaf8b3491b5db3294770b2eae545b2b08fa7b1b9b89cb1935d20b12b8a76b0ba412eb02a5e0aafe6373aafb0dd90afa9f389af1e1cf4af01c3a4ae9e95c5ae13f666adeac070adb40031ad59fbe6ad0ecbfface34454ac905a35ac857047ac0707d9abd1ae2fabb93d63aba938e9aba72f48ab5143c1aaf8f363aaab0016aa913bfaaa83b7faa9dcb0daa9167427a8f285a3a8adeb37a87d0737a7b45779a787170ba77df1eca7325707a6c36e48a69ea38aa6478cf2a641cd3da6132c8fa5979a20a53e5d47a5131d6fa4dddfcfa4c972f6a477a994
  | 8, 12 => 0xc8056c20c7ca2bc0c7bf2e41c78ef939c749d4ecc5d12534c5bd75a7c5abd254c57678aac56e85b2c50d2899c4fea445c4c3a943c4852277c41d1915c3c94e1ec397ce49c35c2706c31a71ffc267a10bc25b793ec24a4dcbc2054b3fc1c7c6d9c188a4c0c162c2b1c1162fb5c0b1d38bc01f313fc004294ebffa6377bf6ba5fcbf043721be9151c1be3cff8dbdadf2e6bda79e73bd29a123bd0b56b6bceb6dddbc61b383bc358b80bc0d280cbbd8456ebba1d803bb314856baf6b536ba926bc4ba84f501ba7e2584ba6412eaba5dd02cba193071b9dbbcf5b94a71c2b91fb8a3b917cd8fb8fca74cb8a6039ab7f3667ab7bcad2cb777c4cfb7304f88b6e81122
  | 8, 13 => 0xd7244ef1d7202886d702bf77d64c5e49d616c134d6069045d5d1d8d7d5a17579d56e1b5dd553ab03d54d50f2d513ef94d4950c5cd46d5c29d4289873d4029aa7d3e96be5d3261dd9d303e22ad2ef3c3dd2e7ae7fd22da76ad1f2a976d1bae1c4d1a4df00d18f0176d170931fd134612bd1105c85d0a58c92d0a04b2cd01640fccfe6e6c3cfd519a2cfa4cb5dcf7e006acf1e1ca8cdd866edcd996ed9cd94c6eecd8669b3cd75390ecd3d5fe9ccaea0ebcc9d3fa7cbeb459bcb9ed109cb64243acb56f0a8cb510693cb4a5d35cb0bf4d2caea6e3dcaada87dcaa8a944ca6f605dca247a61c95ae30ec954b4f9c93813c2c8ddcc02c89dcc01c88e04d1c871ab81
  | 8, 14 => 0xe955a311e945017fe905cf20e7f270b6e7b46f4be7ab06f8e7a23e5ee7919837e6e25abfe646e807e60659a2e5b3348ae548998ee5439b84e4ee52bee48b24f7e43e99c8e3e7eb29e3db6be9e3c899bae3ba066ae2699555e2409462e1693461e152439de11b01c6e0839152e0119ff1dffc3c88dff6d8e6dfdf8bdfdfdbee33dfae7212df7e4a35df632782df333469df3041e7deea97d0ded08536dec9a6b6ddcd7784dd836026dd2676c2dcdb46dbdcae7700dc6d9039dc2535d0db9cc1d4db22e5a3db1011a3daaf06cdda79ad23da3bba91d9d7a6ccd980a4dad9572f2ed92f797bd909a4cbd8bf007fd8a058a1d76b586dd7575791d74a8cf3d744e4e4
  | 8, 15 => 0xfbd7cab9fbb7c077fba678c4fb8c9ad2fb21b90cfaea3f8cfa46cffdfa3b72c5fa0434e2f9eda84ff98187cef9499722f889789af84ea920f7705476f65cc7a3f5fca222f5d3bbf2f5d284e5f589f083f54c801ef50052a3f4ea3e47f4d26aa8f4a87c20f43ab31cf3a764faf2d80fa1f2b86089f2355aabf1b3c92ff16dda4df1551f9cf0fd7c3cf0ed0e96f0cb414af0ca0198f0c94cbff09436cef02010b5efced22eefbf048eef8f5aa1ef86a911ef56e089ef463ff4ee9ef714ee936416ee5c5056ee43f5cfed4cb68ced235708ec02065ceb9a0147eb9773f1eb6e52dfeb693e5beb629153ea804462ea5ac554ea1cb7a9e9ece1f0e9c11186e9b0e5b2
  | 8, 16 => 0xff59cf87ff1600c5fea82cddfe751494fe2600bafe1aa226fe02d276fdcbb131fdae81a5fd8f0165fd7c02acfd23babefcfd74c7fc566e63fc53be82fc481500fc278b8cfbfa4a8a
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f4ea3e47f1b3c92fe2409462dec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2c2f82f95be137c31b777c4cfb398956eb34acaf8ac905a35aa83b7faaa179779a11191f490a7af9c904481bd85e9baae823aeeab7be7163e6aa615616992b6f763e0daa35c4f4d0e5c19f36452b0a2c64d8b8bdc475dbbe84328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf12402a92cbe4227957f719d9378512859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00ff00ff00ff00ff00ff00ff00ffff0000f0f00000f0f00000f0f00000ccccccccccccccccccccccccccccccccffaaffaaffaaffaa0000000000000000ffff0000ffff0000ffff0000ffff0000ffaaffaaffaaffaaff00ff00ff00ff00f0c0f0c0f0c0f0c0c0c0c0c0c0c0c0c0ffffffff000000000000000000000000
  | 0, 1 => 0xfffffffff0f000000000000000000000ffffffaa00000000ffffffaa00000000f0f00000f0f00000f0f00000f0f00000cc88cc88cc88cc88cc88cc88cc88cc88ffffffffffffffff0000000000000000ffffffff00000000ffffffff00000000f0a00000f0a00000f0a00000f0a00000ffffffaaffffffaa0000000000000000
  | 0, 2 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffccffccffccffccccccccccccccccccffffffaaffaaffaa0000000000000000aaaaaaaaaaaaaaaa0000000000000000ffff000000000000ffff000000000000c0c00000c0c00000c0c00000c0c00000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 0, 3 => 0xff00ff00ff000000ff00ff00ff000000ffffffffffff00000000000000000000ffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaf0f0f0f000000000f0f0f0f000000000fffffffff0f0f0f00000000000000000cccc0000c0c00000c0c00000c0c00000ffff0000f0f000000000000000000000f000f000f000f000f000f000f000f000
  | 0, 4 => 0xcccc0000cccc0000cccc0000cccc0000555555555555555555555555555555550f3f0f3f0f3f0f3f3f3f3f3f3f3f3f3fcc33cc33cc33cc33cc33cc33cc33cc33ff00ff00ff00ff00cc00cc00cc00cc00fffffffff0f00000fffffffff0f00000f000ff00f000ff00f000ff00f000ff00c0c0ccccc0c0ccccc0c0ccccc0c0cccc
  | 0, 5 => 0xffffaaaaaaaaaaaaffffaaaaaaaaaaaaf0f0f0f0f0f0f0f000000000000000000000ffff0f0fffff0f0fffff0f0fffffffaaffaacc88cc88cc88cc88cc88cc880000ffff0000ffff0000ffff0000ffffffaaffaaf0a0f0a0f0a0f0a0f0a0f0a0ffff0000f0f00000ffff0000f0f00000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0
  | 0, 6 => 0x3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3faaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaa88888888aaaaaaaa88888888ffff0000ffff0000cccc0000cccc0000cccccccccccccccc0000000000000000ccccccccccccccccc0c0c0c0c0c0c0c0ffffffff00000000f0f0f0f000000000ff00ff00ff00ff00f000f000f000f000
  | 0, 7 => 0xffaaaaaaffaaaaaa000000000000000033333333333333333333333333333333ffaaffaaffaaffaaffaaffaaffaaffaaff00ff00f000f000f000f000f000f000ccccccccc0c0c0c0c0c0c0c0c0c0c0c0ffffaaaaffffaaaaffffaaaaffffaaaaff00ff0000ff00ffff00ff0000ff00ffff00ff00f000f000ff00ff00f000f000
  | 0, 8 => 0xffffffff00000000ffffffffcccccccccccc0000cccccccccccc0000f0f0f0f0f0f00000f0f00000f0f00000ffff0000ffff0000000000000000000000ff00ff0fff0fff00ff00ff0fff0fff00ff00ff00ff00ff00ff00ff00ff00ffffaaffaaffaa0000ffaaffaaffaa0000ccccccccc0c0c0c0ccccccccc0c0c0c0
  | 0, 9 => 0xffffffaaffffffaaffffffaaffffffaaffffff00ff00ff00ff00ff00ff00ff00fffffffff0f00000f0f00000f0f00000ffffffffff00ff00ff00ff00ff00ff00ffffffff00000000cccccccc00000000ff00ff00ff00ff00ff000000ff000000aaaaaaaaaaaaaaaaaaaa0000aaaa0000f0f0f0f0f0f0f0f0f0f00000f0f00000
  | 0, 10 => 0xa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaffaa0000ffaa0000ffaa0000ffaa0000ffff0000ffff0000f0f00000f0f000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffff0000ffff00000000ffff0000ffff0000000000000000ffffffffffffffffffffffffccccccccccccccccccccccccff00ff00fc00fc00ff00ff00fc00fc00
  | 0, 11 => 0xff00ff00ff00ff000000000000000000cccccccccccc0000cccc0000cccc0000cc88ffaacc88ffaacc88ffaacc88ffaaf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0ffffffffcccccccc0000000000000000aaaaaaaaa0a0a0a000000000000000000000ffff0000ffffffffffffffffffffffff0000cccc0000cccc0000cccc0000
  | 0, 12 => 0xffaaffaa00000000ffaaffaa00000000fffff0f0fffff0f00000000000000000f0a0ffaaf0a0ffaaf0a0ffaaf0a0ffaaf0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0f0f0f0f0f0f0f0f0f0f0f000000000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0ffffffff00000000ff00ff0000000000cccccccccccccccccc00cc00cc00cc00
  | 0, 13 => 0xff000000ff000000ff000000ff0000000f0fffff0f0fffff0f0fffff0f0fffffffffaaaaaaaaaaaa0000000000000000f00ff00ff00ff00ff00ff00ff00ff00ffaaafaaafaaafaaa0000000000000000ffffffffffaaffaa0000000000000000ffffffff00000000aaaaaaaa00000000ffff0000ffaa0000ffff0000ffaa0000
  | 0, 14 => 0xf0f0f0f0f0f00000f0f0f0f0f0f00000cc00cc00cc00cc00cc00cc00cc00cc00ffccffccffccffcc0000000000000000c080c080c080c080c080c080c080c080ffff0000fcfc0000ffff0000fcfc0000fff0fff0fff0fff0000000000000000000ff000000ff000000ff000000ff0000f0c0f000f0c0f000c0c00000c0c00000
  | 0, 15 => 0xff00ffffff00ffffff00ffffff00fffff0f50000f0f50000f0f50000f0f50000ffffffff00000000ffff000000000000cccccccccccccccccccc0000cccc0000f0c00000f0c00000c0c00000c0c00000ffaaffaaffa0ffa0ffaaffaaffa0ffa0ff0fff00ff0fff00ff0fff00ff0fff00cccc3333cccc3333cccc3333cccc3333
  | 1, 0 => 0xf0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffff00000000ffffffffffffffffffffffffffffff00ffffff00ffffff00ffffff00f0000000f0000000f0000000f0000000fc00fc00fc00fc00fc00fc00fc00fc00ffffffaaaaaaaaaaffffffaaaaaaaaaaffff0000ffcc0000cccc0000cccc0000
  | 1, 1 => 0xf0f0f0f0f0f0f0f0c000c000c000c000ffaaffaafaaafaaaffaaffaafaaafaaaffff0000ffff0000ff000000ff000000ff00ff00f0000000ff00ff00f0000000ffaaffaaf0a0f0a0ffaaffaaf0a0f0a0fffffffff0f0f0f0f0f0f0f0f0f0f0f0aaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a0ffffffffff00ff000000000000000000
  | 1, 2 => 0xcccccccccccccccc3333333333333333f0ff0000f0f00000f0ff0000f0f00000ffffccccffffcccc0000000000000000fffffffffcfcfcfc0000000000000000c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3ffffaaaaaaaaaaaaffff000000000000ffffaaaaffffaaaa0000000000000000cfcf0000cfcf0000cfcf0000cfcf0000
  | 1, 3 => 0xffaaffaaffaaffaaffaa0000ffaa0000ffffffffcccc0000cccc0000cccc0000ffffffaaffaaffaaffffffaaffaaffaaff00ff00ff00ff0000ff00ff00ff00ff3333ffff3333ffff3333ffff3333ffffafafaaaaafafaaaaafafaaaaafafaaaa3f3f00003f3f00003f3f00003f3f00000f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0
  | 1, 4 => 0xf0f0f0f0c0c0c0c0c0c0c0c0c0c0c0c0ffffffff00000000f0f0000000000000f0f0f0f0f0f0f0f0f000f000f000f000ffff0000ffff0000ffaa0000ffaa00000000ffff0f0fffff0000ffff0f0ffffff0c0f0c0f0c0f0c0f000f000f000f000cccccccc33333333cccccccc33333333fffffffff0000000fffffffff0000000
  | 1, 5 => 0xf0f0f0f0f0c0f0c0c0c0c0c0c0c0c0c0ffffffffc0c0c0c0c0c0c0c0c0c0c0c00055005500550055fffffffffffffffff0f0f0f0f0f0f0f00f0f0f0f0f0f0f0ff0f00000f0f0000000000000000000000f0f0f0f0f0f0f0fffffffffffffffffff00ff00ff000000ff000000ff000000000000000f0f0f0fffffffffffffffff
  | 1, 6 => 0xff0000ffff0000ffff0000ffff0000ff0f0ff0f00f0ff0f00f0ff0f00f0ff0f0ffffaaaaffaaaaaaffffaaaaffaaaaaa00550055005500550055005500550055ffffffff0000000000000000fffffffffcfcfcfcfcfcfcfc0000000000000000ffffff00ffffff000000000000000000ffff0000ffff0000ffff000000000000
  | 1, 7 => 0xfffffffff0f0f0f0ffffffff00000000ffffffff00000000ffaaffaa00000000ffffffff00000000cccc0000000000000000ffff0000ffffffff0000ffff0000ffaaffaaffaaffaaffaaffaa00000000ffffffff00000000c0c0c0c000000000ffff0000ffff0000cc000000cc000000aaaaaaaaaaaa0000aaaaaaaaaaaa0000
  | 1, 8 => 0xaaaaaaaaaaaaaaaafffffffffffffffff0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0fffffffffffffffff0f0f0f0f0f0f0f000005555555555550000555555555555ffffffffaaaaaaaaffffffffaaaaaaaaffffaaaa00000000ffffaaaa00000000aaaaaaaaaaaaaaaaaa00aa00aa00aa00c0c0ffffc0c0ffffc0c0ffffc0c0ffff
  | 1, 9 => 0xcccccccccc88cc88cccccccccc88cc88ffaaffaaaaaaaaaaffaaffaaaaaaaaaaffffffffffffffffccccccccccccccccffffffffffffffffffffffff00000000cfcfcfcfcccccccccfcfcfcfcccccccccccc8888cccc8888cccc8888cccc8888ffffffffffffffffff00ff00ff00ff00ffffff0000000000ffffff0000000000
  | 1, 10 => 0xffffffff00000000ffffffff0000ffff0f0f00000f0f00000f0f00000f0f0000000000000000ffffffffffffffffffff00aa00aa00aa00aa00aa00aa00aa00aafff0fff0fff0fff0fff0fff0fff0fff0cccccc00cccccc00cccccc00cccccc000f0f0f0f0f0fffff0f0f0f0f0f0fffffccccffffccccffffccccffffccccffff
  | 1, 11 => 0xffffffffffffffffffff0000ffff0000aaaaaaaaafafafafaaaaaaaaafafafaff0f0fffff0f0fffff0f0fffff0f0fffffffffffff0f0f0f0fffffffff0f0f0f0ccccffccccccffccccccffccccccffccffffffff0f0f0f0f0f0f0f0f0f0f0f0ffffff0f0fffff0f0fffff0f0fffff0f0fcfc0000fcfc0000fcfc0000fcfc0000
  | 1, 12 => 0x8888aaaa8888aaaa8888aaaa8888aaaaaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0aaaaaaaaffaaffaaaaaaaaaaffaaffaaccccc0c0ccccc0c0ccccc0c0ccccc0c0ffffffffff00ff00ffffffffff00ff00ff00ff0000000000ff00ff000000000033333333333300003333333333330000f0f0f0f0f0f0f000f0f0f0f0f0f0f000
  | 1, 13 => 0xffcc0000ffcc0000cccc0000cccc0000ffffffff00000000fffffffffffffffff0f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5ffff0000ffff0000c0c00000c0c00000ffff0000ffff0000ffffffffffffffffffaaffaaffaaffaaaaaaaaaaaaaaaaaaffffffffffff0000ffffffffffff0000ffaaffaaffaaffaacc88cc88cc88cc88
  | 1, 14 => 0xf0f0fffff0f0fffff0f0f0f0f0f0f0f0ffffffffffffffff000000000000fffff0c0c0c0f0c0c0c0f0c0c0c0f0c0c0c000000000ffffffff0000000000000000ffffffffffffffffaaaaaaaaaaaaaaaaf0f0fff0f0f0fff0f0f0fff0f0f0fff0f0f0f000f0f0f000f0f0f000f0f0f000faaafaaafaaafaaafaaafaaafaaafaaa
  | 1, 15 => 0xcccc0000cccc0000cccc0000ccccaaaaffaaaaaaffaaaaaaffaaaaaaffaa33330000333300003333000033330000ffffffff00000000ffffffffffff0000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0aaaaaaaaaaaaaaaa8888888888888888
  | 2, 0 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f00000c0c0c0c0c0c0c0c0c000c000c000c000ffaaaaaaffaaaaaaffaaaaaaffaaaaaafff0fff0f0f0f0f0fff0fff0f0f0f0f0f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a055555555555555550000000000000000ffffccccffffccccffffccccffffcccccfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf
  | 2, 1 => 0xffccffccffccffccffccffccffccffccbbbbaaaabbbbaaaabbbbaaaabbbbaaaafffffffffffff0f000000000000000000f000f000f000f000f000f000f000f00ffffffff00000000ffffffff55555555cccc0000c0c00000cccc0000c0c000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3f
  | 2, 2 => 0xfffffffffffffffff0f00000f0f00000aaaaaaaaaaaaaaaaaaaaaaaa00000000fcfcccccfcfcccccfcfcccccfcfcccccf3f3f3f3f0f0f0f0f3f3f3f3f0f0f0f0ffff0000fafa0000ffff0000fafa0000aaaaaaaaaaaaaaaaa0a00000a0a00000c0c0c000c0c0c000c0c0c000c0c0c0000000000000000000fffffffff0f0f0f0
  | 2, 3 => 0xf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a00000f0f00000f0f00000f0f00000f0f0ffffffffccccccccffffffffcccccccccccccccc00000000cccccccc000000008888888888888888ccccccccccccccccfffff0f0f0f0f0f0fffff0f0f0f0f0f0f000f000f000f0000000000000000000ffaaffaaaaaaaaaaff00ff0000000000
  | 2, 4 => 0xffaaffaaffaaffaaffffffffffffffffaaaaaaaaaaaaaaaafafafafafafafafa00000000ffffffff00000000ccccccccf0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0ccddccddccddccddccddccddccddccddffffffff333333333333333333333333c0c0c0c0c0c0c0c0ccccccccccccccccfffff0f0fffff0f0f0f0f0f0f0f0f0f0
  | 2, 5 => 0xffffffffffffffff0f0f0f0f0f0f0f0fffffffffffffffffff000000ff000000333330303333303033333030333330300000ffff0000ffff00000000000000000f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5fcfcfcfcfcfcfcfcfccccccccccccccccf0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0
  | 2, 6 => 0x33333333333333333030303030303030aaaaaaaaa0a00000aaaaaaaaa0a000000f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f55555555505050505555555550505050aaaaaaaa8888888888888888888888880f0f0f0f0f0f0f0f0f0f00000f0f0000f0f00000f0f00000f0f0f0f0f0f0f0f0ffff0000ffff0000fff00000fff00000
  | 2, 7 => 0xcccc0c0ccccc0c0ccccc0c0ccccc0c0cfaaafaaafaaafaaaf000f000f000f000f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0000000000f0f0f0f0f0f0f0f0f0f0f0fc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8000000000000000000ff00ff00ff00ffffccff00ffccff00cccc0000cccc0000fffffffffafafafa0000000000000000
  | 2, 8 => 0x3030303030303030303030303030303ccccccccccccccccccccffffccccffff00550055005500555555555555555555ffffaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000aaaa0000aaaafffff0f0fffff0f0ffff0000ffff000055555555555555555500550055005500ccc0cc00ccc0cc00ccc0cc00ccc0cc00
  | 2, 9 => 0xff00ff00ff00ffffff00ff00ff00ffff3030f0f03030f0f03030f0f03030f0f0cfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0f0f0f0f0f0f0f00000f0f0f0f0f0f0000f0f0c000f0f0c000f0f0c000f0f0c000eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c30303030303030303030303030303030
  | 2, 10 => 0xcccccfcfcccccfcfcccccfcfcccccfcfffffffffffffffffc0c0c0c0c0c0c0c0ffffffffffffffff0000ffff0000ffffffff0f00ffff0f00ffff0f00ffff0f00c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0aaaaaaaaaaaaaaaaaaffaaffaaffaaffffff0000ffff0f0fffff0000ffff0f0f00000000ffffffff00000000ffff0000
  | 2, 11 => 0xcc88cc88cc88cc88cc00cc00cc00cc00f0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5ffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3ffff0000fff00000ffff0000fff00000ffffffffffffffffcccc0000cccc0000
  | 2, 12 => 0xffccffccffccffccff00ff00ff00ff00ffff0000ffff0000ffff0000f0f00000ddddddddddddddddcccccccccccccccc00003333000033330000333300003333ffeeffeeffeeffeeffeeffeeffeeffeeffffc0c0ffffc0c0ffffc0c0ffffc0c0ccccffffccccffffccccccccccccccccffff0000ffff0000fcfc0000fcfc0000
  | 2, 13 => 0x33333300333333003333330033333300aaaaaaaaaaaaaaaaeeeeeeeeeeeeeeeeffffffff0f0f0f0fffffffff0f0f0f0f00aa00aa00aa00aa00000000000000000000ffff0000ffff3333ffff3333ffff00555555005555550055555500555555c0c0c0c0c0c00000c0c0c0c0c0c0000000f000f000f000f000f000f000f000f0
  | 2, 14 => 0xcfcfcccccfcfcccccfcfcccccfcfccccaaaaaaaabbbbbbbbaaaaaaaabbbbbbbbffff0000ffff0000ffff0000cccc0000ccccfcfcccccfcfcccccfcfcccccfcfcffffffffffff0000ffffffff00000000ccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8f0f00000f0f00000c0c00000c0c00000faaaaaaafaaaaaaafaaaaaaafaaaaaaa
  | 2, 15 => 0xcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcd000000000000000033333333333333330f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5fffff0000aaaa0000ffff0000aaaa0000ff55ff55ff55ff55ff00ff00ff00ff0000000000ffffffff00000000aaaaaaaaff00ff00ff00ff00c000c000c000c000aaaaaaaaaaaaaaaaffffaaaaffffaaaa
  | 3, 0 => 0xf0f0f0f0f0f0f0f0f0f0f000f0f0f00055555555555555554444444444444444f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0ffffffff00000000fffffffff0f0f0f0ffffffff000000000f0f0f0f00000000fffff000fffff000fffff000fffff000f0f0f000f0f00000f0f0f000f0f00000fafafafafafafafafafafafafafafafa
  | 3, 1 => 0xffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0000000000000000000000000fffffffff0f0f0f0f0f0f0f0c0c00000c0c00000f0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0ffff0000ffff0000ffff0000ff000000ccccccccccccccccccffccffccffccff0000ff000000ff000000ff000000ff000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a
  | 3, 2 => 0xf0f0f000f0f0f000f0f00000f0f000000f0f0f000f0f0f000f0f0f000f0f0f000f0f0f0f0f0f0f0f0f000f000f000f000000ffff0000ffff0000ff000000ff00fffffffff000f000fffffffff000f000aaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccffccccccccccccccccc0c00000c0c00000
  | 3, 3 => 0xffff0000f0f00000ffff0000f0f033333333333333333333000033330000ffffff00ffff0000ffffff00ffff0000555555555555000055555555555500000f0f0fff0f0f0fff0f0f0fff0f0f0ffff0f0f000f0f0f000f000f000f000f00000000f0f00000f0f00000f0f00000f0fffffccccffffcccccccccccccccccccc
  | 3, 4 => 0xff00ff00ff00ff00ff33ff33ff33ff33f0f0f0f0f000f000f0f0f0f0f000f000fcfcfcfcfcfcfcfccccccccccccccccc00000000f0f0f0f000000000f0f0f0f0ffff0000ff000000ffff0000ff000000ffaaffaaaaaaaaaa00000000000000003333333333333333330033003300330033332222333322223333222233332222
  | 3, 5 => 0xffffffffffffaaaa00000000000000003322332233223322332233223322332200330033003300333333333333333333f0f0c0c0f0f0c0c0c0c0c0c0c0c0c0c00000000000000000ffff0000ffff0000ffff0000ffff0000f0000000f0000000fffffffffffffffff000f000f000f000f0f0f0f0f0f0f0f0f0f0f0f0f000f000
  | 3, 6 => 0xffff0000ffff0000ffff0f0fffff0f0ff0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ffffffffffaaffaaffffffffffaaffaaffff0000ffff0000ffff00ffffff00fff0f0f0f0f0f0f0f0f0fff0fff0fff0ffcfcccfcccfcccfcccfcccfcccfcccfccf0f0f0fff0f0f0fff0f0f0fff0f0f0ffc888c888c888c888c888c888c888c888
  | 3, 7 => 0xffff0000ffff0000ffff3333ffff3333c0c0c0c0c0c0c0c0c0c00000c0c00000f0f0c0c0f0f0c0c0f0f00000f0f00000aaaaffffaaaaffffaaaaffffaaaafffff0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0aaaaaaaaaaaaaaaaffffffffaaaaaaaaff0fff0fff0fff0fff0fff0fff0fff0f
  | 3, 8 => 0x5500550055005500ff00ff00ff00ffffffffffffff0000ffff0000ffff0000ffffffffffffffff000000000f0f0f0ffff0ff00fff0ff00fff0ff00fff0ff00ffff0000ffff0000eeee0000eeee0000f0f0f0f0f0f0fffff0f0f0f0f0f0ffffffff0000cccc0000ffff0000cccc0000000000000f0f0f0f000000000f0f0f0f
  | 3, 9 => 0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c00000000ffffffff00000000ff00ff000f0f0f0f0f0f0f0f0f0fffff0f0fffffffffff00ffffff00ff00ff00ff00ff00ff00ff00ff00ff00f0000000f0000000fffffffffff0fff00000000000000000005500550055005500000000000000000f0f0f0f0f0f0f0f0fff0fff0fff0fff
  | 3, 10 => 0xf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c3232323232323232323232323232323200ff00ff00f000f000ff00ff00f000f0fffff0f0ffff0000fffff0f0ffff00000f0f0f0f0f0f0f0f000000000000000000000000ffffffff00000000f0f0f0f0cccccccccccccccccc88cc88cc88cc8800330033003300330033003300330033
  | 3, 11 => 0xffff0000ffff0000f0f00000f0f0ffaaffaaffaaffaaf0a0f0a0f0a0f0a0f0f0fffff0f0f0f0f0f0fffff0f0f0f0ccffccffccccccccccffccffcccccccccccccccccfcfcfcfcccccccccfcfcfcfffff0f0fffff0f0fffff0f0fffff0f0fcc880000cc880000cc880000cc880000000000ff000000ff000000ff000000ff
  | 3, 12 => 0xffffffffffffffffffaaffaaffaaffaaaaaaaaaaaaaa0000aaaa0000aaaa000055555555555555555050505050505050ccccddddccccddddccccddddccccddddf0a0a0a0f0a0a0a0f0a0a0a0f0a0a0a03f3fffff3f3fffff3f3fffff3f3fffffafaaafaaafaaafaaafaaafaaafaaafaaf0c00000f0c00000f0c00000f0c00000
  | 3, 13 => 0xff00ff00ff00ff00ff00ffffff00ffffffffffff00000000ffffffff00ff00ffffffffff00000000ffffffffccccccccffffffffffccffcccccccccccccccccccccccccccccccccccfcfcfcfcfcfcfcffffffffffcfcfcfcfffffffffcfcfcfcaaaaaaaaaaaaaaaaffaaffaaffaaffaa30300000303000003030000030300000
  | 3, 14 => 0xf0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0cccc0000cccc0000c0c00000c0c00000f0c0f000f0c0f000f0c0f000f0c0f000ffaaaaaaffaaaaaaff000000ff000000fafafafafafafafa0000000000000000c0c08080c0c08080c0c08080c0c08080ff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00
  | 3, 15 => 0xcccc0000cccc0000cc000000cc000000fffff0f000000000fffff0f000000000aaaaaaaaaaaaffffaaaaaaaaaaaafffffffffafafffffafafffffafafffffafa05550555055505550555055505550555aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbcfcfffffcfcfffffcfcfffffcfcfffff000f000f000f000f000f000f000f000f
  | 4, 0 => 0xffff0000ffff0000ffcc0000ffcc0000ffffffffffccffcc0000000000000000ffffff00ffffff00ffff0000ffff0000ff00ff00ff00ff00ff0fff0fff0fff0f5555555555555555555555550000000000550055555555550055005555555555000055550000555500005555000055550f0f0f0f000000000f0f0f0f00000000
  | 4, 1 => 0xffffffff000000000000ffff00000000ffff0000ffcc0000ffff0000ffcc0000ffffffffffffffffcc00cc00cc00cc00f0fff0fff0f0f0f0f0fff0fff0f0f0f0f0f00000f0f00000f0000000f0000000ffffffff00000000ffffffffff00ff00ffffffff00000000ffffffff0f0f0f0ff0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0
  | 4, 2 => 0xff00ff00ff00ff00cc00cc00cc00cc00000000333333333333333333333333cccc0000cccc0000ccccccccccccccccffffffffffffff00000000000000000055555555444444445555555544444444ccccccccc0c00000ccccccccc0c0000000ff00ff00ff00ff00ff000000ff0000ccccccccccccffffccccccccccccffff
  | 4, 3 => 0xccccccccccccccccfffffff0fffffff0fffffff0fffffff0aaaaaaaaaaaaaaaaaaaaaaaafffffffff0f0f0f0f0f0f0f0f0f0fffff0f0ffffff00ff00ff00ff00cc000000cc00000000ff00ff00ff000000ff00ff00ff000000000000000000000f0f0f0f0f0f0f0faaaaaaaaaaaa00000000000000000000
  | 4, 4 => 0xff00ff0000000000ff00fffff0fff0fff0fff0ff00ff00ff00ff00f0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c00000ffff0000ffff00ffffff00ffffff0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3ffafaaaaaaaaaaaaafafaaaaaaaaaaaaa00000000333333330000000033333333ccccccccccccccccffffffffffffffff
  | 4, 5 => 0xaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0af0f0f0f0f0f0f0f0f0000000f0000000fcccfcccfcccfcccfcccfcccfcccfccc0000ffff0000ffff0f0fffff0f0fffffffff0000000000000000000000000000f0f0000000000000f0f000000000000000000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafaf
  | 4, 6 => 0xffff0000ffff0000cccc0000cccc33303330333033303330333033303330ffffffff00000000ffffffff33333333fffafffafffafffafffafffafffafffaffffffffffffcccc0000000000000000c8c88888c8c88888c8c88888c8c88888ffff0000ffff0000fafa0000fafa0000ffc0ffc0ffc0ffc0c0c0c0c0c0c0c0c0
  | 4, 7 => 0xf0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfccccfcccfcccfcccfcccfcccfcccfcccfffff0000ffff0000aaaa0000aaaa0000cccccc88cccccc88cccccc88cccccc8833773377337733773377337733773377f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0ffffff00ff00ff00ffffff00ff00ff00f0a0f0a0f0a0f0a0f000f000f000f000
  | 4, 8 => 0x33333333303030303333333330303030ffaaffaacc88cc88ffaaffaacc88cc88f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0f0f0c0c0f0f00000f0f0c0c0f0f00000ff00ff00ff0fff0fff00ff00ff0fff0fcc888888cc888888cc888888cc8888880000000000000000ffffffffffff00000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a
  | 4, 9 => 0xccccffffccccccccccccffffcccccccc00ff00ff00ff00ff00f000f000f000f00000000000000000ffffffff00000000000000000000ffff000000000000ffff55555555555555555555000055550000f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0ffffcc00ffffcc00ffffcc00ffffcc00bbaabbaabbaabbaabbaabbaabbaabbaa
  | 4, 10 => 0xafafafafafafafafafafafafafafafafeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeefffcfffcfffcfffcfffcfffcfffcfffcffffffffcccc0000ffffffffcccc0000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0ffffffffaaaaaaaa0000000000000000fafafafaaaaaaaaafafafafaaaaaaaaaf0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3
  | 4, 11 => 0xffccffccff00ff00ffccffccff00ff000000000055555555000000005555555500000000000000005555555555555555ffffffccffffffccffffffccffffffccfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ffffffffeeeeeeeeffffffffeeeeeeeefafaaaaafafaaaaafafaaaaafafaaaaaffffffffffffffffcccccccc00000000
  | 4, 12 => 0xfcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0ffffffffccccccccffffffff00000000ffccccccffccccccffccccccffccccccffffffffffffffffffffaaaaffffaaaaffffffffffffffffeeeeeeeeeeeeeeeeffffccccccccccccffffccccccccccccffffffffff000000ffffffffff000000f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0
  | 4, 13 => 0xffffccccffffccccffff0000ffff0000fff0f0f0fff0f0f0fff0f0f0fff0f0f0fffffffffffffffffafafafafafafafaffffffffffffffffffff000000000000ffffffffffccffccffffffffffccffccfffffffffff0fff0fffffffffff0fff000ff00ff00ff00ff000000000000000000000000ffff000000000000ffff0000
  | 4, 14 => 0xfcfcfcfcccccccccfcfcfcfcccccccccffffffffffffaaaaffffffffffffaaaa00ff00ff0000000000ff00ff00000000ffffffffffffffffff00ff0000000000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff0005050505050505050505050505050505fefefefefefefefefefefefefefefefe
  | 4, 15 => 0xfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fffffffffafafafafffffffffafafafa3333333333333333000000000000000033333333000000003333333300000000ffffffffc0c0c0c0ffffffffc0c0c0c0ffffffffff00ff00ffffffff00000000fffffcfcfffffcfcfffffcfcfffffcfcffffffffffffccccffffffffffffcccc
  | 5, 0 => 0xffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00fff00000fff00000fff00000fff00000ffffffffcc00cc00ffffffffcc00cc00ffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffccccffffccccfffffffffffffffffcfcfcfcfcfcfcfcfafa0000fafa0000fafa0000fafa0000
  | 5, 1 => 0xffffeeeeffffeeeeffffeeeeffffeeeeffffffffaaaaaaaaaaaaaaaaaaaaaaaafffffffffffffffffffff0f0fffff0f0fff0fff0ff00ff00fff0fff0ff00ff00fff0fff0fff0fff0f0f0f0f0f0f0f0f0ffffccccffff0000ffffccccffff0000fafafafafafafafaaaaaaaaaaaaaaaaaffccff00ffccff00ffccff00ffccff00
  | 5, 2 => 0xffccffccccccccccffccffcccccccccc00cc00cc00cc00cc00cc00cc00cc00cc00000000cccccccc00000000ccccccccfcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0fffffffffffffffffff0fff0fff0fff0fffffffffffffffff0f0f0f000000000ffffffffffffffffffffffffffff000000000000ff00ff0000000000ff00ff00
  | 5, 3 => 0xffffffffffffffffffffffffccccccccffffffffffffffffffffff00ffffff0033003300330033003300330033003300fffffffffffff0f0fffffffffffff0f0ffcc0000ffcc0000ffcc0000ffcc0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc02004004
  | 5, 0, 0 => 0x1c1a0400006540e01c090140b500c1805c0001140300816054005028070340505140301c01000135048070441003d40a00c020040b5028070340c02140e01c0d0300b5028070240502140701805000045
  | 6, 0, 0 => 0xc070582c02c00602807004100ac0b60280301c2a0140b6028030081805c0b60282901c170980b60280301c2801408602807018270400b601c060142602c0060280301c100940b602803058240400b600c16014230001360881201c110400b602803084200400b60481f058050401e602807034050740b600c07070170401b6
  | 6, 0, 1 => 0xc3c0ec1002c0060283a01c0d0300b602807018050980b600c39058050400b6028030e0100dc0b60282901c170d80b602807058340d40b60280301c1603008601c160d01000033600c070c8100002e600c310c0050402e60282f01c0d09c0b600c07058170000460a407070050401b601c06014100002e601c050402d02c006
  | 6, 0, 2 => 0x4807058460401e601c170402b0002e60280301c170981b601c45014100004460282905c101080b6028290c0050400b60280305c1010c0b602807014100b40b6018050404202c0060484101c160140b60280301c160b00b600c07070400401b6028290f40705c0b600c07058050003f601c060403e02c0060f4070180502c006
  | 6, 0, 3 => 0x284f01c090140b602806014101080b60183c0141002c0060881201c170400b60284e034050400b601c4d0141000044600c4c0580500004600c1612c230403360284a0580512444602807018100f80b601c060681002c0060283d01c060140b6028030f03b0400b601c480141000044600c070041011c0b604807034050401e6
  | 6, 0, 4 => 0x285601c160140860280305c101081b601c31154050402e600c0701454000046028030c0050401b6028070580504053604807058270401e61480a0a40705c1060282f01c0d0440b60282f034051080b6028030f40705c1b6148070180504000600c070585100004602803140170400b60282f01c0d0f80b60280301c170d81b6
  | 6, 0, 5 => 0x1c1617810000446028030e0170980b60280703405040086028070585d0ac0b61480a00c3d060176028060f0050400b601c0d01400110136028071340504044602803130160140460280301c5c0405b601c160142b000046028070181a0400b60280301c1706c5a6164070340504000601c0d1601002c006028030840515c0b6
  | 6, 0, 6 => 0x1c160143400013602807034580400b600c070041002c0060280301c650140b600c07190050400b61480a0bc0703405600c070a00500004600c07044100002e6164070582704000601c0605c1002c00600c0718c1704000602807188340400b601c0d014100004461480a01c0601410600c61058600405f600c38070050401b6
  | 6, 0, 7 => 0xc07058050006b600c3c014100002e600c070580c00004600c070ec1006c00600c6701c160146a6028070340511004600c16180100005f60280301c0102c13601c1609c10000446028030f43805c0b600c07058051a40461a06701c160140b6028030e0170d80b60383d01c0d0140b601c1609c0011013601c0d01410000666
  | 6, 0, 8 => 0x282901c320400b601c060141006c00600c0705c000b81360280301c3b0401b602807058271100460280301c160141460286f0580511004602807154050401b60282f01c0d05c0b601c050406e000446028070340502c6d60280301c010400b600c070c4320402e600c02058050005f602807018170400b6028031b0050400b6
  | 6, 0, 9 => 0x2807058780400b602803008160540b6048071dc050401e601c060141000019601c1612c3404033600c0705c100002e601c0d09c1000044600c161d810000756028030f4181d00b60282105c100ac0b60287301c170400b600c18014100007260282901c170401b60283d034051c40b60280301c700400b61480a00c3805c106
  | 6, 0, 10 => 0x283d060170ac0b602803058230405b601c0d014260004460288101c0d0140b601c060141000044602807058800400b60283d1fc0d0140b6028071f8050400b61f4070587c0404460280301c7b0400b600c071841601404602807018050401b6028031e8180140b601c160441000044602879034050400b60284f01c0d0300b6
  | 6, 0, 11 => 0x283d01c0d01408600c0705805000046028290e0170400b60280721c050400b621807058050400b621407034050404460288420c110400b6028030f48205c0b60280301c5c0d40b600c3d060050002e61f44a0580504044600c071701000033600c07040370002e6028030601702c0460a4070c4050400b60280301c320401b6
  | 6, 0, 12 => 0x1c0d0441000044603405040420004460280301c010980b60a40705c1011c0b602803230110400b60280322c180140b601c0d0403e0004460f4070340500044601c8a09c1000044601c060148902c00600c3c05c1002c00602879014101b80b60280301c161740b60280705c100ac1b601c1609c260004460280300816014886
  | 6, 0, 13 => 0x1c0d0141000091602807034900400b6058270404200044600c070148f040006028032383805c0b6028030e0170401b602807018052240b6028030f0170400b60f4070582700044600c3d0601711c0b60282901c110400b60f46f0580500044600c07058150001360280723416014046214070582704044602803008620140b6
  | 6, 0, 14 => 0x2807034052680b602807034102640b60280301c980141060283805c100ac0b60280301c1604097602896014101080b602821080100ac0b600c0705c1011c1b60280301c110400f600c0705c260002e601c1609c100009560280301c170409460280301c930400b60289201c0d0140b600c0703405000046028030f4180440b6
  | 6, 0, 15 => 0x1848d058050405f61f407120050404462800301c110400b600c070145c0001360289f01c1601444601c16278100004460289d01c0d0140b600c07058270000460a40705c1002c00600c070c4170402e60280301c110401b62140301c170402e602803058050409c601c160409b00044600c3c0141006c00600c6f05805000046
  | 6, 1, 0 => 0x28a401c160140460280705c1028c0b600c17040420002e600c30014100002e6028030f4a20140b60380301c280140b61480a00c0700410600c3d0601702c0060282901c1702c13601c0d05c1000044600c07058a10400b602803230170400b600c3d01c170002e602803084170400b601c060140b00013602807240101b80b6
  | 6, 1, 1 => 0x2803058230d40b600c07228050000462a80301c170400060283a01c090140b60283d01c7e0140b62a416014100004462a00a00c0705c10600c1608c10000336028070589e04044600c0729c100002e601c060ec1002c00601c0d298050404460282901c170400b602807058340405b600c61294050405f6028030f0050401b6
  | 6, 1, 2 => 0x28030f41805c0b600c072b8100002e62140301c160140460380301c160300b600c1606005000046028070180502c13601c16160100004462b40301c1601400600c0705c1006c00623416014100005f60280322c0705c0b60280301c05040ac604807034050400f600c3805c1011c0b6028070149a1b80b600c0704410000ab6
  | 6, 1, 3 => 0xc3c0148902c006028071f8052d00b600c0705805040b3600c070583e00004600c0705c10000b26028070183b0400b61f4070340504044601c0d01410000b160280301c1706c1360288d0580517c1360280301c170400f600ca5014100005f602807018050400b6028030e0110400b62c007034050400060280301caf0400b6
  | 6, 1, 4 => 0x1bc1601410000b1601c161f01000044602803060172d00b602821014570ac0b60280301cae0402e602807034052c4136028b7058050400b62c0070582704000600c0712c5c04033602807014102d80b60280301c170401b6028290f4180140b600c1601442000046028b501c0d0140b60282901c100dc0b60282f01c0d0140b6
  | 6, 1, 5 => 0x1c0609c1002c0060385601c160140b6028bc01c1601410600c3805c1002c006028030f4181000b6028030f0052240b60286f058052c4136128160141000044600cbb01c1601400601c55014100002e600c0705cba0402e61f4070582704044601c16014b90400060481f058052e00b6028030f4180dc0b601c0d14410000446
  | 6, 1, 6 => 0x2807034c00400b62fc0301c1704000603807034050400b601c2704054000446028030e01702c13600cbe01c160140460284a0580511013600c0705c10000ab6028030f4180141b60282f01c051b80b600c070a80502c00602807194050ac0b601c1609cbd0404460280301c100dc1b600c070ec100002e6028030f4830440b6
  | 6, 1, 7 => 0x2807034053100b630cc201c0d0140b60288d058053045f602803188230400b6
  | 7, 0, 0 => 0xa01c16014100ac1e700003058170404211c0b70000a00c16014361080b70000a00c0d09c101080b7000851480301c16014107000c700c070580502c00700003058300141011c0b70000a00c07024050400b70000301c1612c100f80b7000030f4070580512c0b70000a00c07314100f82e700007058050402b02c0070000a00c07318170400b70000a00c07034170400b70000a00c3d01cc50142e70000301c1601410000b27
  | 7, 0, 1 => 0x520280301c050406e70000a00cce01c160f80b70000a00c07058cd0407570000a00c1f014101500b70000a00c8c034050400b700000028030e0170400b60005200c0705831014107000520280301c051701070000a00c6701c160300b7000cc00c07058270400070000a00c0732c101500b70000a00c3d01c160f80b70000a00c07328101500b70000a00cc9014101505f70000a32007034050400b70000301c1601400110137
  | 7, 0, 2 => 0xa01c0d014103580b7000d50280301c16014107000520280305805108d47000520280301c620141070000a00cd3060100f80b70000a00c07058050401b70000301c270405411c0b70000a00c07348101500b70000a00c07058050400870000a00c07014103440b700007058d00402b11c0b70000a00c0201c0d0140b70000a00c3d01c1633c0b7000030580512c101080b70000a00c070601702c1370000a00cc5014101082e7
  | 7, 0, 3 => 0xa00c8a0f0050400b70000a00c07058053780b70000a00c07374050980b70000a32416014100ac5f7000dc00c07070400400b70000a01c1636c100ac0b70000301c05040da02c0070000a36407034170400b70000a01c55014101500b70000a00c160403e1080b70000a01c16014570ac0b70000a00c3d01c160440b70000a00c79014103580b70000a01c8d014101500b70000a00c07360170400b7000d700c07058050400b7
  | 7, 0, 4 => 0x301c16014b811c0b70000a01c16154053980b70000a01c100f8540ac0b70000a07c16014100ac0b70000301c16014e511c0b70000a0f407014540ac0b70000a00c07034e40400b7000e300ce2058170400b70000a00c07058103840b70000a00c16060052d00b70000a00c07380050400b700007034050400b0004470000a37c07058051244470000a00c3d1bc1609c0b7000031f407034050400b70000a01c16328100ac0b7
  | 7, 0, 5 => 0xa00c071dc050980b70000a00c1609c230400b70000a00c07014101500b70000a37c0705827040447000eb02807058270400b70005200c07058100f800700007058270402b11c0b70000a00c070145402c0470005200c3d01c160140070000a00c16044101080b70000a01c16348100ac0b70000301c16014ea02c0070000301c1601410000447000e904807058052e00b70000a00c07058053a00b70000a01c16014e70ac0b7
  | 7, 0, 6 => 0xa01cf2014100ac0b7000520280301cf10141070005902807034050400b70000301c1605c2602c007000520280301c8a0141070000a01410150420ac0b70000a00c073c0051500b70000a00c07058ef0400b70000301c280141002c007000aa0280301cc5014107000ee1480301c160142670000a01c0d014100004470000a00c073b4050400b7000dc0280301c170980b70000a0a407034050400b70000a01c16014ec0400b7
  | 7, 0, 7 => 0xa00c073dc050400b70000a00c0705805040f670000301c16014100006670000a00c07314050401b70000a36407034e40400b7000dc00c07070050401b70000a00c073d4050400b70000a00c07058580400b70000a00c021bc160140b70005200c16014101080070000301c160142602cf47000ee00c07014101500b70000a00c07034260f80b7000030f4be01c160140b70000a00c07058053cc047000520282f00c07058057
  | 7, 0, 8 => 0xa01cf0058050ac0b7000cc00c0705805098007000c70280301c160140b70000a00c07034110980b70000a00c0d014261080b70000301c161f01002c0070000a01c0d0140b1101370000301c163ec1002c0070000a01cfa05c100ac0b70000a00c073e4050400b70000301c8a05c1002c0070000a01c16014100ac0b70000e00c3d01c160140b70000a01c16014343e00b70000a00cc901c160140470000a01c160142b02c047
  | 7, 0, 9 => 0xa01ca5014100ac0b70000a01c16014fe0ac0b7000520280301c160f8137000ee01c16014100ac0b70000a00c07034100dc0b70000301c170404702c2e7000030e0160141002c0070000a00c07058263f40b7000fc00c07058050400b70000a00c070583e2d00b70000301c0d1441002c007000031f407058051240b70000a01c48014100ac0b70000301c1605c100002e70000a00c0201c1609c0b70000a00c070341026c0b7
  | 7, 0, 10 => 0x8500c07058170400b70000a00c3d01d030140b7000031f407058270400b70000301c160140b0010270002200c07070050400b70000a00c3d034180140b70010101c1609c1002c00700007058050d01002c0070000301c16014d411c0b70000301c050985411c0b70000301d000405402c0070000a01c16340103fc0b7000ee31c0301c160140b70000a00c0508c5c0400b70000a00c07014351500b70000a00c07240101500b7
  | 7, 0, 11 => 0xa0a407060050400b70005202803058051081370000a2106f014101500b70000a00c07014103680b70000a00c07295060400b70000301c160c4170400b700003414070580511c0b70000a00c07170170400b70005200c0705817040477000520280301c16014367000520280301c0d09c1070000a00c16014422d00b700007058270400b0004470000a00c0740c100f80b70000a04807014101b80b70000a00d0401c170400b7
  | 7, 0, 12 => 0xa00c0705805110047000dc0280301c170d80b70005200c070580512c1070000a00c07058054380b70000a00c3d01cdd0140b70000301c16014f811c0b70000a00c07058050410d70000a01c0d0141002c4470000a00c0705c104300b70010b00c07058050400b70000a0a4070590a0400b70000301c05040d602c0070000a00c07400104240b70000a00c0705c101b80b70000a00c07014104200b70000a00c0741c050400b7
  | 7, 0, 13 => 0x301c1601410000ab70000301c16334100003370000a00c07034400400b700003128160141002c0070000a0f4070a0050ac0b700007058050982b11c0b7000dc01c1c014100ac0b70000a00c07034050400f70000301c160301002c0070000a01c16014350ac0b70000a01c1609c100004470000a00c1605c423500b70000a00c07188170400b70000a0a407058270400b70000a00d03014101080b70000a00c07374100f80b7
  | 7, 0, 14 => 0x5202803338070580570000a00c070a00502c0470000a00c07034054480b70000a00c380580502c1370000a00c073c5110400b70000a00c38014170400b7001100280301c160141070000a00c070441002c2e70000301c160148902c0070000a00c16014230980b7000520280301c160403e70005902807058270400b70000a00d0f1d8101500b70000a00c0718c170400b70000a37c070580509844700052028030f407058057
  | 7, 0, 15 => 0x520280334c180141070000a00c07454110400b7000bf00c07058050400070000a01c160143402c1370000a01c050406e3580b7000ee1480301c160403e70000a00c074005402c1370000a00c07450100f80b7000ee148030f4070580570000a00c071dc100f80b7000dc028030f40705c0b70000a00c07058cd0d40b700007034050402b02c0070000a00c3d01c770140b70000a00cdd014101080b70000a44c07058050400b7
  | 7, 1, 0 => 0xa46807034050400b70000301c160141011c1e70000a00c1609c261080b70000a00c3d01c0d0f80b70000a00c0705c1002d197000520280301c160441070000a00c07060100dc0b70000a01c1609c0b1101370005202803058050404270000a01c0d0141002c6670000a00c07460160140b70000a00c0745c050402e70000a00c16015161080b7000030f4070581702c0070000a0e807014101b80b70000a00c073c0280140b7
  | 7, 1, 1 => 0xa00c07014d602c1370000a00c07228170400b70000a00c77014101080b70000a01d20034050400b70000a00c0705c1047c0b70000a01cdd014104780b70011d00c07470101500b70000a00c070580502c6d7000dc028030c0050400b70000301c16070050401b70000a43c161d8100ac0b70000a00c07054101500b7000c70280301c1646c0b70000301c160403e02cf47000e904807058050401e7000030f4070580502cf47
  | 7, 1, 2 => 0x3058170404202c0070000a00c07118101500b70000a00c07034050401b70000a00c070149a1500b70000301c16014104940b70000a00c07490050400b70005202807014101502b70000a00c3d01c1648c0b70000301c160412202c00700003058300141002c007000ee14803058050404270000a0bc0301c1605c0b70000301c1609cbd0400b7000520280301c164841070000a00c073c4170400b7000dc0280305c101080b7
  | 7, 1, 3 => 0xa00c3d01c163f40b7001290280301d28014107000cc00c07058100f8007001270280301c160140b70000a00c4a0580502c13700003058050404202cf47000cc00c3d01c160140070000a00c071207c0400b70000a00c0d0403e1080b70000a00c3d01c0d0440b70000a00c07498160140b70000a00c07034510400b70000a00c3d034051080b7000c71480a00c070145470000a00c3d0581809c0b70000a00c3d01c0c1500b7
  | 7, 1, 4 => 0xa01c1609c1002c4470000a00c07014104ac0b70011d01c16470100ac0b70000a01c0d0142b02c137000030f4070145411c0b70000a00c07014c11500b70000a00c070592a0400b70000a01c16054100ac0b70011d02803058230400b70000301c270405402c0070000a01c16014340400b70000a00c07400101500b7000031f407058050980b70000301c163281011c0b700007058d00402b02c00700003324160141011c5f7
  | 7, 1, 5 => 0xa01c16118100ac0b70000a01d2e058050404470000a00c07058104b40b70000301c163481011c0b7000cc00c1601410108007000c30283a01c0d0140b70000a01c0d0141002d2c70000a00c0d044101080b70000a00c161801002c5f7000e9048070580502c137000e90481f058050400b70000301c0d014100004470000301c100f85411c0b7000520280301c0d0142670000307c160141011c0b70000a00c07060400400b7
  | 7, 1, 6 => 0xa00c3d1bc160f80b70000a0a407058050980b700007058550141011c0b7000a000c07034050400b70000a00c07014104c80b700007234160141011c0b70000a04807034270400b70000a00c070c8101500b70000a00c07014103580b70000a00c074c4050400b70000a4c007058050400b70000301c16014104bc0070000301c1629c1002c007000c71480a01c160142b70000a00c16040fd1080b70000a0f4070580c0ac0b7
  | 7, 1, 7 => 0xa00c07014104d40b70000a00c0720c110400b70000a00c1605c4202c137000520280301c16014b470000a00c07058054d00b700007058270402b02c0070000a00c07034053980b7000030580512c230400b70000a01c16400100ac0b70000a00c070580502c6b70000a00c160c00502c13700003014101504211c0b70000301c160153302c0070000a00c070580c02c0470000301c16014b802c0070000a00c02058180140b7
  | 7, 1, 8 => 0xa058550c0050400b70000301c1612c170400b70000a00c07058104dc0b7000dc00c38070050400b70000a00c1608c100f80b70000a00c07314170402e70000a00c4a120050400b70000a37c07058100f84470000a00c020580502c5f70000a13c0301c280140b70000a37c3d01c1601444700007058100f82b11c0b70003d01c160142b11c0b70000a00c07058052e01e70000a01c16014c10ac0b70000a00c07034054d80b7
  | 7, 1, 9 => 0xa00c0709c5402c137000520280301d030141070000301c050413c02c0070000a01c160c8100ac0b70000301cfa05c1011c0b70000a00c3d01c164ec0b70000a01c16340e70ac0b70000a00c16014104e85f70000a00c07060050401b70000a01c163402b02c1370000a01cc6014100ac0b70000a00c3d01c161800b70000a00c07059390400b70000a01c0d014100ac0b70000a00c07058050413870000301c160144702c047
  | 7, 1, 10 => 0xe300ce2014101500b70000301c162b81002c0070000a00c074f4050400b70000a01c050406e02c4470000a00cce01c1605c0b70000a37c16014101084470000301c161442602c0070000a00c07058270401b70008401c0d0141011c0b70000a00c07340101500b700016014101082b11c0b70000301c480141011c0b70000a00c3d058051c40b70000301cf00580511c0b7000c70280301c0d0140b70000a00c3d01c1605c0b7
  | 7, 1, 11 => 0x301c8a0141006c0070000a00c1605c101080b70000a00c07014491500b70000a00c1f058052e00b70000301c0d014101a40b70000a00c074fc101500b70000a00cd3060170400b70000a00c07059232d00b70000a00c164ec101080b70000a00c070593e0140b7000520280301cdd0141070000a00c16180101080b70000301ca50141011c0b70000a0e807034270400b7000e302803008160140b70000a00c3d058271080b7
  | 7, 1, 12 => 0xa01c16340100ac0b70000a00c070a0740400b70000332461058050405f70000301c16014d402c0070000301c050985402c0070000a01c1609c1002d2c70000301c1609c100004470000a00c3d01c280300b7000520280301c1609c2670000a50807034050400b70000a01c1609c2b02c1370000a00c07058055040b70000a00c0201c160f80b70000301c170400b0002e7000520280301c160151670000a00c07035400400b7
  | 7, 1, 13 => 0x5200c07058170400070000a00c07058055140b70000a00c07034053a80b70000301c610580502c137000031f407058100f80b70000a0a407058050d80b7000031f43d01c160140b70000a01c0d015440400b7000e338816014100ac0b7000523700a00c0705c1070000a01c160142b50c0b70000a00c0709c101500b7000520280301c770141070000a01c17040540ac0b70000a01cdd080100ac0b70000301c16144100002e7
  | 7, 1, 14 => 0x71848d058050400b70000a00c0705c1051c0b70000a00c07058a70400b70000a04807034050980b70000a01c16014490ac0b70005200c0705805040f47000520280301c0d0403e7000030f4070a00511c0b700052028030f4070340570000a00c07059460400b70000301c0d01410000ab70000a00c3d01c163900b70000a00c0705c100002e700003414070580502c0070000a00c02058051080b70000301c160143511c0b7
  | 7, 1, 15 => 0xa01c1609c100ac0b70000a0a407058100f80b70000a00c070594d0400b700007058050982b02c0070000a0a43d01c160140b7000031f416014101080b70000301c05040540002e70000a00c07034170980b70000a00c07014105300b70000a00c0752c050400b7000841bc160141011c0b7000520280301c165280570000a13c0301c160300b70000a00c07014105240b70000a00c07041481500b70000301c16014f802c007
  | 7, 2, 0 => 0x8500c07014101500b70000343c161d81011c0b7000520280301c16040fd70000a1a007058050400b70000301c16014105400b70000a00d0f008160140b7000c70280301c1609c0b70000a00c0705c0b0b81370000a00c79058050400b7000030f44c0580502c007000520280301c0d0441070000a00d4f058050400b7000cc00c07058054580070005202803034050404270000a00c16390101080b70000a00c07058105380b7
  | 7, 2, 1 => 0xa00c07058050981b70000a01c1654c100ac0b70000a00c07058055480b70000a00c180141002c7270000a00c070149a3580b70000301c31014101500b70000a00c07058172d00b70000a01c16041480ac0b70005200c07014101504770000a54407058050400b70000a00c07014104f00b70000a00c070347c0400b70000a0a416014101080b700007228050402b02c0070000a00c07034fb0400b70000301c1601410000757
  | 7, 2, 2 => 0x301c61294050400b70000a00c05150423500b700052028030f46f058057000030f4070585102c0070000a00c3d1fc160140b70000301c16014105540070000a00c3d01c1626c0b70000a00c07058ae0400b70000a00c160983e1080b70000a00c07058510980b70000a55007014101500b70000a00c38034050400b7000520280301c1605c1370000301c1609c101a40b700007058050402b0002e70000301c1601410078007
  | 7, 2, 3 => 0xa01c0d09c1002c4470008501c16014100ac0b70000a00c161d81002c7570000a00c07558170402e70000301c160541011c0b70000a00c070340502d02700007374050402b11c0b70000301c16014100000470000a00c07400103580b70000a40407318270400b70000a00c0740c170400b70000a40407034270400b70000001c0d014100004460000a01c0d014340400b70000301c160c4053980b70000a00c3d01c160dc0b7
  | 7, 2, 4 => 0x332416014100005f70000301c161181011c0b70000a00c160409b1080b70000a00c07058050406a70000705831014100ac0b70000a00c07058273a80b70000a01c05170100ac0b70005201c16014100ac4770000a56407058050400b70000a00c3d058180f80b70000a01c16015580404470000301c16014260004470000a00c0705c1002c2e70000301c0d0144702c1370000a00c07228050401b70000a00c07059570400b7
  | 7, 2, 5 => 0xa00c07454170400b7000030f4070145402c007000520280301c161801070000a00c07060170980b70000a00c16040371080b70015c01c160141056c0b70000a00c07374170400b70000a00c07568050400b7000c71480301c1601447700052028030f40705827700003058510404202c0070000a01c050406e0ac0b70000301c163281002c007000e904807058460400b7000030f4070580c11c0b700052028030580508c107
  | 7, 2, 6 => 0x301c163481002c0070000a00c4a034050400b70000a01d60058050400b70000a00c0201c1657c0b7000520280301c1605c1070000301c8a014100004470000301c450141002c0070000a00c070a0270400b70000a00c070340c0400b70000a05805108d40ac0b70000a01c62014100ac0b70000a00c3d01d5e0140b70000a00c3d01d5d0140b70000301c100f85402c007000520280301c164ec1070000307c160141002c007
  | 7, 2, 7 => 0xa0bc0301c051500b70005202803058270404270000a00c3d01c161000b700007234160141002c0070000301c16014c111c0b70000a00c07058050781370000a01c1609c105900b70000a00c1f058050401e70000a00d6301c160300b7000dc02807154050400b70000a58807034170400b70000a01c16584100ac0b70000301c1605cba0400b70000a00c07034cd0403370000a00cdd084050400b70000301c164001011c0b7
  | 7, 2, 8 => 0xe904807034050400b70000301cc60141011c0b70000301c0d0141011c0b70000a00c07188cd0400b700003014101504202c0070000a00c3d058055a00b7000ee1480301c1605c107000220280301c110400b70000a00c3d59c160140b70000a04807034100f80b70000a59807058050400b70000a00c071dc170400b70000a0483d01c0d0140b70000a21003060170400b70000a00c070596502d02700007058550141002c007
  | 7, 2, 9 => 0x301c160140b0000470000a00c16100101080b70000a00c07058050d81b70000a00c3d01c090140b70000a00c3d130160140b70008500c070580504044700007058100f82b02c0070000301c1605c1002cf470003d01c160142b02c0070005202803008070580570000a00c07058055a80b70000a00c3d01c0d05c0b70002204807058050400b70000a01c160441002c4470000301c160c81011c0b70000a00c071dd690400b7
  | 7, 2, 10 => 0xa00c160c0320400b70005200c7d01c160141070016d0280301c170400b70000a0bc07058050ac0b70000a00c0d0c0050400b70000a01cf1014100ac0b70000a01c1645c050404470000a01c8a014100ac0b70000301c16334050001370000a00c160144202d6c70000301cfa05c1002c0070000a00cc90580517c1370000a01c16014105ac0b70000a00c38058270400b70000a04807034110400b70000a0480d014101080b7
  | 7, 2, 11 => 0x8401c0d0141002c007000520280301c16390107000cc00c07058170400070000a01c050d1710400b70000a00c07058050401e70000001c1609c100004460000a00c075c00d0140b700016014101082b02c0070000301c480141002c0070000a01c160d0270400b70000a00c07058105bc0b70000a00c070f85402c1370000a00c0d05c101080b70000301cf00580502c0070000a00c1f0580502c137000520280301c165b8057
  | 7, 2, 12 => 0xa00c3d0583e1080b70000a00c3d01c161440b70000301ca50141002c0070000a01c165d0100ac0b70000a00c07058050000470017300c07058050400070000a00c07058100f81b7000d901c0d0141011c0b70000301c160140017c1370000301c1609c4702c1370000301c160ec1002c0070000a00c3d01c160141b70000a00c3d01c165c80b70000a00c070582702d0270000a3248d058050405f70000a00c3d01c16014087
  | 7, 2, 13 => 0xa00c051504202c137000520282901c160141070000a00c0709c103580b70000301c4d0141002c0070000301c170405411c0b70000a00c07014361500b70000a01c0d0142602c4470000301c163401011c0b70000a01c161540502c1370000a00c4a058051240b70000a0e807034100f80b70000a01c0d340100ac0b70000a00c07058055d80b70000a5d407058050400b70000a01c8d0580502c1370000a0e83d01c0d0140b7
  | 7, 2, 14 => 0xa00c4a058270400b70000301c160403e0004470000301c160144911c0b7000520280301c160983e70000301c0512c101500b70000a01c160f82b02c137000030f407058050004470000a00c16014101081b70000a00c07014105f40b7000ee00c07058050400070000a0e97c01c160140b70000a00d7b01c160140b70000301c16014105e80b70000a00c1605d790400b7000520297800c070580570000a00c075dc101500b7
  | 7, 2, 15 => 0xa00c07314053982e70000a00c070580506c5a7000000280301c010400b60000301c160143502c0070000a00c07574052d00b70000a00c070403e1500b70000a00c071701002c3370000a00c07034052e00b70000a00c070403702c2e70000a00c07058105f83370000a00c3d01c051500b70000a0e807034110400b70000a0e80d014101080b70000a00c16144101080b7000dc0282901c170400b70000a00c3d1bc1605c0b7
  | 7, 3, 0 => 0x5202803058050984270000301c61058053040b70000a37c07058170404470000a01c050d05c0400b70000a058051082b02c1370000a00c071200502c1370000a00c3d0600502c2e7000e904807058270400b70000a00c070597f0400b70000301c1609c1011c0b700007058170402b11c0b70000a01c16014360ac0b70000a00cce01c051500b70000a01c0d09c100ac0b7000030f4070a00502c0070000a00c07114050400b7
  | 7, 3, 1 => 0x70580512c100ac0b7000520280301c16040377000841bc160141002c0070000a01cc5014100ac2e70000a21007034d20400b70000a13c5601c160140b70005200c0705851040007000ee00c070580502c1370000a01c16154050400b7000520280301c160409b70000a01c8d058050400b70000a210070340502c1370000a00c1608c170400b70000305805040420004470000a00cc9294050405f70000301c8a0148902c007
  | 7, 3, 2 => 0x301c050405460c0b70000a00c3d034830140b70000a01c8d294050400b70000a01c160403e0ac0b70000a00c160c0270400b70000a60807034050400b700052028030f4160600570000301c160414811c0b70000a0f407058050ac0b70000a00c07604050400b70000301c61034050400b70000a00c07044101500b70000a00d0f01c5c0400b70000a00c05040541080b70000a00c07600280140b70000a00c072940502c137
  | 7, 3, 3 => 0xa05805040420ac0b70000a00c07120050400b70000a00c0201c1605c0b70000a34c18014100ac0b70000a01c16014340980b70000a00c07400261500b70000a00c07614050400b70005200c07014101500070018400c07058050400b70000a00c073345c0403370000a00c070580502c0470000343c161d81002c007000c70280301c160f80b70000a33807058050ac0b70000a00c38058050980b70000a00c16014e61080b7
  | 7, 3, 4 => 0xa00c07294050400b7000520280301c161001070000301c051701011c0b70000a13c07034050400b7000c702803058051080b7000eb1480a01c0d014107000ee00c07058050400b70000301c16040690f80b70000301c1601410000957000030f407058051a40b70000a21007034050400b7000dc00c070700502c1370000a00c07058056180b7000df1f407058050404470000a01c16044100ac0b70000a01c1609c2602c447
  | 7, 3, 5 => 0xa2106f058d20400b70000a0f4070340502c4470000301c0d0140b0001370000a00c07134050400b70000301c160541002c0070000a2106f0580502c137000031f407058170400b70000a00c07014106200b700007374050402b02c007001291480a00c0705c1070000a00c07014263580b70000301c050406e11c0b70000a00c4101c160140b70000a00c07034053500b7000520281201c0d0141070000a00c0761c050400b7
  | 7, 3, 6 => 0xc71480301c16014007000030f4070580c02c0070000a00c070598a0400b70000301c161181002c0070000a00c4a058050980b70000a00c070590e0f80b70000305805040691080b700007058060141002c0070000301c1618c050400070000a1fc16014106240b70005201c16014100ac0070000a00d0501c0d0140b70000a01c0d0403e02c4470000305805108d411c0b70000301c620141011c0b7000520280301c0d05c107
  | 7, 3, 7 => 0xa034050404202c4470000a01c0d014260ac0b70000a00c07035900400b70000a00c07058900400b70000a00d8f060170400b70000a00c07014542d00b70000a0a407058170400b70000301c16014106380070000a00c07058460401e700052028030f4070583e70000a00c07034053e00b70000a00c070158d0400b70000a00c07630050400b700003058310c0050400b70000a00c07058ea0f80b70000a62c07058050400b7
  | 7, 3, 8 => 0xa01c16014106500b7001930280301c170400b70000301c16014c102c0070000a01cdd014570ac0b70000301c61058270400b70000a00c07058056480b70000a00c070a0100f80b70000a00c07059910400b70002204807034050400b70000a00c3d01c280140b7000e904807058050980b70000a01c0d0441002c4470000301c161781002c007000070580509c100004470000301c164001002c007000520280301c05150137
  | 7, 3, 9 => 0x301c160c81002c0070000a01d17034050404470000301cc60141002c0070000a01c16300100ac0b70000301c0d0141002c0070000a00c38058050d80b7000520283a01c0d0141070005202803058100f8427000520280301c161441070000a00c07014106580b7000dc0280301c320400b700052028030f4160144270000a00c07014106540b70000301c16014100009170011d02807058340400b70000a00c07228052240b7
  | 7, 3, 10 => 0xa00c3d01c161f00b70000a00c07668050400b70000a01c0d014106640b70000a00c1605c261080b70000a00c07034050401e70000a00c3d01c163ec0b70000a01c16660270400b70000a01c16014b40ac0b70000a00c28014101080b70000a00c070581502c1370000a00c160c0050980b7000dc0280301c170401b70000301cf10141011c0b70000a00c9201c160140b70000a01cdd0142b02c1370000a00c0765c050400b7
  | 7, 3, 11 => 0xa01d03014100ac0b70000a00c07014010400b7000520280301c050405470000a01c16340260ac0b70000a00c38058100f80b70000a00c07015161500b7000070580512c340400b7000eb1480a01c1609c1070280301c0d0141002c8880000a00c07058056700b70000a01c16560270404470000a00c1f058460400b70000a0f46f0580502c4470000a00c070141066c0b70005202807058050ac1370000000c0705c100002e6
  | 7, 3, 12 => 0x301c1609c0b0001370000a00c161f0101080b70000a01c160d0100f80b70000a00c070590002c1370000a4043d01c1609c0b70000a00c163ec101080b70000a0f407058050d00b70000a00c3d01d001500b70000a00c07058106780b70000a67407034050400b70000a00c3d0581805c0b70000a00c07400170400b70000a00cc9058053045f70000a00cd3060fb0400b70000a00c0709c261500b7000520280301c1805c107
  | 7, 3, 13 => 0xa00c07058106800b70000301c163401002c0070000a01c160141067c0b70000a00c07058102640b7000220280301c170400b70000a00c07034ca0400b70000a00cc9034050405f70000301c160f84702c137000520280301c16014e67000ee1480301c050405470000a00d0501c1609c0b70000a0f4070582702c4470000a00c3d01c054ac0b70000a00c070583e02d027000d901c0d0141002c0070000a00c075dc103580b7
  | 7, 3, 14 => 0xa4041609c101080b70000a058050d0101080b70000a00c070148f0400b70000a00d00040541080b70000a01c16015160ac0b70000a00c070403e3580b70000a68c07034050400b70000a00c073180502c1370000301c050405402cf470000a01c8d058053040b70000a00c3d01c053580b70000a00c1f034050400b70000a00c070580502da270000a00c07058106840b70000a01cdd014100ac0b70000301c170405402c007
  | 7, 3, 15 => 0x3058051084702c1370000a00c3d01c160300b70000a00c07528051500b70000a058270404202c4470000301c160144902c0070000a01c1609c260ac0b70000a00c07694170400b70000301c160143611c0b70000a00c07058052680b70000301c0d09c1011c0b70000a00c160144202d0270000a01c16018050400b70000301c17040476900b70000a00c07034d20400b70000301c163344b0403370005202807058050402b7
  | 7, 4, 0 => 0xa00c05040d61080b7000ee14807058050402b70000a00c076a0050400b70000a00da7058050400b70000301cc50141011c2e7000dc0280705c100ac0b70000a01c77014100ac0b70000a01c16154320400b7000523f00301c160141070000a00c07698170400b70000a00c4a058100f80b70000a01c55034050400b70000a00c3d01c163343370000a04807034170400b70000a01c8d034050400b7000c71480a00c07058057
  | 7, 4, 1 => 0x7058050402b02cf470005200c0705805040697000030f4070580511c0b70000a01c0d0403e0ac0b70000a00c076a4050402e70000a01c0d0141002c9170000a0f407034050ac0b70000a00c07040fd1500b7000ee31c5200c070580570000301c1609c1002c0070000a00c070a0052d00b700007058170402b02c0070000a00c07059000400b70000a21007014101b80b70000301c61058050980b7000cc00c0701410150007
  | 7, 4, 2 => 0xa00c07318050400b7000eb029ab01c160141070000a00cc50c0050402e70000a00c07034050400b70000a01c16528050ac0b70000a00c070340502c0470000a00c07058270401e70000a00c16334101083370000a364070340502c1370000a01c166a8050400b70000a0bc070580d0140b7000e904807058100f80b70000a00c16030101080b70000a2740301c160140b70000301c160403e11c0b7000e90483d01c160140b7
  | 7, 4, 3 => 0x3058050404211c0b70000a01c0d044100ac0b70000a00c070145c3e00b70000a00c07058106b40b70000a03405040420ac0b70000a00c07294053040b70000a00c073c00d0140b70005202807034050404470000334c180141011c0b70000301c160414802c007000e300ce20580502c1370000a00c0705c5402c1370000a00c3d01d3d0140b70000a00c07015ac0400b70000a00c07058d039c0b70000a00c07058d002c137
  | 7, 4, 4 => 0xa00c0705805041af70000a0e807034170400b70000a01c16040fd0ac0b70000a67407058270400b70000a00c3d058171080b7000520280301c16014ea7000ee00c07034050400b70000a00c0705c2602c2e70000a00c160c0100f80b70000a01c1609c1002c9570000301c160441011c0b70000a00c07058106b80b70000a00c3d1bc051500b70000a00c07058170401b7000e904816014101080b7000cc01c16014100ac007
  | 7, 4, 5 => 0xa0a407058400400b7000520280301c1605c2670000a00c1f058270400b70000a01c1605c2b02c1370000a00c3d01c271500b70000a00c0508c101500b7000520280301c280141070000a00c076cc050400b70000a37c07014101504470000a0f407058d00ac0b70000a00c3d01c281d00b70000a00c076c8101500b70000a00c076c4050400b700007014101502b11c0b70000a00c073c0166c00b70000a00cc9058270405f7
  | 7, 4, 6 => 0xa00c0705c101500b70000a00c07374200400b70000a0f46f058050ac0b70000a00c07058d00400b70000301c050406e02c0070000a00c074ec101500b70000a00c070e0170400b70000a00c07180101500b70000a6dc07058050400b70000a00c076d8050400b70000a68c07058270400b70000a36407034050400b70000301c1605c100004470000301c051701002c007001b500c6701c160140b70000a6d007058050400b7
  | 7, 4, 7 => 0xa00c070594802c137000520280301c163ec1070000a00c27040541080b70000301c0d0142611c0b70000a058d0040420ac0b70000a00c6f0580502c0470000a00c07054010400b70000305805108d402c0070000a00c07058052201370000301c620141002c0070000a00c07034050d40b70000301c8a0140b0001370000a01c16154270400b7000c71480a00c070591b70000a01c1605cec0400b70000a01c8d058270400b7
  | 7, 4, 8 => 0xa2106f034050400b7000520280301d260580570000a0f407058270ac0b70000a00c070590e3f40b70000a0580508c100ac0b70000a00c076ec050400b70000a00c076e8050400b70000a00c3d060170400b7000526e40a00c070580570000a00c070580c2d00b70000301c16014000b81370000a00c3d6e0051500b70000a01c160409b02c4470000a29007058050400b7000520280301c161f01070000301c0505c100002e7
  | 7, 4, 9 => 0x520280301d000405470000a0a407058050401b70000a00c07015710400b70000a00c07121be0400b70000a01c1605c100ac0b70000a00c070582702c0470000a1a03d01c160140b70000a00c076f4050400b70000a01c164ec100ac0b7001271480a00c070580570000a00c0201c051500b70000a01c16180100ac0b70000a01c0d015bc0400b70000a00c07120051240b700052028030e0160141070000000c0705805000046
  | 7, 4, 10 => 0xa00c073c01609c0b70005202807058270404470000a00c07058050981e7000c70280301c1605c0b7000dc028030e0170400b7000520280301c160150270000301c61058100f80b70000301c16014b411c0b7000030f407184160140b70000a1cc07058050400b7000520290101c1609c1070000a00c16014b81080b70008500c070580502c1370005202807058050d01070000301c1c014107000b70000a6fc07058050400b7
  | 7, 4, 11 => 0xa00c0705805041c57000ee00c07058270400b70000a00c070146e02c1370000a00dc4060050400b70000a01c1670c050400b70000a21007034270400b7000031f407014101500b70000a05821014100ac0b70000301c160c40502c1370000a00d0f034760400b70000a05827040420ac0b70000a00c07120270400b70000a00c070145c02c1370005200c070580511c1370000a00c07708050400b70000a70407034050400b7
  | 7, 4, 12 => 0x705831154050400b70000318416014101080b70000a00c070580571c0b70000301c16014100002e70000301c1605c101a40b70000a00c071880502c1370000a00c07059530400b70000a00807058050ac0b7001c601c16014100004470000a00c07058105200b70000301d030141011c0b7000520280301c05040d670000a00c07294270400b7000520280301d310141070000301cf10141002c0070000a00c07390101500b7
  | 7, 4, 13 => 0xa01c0d05c1002c4470007d01c16014100ac0b70000a00c07034150400b70000a01c0d0141056c0b70000301cdd0141011c0b70000a0bc07034050400b70000a00c3d01c160146a70000a00cc9058050985f70000a00c07014107200b70000a00c3d01c1702c2e70000a00c3d1bc280140b70000a0a407014101500b70005202803128160141070000301c8a0ec1002c007000520280301c16030107000030f40705805000047
  | 7, 4, 14 => 0xa00c300141002c2e7000523a41201c160141070000a73007034050400b70000a00c07058173a80b70000a00c070145c0400b70005200c07058050404770000a00c0d72c050400b70000301c160151611c0b70005202807034050402b70000a00c0705805041ca70000a01c16390100ac0b70000a00c070580502dc970000a00c070983e1500b70000a00c1f058050980b70000a00c0709d8d0400b70011d00c070351c0400b7
  | 7, 4, 15 => 0x301c770141011c0b70000a01c16154050980b70000a01c8d058050980b70000301c160144b3e00b70000a00c07014107340b70000a00d0501c160f80b70000a00c170404202c2e70000a00c07014101b80b7000c71480a00c0703405700052028030f4070581770000a00c3d01c2809c0b70000a00c3d01c0d0300b70000301c1609c2611c0b70000301c160f80b000137000dc00c07070270400b70000a00c07034460400b7
  | 7, 5, 0 => 0xa00c161d8107400b70000301c160143602c0070000301c0d09c1002c0070000a00c070409b1500b70000a00c07035000400b70000a2106f058270400b70000a00c073c40502c1370000a00c070a0170400b70000a00c07188050400b70000a00c05098541080b70000a00c072280502c137000032c007058050400070000a00c070141073c0b7000e9048071dc050400b7000dc00c0705c1011c0b70000301c16014107380b7
  | 7, 5, 1 => 0x301cc5014100002e70000a37c070587c0404470000a00c0705c1002dd370005202803058170404270000301c16014107480b70000a01c160983e0ac0b70000a00c3d01c167440b70000301c0d0403e11c0b70000a00c07040371500b7000030f4070340511c0b700003058051080b0001370000a00c07034053040b70005202803058300141070000a00c073c4d20400b70000301c510405402c0070000a00c07059610400b7
  | 7, 5, 2 => 0x301c1601410000b170000a01c0d014107600b7000030f4070580502c0070000a36407014101b80b70005202807058d00402b70000a00c070141075c0b70000a00c1608c1002c3370000a00c16014f81080b70000a00c07058107580b70000a00c07034320400b70000301c165280511c0b70000a00c3d060051500b70000a00c16014107540b70000a00c07058400401b70000a75007034050400b70000a01cdd340100ac0b7
  | 7, 5, 3 => 0x301c16040fd11c0b70000a00c3d01c160141e700007058510402b02c007000aa0280301c170400b7000ee00c07058050980b70000a058050d0230400b70000a01c160409b0ac0b70000a21007034050980b70000301c0d0441011c0b70000a05805098420ac0b70000a00c07120050980b70000a00c3d01c167640b700003034050404211c0b7000520280301c270405470000301c160403e02c007000031f40705805040447
  | 7, 5, 4 => 0xa71807058050404470000a01c160d0170400b70000a00c07059db0400b70000334c180141002c007000dc0280301c110400b70000a00c3d1bc160300b70000a00c073c4050400b70000a7306f058050400b70000a00c07294050980b70000a01c16040370ac0b70000a30807034050400b70000a00c070441002cab70000a76807014103580b70000a00c07058100f81e70000a01c0d014101c40b70000a00c38058170400b7
  | 7, 5, 5 => 0xa00c072283b0400b70000a00c0745c05040ab7000ad0280301c160140b70000a00c0705c1002c1b70000301c1605c4702c1370000a00c070342702c1370000a01cdd034050400b7000520280301c16014b870000a2d40301c160140b70000a00c070581702d0270000a234160141002c5f70000a00c07100101500b70000301c160441002c0070000a0f416060050ac0b70000a01cdd09c100ac0b700003058050404202c007
  | 7, 5, 6 => 0x301c160144b02c1370000a00c1633423040337000e300ce2034050400b70000a00c0705c103580b7000c71480a00c070582770000a00c07314050b813700007014101502b02c0070000a00c071dc052e00b70000a00c16770101080b70000a37c4a05805040447000030f46f0580511c0b70000a00c07034d00400b70000a00c160600502c0470005202807058270402b70000a00c16014101081e70000a00c07059740400b7
  | 7, 5, 7 => 0xa01c16100100ac0b70000a00c07059de0140b70000a01cc5154050402e70000a00c4a058170400b70000a00c07034051240b70000a00c1f058100f80b70000a00c07058052c413700007228060141002c0070000a00c3d01c3e1500b70005200c07184160141070000a2100d060050400b7000dc00c07070050980b7000031f4070587c0400b70000a00cc9058100f85f70000a01ddd014100ac0b70000a00c3d01c163280b7
  | 7, 5, 8 => 0x301c161801011c0b70000a0f407234160140b70000a2106f058050980b70000301c16144100004470000a00d0f188760400b70000a00c07034107880b70000a00c07015e11500b70000301c060141002c007000030f4070582711c0b70000a00c07780050400b7000030580508c1011c0b70000a2c007034050400b70000a1bc16014107600b70000a00c3d01c163480b7000df01c160141011c4470000a01c160141077c0b7
  | 7, 5, 9 => 0xe904807058170400b70000a00c3d014541080b70000a00c07318270400b70000a00d0501de30140b70000301c1605c1011c0b70000a00c07034270400b70000a00cd30600502c1370000a01c0d05c100ac0b70000a00c0705c106900b70000a00c07014101501b70000a01c16154100f80b70000a0f407058550140b70000301c164ec1011c0b70000301c0d0142602c0070000a01c8d058100f80b70000a00c16328101080b7
  | 7, 5, 10 => 0xa01c0d0141002cb170000a2106f3c4050400b70000a0f4070583e0ac0b70000a00c07314050402e700003058270404211c0b7000520280301c170402e70000a00c16348101080b70000a00c07059770400b70000a0a438058050400b70000301c16015e602c0070000a00ca50141002c5f70000a00c100f8541080b70000a00c2901c170400b70000a00c07058057940b70000a00c07144101500b70000a00c07059e40400b7
  | 7, 5, 11 => 0x301c0d014100002e70000a00c3d01cfa05c0b70000a00c160c0170400b70000301c16014b402c0070000a00c3d0a0180140b70000301c05040540004470000a00c07034105200b70000a00c070583e02c047000520280301c16014d47000520280301c050985470000a01c051502b02c1370000a00c0705c1002cb270000a05855014101080b70000a00c07058107a00b70000a23416014101080b70000a00de701c16014047
  | 7, 5, 12 => 0xa21007034100f80b70000a2103d01c0d0140b7001ea0280301c170400b70000a058100f8420ac0b70000a00c07120100f80b700052028037a4070580570000a01c16144100ac0b70000a00c073c0160f80b70000a0f416014420ac0b70005202803414070580570000a00c3d01c480140b70000a01c16014100ac1b70005200c0705805000137000031f44a058050400b70000a00c3d01d850140b700003008070580511c0b7
  | 7, 5, 13 => 0xa00c07059ec0400b70000a00c07294100f80b7000520280301c16014f870008500c07034050400b70000a00c07058150980b70000a00c3d01ca50140b70000a1fc07034050400b70000a00c160144202c0470000a01cdd014260ac0b70000a00c07059eb0400b70000301d030141002c007000030583c0141002c007000ee00c07058100f80b70000a13c3d01c0d0140b7000ee00c3d01c160140b70000a36407034270400b7
  | 7, 5, 14 => 0xa2100d014101080b70000301c160c4320400b70000a00def058050400b70000a00c48014101080b7000dc00c07070050d80b70000301c31034050400b700007058050402b0004470005202807058050982b70005200c0703405040477001ee00c07058050400b70000301c163901011c0b70000a00c3d01c056200b7000e300ce2058270400b7000527b40301c160141070000a00c07014e61500b70000a00cfa05c101080b7
  | 7, 5, 15 => 0x5200c07058050400070000a01c161f01002c4470000301c160151602c007000c70280301c051500b70000a00c0740df20400b70000a00c0d014423500b70002901c160141011c0b70000a00c3d01d8c0140b70000a00ca5014101080b70000a2c007058270400b70000a01c1805c100ac0b7001f1028037c0160141070000a01c05040540ac0b7000ee00c16014101080b70000301cdd0141002c0070000a21007034110400b7
  | 7, 6, 0 => 0xa00c077d0160140b70000301c61058600400b7000dc00c0705c1002c0070000301c770141002c0070000a00c0740cca0400b70000a00c07018050400b70000301c1601410001f370000a00c3d01c280f80b70000301c160983e11c0b7000dc00c07070100f80b70000a01c16014e60ac0b7000dc00c3d01c1c0140b70000301c1609c2602c0070000a01c8a018050400b70000a1bc160141002cb170000a00c07059000980b7
  | 7, 6, 1 => 0xa01c16155f60400b70000a00c16014351080b70000301c0d0403e02c0070000a00c077d4050400b70000a00c073740515c0b7000030f4070340502c0070000301c8a09c1002c0070000a00c071dc050401e70000a2106f058100f80b70000301c61058170400b70000a00c38058400400b70000301c18014100002e70000a01c16014b90400b70000a00c07318050980b70000301c05040691500b70000a01cf7014100ac0b7
  | 7, 6, 2 => 0xa0bc0301c0d0140b70000301c160403711c0b70000a00c07058057e80b70000a00c07058c00400b70000301c165280502c0070000a00c07059f90400b70000301c160409b11c0b70000301c1609c100002e70000a00c18014107e00b70000a00c3d0a0051080b70000a00c07208170400b700003058050984211c0b7000c702807058050ac0b70000a00c3d058180300b70000a00c077dc050400b7000dc00c1c014101080b7
  | 7, 6, 3 => 0xa00c07058057f40b7000030f4160600511c0b70000705805040690ac0b700052028030f4070145470000301c0d0441002c00700003034050404202c0070000a7f007034050400b70000a00c07058052d00b70000a00c07058053100b70000a00cbb01c160140b70000a01c550141002c2e70000a00c07014ea1500b70000a4680301c170400b70000a00c07058057ec0b7000520280301c163281070000a00c073740502c137
  | 7, 6, 4 => 0xa00c071dc0502c1370005202807234160141070000a00c1f1dc050400b70000a00c07058d00980b70000a5f007034050400b70000a00c0778c050400b70000301c160c4270400b70000a00c0709c5c0400b70005200c0705827040477000520280301c163481070000a36407034050980b70000301c16040fd02c0070008500c07058270400b70000a128160141002c447000520280301c100f8547000520280307c16014107
  | 7, 6, 5 => 0xa00c16014233e00b70016d00c07014108000b70000301c1605c0b0001370000a01cdd0403e0ac0b70005202803014101504270000a0f407374050ac0b70000a00c07015560402e70000a01c8d059ff0400b7000e300ce2058050980b7000ee1480301c160141370005202807058550141070000a7f807034050400b7000dc0280301c1702c1370000a00c38058050401b70000a00c0709c101b80b70000a00c0705c261500b7
  | 7, 6, 6 => 0xa00c3d01c161180b70000a00c07374050400b70005202807058100f82b70000301c161001011c0b70000a01c0d014108040b7000030f46f0580502c007000520283d01c160142b70000301c160140b04cf470000301c16014100007270000001c060141002c0060000a00c070343e02c1370000a00d0501c1605c0b70000a01c16014ea0ac0b70011d00c3d01c164700b70000a00c1609c423500b70000a00c07188270400b7
  | 7, 6, 7 => 0x301c0d05c1011c0b70000a00c07034050d80b7000520280301cfa05c107000520280301c160141070000a37405040420ac0b70000a00c3d01c161d00b70000a01c28014100ac0b70000a81407034050400b7000000282901c170400b60000a00e04058050400b7000520280301c160140470000a00c070580580c0b7000c71480a00c070583e70000a00c071f0101500b70000a00c073ec101500b70000a00c07058058080b7
  | 7, 6, 8 => 0x30f4070582702c007000520280301cf0058057000030580508c1002c0070000a81c07058050400b7000cc00c07058050001370000a00c3d01c164000b70000a00c070341102c137000df01c16014100004470000a00c38014101500b70011d00c16470101080b70000a00c0d0144202c1370000a58807034050400b7000526100301c160141070000a01c1605c260ac0b70000a00db8014104300b70000a00c0705805042067
  | 7, 6, 9 => 0x301c0d0144b0400b70000301c161801002c007000030f4070583e11c0b7000dc0280301c170400b70000a00c16118101080b7000528280301c160141070000a00c071dc050400b70000301c161453302c007000520288401c0d0141070000a00c07058fd02c1370000a0e80301c280140b70020900c07058050400b70000a00c07820050400b70005202816014101082b7000520280301c480141070000a00c0705c1002cab7
  | 7, 6, 10 => 0xa01c270405402c4470000301c1605c1002c0070000a01c16080100ac0b7000520280301ca50141070000301c8a0142602c0070000a00c070145402d0270000a00c074a8101500b70000a00c07034107a00b7000c71480a00c160144270000301c164ec1002c0070000a4040709c101500b70000a01c8d82c050400b7000ee1480301c160141070000a01c050d0101500b70000a00c07314320402e70000a00c3d0580c1080b7
  | 7, 6, 11 => 0xa00c3d01c160c80b70000a00c07318100f80b70000a0bc0301c1609c0b70000a01c161f0100ac0b70000a00c07034100f80b70000a00c073c4270400b70000a83807058050400b70000a00c07058265200b70000a00c3d01cc60140b70000a01c163ec100ac0b70000a00c3d01c0d0140b70000a00c07228270400b70000301c051504702c1370000301c160160d0400070000a00e0c014101080b70000a00c0705805040947
  | 7, 6, 12 => 0xa00c16014c11080b70000301c050412f1500070000a00cce01c0d0140b70000301c160141011c1b700003058270404202c0070000a00c07058170401e70000a00c070580584c0b70000a00c16400101080b70000a00c07036120400b70000301c16014260002e70000a00c07058cd0405b70000a00c16014108440b7000bf0280301c170400b70000a00c0705a100400b70000301c160141002cf4700007058050402b83c0b7
  | 7, 6, 13 => 0x8500c07058050980b70000a00cc6014101080b70000a00c4a014101500b70000a00c0d014101080b70000a01d00040540ac0b700003008070580502c0070000a00c0782c050400b70000a00c07030101500b70000a00c07059230400b70000a00c07058050421470003a01c0d0141011c0b700003058100f84211c0b70000a00c3d01c166b80b70000a0e016014100ac0b7000030f4160144211c0b700059028df01c16014107
  | 7, 6, 14 => 0xa00c070145c0980b70005200c0705805098477000523700301c1c0141070000a00c07058103f40b700007058050ac4702c1370000a00c160141085c0b7000520280301c160143570000301c160421602c007000520280301c1685410700000028030f41805c0b60000a01c160142b02d027000071bc16014100004470000301c8a014100002e70000a00c160c8101080b70000a00c07334101503370000a00c07034110400b7
  | 7, 6, 15 => 0xa00c3d01c163400b70000301c1805c1011c0b70000a00c07060050d80b7000e904807014101500b70000a01c05040d60ac0b70000301c050405411c0b70000a00cc9058170405f70000a36407034100f80b70000a3643d01c0d0140b70000a00c07014261b80b70000a00c160142302c1370000a37c07058051101370000301c160c4050980b70000a00cc9058600405f700052028030f4070a00570000a00c070580507a187
  | 7, 7, 0 => 0x301c16014e611c0b70000a01c16334100ac3370000a12816014100ac0b70000a01c8d058600400b70008500c07058050402e70000002807018050400b60000a01c16030100ac0b7000e300ce2058100f80b70000a00c16014108680b70005200c07034050400070000a00c07188050980b70000a00c1f058170400b70000301c163901002c0070000a00c3d01c171500b700052028841bc160141070000a00c07014108642e7
  | 7, 7, 1 => 0xa00c07314270402e70000a00c16340101080b7000520280343c161d81070000a0e80301c160300b70000a00c30014101500b70002901c160141002c0070000a00c07870050400b70000a01c16154170400b70000301c160c4050402e70000a00c1609e1b0400b70000a36407034110400b70000a01c8d058170400b70000a0f4a401c160140b70000a3640d014101080b70000a00c1609c4202c137000520280301c1646c107
  | 7, 7, 2 => 0xa00c07058514cc0b70000a00c07035f90400b70000a00c160c0053980b7000c700c070580511c0b70000301c16470108840b7002200280301c1687c1070000a00c3d01c1609c0b70000a0f407058170ac0b70000301c160983e02c0070000a37c07058050404470000a00dc420c050400b700007058050402b11c0b70000301c1612c270400b70000a87807034050400b70000a00c07058058740b70000a00c17040541080b7
  | 7, 7, 3 => 0xa00c07894050400b70000a00c07034052d00b70000a01c16014108900b7000031f4070580502c1370000a00c07060110400b70000a00c073c4050980b70011d0280301c5c0400b70000a00c07228050980b70000a00c070581702c0470000a00cce01c1609c0b70000a37c07120050404470000a00c070141088c0b70000a00c078880d0140b70000a00c16014491080b70000a01cd0040540ac0b7000000282f01c0d0140b6
  | 7, 7, 4 => 0xa00e26060050400b70000301c160409b02c0070000a00c3d01c165200b70000a05817040420ac0b70000a00c07120170400b7000dc0280301c100dc0b7000524740301c16470107000520280301c0d0141370000a00c073c01605c0b70000a00cd3060270400b700003058050984202c0070000301c8a0403e02c007000520280301c160541070000a05830014100ac0b7000030f4072280502c0070005202807374050402b7
  | 7, 7, 5 => 0xdc028030f4180140b70002200c078a8050400b70000a01c16014108a444700052028030f4070580c70000a00c07058058a00b7000520280301c161181070000301c160403702c007000ee00c07058170400b70000301c160403e0002e70000a00c3d6e0160140b70000a00c07294600400b7000030f407058050002e700003388160141089c0b70000a21007034170400b7000000280301c170401b60000a00c1609c101080b7
  | 7, 7, 6 => 0x301cc50c4050402e70000a00c9f01c160140b70000a00c07228050402e70000a01c27040540ac0b700003228050404202c0070000301c162781002c00700007034050404702c447000030f4160600502c0070000a0a4070580502c1370000a00c07534101500b7000070580d014100004470000a0a407014170400b70000a01c16014108b00b70000a01c0d0141002e2b70000a00c07294170400b70000a00c07014b81500b7
  | 7, 7, 7 => 0x520280301c16014c170000305805040420002e70000a00c078b8050400b70005200c07058270400070000301c16014ea11c0b70008500c07058100f80b7000520280301c164001070008500c3d01c160140b70000a00c79014101500b70000a00c16041481080b70000a00c070c81002c2e70000a00c078b4170400b70000a00c071dc460400b70000a00c070a00c0400b70000a00c07058108580b70000301c0512c5c0400b7
  | 7, 7, 8 => 0x301c280141011c0b7000520280301c0d0141070000a00c07034054580b70000a00c070403e1b80b70000a00c0705a300400b70000a00c3d01c051b80b70000a00c07014548bc0b70000301c61014101500b70000301c160c4100f80b70000a01c160141028c0b7000030f407058310140b70000a00c07170100f80b70005200c07058100f84770000a00c3d01c051700b70005200c3d01c160144770000a01c160d01002c337
  | 7, 7, 9 => 0xa00c160f8423500b70000a00c07188100f80b70000a00c07058050423370000a00c3d01c2805c0b70000a00c3d01c620140b70000304807058050401e70008500c16014101080b70000a00c07036320400b70000301c1605c2611c0b70000a00c07034270980b7000dc00c07070170400b7000031f407120050400b7000520280301c160c81070000a01e31058050400b7000520280301cc60141070000a01c16014b80ac0b7
  | 7, 7, 10 => 0xa00c07314050982e70000a00c0201e380140b70000301c161440b0001370000305831014101080b70000a00c05170101080b70000a01c16014108dc0b70005200c16014101084770000a01c16340270400b70000a00c07058108d80b70000a00c4a0587c0400b70023500c07058050400b70000a43c07058340400b70000a00c077d4270400b70000a00c6f058052d00b70000301c161001002c0070000a00e3401c280140b7
  | 7, 7, 11 => 0xa00c3d01c168f00b70000718416014100ac0b70000a00c3d0600505c0b70000a5e00301c160140b70000301c0d05c1002c0070000a00c070580502c3f70000a00c07044101b80b70000a00c3d01c168ec0b70000a00d8f060050400b70000a00c078e8050400b70000a2106f058170400b70000a00c050406e1080b70000301c160144b0980b70000a8e407034050400b70000a0a407058050400b7000ee1480301c0d014107
  | 7, 7, 12 => 0x52028d901c0d0141070000a00c070354a0140b7000520280301c1609c1370000a00c07014543500b7000030f4070583e02c0070000a00c07374d00400b70000a00c0705a3e0400b7000aa00c07058050400070000a01c16334340403370000a00c07058272d00b7000a80280301c160141070000a01c0d014108f40b70000301c161f01011c0b70000a00c62014101080b70000301c0d0141002cf470000301c163ec1011c0b7
  | 7, 7, 13 => 0x7058050d01011c0b70000301d000405411c0b70000a00c3d01c8a0140b70000a00d0501c051500b7000520280301c170405470000a00cd3060050980b70000a00c8b01c160140b7000520280301c16340107002410280301c160141070000301c051500b0001370000a00c07014109000b70000a0f47f058050ac0b70000705805041550ac0070000a00c0705c107000b70000a01e3f014100ac0b7000030e0160141011c0b7
  | 7, 7, 14 => 0x7058270404702c4470000a00c07034103f40b70000a00c07910050400b70000301c160144702d0270000301c160141006c0070000a0bc0301c160f80b70000a00c6701c280140b70000a00e43058050400b70000a00d0501c169080b70000a00c073c4100f80b7000cc00c07034050400070000a00c07228100f80b70010101c1609c1011c0b70005238c03388160141070000a00c0740c270400b70000a00c3d01cf10140b7
  | 7, 7, 15 => 0x301c05040d611c0b70000a01cdd05c100ac0b70000a03405040421c40b70000a01c16014d40ac0b70000a01c05098540ac0b7000032283c0141002c0070000a2100d20c050400b7000520280301c160144970000a048070340502c1370000a00c07914050400b70000a00c07014f81500b70003a01c0d0141002c00700003058100f84202c007000036ac07058050400070000a01c170402b02c2e7000030f4160144202c007
  | 7, 8, 0 => 0xa0a407314050400b70000a92407034050400b700007058050ac0b0001370000a00c07014104bdd370000a00c0705a480f80b70000a0bc03058051080b70000a00c070341702c1370000a00c070581091c0b70000a00cf1014101080b7000dc0a407070050400b70000301c164a0050400070000a00c8a014101080b70000a00c070589e0400b70000a00e4601c160140b70000a00c07374270400b70000301c0d298050400b7
  | 7, 8, 1 => 0xa00c070580592c0b70000a00c07574050400b70000301c050405402c007000c71480a00c070581770000301c163341011c3370000a00c3d1bc0d0140b700003128160141011c0b7000032a4160141002c0070000a37421014100ac0b7000520280301c1609c1070000a00c07928050400b70000301c160301011c0b70000a41407058050ac0b70005202807058170402b70000a00c077e4101b80b70005200c0705805098007
  | 7, 8, 2 => 0xa01c480141002c4470000a01c16014105552c70000a00c07058050400f7000eb02807034050400b700007034050402b11c0b70005200c07228050400070000a00c07014101501e7000ee1480301c1609c1070000a00c07058010400b70000a00c07288050400b7000ee9340301c160141070000a00c071dc270400b70001201c16014109300b70000a01c16014f80ac0b70000a00c07578050400b70000301c1805c1002c007
  | 7, 8, 3 => 0xa01c1693c100ac0b70000a01c1609c108f40b70000a00c16014109380b7001290280301c170400b70000301c1609c1002cf470005900c07058050400070000301c161601002c007000030f4070581711c0b70000a00c3d01c0d09c0b70000a00c070580506c1370000a00c0d014230400b70000301c16014e602c007000520280301c160414870000a0e807034ca0400b70000a37c07034050404470000a00c07014170401b7
  | 7, 8, 4 => 0xa00c070353b0400b70000a0e85601c160140b70000a00c07940050400b70000a00c07034600400b70000a00c160f84202c1370000a00c070585102c137
  | 8, 0, 0 => 0x280301c160141002e5280280341407058050400b80000a00c3d01c160f80b70280301c16014105900b8028df00c070580502c1384740a00c07058050980b80280332407058270400b802807058056f0100ac0b800c071bc160141002c0080280301e51058050400b800c07058051d81011c0b800007058050402b02c00700cd301c160141002c0080000a00c07034170400b70280304807058050980b80280305805040541080b8
  | 8, 0, 1 => 0x280731416154050400b80280301c16294050400b89500a00c07058270400b80000a0e807034050400b70000a00c160403e1080b70000a00c07058510400b70280301cc50580502c1380000a00c3d058051080b70288401c16034050400b80000a00c07058050401b70280301c16120050400b80280301d80014101500b80000a00c070145402c1370280301cfa058170400b80280301c1694c050400b838c0301c160141011c0b8
  | 8, 0, 2 => 0x28df00c07120050400b800c07058050404702c3380280301c1609c1002c44802807058050402b56c0b80280301c6f0580502c13830c0301c160141011c0b80290100c07058270400b80000301c16014100004470280301c16014340400b80280760016014100ac0b8028df00c07058050400b8000520280301c160142670000a01c160142b02c1370280334c070580502c13800c07058050404211c0b80280301e2d058050400b8
  | 8, 0, 3 => 0xd0f01c160141011c0b89680a00c07058050400b80280301e59034050400b800c07058510141002c0080280301c0d0141002cab80280301cc5058050400b81480a00c07058170400b8028030f407058280140b83700301c16070050400b80280301c16016580400b80280301c16016570400b8028030f40705a560140b80280371007034050400b80000a00c07060170400b70280395407058050400b80000a00c07014101500b7
  | 8, 0, 4 => 0x28030f407014101500b80280304807058100f80b80280332407058050980b8028030483d01c160140b80280301c160140b0001380000a01c16014100ac0b70280301c050405402c2e802a5c00c07058050400b80280334c07058050400b80280305a56014101080b80280301e5b058050400b800c070580d0141002c0088800a00c07058050400b80280301c16014108a40b80296200c07058170400b83700a00c07034050400b8
  | 8, 0, 5 => 0x280301c160141002c1e80000301c16014101a40b70280304816014101080b80280301c0d0141011c0b81480a00c07058050405480280301c160141002c7584740a00c07058100f80b80280301c16014107000b84740a00c3d01c160140b8148cc0280301c160141083a40304807058050400b80280301c16014109740b83300a00c07058054580b81480a00c070580509c108000c70280301c160140b70280301c0d014100ac0b8
  | 8, 0, 6 => 0x290100c07058050980b80280397c07058050400b80280301c160340502c1380280301c160141002c0483640301c160141011c0b80000a01c0d0141002c4470280301c0d014170400b80280737416014100ac0b80280301c16014109780b82100301c160141002c0080280301c16014105540b84740a00c16014101080b80280301c16334053e00b80283d01c16014100ac0b80280301c0d0151c0400b802807058050402b02c2e8
  | 8, 0, 7 => 0xc07058cd0141002c00800c07058180141002c00802803324160141002c5f80280301c16014107e00b8000520280301c160403e70280301cf0058050400b800052028030f407058057028030f407058050f80b83700a00c07060050400b80280301c160142602c4480000a00c07058053a80b70283a00c07058100f80b8028036e007058050400b80280301c16340100ac0b80283a00c3d01c160140b80280301c16980050400b8
  | 8, 0, 8 => 0x280301c16318050400b80280301c16034050400b80280301c163cc100f80b8028030f407058053cc0b80280301c1609c100ac0b89840a00c07058050400b84a40a00c07058050400b800052028030580504042702803058050403e1080b800c07058050400b0005f80280301c16144050400b80000a00c07058170980b70283a00c16014101080b80000a00c070a0050400b73700a00c07058270400b85b40a00c07014101500b8
  | 8, 0, 9 => 0x2803058053cc101080b80280301c16015560400b81480a9340301c160141080000a00c38058050400b738c0301c160141002c008028030f4070a0050400b80280332407058100f80b8028030f4c901c160140b80280301c1609c1011c0b83a40a00c07014101500b80000a00c070587c0400b70288400c07058d20400b80280301ce2034050400b80000a00c07058fb0400b700c07058051d81002c0080288400c070580502c138
  | 8, 0, 10 => 0x301c160144702c1370280332416014101080b83300a00c07058170400b8028df00c07034050400b80280301c16660050400b80280301cd8058050400b80000a01c1609c1002c4470000a00c070580502d0270000a40407058270400b70000a01c16014340400b70000a00c07400101500b71480a00c0705a560141080280301c163340502c1380280301c160600502c1380280301c18014170400b80298200c07058050400b8
  | 8, 0, 11 => 0x280399407058050400b80284f00c07058050400b83ac520280301c160141080280301c16014108840b80000a00c07014103580b70280301c1605c101500b802a6400c07058050400b80288400c07058050400b80280301c1698c050400b85cc0a00c07058050400b83a40a01c16014100ac0b80280301c160140b17c13802a6200c07058050400b80287f01c16014100ac0b8028d901c16034050400b800c07600160141011c0b8
  | 8, 0, 12 => 0x1491d0280301c160141080280301c160403e02c4480280301cfa014101500b8028030f4070580502c44800c07058050400b0003383b80a00c07058050400b80000a00c07058cd0403370280301cc5058320400b80000a00c4a058050400b70290100c07058100f80b80290100c3d01c160140b80280301cc5034050400b80000a00c070580c0400b730c0301c160141002c0081480a00c1201c1601410800c07058050404202c008
  | 8, 0, 13 => 0x280301c16014260ac0b80280301ce2058270400b800d0f01c160141002c0080280315807058050400b80000a00c3d01c1605c0b70290100c16014101080b8000e904807058050400b79980a00c07058050400b80280301c6f034050400b80000301c160141011c0b70000a01c0d014100ac0b70280334c07034050400b80283a00c0740c050400b838c0a00c070580502c1380280301c16334050400b83700a00c07058050980b8
  | 8, 0, 14 => 0x1480a00c07058050403e81480a00c07059280141080000a00c1605c101080b70280301e67058050400b80280301c160144202c1381480a0e80301c160141080280301c160142611c0b80000a00c160c0050400b70280301c0d8a8050400b8028073e816014100ac0b831c520280301c16014108028df00c07058051240b800c07228160141002c008028030f4070580c0400b81480a00dab01c1601410802803058050404202c448
  | 8, 0, 15 => 0x280358c07058050400b80280301c160141002c9580280301c160145c0400b800c0705805040479a00b80280341007058050400b80000a00c0709c101500b7028038d03d01c160140b81480a00c07014101500b80000a01c16340100ac0b70280301c0d0141002c0080280301c16014106640b800c3d01c160141011c0b80280301c16014108640b8028df00c07058270400b838c0a00c07058050400b800c07058050404702c2e8
  | 8, 1, 0 => 0x280301c6f058270400b80280368c07058050400b80000a01c1609c100ac0b70280334c07058270400b81480a00cc901c160141080280301c1618c050400b80280301c160141002e6981480a01c16014100ac0b80280301c16188050400b83700a00c07058050d80b83640301c160141002c0081480a00c07058053cc1080280301cc5058270400b80280301c16014101b80b80299d00c07058050400b80280343c070580502c138
  | 8, 1, 1 => 0x28070580509c1002c4489ac0a00c07058050400b80000301c61058050400b70280301c16154050400b83700a00c07058100f80b80280304807058170400b80280301c8d058050400b80280301c16014106380b83700a00c3d01c160140b80280301d00014101500b8028030f46701c160140b89a80a00c07058050400b80280301c160403e3f40b831c520280301c160140b80280301c160700502c1380280389807058050400b8
  | 8, 1, 2 => 0x2a6f00c07058050400b8028039b807058050400b80280301e6d058050400b8028d900c070580502c13800c07314160c4050400b80280301c163c4050400b83700a00c16014101080b80280301c8a058050400b80280301c160141047c0b80280301c160403e0ac0b80280301c160141002c918028030f407058050ac0b84740a00c07058170400b80280343c07058050400b8028039b007058050400b80280301ce2058050980b8
  | 8, 1, 3 => 0x283a00c07058170400b80000a00c07014261500b7028030f407058054700b80288400c07034050400b83a40301c160141011c0b80280305805040420ac0b87c40a00c07058050400b81480a00c07058050404480000a00c0705c1002c2e7028df00c07058050980b80280301c160403e11c0b8028030f4070580511c0b80280301c16014109300b81480a4040301c160141080280301c05040544240b80280301c1609c1002c008
  | 8, 1, 4 => 0x9c80a00c07058050400b80280301c16014109c40b8028d900c07058050400b80280301c0d334050400b80280305805470101080b80280301c0d060050400b802807058050402b4780b80280301e70058050400b80280301cc5058050980b80000a00d0501c160140b7000520280301c1605c10702803058050404211c0b800c07600160141002c008028030f4070580505c0b80000301c160140b0001370280363c07058050400b8
  | 8, 1, 5 => 0x301c160141002c0070280301c0d014760400b80280301c0509c101500b80280332407058600400b802807058d0014100ac0b80280301e74058050400b80280301cc5058050402e80280301c1605cf30400b80280301c0d0141002c5f89cc0a00c07058050400b80280301c6f058050980b8028030580505c101080b80280301c16034270400b80000a01c16014260ac0b70280334c07058050980b80000301c0d0141011c0b7
  | 8, 1, 6 => 0x28070580509c100ac0b80288400c07058270400b80280301c160142602c0080280334c16060050400b80280370407058050400b80280301c160141002c8883a40a00c07058052e00b80280301d2e058050400b838c0a00c07034050400b80280301ce2058100f80b80000a00c07058050401e70280301c16015bc0400b80280332407058170400b80288400c6f058050400b83300a00c07014101500b800c073e8160141011c0b8
  | 8, 1, 7 => 0xa00c070403e1500b70000a00c1f058050400b70280301c16334270400b80000a00c3d01c051500b70280301c0d014101080b80280301c16060270400b8148dc0280301c160141080280705805040540ac0b80000a00c07058ca0400b70000a00cc9058050405f7028df00c07058100f80b8028df00c3d01c160140b80280301c0d014101b80b800c3d01c160141002c0083300a01c16014100ac0b800c07058050400b0002e8
  | 8, 1, 8 => 0x1480a00c07058050402b8028030f407314160140b8028df00c16014101080b80280301c160141051c0b80000301c1609c1011c0b70280301c0d0141002c3380280301c1605c1002c4480000a00c07058d20400b71480301c160141011c0b80280301c16014105f80b80280305805040429d40b80282f00c07058050400b80280301c16014100002e80280301cdd014100ac0b830c0a00c07034050400b80290100c07058170400b8
  | 8, 1, 9 => 0x280334c07058100f80b80280343c07034050400b80000a0f407058050ac0b70280334c3d01c160140b81480a00c07058050404780280301c0505c1002c2e89e00a00c07058050400b80000a00c05040541080b70280301c16034050980b80280301e77058050400b80000a01c16154050400b70280373007058050400b89d80a00c07058050400b80280301c1609c1002c5f80000a01c8d058050400b70280301cc5058100f80b8
  | 8, 1, 10 => 0xa05805040420ac0b70000a00c07120050400b70280334c16014101080b80000a00c073c0160140b70280301ccd0145c0400b81480a00c070580505c108029d400c07058050400b80000a00c073e8170400b738c0a00c07058270400b80000a00c070580502c0471480a00c07058054701080280301e67058270400b80280331416014101080b80280301c6f058100f80b80280301c160140b0b81380000a01c160403e0ac0b7
  | 8, 1, 11 => 0x2807058050402b6240b80280301c160141002c2e80280301c160403e02c0080280301c050405402dd38028030f4070580502c0080280301c16014101c40b8029da00c07014101500b80280301c1640c050400b80288400c07058050980b80000a00c07294050400b7000ee00c07058050400b70280301c16014107600b80280301e56014101500b800c07058050404702cf480000a21007034050400b70280301c1c034050400b8
  | 8, 1, 12 => 0x3a40a00c07058050401e80280301c16014109a00b80280301d15058050400b80280705a56014100ac0b80280301c16334050980b80280333807058050400b8028d900c07034050400b80280301c16060050980b80288400c073c4050400b80280301cdd058050400b80280304807014101500b83a40301c160141002c00802a7900c07058050400b830c0a00c07058270400b80280301c1609c101080b8028030f4070580502c048
  | 8, 1, 13 => 0x280301c160403e9f00b80000a2106f058050400b73700a00c07058170400b80280343c07058270400b80280301c161dc050400b80288400c16060050400b80280301c160142602c5f81480a00c07388160141080000a00c3d01c280140b70000301c160142611c0b79ec0a00c07058170400b84740a00c07014101500b89e80a00c07058050400b8000dc00c07070050400b702803058050404202c0080280301c16014107400b8
  | 8, 1, 14 => 0x283a00c07014101500b80280301cc50141002c2e80280301c16070270400b83a40a00c070580502c13838c0a00c07058050980b83a40a00c1f058050400b81480a37c0301c160141080280301c05040543580b84740a01c16014100ac0b80280301c1605c100ac0b80280301c16015580400b80280301c16034100f80b8028030f4070580d0140b8028032c007058050400b80281201c16014100ac0b80000301c0d0141002c007
  | 8, 1, 15 => 0x3300301c160141011c0b84740a00c07058cd0400b89f80a00c07058050400b800c070580509c1011c0b80280301c160141002cb180280301c16034110400b80280301c1605c1011c0b8028030580d014101080b800c4c01c160141002c008000520280301c050405470280379c07058050400b85b40a00c07058050400b80280301c050403e1500b80280301c160141002e7d800c073e8160141002c0080000a00d0f058760400b7
  | 8, 2, 0 => 0x284f00c3d01c160140b80280301d80034050400b8880520280301c160141080011d00c070591c0400b70000a00c070340502c1370280301c16014261080b8028d900c07058270400b80288400c07058100f80b80000a00c07058150400b70288400c3d01c160140b80283a01c16014100ac0b86d40a00c07058050400b80000a01cdd014100ac0b700c07058050405411c0b81480a00c070580587c1081480a00c0731416014108
  | 8, 2, 1 => 0xc07058cd0144b0400b80000a00c3d01c160300b73700a0a407058050400b80280343c07188050400b84740a00c07058760400b80000a00c07058460400b73a40a00c07058050400b81480a00c071bc160141080280301c16014102d00b80280301e80058050400b8028031fc07058050400b80005202807058050402b70280301e7f058050400b81480a00cd301c1601410802807058050403e0ac0b80280301c053cc101500b8
  | 8, 2, 2 => 0x2807058053cc100ac0b80000301c160403e11c0b70280343c07058050980b8000030f4070580511c0b70000301c1609c1002c0070000a00c07059000400b71480301c160141002c0080280301c16334100f80b80280301c16060100f80b8028030f407058cd0140b80280301e81058050400b80288400c16014101080b80280301c1645c050400b80280301cfa0580502c1380280332407014101500b8000c71480a00c07058057
  | 8, 2, 3 => 0x280301cfa058050400b800c07058053cc101a40b80280301c16014105a00b80280359c07058050400b80280301c16070050980b800003058050404211c0b70280301ce2058170400b8028c901c16014100ac0b81480a00c07058050400080000a00c07058320400b702803058cd014101080b80000a00c07318050400b70000a00c07034050400b70280301c160403e02c5f8028030f45601c160140b802807058050402b3fc0b8
  | 8, 2, 4 => 0x280301d80058270400b80000a36407034050400b7028030f407034050400b80000a00c070582702c137028df00c07058170400b81480a00c077c0160141081480a00c070580502c138a100a00c07058050400b80280301c0d0141002c2e8a0c0a00c07058050400b80280301c050405402c4480280313007058050400b802a8200c07058050400b838c0a00c07058100f80b80290100c07014101500b838c0a00c3d01c160140b8
  | 8, 2, 5 => 0x2807058050402b02c448028035f007058050400b80290101c16014100ac0b83700a00c07058400400b81480a00c070580d014108000e300ce2058050400b700c0705a560141011c0b80280301d15034050400b8028d900c07058050980b80000a00c0705c101500b702803a1407058050400b838c0a00c16014101080b80000a00c07058d00400b74a4520280301c160141080280358c3d01c160140b8029fc00c07058050400b8
  | 8, 2, 6 => 0x2a0500c07058050400b837c031f407058050400b80280301c6f058170400b864c0a00c07058050400b80000a00c07058270400b70000a01c1605c100ac0b70280334c07058170400b81480a00c07058050400b80280301c160141089c0b80000301c160142602c0070280301c16014108040b8028030f4070580502c33830c0a00c07058100f80b830c0a00c3d01c160140b80280301cc5058170400b80280301c160403e1080b8
  | 8, 2, 7 => 0x3a40a00c07058460400b80280301c180141002c2e83700a00c07058050401b81480a2100301c160141080000301c8a0141002c007028030f46f058050400b80280301c16054050400b83b85200c07058050400b80280343c07058100f80b802803058050404202c3380280343c3d01c160140b80296200c07058050400b84740301c160141011c0b80280301c160141002df3802803058050404202e69830c0a00c16014101080b8
  | 8, 2, 8 => 0x280301c0d20c050400b80e80301c160141011c0b80280301c16400050400b81480a00c07058cd0141080280301c1605c1002c0081480a00c0705818014108028030f407058270400b83b8520280301c16014108a180a00c07058050400b80280301c16070100f80b8028030f4070581c0140b80280343c16014101080b80280301c1609c1002c2e8028030f407058050300b80000301c16014100002e70000a00c07058105200b7
  | 8, 2, 9 => 0xc07058050405402c0080000a00c07014101b80b71480a00c07058050405f8028030581c014101080b80880a00c07058050400b80000301c160c4050400b73a40a00c07034050400b83700a00c07014101500b80000a00c070145c0400b70005200c070580504047702803a1c07058050400b800c07058050403e11c0b80280301c160141002cf483300301c160141002c00800c070580509c1002c0080008500c07058050400b7
  | 8, 2, 10 => 0x280301c16560270400b800c07058053cc1011c0b80280301c16698050400b80281201c16034050400b80280301c160141002c7280280301c16014104780b80280301c16694050400b81480a00c07058051d810800c0705805040476900b80280301c05040540ac0b8028d900c07058100f80b80000a00c16014423500b70000a00c07188050400b7028d900c3d01c160140b80280301d17034050400b802807058050402b02d2c8
  | 8, 2, 11 => 0x280301cfa034050400b80280301c0505c101500b80280301c16340050400b802a1e00c07058050400b83300a00c070580502c138028df01c160141002c4480000301c160403e02c00700cc901c160141011c0b8000030f4070580502c0070280301c05470101500b8028d900c16014101080b80280301c16034170400b802803a2007058050400b80280301c050405411c0b8148e30280301c160141083700a01c16014100ac0b8
  | 8, 2, 12 => 0x1480a00c07058050403380280705805470100ac0b80280301c050412f1500b80283a01c16034050400b8148c30280301c160141080280301c160142602c2e81480a00c070580504042800003058050404202c0070280301c16016890400b802807058050402b11c0b80280301c160160d0400b80000a0bc0301c160140b70000a00c073c4050400b70000a00c07228050400b70280301c160145402c1380280301c16558170400b8
  | 8, 2, 13 => 0x280301c16014101500b81480a00d0f01c160141080280301d80058100f80b80000a00c070583e02c137028030f407600160140b80280301c16014104e80b800c07058050404702c44802a8a00c07058050400b802803058cd014230400b84040301c160141011c0b8028071bc160141002c4483300a00c07058050400b8028070580505c100ac0b85700a01c16014100ac0b80288400c07058170400b83a40a00c07058270400b8
  | 8, 2, 14 => 0x301c160144b0400b70000a00c07314050402e71480a00c070581c0141080280301c1605c1002c5f80280360016014101080b80000a00c160144202c137028030f416060050400b80000301c1605c1011c0b70000a00c07034270400b71480a00c07034050400b80280301c16014105200b80280301e8b058050400b80280301ce2014101500b80280301c16334170400b80280301c16060170400b800c0705a560141002c008
  | 8, 2, 15 => 0xa00cd3060050400b702803a3007058050400b80280301c0595c101500b80280301c16014108f40b838c0a00c07058170400b80000a00cce01c160140b74740301c160141002c0080000a00c07058100f80b73700a00c38058050400b80280738816014100ac0b80000a00c3d01c160140b700cc901c61058050400b802a3900c07058050400b8028df00c07014101500b80280301cfa058270400b87c4520280301c16014108
  | 8, 3, 0 => 0x28070580d0141002c4480000a01c05040540ac0b70280334c07014101500b8028030f407058100f80b80280301cc5058053980b800c0705805a381002c0080280301c160403e02c2e80880a00c07034050400b83a40a00c07058050980b8028030f4070580502c2e8028df01c16014100ac0b802a8d00c07058050400b80000a00c07058110400b70000a00c16014101080b70280301cc5014101500b81480a3640301c16014108
  | 8, 3, 1 => 0x280301c160a0050400b83700301c160141011c0b8028030f416014101080b802a4900c07058050400b84740a00c070580502c13802803058050404202c2e81480a00c07058270400b80280731416014100ac0b80280305805040421c40b830c0a00c07058170400b80005200c070580504000700c07058050403e02c0080280301c1605c101080b802803048070580502c1380280301c6f014101500b80e80301c160141002c008
  | 8, 3, 2 => 0xc070580504047a400b802a8f00c07058050400b80280301cfa058050980b80283a00c07058ca0400b8028df00c07058050404480280301c050405402c0083ac0a00c07058050400b800c07058050402b11c0b80280343c07058170400b800c07058053cc1002c0080280301c160141002dd38028071bc16014100ac0b8028d301c16014100ac0b87180301c160141002c008029da00c07058050400b80000a00c07034050980b7
  | 8, 3, 3 => 0x2807058050402b02c0080280301c16400101500b80000a00c0740c050400b70280301c05040548000b80280705805041550ac0b82a80a00c07058050400b80280301c16070170400b81480a00c0760016014108000520280301c160141374740a00c07058050400b80280379c3d01c160140b80280301c160403e02e7d8a440a00c07058050400b80000a00c07058052d00b700cc901c160141002c008028036e007014101500b8
  | 8, 3, 4 => 0x280301c16014103580b83a40a00c3d01c160140b8028030f407058052d00b80280301c160168e0400b80280301c0d014101500b831c0a00c07058050400b802803a4c07058050400b8028df00c070587c0400b8028036ac07058050400b80280301c16a48050400b86d40a00c3d01c160140b80280301c160141002c1b83300a00c07034050400b80280363c07058170400b800c070580505c1011c0b80280301c0d014270400b8
  | 8, 3, 5 => 0x28c901c8d058050400b8000dc0280301c170400b70000a00c071dc050400b73a40a00c16014101080b84740a00c07058050d40b80000a00c07058270980b700c07058050400b00044802803a2007058270400b802803324070580502c1381480a00c07058050980b8000520280301c160141070280301c164a0050400b84040301c160141002c008028d900c07058170400b83a40a00c07058100f80b80000a00c07374050400b7
  | 8, 3, 6 => 0xa00c070594a0140b70280301c16014ea0400b80288400c07014101500b81480a00c07058050402e81640a00c07058050400b80000301c160141002cf470000a00c07034100f80b70280301c16014100004480000a00c3d01c0d0140b70280334c07058fb0400b8028030a407058050400b8029c600c07058050400b80000301c1605c1002c007028070580d014100ac0b80280301c16014106900b8000ee1480301c16014107
  | 8, 3, 7 => 0xa00c07058103f40b70280301c18014101500b80280301c160140b110138000cc00c07058050400070000a00c07034110400b70290100c070580502c1380000a00c0d014101080b70280301cfa058100f80b800c070580504047a540b8028030f4073e8160140b80280332407058050400b8028d900c07058e40400b80280301c160141002cb280280301e94058050400b8028df00c4a058050400b81480a00c3d01c16014108
  | 8, 3, 8 => 0x28030580504042a580b89500a00c07058050400b80280301d80058170400b80000a00c070581702c1370280301c050405402c5f80280301d800593b0400b8028033e816014101080b80280301c1609c101500b80000301c050405411c0b70280332407294050400b80288401c16014100ac0b80280305805040425a00b80280301ccd014101500b837c0301c160141011c0b83300a00c07058270400b87a80a00c07058050400b8
  | 8, 3, 9 => 0x1480a00c3d01c160140b80000a37c070580504044700c071bc160141011c0b838c0a00c07014101500b802803a5c07058050400b800007058050402b11c0b700cd301c160141011c0b80280301c160141002c4480290100c07058050400b80280301c166a4050400b802807058cd014100ac0b80280705818014100ac0b80280301c051d8101500b80280301c0d958050400b80000a00c3d1bc160140b700c07314160141011c0b8
  | 8, 3, 10 => 0xa00c1609c101080b70280301c160141002c5b81480a00c16014101080b84740a00c07034050400b800c07058050402b02c00802807058051d8100ac0b80000a00c07058170400b70000a00c070593b0400b70280304807034050400b80000a00c07058600400b73700301c160141002c0080000a00c3d01c1609c0b71480a00c07058100f80b802807058050402b02c5f80000a00c16014230400b702803314160c0050400b8
  | 8, 3, 11 => 0x28038d007058050400b83700a00c07014170400b8028030f407058170400b80280301c1605c1002c2e83300a00c07058050980b83a40a00c071dc050400b80280301d20058050400b80280301c050405402c3380000a00c0201c160140b730c0a00c07014101500b80291a00c07058050400b80280301c05040541080b80280301c160141002c668148e90280301c1601410838c0a01c16014100ac0b80280301c05040544300b8
  | 8, 3, 12 => 0x30c0a0e80301c160140b80280301c160141002d2c802807058050402b02c3380280301c160142b02c13830c0a01c16014100ac0b80280343c07014101500b8000520280301c0d0141070280705805040420ac0b80000a00c07058e40400b70280301c0d014100f80b800c070580505c1002c008000031f407058050400b70283a00c07034050400b83700a00c070580502c1380280301c16014261500b802803a6007058050400b8
  | 8, 3, 13 => 0x290f01c16014100ac0b80280301e59058050400b80280301c0d014f30400b80280301c160141002cab80280301c163341002c3380000a00c07058260f80b70280301c16014103f40b80280301c160144702c1380280301c1c014101500b80280304807058270400b89ec0a00c07058050400b80280301c0d014110400b800c070580d0141011c0b81480a00c073e8160141080280371007058050400b80000a0a407058050400b7
  | 8, 3, 14 => 0x28d900c07014101500b80000301c161441002c00702a9b00c07058050400b8028070581c014100ac0b80000a00c070581026c0b70280301c160403ea680b80280301c16014100ac0b80280343c07058cd0400b80000a00c16014261080b72fc0a00c07058050400b80280332407034050400b8a640a00c07058050400b802807058cd014340400b84740a00c07058270400b83700a00c07058050400b80280332407058053040b8
  | 8, 3, 15 => 0xc07058cd0141011c0b8028d901c16014100ac0b80294200c07058050400b800c07058180141011c0b80000301c050405402c0075700a00c07058050400b83a40a00c07058170400b83300a00c07058100f80b8000520280301c1609c1073300a00c3d01c160140b8028030f4070580509c0b837c0301c160141002c0080283a00c07058270400b80000a00c3d058180140b72100301c160141011c0b80000a00c07058100dc0b7
  | 8, 4, 0 => 0xc07058050404702c5f80000a04807034050400b70000a00c07058400400b73300a00c16014101080b80280301c16015440400b80280301c160403e5200b8028030580509c101080b800c07314160141002c0080280301ce20580502c1380280301c0d0141002c448a700a00c07058050400b80290100c07318050400b83700a00c07314050400b80280301c160403e1500b80290100c07034050400b8028030f407058051500b8
  | 8, 4, 1 => 0x280301c1609cf30400b80280301c16014104bc0b8
  | 9, 0, 0 => 0x38c0a00c07058050400b80280301c16014760400b80280301c160141002c5f80000301c160141011c0b70280301c16334050400b80280301c16060050400b80288400c07058050400b80280301c16034050400b80280301c160141002c0080280301c6f058050400b80000a01c16014100ac0b70280334c07058050400b80280301cc5058050400b80000a00c07014101500b7028df00c07058050400b80280301ce2058050400b8
  | 9, 0, 1 => 0x1480a00c07058050400b80280301cfa058050400b80000a00c07034050400b73a40a00c07058050400b8028030f407058050400b80280301c160141002c2e80000a00c07058050400b70280301d80058050400b80000a00c070580502c1370000301c160141002c007028d900c07058050400b80280301c16070050400b80280343c07058050400b80280301c160141002c33830c0a00c07058050400b80280301c16014101080b8
  | 9, 0, 2 => 0x280332407058050400b80280301c16014f30400b8000520280301c160141070280301c16014100f80b80283a00c07058050400b84740a00c07058050400b80280304807058050400b80280301c16958050400b80000a00c16014101080b70000a00c07058100f80b70000a00c3d01c160140b70280301c16014101500b83300a00c07058050400b80280301c16014270400b80000a00c07058050980b70000a00c07058270400b7
  | 9, 0, 3 => 0x280301c16014170400b80280301c160151c0400b80280301c160141011c0b80280301c16014100ac0b83700a00c07058050400b80000a00c07058170400b70280301c160141002c4480290100c07058050400b8
  | 10, 0, 0 => 0xa00c07058050400b7
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 44
  | 5 => 54
  | 6 => 64
  | 7 => 84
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
  | 0, 0 => 0xff0007ff83ff003ff0fc600001fe00000781f80001e738e3c3839e19a0f3ccf3283f8007f8e6bfffe00000000000000fffff80003ffffc000ff8001fe39affffffe007fe1f8f80003801fe18003c0f0200ffff800000000000000000000
  | 0, 1 => 0xfff00ff000000000000000000000000000007fffffffe00000003fc00000f03f00003ce000780063c3341e611e6507bffffffffffffc00000000001ffe0000000007fffffffe000000007000000f03200003cc0007ffffffffe00000000000
  | 0, 2 => 0xe0000e007806000f03c0803ff8001fe0ff0e781f87e19e7f8e3ff839fffa0f3ccf3283f8007f8e6bfffe00000000000000cc1cd6657c000000000000000000000007ffff8000000000038000000003c000000e000660e6b32bf99655957e5a
  | 0, 3 => 0xff00000003ff003ff0fc1ffffffff000000000000000000330735995fccb2acabf2d7e00000000001e07e1f86000fff00ff07f8700000000000000001c000000001e0000007000003fc0000000000000000000000003fc01e0001f80783
  | 0, 4 => 0xf0e0e000003cf300000f9ffe67c65335019a6a9aa06947fffc7fe01e7ffc3f0fdff00e3f80f8fc30a1e067e62863000ff0007ff803c003cc00c7ffe01fe000007ffffffffe7000000001ffe0f0000ffc3c1f1c007003c33400781e6501f
  | 0, 5 => 0xcc1cd6657ffffff2afcb5f8001fe0ff0e000000000003ffffc03fffff0fc0ffffc31800780063c3341e611e6507bfff000007fffc00003fff00600000380ff0e781907e19e6c00003fc00000fffff0003ce000000e03fc39e0641f8679b
  | 0, 6 => 0x1ffff1ff87f9fff0fc3f7fc000000380cc0e66595655f86800300031811accb2acabc2d0007ffffc00001e79800007ce38f0e0e7866800000000001c71e1c1cf0cd001e0781007fffc000000000f03f0fc30000007f8003ffc1e0001f80783
  | 0, 7 => 0xff1cd6657c0000000000038e1e3e30f32f8619866be00003fc735fffffff2afffffd800000003fc01e0001f80783e3800e007806000f03c0803e001fffffccaffffffe55fff800003ffe001fffc00ffc00e000000003fc01ff801ff8783
  | 0, 8 => 0xfffffffffc00000000fffc71e1c1c0000079e679941f3f0003fc00000f03f00003ce0007ffffc000000000000000ffffffff807fc00ffc00f0f9ffe01fff000f801ff801e070003fc7340000fff2afffffc71c007003c0301e799e6501f
  | 0, 9 => 0xffffffffffffffffffffe001fe000fff07fe007fe1f8fffc03fc00000f03f00003ce7ffff8003ffc1ff801ff87e3fff00000000003cf33cca000001fe000fff07fe000001f8000330735995fccb2a00032c7e0007f83fc39e07e000079c
  | 0, 10 => 0x1c06657f00c832afc34001fe39a00007ff950001fe0003ffffe0000f03f00003ce01fff807c03c61f81e079860000fffff8000000003fff0060000000000007ffffffffffffffc3839e19a0f3ccf3283f800780003ff01ff801ff87e3
  | 0, 11 => 0xff0007ff8000000000001c71e1c1c0000079e600001f0003c0031ffff0f308fffc3dfe0007f83fc3800781e0401fffff0e0e786680000000000000000380cc0e000000000003ffc00001fffffffffffffff80078707000001e79800007c
  | 0, 12 => 0x3ffcabfff001f81fffffff0e00000000000000000701fffff0320ffffcdfe07f807c03c7e07e1f86060fc000ff07f873c0fc3f0c001c0001c00ff0c781e07e11e7fffc000000000ffc00ffc00071c787073c3341e001e60063
  | 0, 13 => 0xff00000003ff000000fc1ffffe01fffff87e07fffe18c00330735995f0000000000001f80007ffc07e001ff81f83000cc1cd7fd7c00000000001ffffe39affff800000000003ffc000000000ccb2acabc000007f8e680001ffffe0007f8
  | 0, 14 => 0xfc000ff000003c0fc3f0cf38001e0000f0c007800798018f8e3ff839fffa00000000000000000003c03000601e0401b000f0ffe00003ffffc000ff9f81fffe0fffe00000000000000003ffe0000003ff00000e000007003fc000078000001c
  | 0, 15 => 0xfffff0007ffffff003ffffc600001fe50000781fa8001e73ffc000000000fffff00000071c787073c3341e79800007c00000e000000000f00000038001fe380fffe7ff957ffffec003fc03fffe0ffc0fffc3f18e3f870703cca1e79819a87c
  | 1, 0 => 0x3f00ff00078fc0fc00f3f3800000000fffffffff800000c003ffffffffffffffffffff8007fffffffc1fffffff87ff0000000000003c0000000f00001e0000ffc07f8007f81f8c00330735995ffffffffff2d0007ff07000001e79800007c
  | 1, 1 => 0xfc000ff07f87000003c000060019839affaffff957ffff6c003ffffe0000ffc000003f00000000000001ff801ff8780000001c07f873ffcabffff37ffe01fe0ff0e781f87e19e7c00000701981cc0320c8330d7ffff8003ffc000000000000
  | 1, 2 => 0xe38f0e0e7866bc30cc335f0000001fe00000781ff8001e738e3fffffe19a000000000007fff87ff3ff3c00000000000e070fe01f81e403f0fc3903e0019839accaffffff8000000003fffff995f000000000000007ff07c00001ff9e00007c
  | 1, 3 => 0xff1cd7ffffffca8000ff1fffe1c1c0000079e600001f0003fc735ffffffffffffffd8007f8003ffc0007fe00781cfff0f1f1fffffc30cfffff06001fe39fccafe7f97e55f9e8003fc7fe0000ffc3f0003f001fff807c03c7e07e1f8679f
  | 1, 4 => 0xfc000e007806000f03c0803fffe000000000781f80000003f0003fc1fe1cf0000fc03c18007ffffc0001ffe540007f8fffff00fffffc00003fff0c7c0001c00ff0c780007e01e0f8e03c7c61e650f3ccf32bc07ff8000000001fffffffff80
  | 1, 5 => 0xfc000e007f86000f03c0803fffe01c00f00c001e0781007fffc038ca0000ffffffffffffe0007f83fc381f81e07986000000ff0000000000000000007ffe01f00f1fffffffffffc003fc0000000ffc000003f00007f807c03c7fffffffffff
  | 1, 6 => 0xfffff0000007fff00000ffc1f81fe01fff0e07e07fe1818c003fc735995ffffffcabffd7ff8071940000001aa000004fff000000000000000000fffff1e1ffcffcf000000000000003fffffffe0000000000000007ffffc0001ffffe000000
  | 1, 7 => 0xfff00ff07f873ffffffff001ffe0000000007ff957ffe003ffc0000000000f3cc0000007ff800003ffffffffe0007fc000ff1cd7ffffffcabfff001ffe000000000001e07810000003ffffe00000f000000030000660e68000199655957e58
  | 1, 8 => 0xcc1cd6657ffffffffffffc0001fe0f00c781f87811e7ffffffffffffff03f0fc33cffff99f194cd40000006a81a5fffcc1cd6657fffffffffcb40000000000007ffffe55e00000330735995fcc800ca83217ff807003fffe00781fff81f
  | 1, 9 => 0xe38f000c786683cf33cca0f60019839accaffff957fff96bffffffffffff0f3ccf3283ffffffffffffffffffffff800e3ff0e0e786683ff3fcfb0fe001e1c1cc08d079e661141fbffffffffffffffc00ffc3f18000000000001fffffff8000
  | 1, 10 => 0xfff0000000003ffffffff006001fe01f000007e07800018000000001fffffffffffffff800000e68003e00654007818fc0ffff07fff3fffc3ffcffe001e1c1cf0c0079e679801fc0fffc03fffff0fc0f03cc31ffff87073fffe1e799fff87f
  | 1, 11 => 0xfffffffffffffffffc000ff8001fe39fccffe6595655f9ebffc03fc1fffff03f0ffffcffff807f83fc39fffffffff9fe38f0e0e7ffe83cf33ffa0ffffffe01f00f187e0781e6183f03ffffffe1cffffffc33ff800787ff00001fe7f80007fc
  | 1, 12 => 0xc000c6657c30c232af0b40019839accafe01906419868003fc735ffffccb2acabffdf00787073c0301e799e0407ffffff0007ff83fffffffffc60000000000007fe007fe000071c3c7c60000f0c330cd7c07e0007f83fc01e07e1f8679f
  | 1, 13 => 0xffe0e000003cf300000f9ffe0000000007fffffffffffffc03fc1febcf03f0fd73cf8007ffffc00000078000001c000fffff80003ffffffffffe001fe39affffe6595655f96bfffffffe0000ffffffffffe0007f8e6bfffe1e611e6507b
  | 1, 14 => 0xfff00ff07ffffc0fc3f0cf3fffffffffffff80000000000f80003801e018f03c0f023cf8007ffffffffe00000000000fffffffffffff32cab2afcb5f8001fe0fffe781f87ff9e7c00003fc1fe00f03f0fc03cf800660e6bfebff9655fd7fdb
  | 1, 15 => 0xe38000007866800003cca0060019839affffe65957fff96c0003c7c60000f0c330003c07ff8000000001ffffffffffce00f0e00786603cf03cc80ffff1e1ffcffcf7f9fe7f9dffff0003fc1fe1cf03f0c833cf000660e6b32be1861184505a
  | 2, 0 => 0xfc000ff07f873c0fc3f0cf39c0001c00f00c00000780000c003fc735995ffff2acabffd7e0007f83fc39fffe1ffe79f00000ff066073c0fc320cf3dffe67c6533500000000000038e3fffffe19affffff32bfff1ffff07fc3f61ff9fe7d87f
  | 2, 1 => 0xe38ffe0e7ffebfff33ffaffe0019e3fbccaffe79de55ff6bfffffffffe1c000000000000007f800003c01f800078060fff0000000003ffffffff34a00001c000000079e600000700e3c003801820f00c03083001fff807c03c7ff87e1fbfe0
  | 2, 2 => 0xfffffffffffffc0fc0000f380019839accafe6595655e0038e3c3ff9e19aff3fcf32bfffe3807f83fc39e1fe7f9ef9f000ccffd00003ffffc000fb80019839accafe0190000186000003801e000003c0f0000f8000000000001fffffffff9f
  | 2, 3 => 0xfc000ff07f87300c8320cc35f8000000ff0e000007e1800ffffc3839e19affffffffc3ff1c00000000001e799e65000000c000c604683cf33cca0fff8001fe0ff0e7fffffe19e7c00000001fe0000000000000000660e6b32bfff801ff8000
  | 2, 4 => 0xff1cd7ffffffffffffffe0019839accaffe5fd7f5ff7c003fffffffff0000000003ffe0007f83c031e07e1f8679fffff0e3ef86683cf77cca0ffffe1e3e30f32f8619866be0380003801e0180f3ccf3283ffe07ffffffc39e07e1f8679f
  | 2, 5 => 0xffffffffffffc3f03c0f30c1ffffffffffffffe000001f807003c7c61e04f0c330c13c07ff800003fffe00000000000fffffe3f8078c3f37c0f30c9c7fffc1ff0fd879e679941fff0003fc1fe1cfffffffffff8000000000001e07e1f8679f
  | 2, 6 => 0x1c70f1f187997c00c0304f0000000380000066595655f8607fffc7fe01e70fc3f03dc307ff807180cc00669aa6a8185000c000c6046830c2308a0b407ffe01f00f187e07800018000003fc00000f03f0fc33cf8007ffffc0001fffe00007fc
  | 2, 7 => 0x38f0e0e006083cf300c20f80019839affaff80007e01e0c00003fc1fe1cf03f0fc33cf8007f807c03c61f81e079860e00c0e0c7846830f23c8a0be000000000000001ff801e070003ff839ffe00f3cc00003e7ffe67febfebe00000000000
  | 2, 8 => 0x70f001801840300c031001c71e1c1cf0cd079e67ffe1ffffc038ca0000334d53540d28007fffff32bf99655957e5a000cc1cd6657c000032af005f81fffffff0e7ffff8001ff3ffccf8ca66a0334003540d0800787003c3001e781e6007f
  | 2, 9 => 0xff0007ffffff003ff0fc7f80003e0ff0e780187e19e0c0ffff83e01e30ffcf03cc3e01fff807c00001f81e07986000000ff078003c0fc3c00f3e001f839afcefe7d957ddf9ec0e3fc03e01820fc0f0308300e0000f803c09e0060182780
  | 2, 10 => 0xe3ff0e0e787ec3cf33cfb0ffffffffffffff801e0781007fffffffffffff00000fffc018007ffffc03c1ffffe0787fcfc000e007f87000f03f0c03e0019839accafe65ffe55f978003ffffe01e3fffff0003fe0007ffffffffe000000007fc
  | 2, 11 => 0xf000c786683c003cc00c7f8001fe0ff0e781907e19e6fffc03fcbfe1cf03f5fc33cffff800003ffffffffffff803fff000000000000003fff001f8e01fe3ff0ef81f9fe1be7c003fffc00000fffff0003fe7fffffffffffe1e79800007c
  | 2, 12 => 0xe38ffe0e7ffebff003ff0fc6001fffff00007ffff8001e73fffcf8fbe7ba0f3ccf3283f8e38000003cca0000019a800e38fffcf7fffffffbbffffffc01ffffff00c7fffff811ffffffc3839ffff0f3ccf3283f8007ffffc0001fe7f80007fc
  | 2, 13 => 0xf1f187983c30cc330f000019839accafe7df77ddf9ffffffc03e01e3ffffffffc30000000e68003e00000000000fff000007ffffc30cfffff07ffe01c6533500006a9aa0017800038000000003c0f0200e7e0007f800038007e000601c
  | 2, 14 => 0xe38ffe0ff86683ff3fcca0fe0019e3fbcfbfe6595655ff68003ffffe0000fffff00003e7fc787073ff3c1e799fe707fffffffff80003ffffffff001c01e1c18f0cd079e479941fc00003fc00000003c000000e000660e6b32bff9655957fda
  | 2, 15 => 0xe3ff3e0ef86e83df37cda0fe00000000000078619866be03ffffc03e67e30fc0f37cc30800660e680001ffffe000658fffffe32fff83ff003ff0fc6001fffffffff800000001968003fc001ffe000000f00001800660e6b32bffffff957ffe
  | 3, 0 => 0xfc000ff07f873c0fc3f00f3fffe67c65335001862188009780003f01fe1cf03e0fc33cffff8000000001fffffffff9ffff00000000003f03c0f3000001fffffff007fffffe01ffc00003fc00000f03f0fc03ce7e0667febfebff97f5fd7fdf
  | 3, 1 => 0xe00ffe007ffe3fff03ff8ffe000000000000000000001ffff0003fc1fe1c003c000000e7e0000e03fc39e07e1f8679b000fffff80003ffffc000fc1c71e1c1cf0cd079fff99e1fc00000001ffe000000ffc0018007f806803c61f814079860
  | 3, 2 => 0xff07f803c0fc0000f38001fe01f00f007e0781e01800fffc03e01e30fc0003c0307ff800003fffe00001ff8003fff000007f803fffffffff060019839accafe65957fff96ffffc3839e19f0f3ccf33c3ff1c787073c3340078000001c
  | 3, 3 => 0xfff000007f87000003fff00638e1e3e30f32f86198001e00003ffffe0000fffffffc3fe7ff99f1940000669aa6a81a4fffff00f807fc3f03c0ff0c000001fe0ff00780007e01e0c0fc0000001e30000003cc0071c7fffffc3341e799e6507f
  | 3, 4 => 0xff0007ff83ff0cfff5fc7f8000000ff00781f87e19e0ffe3c3ff9ff9e0f3ccf3283f800007f83fc380000000079f000ff00000003ffffc000fc00019839accaf80000000000071c3c7c61e65f0c000cc3c0000078f8c308be1866112f80
  | 3, 5 => 0xffffffffe657c000000000000001e3820f32f8611066be0071c007c60005f0c330cd7c0700007f83c03000781e0401f0000000000003ffffc000ff8001fffff0000780000001e03fffffffffffff0000fc03c1fe0007f83fc39e07e1f86783
  | 3, 6 => 0xfffff80003ffffc0f3ff9f8001fe0ff0e787f9fe7be7fffffc735ffffffffffffffd8007ffffc0001ffffe007ffcfc000ff07f873c0ffff0ff3fc71ffc1cf0fd07fe679f41ffffc03fc1fe1ff03f0fc3fcf800600063c23418611e4505b
  | 3, 7 => 0xfffff80003ffffc335ff9c0001c00f00c001e0000007380003fc1e018f03f00003ce7ffe60e6bffff99655fffe5be0000ff07e073c0fc3e0cf3fc0001fe0ff0c781f87e11e7c00330735995ffffffffff2d01fff807fffc7ff81fff9fe3
  | 3, 8 => 0xfff00e328000000ffc00f039ffffffff00007ffff8001ff3ffffffffffff000000000300007fff83ffc1fffe1ff87ff000fffff800033efb8000cf9f8001fe0fffff81f87e19e7c003c38380000fffff00003e0007f807c03c600000000060
  | 3, 9 => 0x38ff00e007883f0300f20c0001fffffffff800000001f8c0fffc03e01e30fc0ffffc318007fffffffc1ff801ff87e3000ff0007ff83c0000000f01ffffffe0fffe000000000003ffc038ca00000000000000001fff807c03c61fffe07f87c
  | 3, 10 => 0x3fff00f8078c3c0300c20c0380183e20f22f8419064be03ffc03fc0001c003ff003c0e7e07ffffc0001ffffff867fc03fff00f8078c00000000000001fffffffff800000001e7f8e3c3839e19a0f308f3283d8e3800f8c000a00066002800
  | 3, 11 => 0xfff000007fffc00003f0c006001fe39afffff81907e19e6fffc03fc1fe1cf03f0ffffcfffff87073c3341e7ffe6787fe38ffe0ff87ec3cf33cca0fe07ffffff00f1fffff81e7ff0003c003000000f30800003c7ff800000003e00000007800
  | 3, 12 => 0xfffffffffffffffcabfffff60019839a0000665950001963ffccf8ca66a0300d03400c2ffff87073cf741e799eed07f000001c066073c0c8320cf35ffffe3ffffffffe1ffffff8c003fc73599ffcff2acbff3d0000070000001e078000079c
  | 3, 13 => 0xff0007ff83ff003ffffc7ffe0000000007fffffffe073ffc000000000ffffffffc3fffffff073fff41e799e6507fe38f0e0e786683ff3fcfb0fffffe1ffcffcf7ffffffffffc00330735995ffff2afffffd800000f800001e0060000780
  | 3, 14 => 0xfc000ff07f87300f83e0cc3e001e1c1c0000001e0000007000003801fe00f03c0fc03cf8007f8e6b32bfff8000007e0fc0ccffd7fd7c0000000000000001c00c00c001e06010078003fc001ffe0fffffffffff8000000000001ff801ff87e3
  | 3, 15 => 0xf0e0e000003c0000000c1f800000000007fffffe1800000330735ffffccb2acabf2dfe07ffffffebfffffffd7ffffff33e32802800d3540500480019839accaffe79de77ff6bfffff83fffff0ffcffffc3f81f80007c00060001e001800
  | 4, 0 => 0xfffff80003fff30000ff9fffffc1cfffd000000000000003fffffffe0fffff0003fe0007f8003ffc1ff81fff9fe3fff33e3299a80cd354d50001ffe67c6533500006a8000697ffc0000066a00000035400081f80000000001f81e079800
  | 4, 1 => 0xfff000000000000003fff000001ffc1c00007ffff8001ff3ffffffffffff0f000f30031fff807f83fc39e07fff87f9f00000ff000003c0000000f01ffe0000000007fffffffff8fffc000000000ffffffffc307e0007f83fc39e07e1e0479f
  | 4, 2 => 0xfff00fff8007c00f3000a0380001e3e30f32f8619866be00003c383800000f3ccf3283ffffffffffffc000000000000fff30e0218200cd354d5004bc7001c000000079e67994073ffc03ffe001f003ff00000e71c787073fffe1e799e6507f
  | 4, 3 => 0x3cf33cca0fff81ffffffffe7fffffff9ffc00330735995fccb2acabffffe0007f83fc39e07e1ffff9f000ff0007ff803c0000000c1ffe01fff0000001ff801e0700000000000000fc0f03cc30000660e68000000000000000
  | 4, 4 => 0xfff8007c00000000039f81fffe0fffe7fe007fe1f8ff0003801fe18f03f0fc33cffff800003fffe007fffff81f1ffff00f87f9c3f03c3f70c00019839accaffe5fd655f9680003c7c61e65000000003c071c787073c335fffffffffff
  | 4, 5 => 0xcc1cd6657c320280a3081f8001fe0ff0e780000001e038e3c3839ff9aff3ccff2bfffff800003fffe1f81ffff863000000000000000000000000000000000000781f8000000000000000000000000fffc01800660e6b32bf9fe5f97fe7a
  | 4, 6 => 0xfff000007fffc00003cca0063801e3e00f32786180669e03ffc000000000fffffffffc07e07fffebffffffff5fffffffffffffff86680000000000000181c18c08d061e46114178003ffffe0000fcbfa0003ee7007ff003fff000781e0401f
  | 4, 7 => 0xff800ff07fe7bc0fc3fcef3fc7fe1c1ff0cd879e7f9961fc003ffffe0000ccb2a00032c000787073c3341e799e6507ffff0fff387997c33dc335f09f8001fe0ff0e781f87e1807c003fc001ffe0fffffffc3f1800000e03fc39e0001f80783
  | 4, 8 => 0x1c7001f007813c30cc335f00001e0018f0cd7ff957ffe1eff0003fc1fe1cf03c0fc23cff00007f800001e07e1e0479c000ff00ffff8fff003ff0fc6001e0018c08d0798461141e8000000000000ffffffffffe0007f807c02861f81e051860
  | 4, 9 => 0xffff0e0e786683cf33fff0ffffe01fff000f801f80018070000000000000ffffffffc00000000003fffe00000000003fff33e3299a80cd354000349f8001fe0cc0e781f87e19e78003fffffe180ffffff303ff800678e6b3efff9e559dffda
  | 4, 10 => 0x3fff1cfe67ff3fcbf2ffcf5c71f9f9efcefe7df77ddf9fffe3ffff9fffeffffcfffbffffff870700001ffffffff87cfc0001c066073c0fc3f0cc35fff9839accaf800000000003f0330735995ffcbfafebf2d7e3807f83fcfbe07e1f9ef9f
  | 4, 11 => 0xe38ff0007ff83fff33ffafc600067c653350000000000694000000000000334d53540d2f1c7ffffffff5fffffffd7ffff8f0ffe7fe7bc0fc3f0cf3fffff9f9efceffffffffff9fc00333ff5995ffcbfacabfef7fffffffffffe1e799e65000
  | 4, 12 => 0xfc0f0ffe7f873fcff3f0cffffffe1c1cf0cd7fffffffe0038e3ff839e19afffccf32bffffffffffffffffffff957ffefffffffffffff3efbbeefcffc71e1c1cf0cd7fffff9941ffffffc0000000ffffffffff07e0007003c031e07e1f8601f
  | 4, 13 => 0xe38ffffff866bffffc000ff9f81fffe0ff0e7fff87e19ffffffffffffffffcbfafebfeffffffffffffffffffe000000fffffe0e7ffebfffffffffffffffffe0fffe7fffffffffffffc03ffe001f000000000000007ffffc0000000000007fc
  | 4, 14 => 0xff8f0e0e7866bfcff3fce0ffffffffffccaffffffffffffbffc000000000003ff003c007ffffffffffffff801ff8000ffffffffffffffffffffff3fffffffffffffffffffffff8c0fccc00a00a0034050140107fc7e7ffbffbfff7fdff7fff
  | 4, 15 => 0xfc0f0ff07fe73fcfc3fccffffff99ffaffafffffffffff7c71c3c7c61e65000000000000e38000000001e186619a800fff00e0078063ffffffff03fffffe000fff07fffffffe003fe3fffffff9efffffff3bfffffffffffc335fffffffffff
  | 5, 0 => 0xffffffffffffffff33ffaffffffffffffff07ffffffffffc003fffc00000ffff00003fe7fff80003c301ffffffff863fffffffffffffffffffffcb5ffffffffffffffffff995fffffffffffffffff3fcff3bff800667fe80001f97f40007dc
  | 5, 1 => 0xe38ffffffe77ffffffeefffffff9839accafe6595655f96bffffffffffffffffffc33fffe07f8003ffc1fffe1ffe7e3fc0ffff07fff3c0fc3f0cf3fc71fffff00007fffff995ff3f0333ff5ff5fccb2acabf2d0007ff073ffc1fff99ff87ff
  | 5, 2 => 0xe38f0e0e7866bfff33ffa0ffc7001c1c000d001e60014070003c3839e19a0000000003fffc007f83fc39fe7f9fe779fffffffffffffffffc3ffcffffffffffffffff81f87e18003ffffffffffffffffffffffe0007f8003ffc0000000007e3
  | 5, 3 => 0x7ffffffffffffffffffff87fffffffffffffffffffff0ffe0001e0000f30786000661e03fffffffffe1cfffffffffff8007ff0700001fff980007fc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x492ff4907ff83ff503ff0fdf249fffff55047ffffa801fff8e3c3939e19a5f3ccf3297fb6dffbeebffff55c555ffd10924fffffaa823ffffd400ffedb7fefbafffffffb57ffffffa0157b51fe18f53c0fc23fffffd5495eabef55d7f5ff800
  | 0, 1 => 0xffffffffffffeabafebffa21fff55257aafbffffffffe00240157fd0aa08f53f05003ffb0c783263c334be691e652ffffffffffffffeabafebffa21fff55257aafbffffffffe00000155f50aa08f53605003fffffffffffffff55d7f5ffd10
  | 0, 2 => 0xe0050e447806154f03c085fff80abfe8ff0e7a9f87e19fffaebffb79fffafffccffebfffffffffffffff55d7f5ffd10249cc3cd6657e228aa2af8212495525700007ffffa80000200143910a008553c050017f924e61e6b32bf99655957e5a
  | 0, 3 => 0x492ff4907ff83ff503ff0fdfffffffffffffd575fd7ff442db7bafbf995feefbfcabf2d7e0004902a829ea7e1f86000ffffffffffffeabafebffa21041e1c9c50042f9e62800bfe493ffffeaa08aaebf0002882402aa483fc01ea281f807ef
  | 0, 4 => 0x820f0e4e280217cf314005ffb6c67865335019a6a9aa06945fea84ae01e70ac3f03dc002aaf8290fc30abe2e7e62aef492ff4907ff83ff503ff0fdffffffffffffffffffffffffd24955241ffe0f5140ffc3f7f0c287223c334aa781e652ff
  | 0, 5 => 0xb6deebefe657ffffff6afcb5f80abfe8ff0e501585619441b6c0000155f700000affc0036dfd3a6bebffffed5fffaff6db00000557dc00002bff000db7fefbafffffffb57fffffe493ffffeaa08fffff5003ffb602abea3fc39ea6c1f867ff
  | 0, 6 => 0x1ffaf1bb87f9eab0fc3f7a004939879accafe6595655f96892720d35915fccb2acabd2d4927ffffd5411ffffea007ffe38f0e4e7866828a328ca021c71e1c9cf0cd2f9e67994bffffeaa4af55f7ffffffffc002497fa483ffc1ffa81ff87ef
  | 0, 7 => 0x249ff7dd6ed7eab8aa2afa2038e1e3630f32d0619866b401b6ffdf75fffffff6affffffa497fa483ffc1ffa81ff87efe38f0e4e786697cf33cca5ff6dbfffffddaffffffed5fffd24aa891155e8ffd40ffc0082497fa483ffc1ffa81ff87ef
  | 0, 8 => 0x556d42a82000000000fffc71e1c9cf0cd2f9e67994bfff0157fd1fe1cf53f0fc33ffc927ffffd541155d7e000510b6d00b6f8007c00afc00f0216da016df000f8015f801e041b6ffdf75fffffff6afffffff1c787273c334be799e652ff
  | 0, 9 => 0xffffffffffffffffffffffffb6dffb77fff07ffffffe1fbfffffffffffffffffffffffffffffeddfffeffffffffffeffffaa92bd57dfffffffff000925fe920fff07fea07fe1fbc92730f35995fccb2acabf2d7e02affa3fc39ea7e1f867ff
  | 0, 10 => 0x249443c46657f10c832afcb4001fefba55047ffb52801ffe493ffffeaa08fffff5003ff81fd5005c03c61581e079800924fffffaa822abafc000a200000000000002a8a02800bbffffebdbff5ffffffffffd7fa497fa483ffc1ffa81ff87ef
  | 0, 11 => 0x492ff4907ff82ab002bf0a01c71e1c9cf0cd2f9e67994bfdb6fc1931f5ff5f348fffd7ffe02affa3fc39ea7e1f867ffffffaf6ffd7feabafebff0204939879accafc4515455f041b6c0000155f755140fffd77c927d7b7d4011ffffea002ff
  | 0, 12 => 0x6dbaa109557dfffdabfff001fc9fffffff0e5575fd619441b6d55f51fffff5360fffffffe0004902a829ea7e1f86000fc055ff47f873d4fc3f0ca21d00abda8ff0c7a9e07e11fffffeaa4af55f7ffffffffc0071c787273c334be799e652ff
  | 0, 13 => 0xff4902a803ff501400fdedff54017aafb85607d7fe002db7bafbf995faaebf8abe08256aaa4dffc07ea29ff81fef6c9dd7dd7fd7ea28aabafa21ffffffffffffd575fd7ff443ffeaa4af55f7eefbfeffc004927ffffd5411ffffea007ff
  | 0, 14 => 0xfc055ff47f873d4fc3f0cffe821e0800f0c02f8a07980bbfaebffb79fffaaae8cafea88300283223c030aa681e042ff924fffffaa823ffffd400ffffa5fffe8fffe5575857f944249002dbe0008002bf0000086402af6a3fc11ea781f807ff
  | 0, 15 => 0x6dbff4907ffdfff503ffffdf248abfed55047a9faa801fffffeaa4af55f7ffffffffc0071c787273c334be799e652ff80055ed42a823d4f01400ffedb7fefbafffffffb57fffffd2dbfd26fffe0ffd4fffc3f7c71f8727168dabe798b9aaff
  | 1, 0 => 0x91b55ff42afafd4fc14f3fff2495525700007ffffa80000000155b50aa08551405003ffedb7fffffffd1fffffff87ff000554902a803d4501400fde921ea920ffc07f8a07f81fbffffbafbfddfffffffffff2d4927ffffd5411ffffea007ff
  | 1, 1 => 0xfc055ff47f873d4fc3f0cffedb7fefbafffffffb57fffffe493ffffeaa08fffff5003ffa497fa483ffc1ffa81ff87ef6dbff7dd7ffffffdabfffffffffffffffffffffffffffffc92730f35995fccb2acabf2d7ffffeddfffef55d7f5ffd00
  | 1, 2 => 0xe38f0e4e7866828a328ca021248abfff55047a9ffa801fffcf3fffffeb9aaaebfa32a887ffffffffffff55d7f5ffd10e075ae45f81e557f0fc395ff6dbdd7dfccaffffffed5f042db7fffffbb5faaebf8abe884127d727d4010bff9ea002ff
  | 1, 3 => 0x6dbff7dd7ffffffdabffffffffff5edffaffffffffffebfffffffffffffffffffffffffa497fa483ffc1558015f85007df0f1b1d7fde830cebffa004dbdc79fccafe7797e55f968492bc6ee0a00aac3f00028001fd5005c03c6bfa9ea79aef
  | 1, 4 => 0xfc050f647d073d4fc3f0c5fffff55257aafbffffffffe003f0157fd1fe1cf53f0fc33ffc927ffffd5411ffffea007ff6db00000557dc00002bff001d00abda8ff0c7a9e07e11fff8e2962694b925f3ccf32a807ffffeddfffeffffffffffef
  | 1, 5 => 0xfc055ff47f873d4fc3f0cfffffff5edffaffffffffffebfe4900208a0000551d5500177fe02affa3fc394056158651090055ff42a82280ac0000a2007f5401700f1afea7a9e6bbd24bfd241ffe0ffd40ffc3f78000000000000aa280a002ef
  | 1, 6 => 0x249ff4902a85fff50140ffdedc954017aa0a05607d618002db7fffffbb5ffffffdabfffc9200411400000012a000000fffaa92bd57deabafebff5dfff1ebffcffcf5515e579d4436dbfffffffe8aaebfafc2884927ffffd5411ffffea00510
  | 1, 7 => 0xfffffffffffffffffffffa21fff55257aafbffffffffe003ffeaa4af55f7ffffffffc0036d800002abeeaa281fffaef6dbff7dd7ffffffdabfffa21fff55257aafbffffffffe002493ffffeaa08fffff5003ff924e61e6b32bf99655957e5a
  | 1, 8 => 0x249cc3cd6657f76dab6afdffe00abfe8f50c7a9f87811ffffffffffffffffffffffffffa4908a080cd40000004a81a5fffeebeff77ffffffffffcb56db5525788abfffffed5e00092730f35995fccb2acabf2d76da87223ebfeaa781fffaff
  | 1, 9 => 0xe38f0e4e786697cf33cca5fedb7dc79aeefffffb57fff96bffffffffffffffffffffffffffffffffffffffffffffd10e3ffae4ff87ed7ff3fcfb5ff451e1c9cd08d2f9e66914bfffffffffffffffffffffffffedb55495eabc1fffffff8000
  | 1, 10 => 0xfffaa92bd57dfffffffff00004954017000005607800000000000000000055140500177924801a68003e00454007810fd2ffff47fff3fffc3ffcfff861e1c9cf0c42f9e67980bfc0fea802e01e30ac0f03cc0077df87273ebfebe799fffaff
  | 1, 11 => 0xfffffffffffffffffffffffe4939879accafe6595655f96bf6d57fd1fffff53f0ffffffffffffffffffffffffffffffebaf0e4e7d7e97cf33ffa5fffff55257aafbd575fd7fe003f93ffffffe1cffffffc33ffc907afff15411fe7f8a007ff
  | 1, 12 => 0x249c024c6457d30c232af4b44939879accafe6595655f96892775f75bb5fccb2acabffff10787273c030be799e042fffffffdbbfffdffffffffffde92554000aaf07fea07fe000071c3c6c61e65a0c330cd6807e02affa3fc39ea7e1f867ff
  | 1, 13 => 0x820ffede2a823fff31400ffffff55257aafbffffffffebbff4957fd1febcf53f0fd73ffc927ffffd5411ffffea007ff924fffffaa823ffffd400ffedb7fefbafffff779577ffd6bfffffffffffffffffffffffb6dffbeebffffffed5ffffff
  | 1, 14 => 0xfdb55ff47ffffd4fc3ffffffffffffffffffd575fd7ff44380157b51ea18f53c0f023ff8002ab6a1541000000000510fffffffffffffbbeffbffeb5fa4abfe8fffe7a9f87ff9fff60157fd1fe08f53f0fc03ffb64eebeebfebffb6d5fd7fff
  | 1, 15 => 0x6180000050648000028ca000db79879aeeffe659577ff9684103c6c60a00a0c330002807ffd5495eabefffffffffaefe10f0e44786617cf03cc85ffff1ebffcffcf7f9fe7f9dffff0157fd1fe1cf53f0fc33ff924e61e6b32bf99655957e5a
  | 2, 0 => 0xfc055ff47f873d4fc3f0cfffc00a1c88f00c2a9e07810bfc927fdf75bb5ffff6adabffffe97fffa3fff9fffe1ffe7ffb4055ff46e873d4fc360cfffb6c6786533501124a92a0403cf3fffffeb9affffff32bfff1ffd727fc3f6bff9fe7daff
  | 2, 1 => 0xebaffede7ffebfff33ffaffe69b9e7fbcdaff679de55fd6bffffffffffffaaebfaffe8800955000003c015800078000fffaa92bd57dfffffffff14b041e1c9c50042f9e62800bfc0e28002801820a00c03080001fd5005c03c61581e079800
  | 2, 2 => 0xfffffffffffffffffffffffe4939879accafe6595655f043ce3d7ff9eb9aff3fcf32bfffe3afffaffcfbebfe7f9efff924fffffaa823ffffd400ffe4939879accafe6595655f96b00143911e008553c0f0017f8000000000000aa280a002ef
  | 2, 3 => 0xfc055ff47f87390ec3b0ceb4d8000000aa0a000005618003fffebdbff5ffffffffffd7ff1c5040528324be799e65000208c024c6046974d2348a5fffc9fffffff0e7fffffe19ffd20155241fe00a0000ac028036df71e6bbbffffed5fffc10
  | 2, 4 => 0x6dbff7dd7ffffffdabfffffe4939879accafeedb56d5fbfc00155b50aa08000000003fffe02affa3fc39ea7e1f867fff3cf0e6ef86697cf77cca5fffff5f377affbd575fd7ff40380143911e018553c0f0217fff27ffffffc39ffffff867ff
  | 2, 5 => 0xffffffffffffeabafebffa21fffffffffffffffffffffffc7103c6c61e04a0c330c128036d800002abee000015ff80093faa82b8078c2b27c0f3001c7ff5c9ff0fdaffe7f9f6bfff0157fd1fe1cf53f0fc33ff8000000000000aa280a002ef
  | 2, 6 => 0x1c70f1b187996830cc335a004939879accafe6595655f9685fea84ae01e70ac3f03dc006db19e194cd40669aa6a81a5249c834d6457f32cab2af4b407f5401700f18560781e600240157fd0aa08f53f05003ffc927ffffd5411ffffea007ff
  | 2, 7 => 0x838f0e4e286297cf314c25fed93bafbaffaffedb57f5fffff0157fd1fe1cf53f0fc33ff800000000000000000000000e08d0e4c7846974f23c8a5fe0000000000000000000000032cbffb79ffe8fffccffc3fffffffffffffff55d7f5ffd10
  | 2, 8 => 0x70a001801840300c031001c71e1c9cf0cd2f9e67994bfe4900208a0000110d5100052db6ffffff76bfddf7f957f5a249cc3cd6657e228aa2af821fc9fffffff0e7fffffe19fff6d8cf0ca66a0334d53540d2e08787223c310be781e602ff
  | 2, 9 => 0x492ff4907ff83ff503ff0fdef800a360af0a5001856194020ffeb93ea1eb5ffcf53cd7f81fd5005c03c61581e079800d0055ff47a823d4fc3c00ffecb3f8f9afcefefdb57ddfbfc0f2a802e01820ac0f0308000e0028d803c0940060182500
  | 2, 10 => 0xe3bf0e4e787ed7cf33cfb5ffffffffffffffffffffffffffffffffffffffaaebfaffe8849b7ffffd57d1ffffea787ffec050e447d07154f03f0c5fe4939879accafe6595655f96a493ffffeaa08fffff5003ff8002ab6a15410000000007ff
  | 2, 11 => 0x618f064c786697cd23cca5fff80abfe8ff0e7a9f87e19ffff9157fdbfe1cf53f5fc33fffffd5495eabefffffffff8006db00000557dc00002bff001f8aabfebff0efa9f9fe1bffe493ffffeaa08fffff5003ffffffffffffffffffffffffff
  | 2, 12 => 0xebaffede7ffebfff33ffafff249fffff55047ffffa801fffefbcf9fbe7ba7f7ddf769ff86180000028ca0000019a800efbfffdf7fffffffbbffffffe49ffffff50c7fffff811fffbefc3939f5ff5f3ccfffd7fc927ffffd5411ffffea007ff
  | 2, 13 => 0x1860f1b187982830cc330a004939879accafeedb56d5fbffffeaa4af55f7ffffffffc00124801a68003e004540078106db00000557dc00002bff001b6c0104522500004a92a000380143911e018553c0f0217fda0005b20003800560006010
  | 2, 14 => 0xe3cfae4ff86697ff3fcca5fe4939a7bacdafe6595655fd6a493ffffeaa08fffff5003fff7c787273eb3cbe799fe72fffffffffffffffffffffffa21c31e1c98f0cd2f9e47994bfe40157fd0aa08f53f05003ff924eebeeb76bffb6d5b57fff
  | 2, 15 => 0xe3ef2e4ef86e97df37cda5fe0000000000000000000000012fea802e45e30ac0f27cc00492775f7d1011ffffea0065adb6ffcb2fff83ff757ff0fde000aada85504000000001d6924bfd241ffe0ffd40ffc3f7924e61e6b32bfbb6d5b57eff
  | 3, 0 => 0xfc055ff47f873d4fc3f0cfffb6c67865335019a6a9aa0697b0157f51fe1cf53e0fc33fffffd5495eabefffffffffaeffffaa92bd57deabafebff001b49fffffff047fffffe01fff60157fd1fe08f53f0fc03fffe4eeffebfebffb7f5fd7fff
  | 3, 1 => 0xe92ffed47ffe3fff03ff8ffe000000000000000000000bbff0157fd1fe1cf53f0fc33fffe02affa3fc39ea7e1f867ff924fffffaa823ffffd400fffc71e1c9cf0cd2f9e67994bfd2480000155e000000afc00000dd5004803c615814079800
  | 3, 2 => 0xd8055ff47f823d4fc3f00ffe06d5401700f00560781e00000fea802e01e30ac0f03cc0036d800002abee000015ff800fffffdbbfffdffffffffffde4939879accafe6595655f96b9e7c3939e19f5f3ccf33d7ff1c787273c334be799e652ff
  | 3, 3 => 0x6db00000557dc00002bff00038e1e3630f32d0619866b4036dbfffffffe8fffffffc3ffedb19e194cd40669aa6a81a527faa00b807dc2b03c0ff001b00abfe8ff047a9f87e01ffc06c0000001e30000003cc0079e7fffffd735fffffe657ff
  | 3, 4 => 0x492ff4907ff83ff503ff0fdff80abb60ff0a7a9f87e19fbffe3d7ff9ff9eff3fcff3bff8002ab6a15410000000007ff924ffdbbaa803ffffd400fdedb7dc79aeeffd571557ff04071c3c6c61e65a0c330cd6800a2878d8c348b41866112d00
  | 3, 5 => 0xffffffffffffeabafebffa201861e3220f32d0611066b400514004860005000330014007802affa3d431ea7e1e047ff0000000000001545014005df249fffff55047ffffa801fffffffffffffffffffffffffffe02affa3fc39ea7e1f867ff
  | 3, 6 => 0x924fffffaa823ffffd400ffff80abfe8ff0e7a9f87e19ffffffffffffffffffffffffffc927ffffd5411ffffea007fffc055ff47f873d4fc3f0cfffc75f5c9cf0fd2ffe679f4bfff2557fd1fe1ff53f0fc3fffb04683263c234ba691e452ff
  | 3, 7 => 0x924fffffaa823ffffd400fffc00a1c88f00c2a9e07810bffc0157fd1ea18f53f0f023ffb6de61e6bbbff99655dffe5af4055ff47e873d4fc3e0cffff00abfe8ff0c7a9f87e11ffc92730f35995fddb6adabf2d25fffa4dfffc7ffa9fff9fef
  | 3, 8 => 0x924008228000000254000001ffffffffffffffffffffffffffffffffffffaaebfaffe886c97fffa3ffd1fffe1ff87ff924fffffaa823ffffd400ffff80abfe8ff0e7a9f87e19ffe493ebdbea008fffff50017f800000000000000000000000
  | 3, 9 => 0x3aaa00a007882b0300f2000000aada85504000000001ffc0fea802e01e30ac0f03cc006db7fffffffd1fffffff87ff492ff4907ff83ff503ff0fdfffffffffffffd575fd7ff4424900208a00000009500000001fd5005c03c61581e079800
  | 3, 10 => 0x3faa00b8078c2b03c0f30003821a3620f22d0419064b402db402dbe001f002bf003c087f27ffffffc39ffffff867ff03faa00b8078c2b03c0f3000000aada85504000000001fff8e3c3939e19a5f3ccf3297f8a280090c000a00066002800
  | 3, 11 => 0x6db00000557dc00002bff000db7fefbafffffffb57fffffff6d57fd1fffff53f0fffffffbef87b7fc33ebe7ffe67affe38f0e4e786697cf33cca5ff27ffffff55f5fffffa9e7ffc003c1930a0085f34850017f924800000002e00000007800
  | 3, 12 => 0xfffffffffffffffffffffffe4939879accafe6595655f96b6d8cf0ca66a0334d53540d2f5d787273cb74be799eed2ff240557d46e873d4d8360cffefff5e377affbd561fd7ff40096fb8f3599ffcef2acbff2d4002af6a15411ea780a007ff
  | 3, 13 => 0x492ff4907ff83ff503ff0fdffff55257aafbffffffffe003ffeaa4af55f7ffffffffd77ffffffffffffffffffffffffe38f0e4e786697cf33cca5fffffffffffffffffffffffffc92730f35995fddb6adabf7f880028d80140140060000500
  | 3, 14 => 0xfc055ff47f873d4fc3f0cfff041e1c9c50042f9e62800bff20157b51fe08f53c0fc03ff924ffbeeb76bfffed5b57ffffc9ddffd7fd7ea2aeabafa21400a1c88d00c2a9e06810bfd24bfd241ffe0ffd40ffc3f78000000000000aa280a002ef
  | 3, 15 => 0x820f0e4e280217cf314005fffc955257aa0a7fffffe1800092730f35995fccb2acabf2d7f6fffffffebfffffffd7fff9362282280280092540500004939879accafe6595655f96bbffeb93ff5ff5ffcffffd7f81680005c00060001e001800
  | 4, 0 => 0x924fffffaa823ffffd400fffffffffffffffd575fd7ff4436dbfffffffe8fffffffc3ffa497fa483ffc1ffa81ff87efdb633c3299a80cd354d502012482386511000004a80006952480000044a00000025400001fd5005c03c61581e079800
  | 4, 1 => 0xfffaa92bd57deabafebff001249fffff55047ffffa801ffffffffffffffffffffffffffff6aafffffc3fea7fff87fff90055ff42a823d4fc1400ffffff55257aafbffffffffebbfffeaa4af55f7ffffffffc007e02affa3fc39ea7e1f867ff
  | 4, 2 => 0xb6d00b6f8007c00afc00f0200000a1200500000000001402083c3938a0085f3cc50017ffffffffffffff55d7f5ffd10db632c2299280cd354d5014bc71e1c9cf0cd2f9e67994bfedb402dbe001f002bf003c0871c787273c334be799e652ff
  | 4, 3 => 0x1545014005dffedffffffffe7fffffff9ffc92730f35995fccb2acabf7ffe02affa3fc39ea7e1f867ff492ff4907ff83ff503ff0fdf6da016df000f8015f801e04000000000000000000000000124e61e6b32bf11455157c10
  | 4, 4 => 0x2440002000000000021fa5fffe8fffe7fff87ff9ffff0157fd1fe1cf53f0fc33ffb6d800002abee000015ff8000ffaa00b8579c2b03c3f7001693997daccaffedfd6d5f968000142400a000000000028071c787273c334be799e652ff
  | 4, 5 => 0x249cc3cd6657e228aa2af821f80abfe8ff0e7a9f87e19fffae3d7b79ff9aff3ccff2bffb6d800002abee000015ff800924aa92b80002abafc0000012000124000007a9f8280000000000000000000000000000124e61e6b32bf99655957e5a
  | 4, 6 => 0x6db00000557dc00002bff0003841e3600f32506180669403ffeaa4af55f7ffffffffc007edffffebffffffff5ffffffffffffffffffeabafebffa21411a1c98d08d2e9e46914bfe493ffffeaa08fffff5003fff497ff6a3fff1fff81ffc7ff
  | 4, 7 => 0xfd855ff47fe7bd4fc3fcefffc7be1c9ff0cdaf9e7f996bfe493ffffeaa08eefbf4003ad71c787273c334be799e652ff9e70f9b387996832dc335a01f80abfe8ff0e7a9f87e19fff6dbff6efffe0fffffffc3f7b602abea3fc39ea6c1f867ff
  | 4, 8 => 0x1c70f1b187996830cc335a00db7f4e9afafffffb57ffebfff0157fd1fe1cf53f0fc33fff802affa3d431ea7e1e047ff492ff4907ff83ff503ff0fde411e0c98d08d2f9a46914bfc00000000000055140500177816d5005c02861581e051800
  | 4, 9 => 0xefbf0e4e7d7fd7cf33fff5ff6da016df000f8015f801e04000000000000055140500000000000000000000000000000db633c3299a80cd354d5034bf80abfe8ff0e7a9f87e19fff4d3fffffeb88ffffff303ff965e79eeb3effd9e559dff5a
  | 4, 10 => 0x27fee3cfe67ff3bcbf2ffcb5cf3f9f9efcefefdf77ddfbfffebffff9fffeffffcfffbffffffd7b7febffffffffffafffc044be477073d4fc3f0ccb5fffdd7dfeeffd575fd7ff043f2732fb5dd5ffdbfafebf2d7e1aaffa3fcfbea7e1f9efff
  | 4, 11 => 0xebaffc9a7ffcbfff33ffafde00022820110000000000069400000000000011040100052fdf7ffffffff5fffffffd7ffff8f5ffe7fe7bfcff3fcefffffffdfdffefffffffffffbfed2777ff5bb5ffdbfadabffffffffffffffffffffffffd10
  | 4, 12 => 0xfe0f5ffe7f873fcff3f0cfffffff5edffaffffffffffe0438e3ffb79eb9afffccf32bffffffffffffffffffffffffffffffffffffffffffffffffffe79f5edff0cd7fffff994bfffffff6effff7ffffffffff7fe0287b23e839ea7e1f862ff
  | 4, 13 => 0xf3cffffffae6bfffffccaffff81fffe8ff0e7fff87e19fffffffffffffffffffffffffffffffffffffffffffffffd10fffffffffffffffffffffffffffffffffffffffffffffffedb402dbe001f002bf003c080002ab6a15410000000007ff
  | 4, 14 => 0xff8f0f6e7d67bfcff3fce5fffffffffffffffffffffffffedb4024ae0017002bf003c007ffffffffffffffffffffd10fffffffffffffffffffffffffffffffffffffffffffffffc0d88800a00a0024050140007fcfefffbffbfff7fdff7fff
  | 4, 15 => 0xfd0f5ff47fe73fcfc3fccffffffffffffffffffffffffffc71c3c6c61e65a0c330cd6800e385090c28cb4186619a800ffffaf6ffd7ffffffffff5fffffffb77fffbfffffffff403ff3fffffff9efffffff3bffffffffffffffffffffffffff
  | 5, 0 => 0xfffffffffffffffffffffffffffffffffffffffffffffffe403fffd0aa08ffff05003ffffffd695febefffffffffaeffffffffffffffffffffffeb5fffffffffffffffffffffffffffffffffffffffffffffffc806effe95411fb7f4a007ff
  | 5, 1 => 0xf7dffffffef7ffffffeefffffffdd7dfeefff77dff7ff96bffffffffffffffffffffffffe97fed83ffe9fffe1ffe7effd2ffff47fff3fffc3ffcfffe79ffffff5cd7fffff995ffff2777ff5ff5fecbbaeebfad6597ff6f3ffd1fff99ff87ff
  | 5, 2 => 0xebafae4e7d7ebfff33ffa5ff4500149c000d00146001404000141910a0080000000017fffc7afff3ff3dfe7f9fe77fffffffffffffffffffffffffffffffffffffffffffffff443fffffffffffffffffffffff8002aa4815400000000007ef
  | 5, 3 => 0x7ffffffffffffffffffffffffffffffffffffffffffffffe1041e1200f30506000661403fffffffffffffffffffffffc107ff6f15411fff98a007ff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 95 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 95 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 669 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 669 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 669 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 669 then wireAt i else 0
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
  | 6 => 22
  | 7 => 634
  | 8 => 450
  | 9 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xd86532d2d7eba78ecf8b0a69ca39f20dc34bd081b69f95fbaffd6bc2ad98cad8abd071eba847b27c8f9801147d393eac6d5d0b393ef0020b2234c4181deb2bdb1da9044617ac44a611fe1306105f784c05825b0003da3af1
  | 7, 0 => 0x1e99ebb21e4bb9171dd37b561cadccc41c9b82401c71e4881c0f84c21bcad3701bb5f83619f698881935201217c643f817bf34b41749637516fee69616fa6d0e16d9da4615e7beba1581e15915323cde146ac20b13f7d325124f981e12344f2212210860115dfbf90fd0eae90f3ad1d20f3385cf0ef32bf10e4a5e270cff68d80cd062b30c3bfefa0c3670f10bc14fd20b802fe30b4468b70b20270b0ac65b250a6e173a0a4627ff09380fd4085d631f08574190079798d6073f88a00703f3cf06e1b524062261d505adbcb60508f76c04efe59204bc7839048b09aa03ccfee4035deb4a02f837d302dd72760285c8da01c0a2e70145ee0800ddacaa00b040de
  | 7, 1 => 0x348bc674347febe2343e2e1c341521d8338d7ef4330fd5ca32a75c79327d376f32607e9c31e7888831d1dc0f30f8a76830be633530166e862f497c342f2ce4cc2e51cea52e17c79a2deeffb72dc2dfc42d8fa4172d7813492d3c4e342cd3970b2ba14e5f2b6264c42b2a4f652aff62512aafe87f2a9d14172a97ccdf29d8b8d128f77bf62899f5ac28681886283e128927b71d742780561126cf67d326bde4b6261f058325fbf88525b8ea7e254d36b0253a3e0424e08d72247d0fd324510b1c23fd98f423d66c0123a126b0237cdf7522e324e6224692d0220049b521fc0c0b21df9ded21c76e4920e552502086e9f0200418631ff036351f714bb31ec5cdd5
  | 7, 2 => 0x52b0a2c652b0354c5258715f524925a45169e9d251231ff251017081508cb8124f794c924f3dc68f4f29e0d14e0cadc64deb8f024ddd2f934d5727714cc975b84c76b6584bdef1464bb054c54b55cbb84b49022a4b032b994ae9bb874ad4bf8d498803884982a83a495d7fa148eba98648d1af4745553f8844a53e4844703ff1441373a543c3903843c02be142281bed41dca50e41ba6c90407c88214062af313fd297383ea6761b3e87bd2c3e06d4c33da1925e3d7fd1de3d79f0be3c01a6cb3bf942313b56b80b3b30234f3ac8ab9f3a7ddcbe399a680e398723eb3976a0a937e6fc0436ff408436d0c11e36b1bf2b361da6be352a871634fe19b334fd8f94
  | 7, 3 => 0x6a40c5b76a31dc9469cebe9e6889e0736770f1946769073666dbb40166cbbb60655ad61764e7d4c5643c4cfc640b0b2163e67dd563e0daa363d7187c62ccf2c4629bae8561109d0b6107235260ceb19860ad96c660674cdf5fd6aac35fc444005fbe7b1f5f93d1ef5ef28c9d5e5e75555dd4e3c05d8b50955d81b6995d414e7f5d2738d75d2251fb5ca815a85c4423e25c3a53085c35b7855c19f3645bf685265be9bf4c5b5bdba75ab49b4a5aa9b1995a659f5159e968a859775ad458ff5b2158952d38585f81d557aac49c577cac4655cf12405565e3aa555b6abc54efd2e654b6764c5476faa3542b245f54096d6653f4d42853e2c5295347aaef52bef0ce
  | 7, 4 => 0x858bc6a5857d0f5785325e8684677fe9842ce84783d55b4e83b5fb2483b3d10982c7909582bdd06b82af60f181a40185816145a28031dae5800163fe7f7740317f34ac6f7f1ebabe7f16c98d7f0181c57e264b047d8aee9c7d7f39fa7cf9946c7c35fc257b87862a7b6057077af6e92c7aa4048c7a7d51517a74076c79fe75a079f6d08479a807f8796f7775796ca7a078273e627752afe9764ed88175b65fd3758df98c7522dad3746f14e6744b2fc672d6cc9f72b66a1272562a0c721be5d971bb686171b92228709007b370833a4e6f61bd9c6ed9ebf36def1a866ddd217a6dc9ac696d9e99316d9071996d25bd346cf2dada6c8448876bfb4b7e6af39715
  | 7, 5 => 0xa11191f4a0d8e4b1a0517a1a9f9ed0dc9f473ef19f22ad409f17ee399ef67b8e9ee8402f9dbfc3e49d94ea5e9d8adec59d693aad9d1eedb49d09b6859c6c5b109c663a479c542b6c9a80fad19a74c3bf9a5a1d339a5746929a53094c993fbe5398d6290598cd057098b731ef97b68f5e940e256a93ada7f290a7af9c9066cae3901edd428ff1716e8fe15a178f9cdb348f7a01798f1e1dd48eebe2598ee7e0d48da15e9c8d9a8b918d6196138d5a122c8d31ab898cd699228c5bedf68c3546d98b313f378afb01f28a6c67b389e1cbbf89a8159288e0c85d880948ff87e6404786a6bff68698f625868e905286524ca18645f2558624ab3a85c8c0fd85c57529
  | 7, 6 => 0xba1b9cc9b966b376b948e646b8f1c043b89f86c5b8326cf4b7bcad2cb7ae08a2b78e6097b777c4cfb7599c14b6b87180b678c9cab643162fb6223002b5f12616b5c738d6b5c72fceb5a4d64fb4c678f3b44b4698b3e5304db399a7ccb398956eb34acaf8b2de4f3db2ab3aa7b28eac9cb2754e97b1935d20b17be717b16f8f89b1575fe5b14d27d4b07fffe4b044a1abb03607c1b01f7f16aff5c5edafb0dd90af18598aad3bdcdaacc838f7ac65e7a8ac52b293ac013418abd1ae2fab53afa1a9cf8fa6a89574a1a84c7657a7d3d57ba76f4ee8a5b7b460a5b70c88a53e5d47a4dddfcfa49e2640a46037bda3964116a2e77a00a2410fa2a1bba7cca13bc272
  | 7, 7 => 0xd4dc0bdcd4a27a0dd4a25d6ad3e96be5d3e17c61d1f036bad07e8584cfd87c68cfc159bbcfb91ec9ce44f224cdf4cdc0cdd866edcdd59e19cdd53e1bcdc71827cdb5eb8acd955fccccf611f9cc3ce952cb529d26cad67017ca8427d2ca82e4d1c96865f5c87f4718c7e7bd47c7bf2e41c7a849aac7a5d554c65511a7c61e73d1c57678aac55a2346c5321e52c51ee278c490a242c47709d4c45af3f8c412c2bac3ecfce1c3b5201bc313fc70c2cff149c2931cfdc1816788c1322c55c11c134cc07bc497c03691f8bff9f808bff84702bfee87bcbf9f4a40bf96f89dbf6ba5fcbe1ecd1cbd482c64bbd9aa7dbbc864ccbade83e6ba286b0cba28122bba269788
  | 7, 8 => 0xea86bbddea5ac554e973ebefe804970ae772088ce6e25abfe6d02b6de69c1567e668c321e58bbf71e5665bbee55f3bdfe53031e4e52a800ee4cb9d88e48c223be453c108e3a2571ce391f66be2409462e13c0a65e123dac1e11b01c6e0277a65dfdf8bdfdfc005fcdf708d55df5e8ecfdedfcd84de13fccdddf1c139dda0e3cbdd1950dedc944d12dc48edbadc2535d0dc16dd87dbdf2e83dba99926db89aee9db80ec10db71c8ebdb640746db57c61adb234179db126aabda9b2f8cda79ad23da706628da208f12d9d32e31d9baf25ad9a24d22d9541a87d87e4588d7eff94dd7b78622d739dc77d6f99acdd64c5e49d582a74bd5411c2fd53a5323d4f9c91c
  | 7, 9 => 0xfffc5d93ffed5e5cffdf9f6affd52eb8ffa51c9eff78a161ff5e4a71feff169ffed01455fe751494fe611dbdfe2600bafdcf3e09fd3b8b21fd0dbf9cfcef2995fb48ea22f9ca571bf9bce6f2f9b12052f85763bff84ea920f76c416df72cb833f6b5523af694b99ef65f197bf65cc7a3f5fd26dcf5d3bbf2f5aa601df5603df3f54c801ef53ae9b1f523895df4ed647df4b52652f4a87c20f35e7998f0efa983f0ca90eaf0c94cbff0af8180f0806e1defc8a02fef241b62ef23c38bee9f484bee95e064ee587d50ee232b98edc84c15ed8598dfed44dcb7ebf02b58eb693e5beb5b6847eab87239
  | 8, 0 => 0x24ebbc022406283b23c8f7f12337f35b22e94729217a73ff20e76f151f6c42e51f233dd11f1de2f31cca14431c4f9d401aea0a4d19d93785194af0fa1795e897165c071915d59321143b447a13753dcd12859ef011f56dd81148f4dd1133706110fb98ac1082a12f0fccaf800fc3b1df0f3fa5900f3ad1d20f0eb80d0ebc67fb0dd52f760dcb36fc0c773f860c0d30c80a39349c0a332f5109d68ccf09b19a3509362f25090539cd08f35af2089092cb0833f08107c4f17b074f616d069910f8068a0226060e48370542e9eb053879fc04d9263804a55b440455b23902aad2c5025d084f024505f002364b0c0207384501203cb500e490f200e34df100ddf2a3
  | 8, 1 => 0x42a96605429c681a426ce24241a5e6104127055141063c8740e84f8e404f1c0b403c12c63ff68f7c3f2081f13ef803273dd5d1c13d79f0be3d4653de3d421e443cecc7523c82caf53c7335f03c5a87423c1a0eb13b833cf43a93fdb63958a0f338e13390378e462f375cae6737599ab23739210536b8da2f36749073362d840b360eea8235758c3a353ad8eb34f24128343d60ba342fa729330fd5ca32f7a62631cf51d531cd2cc231caa44b31a90883315793513152d1b930290db42efd20052eaf12402eada9342e4d59812e1d54c32dbc729b2c76797b2c15bd4a2b6edaf12a709c1529c1469029bd37e2298a64c928775138281f5435264ef7d7254a64ef
  | 8, 2 => 0x65a9e554658d4dec657e3cb1653f837664fe0ced649c97a164551b2863e0daa36379968f632cf89862df2e2261ef8f4561ea5a3f619d587e615fcb71611f4c95610435b360e2837260b4fdac5ffebdc45f0070025e6fdd7c5dfdfb1f5d9313835cd9d4965c4f4d0e5c19f3645b642e405ad63cb15ab1743c5aa50f2358d9d417586cdc5d574bad0e57071c3856be7b5a5628883b55ca6f1f54acda40548865cf547a381d53a138d552d9dbb35259d3f65146eedb4f8c4ec84ece85e74ddd2f934d654bd94b8bd0864b68370a4a46c81349880388493fdda948729a8747e83f48475dbbe8473ca4804732c7a146710d20465f83814518904744bce07c43007ac4
  | 8, 3 => 0x8c564a1f8b44b64e87d44ae6878bfb7786ca8c4985618e778533b156847d64f584515c6283f51b8583a7510f835820f58245fc6c81a96b4a813494a080f2af93805cdfa1800163fe7fd0a08c7f4e6f717f3218677e1902957df89e587d7af2fe7cd1c3137c5cd0ed7c5139427bf5a68f7b9511f57b0689127a73dcc578bbf1df78684b4e77e7dc9d775fe21d76ce827376c6f065769239d8758352767506df3b74b531aa73f5bfea71df6540716e180b70c409cc6ffb47d66ff842d26fdeeb236ecbe70b6dbc6b376db13d6a6d9071996ce1db266be756ea6aa615616a64da1869dfb634696c7d4d6905f1de687be4eb6820446d670c27f96673a3f3661c891c
  | 8, 4 => 0xb3a73663b359fd8cb2f317fab29d1a79b270e6dfb1c7f7b8b1c03c6db1835a13b07cfb78afb0ccd5af18598aaec60e88ad2b887fac03c689ab8343f3ab18fe74aa8f5ebaaa179779a85be6eea854886da8249728a81cf1a1a7d6ccb2a7451c10a54897d8a445f1fca390573ea31aba40a250b03aa1c2e01da11191f4a02f27be9ea809f79e2ebeaa9d88b8ae9d74f3089c2db8489a6fb15599ef25fd9980045f995f26dd96d0746a9676bde995f6170295cf9faa95a5e4029575775e9501a08594354ce093ed392e92e93b1e9222e77091ea826391d4f78c90bdf7528fd5b8278ed83cbc8e6174548e2c693f8dbb17a38d7050208d6196138cac0e998ca08ee2
  | 8, 5 => 0xd70629ebd6d9413cd6cc961cd5785759d3803890d3360f72d2ef6187d2cc32a8d292fa8ed220727dd20732cdd14d2c02d12c9509cfe18f39cf2bfc21cee4c0d7ceac2f17ce88a557cdfdc547cd087d4bccf611f9cc1e29fccbf8a2e1cbc2a3a1cb4cccc0caff024acad798a1cacc134fc7b2b977c74fc98cc6961c3bc665ab70c541960cc401c7bcc3fbbc62c2f82f95c28895cfc2838668c23db30dc1c961a3c1a17268c174ce48bf932072bf203be4bee9bc69beaa9bedbe46a967be137c31bd803bb0bcfc50b1bcb2b5c1bca76cc7bc493651bbec2fc5bbe65413bb73ec4ebac7e909b91526ddb8d96746b89f86c5b893fc46b87c35b6b873dd03b64c94f2
  | 8, 6 => 0xfdf36a02fbb07c3ffb7f6cb6fb443382fad91c3efa8ae9a3fa551912fa15893bf9f4cbb4f9cf5244f98822def9305a69f8213c27f7e6f7f4f6ba45b7f6b1a46cf65a6128f60d202bf4d53b27f412b20ef3f7ad9df3e99500f3b5d1abf3481209f2d2750bf284aa95f2721ab8f1c13b9ff1585dc2f110d2eced407379ec49cb77eb937f53eada512aea52f08fe9b49d18e98d012ee90c618ae857eb01e79942e3e7484ecae6c9add1e6b6c017e682d354e5b9d19ce4f1973be39c45fae2b31bb3e2a438f4e1daa23be1b418c1e18cd7c5e052c65fe02ff8c6dfdc66f4dfb9ecf3df752a01de2301cddd4e61d9da67937eda3e4308d9ce1a0cd8a178c2d85ec19b
  | 8, 7 => 0xff4ee851ff42f187
  | 9, 0 => 0xb2f317faa31aba409222e7707b9511f5586cdc5d15d5932113753dcd
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1510458054813601520400240400008010400100410008410498054810011410400028410000000300058410000e104000484100002104003104100006104003004100000001000000000000004000000080048101004204000084101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 6, 0 => 0x840000401000200044008420
  | 7, 0 => 0x1dee314836b16650d2531863491071986331483
  | 7, 1 => 0x9b88e195c6719037165019a2330cc42388481803
  | 7, 2 => 0x5b8041988a4b8c8a0dc628c631848d840862ba72
  | 7, 3 => 0x3b0837108e18ea528cca23923338661b60633c63
  | 7, 4 => 0x31864294cd098635908e2b8a31906574cae29466
  | 7, 5 => 0x298c34c1231b060311c5204ce3020f221cd694c9
  | 7, 6 => 0x20cce0109233d23338640186a74dc029a0221867
  | 7, 7 => 0x750c419c6c33a03190a4321c6700e43c1c498cd6
  | 7, 8 => 0x198a6191c5319c31b8a528cc63156528c833386e
  | 7, 9 => 0x32d867206650d4530c881c86348ca61986e70d26
  | 7, 10 => 0x1be031a4636389470c633108321ca8799f22cca3
  | 7, 11 => 0x20c6330cc9219c723c6d83525939ce28c6729463
  | 7, 12 => 0x9926640dcf219c558d4635063819a528c65290ae
  | 7, 13 => 0x1b8a62186e318866146c18cc61840322c63295d3
  | 7, 14 => 0x694a5315e4218a6290a3510c9714a91b9c583885
  | 7, 15 => 0xad2328d23bba0338cc51988e0b884319c932465
  | 7, 16 => 0x70c66338a441486310d3334a59b8c31992528c64
  | 7, 17 => 0x6146419086298e6319061b86363066314a32b8c6
  | 7, 18 => 0x70cc51a4632b8af910aa78c61999c618dc170c83
  | 7, 19 => 0x6b6ac89219c170d2e21086714a600cb0
  | 8, 0 => 0x239a3739c5294831906c790c41c0aa2406529088
  | 8, 1 => 0x220c334ca53148d214c3290a430e6334c6419183
  | 8, 2 => 0x210851a484490ce34cc331086238665b1c41906b
  | 8, 3 => 0x21dc51906c3986421066199c430d0670c8e1b885
  | 8, 4 => 0x24063310c4790c560ca43206620d662c06371086
  | 8, 5 => 0x328c42606422886194cc190855b8c429088298c6
  | 8, 6 => 0x28cc648c8618cee21564291c430c90a3ca423c86
  | 8, 7 => 0x238c3218e420cc9318d02916569883699c5210c5
  | 8, 8 => 0x19065199242908620cc498c8484d4519063290c5
  | 8, 9 => 0x29883294854b88423cc528ced5388530c6474086
  | 8, 10 => 0x730851906d624643910419645299063186420ca4
  | 8, 11 => 0x21266190832148919de5298a3214645108419485
  | 8, 12 => 0x1b886318a4714a37b4cb228c4598c72146541083
  | 8, 13 => 0x18da418cc698c66294cf30c85238835108e29065
  | 8, 14 => 0x66
  | 9, 0 => 0x108421084
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_95 roots_95 7 s ws hint
  | 1 => checkCutEntry dom_119 roots_119 7 s ws hint
  | 2 => checkCutEntry dom_125 roots_125 7 s ws hint
  | 3 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 4 => checkCutEntry dom_126 roots_126 8 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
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
private theorem z7_2112 : ∀ i, 2112 ≤ i → i < 2118 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 2112 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 2118 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 z7_240)))) (range_split (range_split (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304)) (range_split (range_split z7_320 z7_336) (range_split z7_352 z7_368))) (range_split (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432)) (range_split (range_split z7_448 z7_464) (range_split z7_480 (range_split z7_496 z7_512)))))) (range_split (range_split (range_split (range_split (range_split z7_528 z7_544) (range_split z7_560 z7_576)) (range_split (range_split z7_592 z7_608) (range_split z7_624 z7_640))) (range_split (range_split (range_split z7_656 z7_672) (range_split z7_688 z7_704)) (range_split (range_split z7_720 z7_736) (range_split z7_752 z7_768)))) (range_split (range_split (range_split (range_split z7_784 z7_800) (range_split z7_816 z7_832)) (range_split (range_split z7_848 z7_864) (range_split z7_880 z7_896))) (range_split (range_split (range_split z7_912 z7_928) (range_split z7_944 z7_960)) (range_split (range_split z7_976 z7_992) (range_split z7_1008 (range_split z7_1024 z7_1040))))))) (range_split (range_split (range_split (range_split (range_split (range_split z7_1056 z7_1072) (range_split z7_1088 z7_1104)) (range_split (range_split z7_1120 z7_1136) (range_split z7_1152 z7_1168))) (range_split (range_split (range_split z7_1184 z7_1200) (range_split z7_1216 z7_1232)) (range_split (range_split z7_1248 z7_1264) (range_split z7_1280 z7_1296)))) (range_split (range_split (range_split (range_split z7_1312 z7_1328) (range_split z7_1344 z7_1360)) (range_split (range_split z7_1376 z7_1392) (range_split z7_1408 z7_1424))) (range_split (range_split (range_split z7_1440 z7_1456) (range_split z7_1472 z7_1488)) (range_split (range_split z7_1504 z7_1520) (range_split z7_1536 (range_split z7_1552 z7_1568)))))) (range_split (range_split (range_split (range_split (range_split z7_1584 z7_1600) (range_split z7_1616 z7_1632)) (range_split (range_split z7_1648 z7_1664) (range_split z7_1680 z7_1696))) (range_split (range_split (range_split z7_1712 z7_1728) (range_split z7_1744 z7_1760)) (range_split (range_split z7_1776 z7_1792) (range_split z7_1808 (range_split z7_1824 z7_1840))))) (range_split (range_split (range_split (range_split z7_1856 z7_1872) (range_split z7_1888 z7_1904)) (range_split (range_split z7_1920 z7_1936) (range_split z7_1952 z7_1968))) (range_split (range_split (range_split z7_1984 z7_2000) (range_split z7_2016 z7_2032)) (range_split (range_split z7_2048 z7_2064) (range_split z7_2080 (range_split z7_2096 z7_2112))))))))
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
private theorem z8_1040 : ∀ i, 1040 ≤ i → i < 1042 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 2 1040 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 1042 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112))) (range_split (range_split (range_split z8_128 z8_144) (range_split z8_160 z8_176)) (range_split (range_split z8_192 z8_208) (range_split z8_224 z8_240)))) (range_split (range_split (range_split (range_split z8_256 z8_272) (range_split z8_288 z8_304)) (range_split (range_split z8_320 z8_336) (range_split z8_352 z8_368))) (range_split (range_split (range_split z8_384 z8_400) (range_split z8_416 z8_432)) (range_split (range_split z8_448 z8_464) (range_split z8_480 (range_split z8_496 z8_512)))))) (range_split (range_split (range_split (range_split (range_split z8_528 z8_544) (range_split z8_560 z8_576)) (range_split (range_split z8_592 z8_608) (range_split z8_624 z8_640))) (range_split (range_split (range_split z8_656 z8_672) (range_split z8_688 z8_704)) (range_split (range_split z8_720 z8_736) (range_split z8_752 z8_768)))) (range_split (range_split (range_split (range_split z8_784 z8_800) (range_split z8_816 z8_832)) (range_split (range_split z8_848 z8_864) (range_split z8_880 z8_896))) (range_split (range_split (range_split z8_912 z8_928) (range_split z8_944 z8_960)) (range_split (range_split z8_976 z8_992) (range_split z8_1008 (range_split z8_1024 z8_1040)))))))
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
private theorem z9_48 : ∀ i, 48 ≤ i → i < 56 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 8 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 56 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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

def target (x : Fin 7 → Bool) : Bool := (340282360181747632112510121473801715712 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 4]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [10, 6]⟩, ⟨.and, [9, 11]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [12, 3]⟩, ⟨.or, [14, 13]⟩, ⟨.and, [15, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_112828__k11_aux

theorem PEqualNP.Outside.V_meta_112828__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282360181747632112510121473801715712 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282360181747632112510121473801715712 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_112828__k11_aux.upper, PEqualNP.Outside.V_meta_112828__k11_aux.lower⟩
