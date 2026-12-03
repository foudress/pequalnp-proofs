import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_131933__k11_aux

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

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0xacccacccacccacccacccacccacccacccacccacccacccacccacccacccacccaccc
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0xa0a0a0a0cccccccca0a0a0a0cccccccca0a0a0a0cccccccca0a0a0a0cccccccc
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0x444400004444cccc444400004444cccc444400004444cccc444400004444cccc
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xe444accce444accce444accce444accce444accce444accce444accce444accc
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xa0a0a0a0acccaccca0a0a0a0acccaccca0a0a0a0acccaccca0a0a0a0acccaccc
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xe4e4a0a04444cccce4e4a0a04444cccce4e4a0a04444cccce4e4a0a04444cccc
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xe4e4a0a0e444accce4e4a0a0e444accce4e4a0a0e444accce4e4a0a0e444accc
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_15
def pairsG : List (Nat × Nat) := [(0, 2), (1, 3), (4, 6), (5, 7), (5, 13), (14, 6), (8, 10), (9, 11), (9, 13), (14, 10), (12, 13), (14, 15)]
def r1sG : List Nat := [0, 1, 4, 5, 5, 14, 8, 9, 9, 14, 12, 14]
def r2sG : List Nat := [2, 3, 6, 7, 13, 6, 10, 11, 13, 10, 13, 15]
def mpG : Nat := 0xfff
def pool6G : List Nat := [15453527343618]
def xsM : List Nat := roots_15.map (· &&& dom_15)
def goalM : Nat := goal_15 &&& dom_15
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x77b9f7fe
  | 4, 0 => 0x57e3d3b0
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00f0f0f000ccccaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x8c84
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 16 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfe0e3ce20a2019a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfd0d3cd10aefd9a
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_15 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_15 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_15 == dom_15) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_15 goalM u ys) : RunD dom_15 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_15 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_15 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_15 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_15 roots_15 goal_15 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_15 goal_15 := by
    have h0 : isConstB dom_15 goal_15 = false := by decide +kernel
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

end S_15

theorem low_15 : Lower dom_15 roots_15 goal_15 5 := S_15.noCircuit

namespace S_39
def pairsG : List (Nat × Nat) := [(0, 2), (1, 3), (34, 2), (35, 3), (4, 6), (5, 7), (5, 37), (38, 6), (33, 37), (35, 39), (36, 37), (38, 39)]
def r1sG : List Nat := [0, 1, 34, 35, 4, 5, 5, 38, 33, 35, 36, 38]
def r2sG : List Nat := [2, 3, 2, 3, 6, 7, 37, 6, 37, 39, 37, 39]
def mpG : Nat := 0xfff
def pool6G : List Nat := [38633818161666]
def xsM : List Nat := roots_39.map (· &&& dom_39)
def goalM : Nat := goal_39 &&& dom_39
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd72b3e6f
  | 4, 0 => 0x76e5fe7b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0000000f0aa000000aaff00000000cc000000cca0000000a0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x50b4
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 40 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xcf036af8ca8c060
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff0f6af40abff60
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_39 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_39 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_39 == dom_39) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_39 goalM u ys) : RunD dom_39 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_39 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_39 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_39 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_39 roots_39 goal_39 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_39 goal_39 := by
    have h0 : isConstB dom_39 goal_39 = false := by decide +kernel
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

end S_39

theorem low_39 : Lower dom_39 roots_39 goal_39 5 := S_39.noCircuit

namespace S_51
def pairsG : List (Nat × Nat) := [(0, 2), (1, 3), (34, 2), (19, 3), (35, 3), (16, 18), (19, 18), (34, 50), (48, 50), (51, 50)]
def r1sG : List Nat := [0, 1, 34, 19, 35, 16, 19, 34, 48, 51]
def r2sG : List Nat := [2, 3, 2, 3, 3, 18, 18, 50, 50, 50]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [56294992118274]
def xsM : List Nat := roots_51.map (· &&& dom_51)
def goalM : Nat := goal_51 &&& dom_51
def NN : Nat → Nat
  | 4 => 10
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd90fca06cc3cd03a9e9958d1614609e047c8ff9c4213af5929c5ac2a236823631d9754f30dda68c0
  | 5, 0 => 0x29c5ac2a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0000000f5000500050005f000f00000000a0000000a0000f000f000f0000f0000000f0000c000c000c000ca000a000a000a
  | 0, 1 => 0x800080008000800000000f000f3000300030003c000c00000000c0000000c0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x521c4210b4520a421904518045107452104521645214432104
  | 5, 0, 0 => 0x52104
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 52 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x25da5e5248ff368b725a
  | 0, 1 => 0x2581ad23a5248
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7fe5e0000f83e0ffc1a
  | 0, 1 => 0x1a1fc00e03e0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_51 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_51 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_51 goalM u ys) : RunD dom_51 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_51 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 10 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 0 = true)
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
  scr dom_51 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_51 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_51 roots_51 goal_51 6 := by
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

theorem low_51 : Lower dom_51 roots_51 goal_51 6 := S_51.noCircuit

namespace S_31
def pairsG : List (Nat × Nat) := [(0, 2), (1, 3), (19, 3), (4, 6), (5, 7), (5, 13), (14, 6), (23, 7), (8, 10), (9, 11), (9, 13), (14, 10), (27, 11), (12, 13), (14, 15), (14, 30), (16, 18), (19, 18), (20, 22), (21, 29), (23, 22), (23, 31), (24, 26), (25, 29), (27, 26), (27, 31), (28, 29), (28, 30)]
def r1sG : List Nat := [0, 1, 19, 4, 5, 5, 14, 23, 8, 9, 9, 14, 27, 12, 14, 14, 16, 19, 20, 21, 23, 23, 24, 25, 27, 27, 28, 28]
def r2sG : List Nat := [2, 3, 3, 6, 7, 13, 6, 7, 10, 11, 13, 10, 11, 13, 15, 30, 18, 18, 22, 29, 22, 31, 26, 29, 26, 31, 29, 30]
def mpG : Nat := 0xfffffff
def pool6G : List Nat := [25387939536386]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 3 => 9
  | 4 => 280
  | 5 => 636
  | 6 => 327
  | 7 => 26
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xc171a121be60a108ba632a785e80bec35cb687cd39595e9c31fdcbd42bb2edcb0095cb38
  | 4, 0 => 0x357cfc9a2f2e81a32ed8914b2eba02b52e5fec2c2d0a384a2babdd422a9d41452a34bc6e28eaabfe28e2100a28ab8e9d28787ee825f74c9b254207882303db7c2261ff342196ec1921462d9720b433402008616c1ff31c731e76d5fb1e489d4d1ddbd65b1d2275031c94ccdb1ba81a341b926ec31acc9903196003691876e2f5185a21f617851ab0168f31b115f1e0711590a56514a91559137677ff11aa538c10ea80170ccbf25e0af06e8c0aaaeafd0a92945e0a745cb70a4415ea095c4f1d08eebfb808dfe2c8088d94ce080a0a080705c51d06cd6f080681750b063fd312044c9b3f03e4398e037c633a023b17620217a0d4012add47008b0f48005ddbbc
  | 4, 1 => 0x6b10ab916ac486f2699870a866edaed365c6e9d26531d21663ec75bd634410526322626063088b8d6277354e61424b4d6122ed56604aef9f5f497f5a5ed63bd25eb3f91d5b6fe7a15988c99d58d58b6456c374df56a10ef4567b1d0e5636032b55aa9cb555a2c9a451d9b5154fcad0be4fc2ca2b4f5410fb4f1da3984e210d074dfb3c4f4dda0c394d75ac194d68658f4c8e7d814c11019c4a48a59749b2c10448d11df5467477ac453c22154209197c41dc48fa41b47a55407de7bb4012afd83ef321193dc1e3f23d0fe18c3ced711a3bcd9e673b07697339f76c0b39633a4538a513f23874b83737f6f90937d460da378fd0fd376052a737310865362c1627
  | 4, 2 => 0xa4ef4e12a3e73a72a3057622a2f15173a25aab11a1b72ec4a187f9cfa1086cfda0a12f81a09cd9a3a00f1ca89dfdd0b29c496edb9a776e609a4c5bab99d90ca999b281d0994668bf9825f26f97f8f4d796a635ac95da640693f11b2a93702210924dca7a924186bb91896c8d9161d1648ffaa70d8ef9597e8cfde3a78c717d0a8b89b63d892e85a3862e26ff844507f48286156a81606a3e80ec38db7f75734a7e30749c7d8b6d957d2bfc4d7c4637ff795f3a52778f49ef7705d0d575ce446a75a5436773fbbbfa736af5a5732ee0f67235330b71a9e8336fa9aab56f6d7e276ec899716eb3d9816d9def8a6d78c8f46d22dcab6c013e1b6b5834266b290230
  | 4, 3 => 0xed834ac5ec6d6076e94323a5e92acd06e91b15f3e784c5eee746457be73efe65e6dea2ebe6adc7c6e5eae95fe589f0fee4a22a31e4251acae3d26d71e300e3e5e27e3c7ee17571bae116a932def61464dbb630bdd9e5a721d8ba9581d88b77fdd873215ed70ec112d5bedf5cd53c3910d4d2d04fd43595f2d26c8271d124a61aceb78d99ceb74416ce3e68bccd201b9ec9df5691c8e78c43c5fbdb74c5ddb0a6c5c55a07c477472bc3932827c2b00334c18d6fcbbfef4b12bfcbfb49bf9302bbbdd37333bcc5b9f9bc6efe33bb90a165bb477edfb909e664b7a46adeb6d7b7c3b0904369b0704d5aae65aaffadb9f724ac0e0e51ab0a59fea97b06c3a6fbe21e
  | 4, 4 => 0xff9100b8fd31c038fc8643fffc634ac4fbcdc487f9cc073df8a4a375f854afc3f788685ff6d82840f5f06173f55c4816f53e4bb1f505c6adf48a1919f3682534f34fce95f329beb2f2caf5c4f2931850f22e9222f15ff52ceeb51b31edfc97ca
  | 5, 0 => 0x12565b5611e737421159befd111cdf6f1108a45f102346df100535410ff974e10fcdd4410fa97ca70ec86f400e6c83b40e1076140dd9a56a0dc4602d0dc07dda0d24be5c0d0a83c10caec5ce0c5ebf740bfa27840bac1ba70ac1b0090a92945e09d43ae409b3068009286ed908d8769f08beeedb087b1dd708640a3008525ef4081afafc07ce9a4d07433e0206dd0cd905d07c9f05c4bc3f05b8196304a559e1047f5dda033350e5032e4c67031214e202e479e602e3b84b02440df0022a06d2020c0d150174bb570152fcc701447980014244ab0139a5d901328454011480e400f814f700f573c300b739ce005ddbbc004cc024002ebcde0027d797001225c7
  | 5, 1 => 0x2515df972506bf1924b86fc6249b183d24236c5823c7602023733974236daa1f2323085e22199ee721b0e62521614aff2061284f2002ead81f801ae81f79f4e31f578faf1f3073e81f2e8eac1e8c105d1e7259df1dc22f691d85073f1d72372f1d1c39c61d0d7b201cb82c3b1c5409871bae10a41b999b8b1b3333781b311f2f1ae126f51ad06eae1aadba881a57ff8119d470431960036918ee4fbc18ea7b9c18afffba1826b4ab17b1bde217ac2d6f174acbc117371abf171a6e4016ac27f0164c8f2a1610ad0d15d708f5158a8960152e706214fbbb4614e17f6b14a91559144dd23714392a991400c41e13c68b08137692ce1321bbed12b8615112a81bdc
  | 5, 2 => 0x3cf96d553cb2e46f3c3888bb3c372f6f3bb031703b226a033b12b7d23ac89b313a8e0deb3a7cf22a3a1654e13983f25239633a45392b0e6a38bae90a38856c7f38474d1237b45682373ed04d36872eec3639448d3598f60b3554502c351471933513018234dd192034be89c434ade1b2346e918a33f45d6b32f3ca5832e34f2832d496f230fc5eeb3093e28f306ff6c0306295592fe19c3f2fd44b0c2fbc1afa2fb772442f6795e42f3eb51e2eb300ea2d86cedf2d36d6a52d0bb52f2ae9b5832a96d1d92a7929102a75842029ed984f29e5daca293ec63628febe8f28ab8e9d2827ac8b27b9bfe12712170926f760a626b5479226680ea0260d21b32565d7d1
  | 5, 3 => 0x51e7c38651d7be18511445ee50a6630e50852d634fb7294a4f8e5b594f6731104e3e2a0e4e399f214d01bd984cd4be184c9edd784c8ec1674c11019c4c06f15e4bb4417f4b8737a74ac220864a8bab3a4a32ced7493233d84927d9bb48fdad43488542c247e2e407475d61fd46a0f039466d415d465cb7fc4632b10b4620371e45ace20f4572c2b744b1aacc4499af72447cbac043a72c2a4371e8e1435fc70c433bcd15432808d342e90c8b42c5acaf42acb9b7428d989c4209197c41c8efa741689a2d40f5e44040e7e240407e38f53fd9f65b3fbdc28e3f5c07b13f059fb23df89bb73de7bec13db156813d9a5dd23d97c6873d79e72c3d5501293d1807ca
  | 5, 4 => 0x699010e0691c4e0068ffa2e568753722684073cb67f6845667e22dbf66e75a07664f053e65caae7c65c28c0b65590672654b2dff6519ecaa63f3ec2f63d0b0c5633f695a62f532a0628f69c0628ec895623f7186623a5b1f615e0eb6612db62360ebf165607a977060597078603da2806031e2206017ee865f861dd35f84236f5e2e0e305e1212a95dc99baa5c972cb35b0f668c5aee2a895a04388b59f9989f59ebe1ec59e9df80599bf823599be9b25988c99d58f770b158a222a757eef644577b90d257568710572a821756c374df5624b7d655a4ef6e554f6acd550d7fce5493a5435461d1ea5415e50d53f9558e53741e83531ce72552b9fb645287bdb2
  | 5, 5 => 0x80a2d5e27f95d5887f482aa17e8f2c467e3570eb7e30749c7dbee1377d8d07447d0bd08f7c49ae8f7c34a1117c02fcc97b951c2e7b052ad07a1d64037977217378ff4447784050a0781f16c676f70c6476d601c776a966e376a6741176825a2475e58c2f75c9994275a54367759e4510758cecc875611ce6754e4cd67534290974dfdeb174c755ca749441e273eaa0627313142072eb69d772d8b5ba7250941b7225db9b71ce442771a39d0d71668bee70bfda006f76205d6f23e7886e28a4d16e0921106dea5e246d78c8f46d646ae96d3267f56d1c736c6ca149256c71bb6f6c6f13c16c1540406ba18ece6b77203b6b5834266ada5c0a6a6be1f86a68187f
  | 5, 6 => 0x98b3bfd5983e667697ff76a097ea217c9785e30f977f4290970c960a96a635ac95c0f2b295be6edf958edb96955267ba94c629f294c0594e9398344b930b646592d31be092b4184b922dcfdc910e11339099ead48f9570a78f7434a48f348c1f8f04927f8e79c0968de9c3c08c5e6ddc8c4efcb68c2c9b808c1feeea8c1936e08bf12d928afd43428a8ba0ac8a4ec22089c14ef589aa2bec8949f51788a2892c887f5fa988462f968750469786b9a035865ad590865a5157853f7c0285302258852bcd9f84e9f9a984e64ef184a730b2847e4903842d2a0f840232dc83f7b9de83a3157f8397551f82cd5fe2825e80c88203cfd6817785a880ec38db80c88aa0
  | 5, 7 => 0xb2e59a62b2b46c17b29d5de0b2692e0db11a8f88b091ddb7b00ac050aff64f9fafe7f22eafbc90aeaf391c4fae8e567cae82f8d8ae8049f7ae6c414baddb3094adb4351facf9e047ac5bc3c3ac208ceaabfa9149abe23aaaaab4288caaae09fcaa307ddeaa244f2ba9e72701a91a4bfda86e819ea8672939a84bc1f0a80eb280a744bda0a6e5d6e6a6d1576fa5155b4ca50adcd7a4ff1c77a4007597a3e73a72a3555282a2f15173a2df4d00a25ad45ea25aab11a22e12a5a22b0f28a1ddfb08a1ad8208a005d84b9fef96899fec37c79f79acb89ee5935b9e588af89e34b2179da4dab29cfc89779cd919da9c9cd2af9bb7dd679acea37699b3e285992e1220
  | 5, 8 => 0xd7aec3b9d786cf30d76e9103d6b72ccbd5d4b474d5bedf5cd405d5a4d3f750b6d37292b6d32203add1e90728d0b465a3cfee625ccf8097e0cf1bfc77ce3e68bcce2c892fce05c064cd8b8c13cd89c22acc1e6727cb9ffbd2cacf78dcca49de83ca2403b4ca076356c9b38948c8a8c0a1c8578405c7a14220c6dee150c6b6e55bc600567cc5c55a07c455e448c3d107c2c38455ecc3550988c33fa50ec2fbb400c2e94eaec26a5805c268c6cac1e36d3bc10e65f5be611210be32609ebddf2a52bcd83892bcd21682bca78100bc93c04dbc79db9bbc4fb821bc1db5d0bbe174adbb90a165ba1dd480ba1b872db9147de5b60ad86ab5213178b4091e04b3c864d8
  | 5, 9 => 0xfffc4e1aff9100b8fe9b2380fd31b9f0fc634ac4fc1aa7e9fb63005af8dd5c40f8d6585bf8c9adddf8afc144f8031a4ef70fc0def66b4020f5326508f489cb05f3d1042df34fce95f240eeefefa1891cee70837bede377d8ecef3370ebbcf704eb9264c1ea44544fe92acd06e90d3232e87c6c5ee83e7ad8e81656eee7647d99e6e07605e5eae95fe56cd07ae4d08689e4bcd0e0e490b4b8e3eff5dce2ec858ae1c6850fe0c23fe8e0ba53aadfcddde6dfc1ae34df38766ddef61464dcabbd63dc1746a0db35b081db054b5cda853a45da77a4f6d9e0fe94d98ca8a7d95262c5d8b7cce8d873215ed7e93771d7d8b559
  | 6, 0 => 0x1f2790551f16380d1e754a051e50a10f1e3bac671e2551cb1d3eae291ceeb5ef1c27b8bd1b578f6c1b2ce8521a57ff811773a9691708a925162a946a15fb06b4151f252714e17f6b1495c9761463a74f1419b80513f52d3d13195c251301e526129dfe451288ee2a117fcf9b116b790410ad4cad1070a54c105d5473100535410ff974e10dd9a56a0d59fc0a0cb5dee50caa1e850c5ebf740ae759fb0a92945e0a8a4f0e0a03e2b509e2bbbd09c6edc509c4ccf50974d4bb090f6918090d6eb4079b5dee0752e6ef07433e0207080969055409fa042f0bce03732ac503254368031214e202ee6cc502e479e6019d2ee6014244ab00dfd255004cc024002ac174
  | 6, 1 => 0x4c17dab44ad7f59e4975830c493a5854482fa5e947e1d63d47dfadaf47bdfd5c472e25f7466d415d46261df444b8659c44686d6243e3189343932059435fc70c431deb01428d03544188c1e53f63e2d23f47ba243f1826db3e4f75373e49a4933c94afaa3ac89b313a1654e139a9873237730f053623390134b1055a34ade1b234868e873414ebf1340a509433d80d653333773132d3405c3216e1eb30b117c62eb518e42e71161b2e0794482d994d782d8b7e212d2c60c42c50a23e2c4f21532c4e57892b00d0ed29d57b0527bebc3027b9bfe125bdec56258c480e2565d7d1251e67732515df97221681752200a8ef21c99be521a8620b205f4d0c202fbf56
  | 6, 2 => 0x6f5c38666f4ea54c6f367d346e28a4d16d5a53076c6f13c16bf2120f6be43cfb6b58342669478eab66bb1336656abff26519ecaa6432baff63f4caac63d0b0c562c15b6962446dd561b03f6d6061f1ed605970786011f9b35f9423af5f84236f5e2e0e305d9269495d0a1a1c5c7e0bea5b4f406c5b0569355ab570fb5aa3dacd5a1b28fc59ebe1ec599be9b25945dbf358ff8fbe58c2679458af9784586544815809953c57f58c90579c512c57647bd9573d8064569c8b9056832b8c564c935655e50f08556b85ef53b9c92352b9fb64528799f5522a38b65171b7b950ce08e54fb7294a4f6aa5084f6731104e9ea6914e94281c4d7085b74c6898454c67d2ee
  | 6, 3 => 0x9ff48b659ee863539e13164a9dcd98c69dccca159d5a4f729acea37699c05aac992ad461957984ac9546424993cd9f949398e02492b4184b92967d7791c7c61d90b3b74b90412fce8f9570a78f7434a48f5b40ab8bf7695e8afd4342894af979887f5fa98765ed6c863508a885a091e58508766b840e858a82dce69480f7dc48804078108033d1dc7f95d5887f5dffb97f482aa17f2d989a7d809bfb7cfbddfb7cab4ef27c02fcc97b72526d7a04c1c178b3a66d78a547bc781f16c6778f0ba9770f4e3f76a67411764585d575ff193a75d4341275c4b54d758cecc87529471774a09a9a736c0bfb7308fdf971e0cf4a712a8d6570682c956f89a1c16f86756e
  | 6, 4 => 0xefbbfc50efa1891cecfb3426eba23326e92acd06e7436f0ae73aa1c6e6a1530fe64bff42e5c07ab4e5a139cfe5397cb5e39fa026e2ec858ae264b1f3de17f42adc6c9a6dd96ae784d8f0e129d873215ed6950074d5d4b474d4201d1ed4007e40d1cf2b62cf966cf8cd89c22acba2ea2ccaaaf466ca3a6bcec9c2cb20c5c55a07c2e94eaebf55ea1abcd21682ba33a998b98e8086b982c026b96dd4f1b762f0afb6ae09a1b58372c9b53566ecb41bdfa3b2b1ba1eb1ed5575b11a8f88af59c7e4af58523bae08a91fad70886eac6dc52babe23aaaaac2f11eaabbcf99aa244f2ba9e72701a91a4bfda78f0814a6d4f8cfa5ec9609a2ce3168a25fa3a0a252f922
  | 6, 5 => 0xfed8b612fe96cb13fd9f3052fa9d9133f7c77553f2b12500f0f4f725
  | 7, 0 => 0xe39fa026d5d7a2ceb98e8086b762f0afb41bdfa3a78f08149dcd98c692b4184b8fd54a877f5dffb9758cecc86f4ea54c62f7203659ebe1ec599be9b2569c8b90564c9356258c480e21a8620b202fbf561f16380d1e29e5df14e17f6b0d59fc0a09e2bbbd090d6eb4
  | 8, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc333c3333ccc3cccf000f000cccc3333aaaaaaaaffff0000cccccccc5aaa5aaa
  | 0, 1 => 0xfff0fff555555550000fffff0000fffa555a55599999999aaaa555566666666
  | 0, 2 => 0xff880000eccc0000fccc000033333333eeeeeeee0000ccccffffcccccccc0000
  | 0, 3 => 0x3333ffffffff333333330000ff00ff00f0f0f0f0fcccfccc3fff3fffabbbabbb
  | 0, 4 => 0xe000e000eeee0000ffff0303bbbbbbbbffffaa00aaaa0000ffff0fff0fff0000
  | 0, 5 => 0xffff30000ccc0cccfcfc0000a888a000fffff000f0000000aa88aa88aaaaa000
  | 0, 6 => 0xaabbaabbaaaaaaa0aaaaaa0013331333aaa8aaa8faaafaaaa000a000a888a888
  | 0, 7 => 0xff000000ffffa000ecccecccc000c0000ff00ff0555550005a5a5a5aeeeecccc
  | 0, 8 => 0xb333b333cccc0ccc55555500888888881fff1ffff333f333300030000333ffff
  | 0, 9 => 0x5550fffa8a8a0a0c8c8000003330333bbbb3333aaaaaa88faaa0000a0a0a0a0
  | 0, 10 => 0xafffafff0aaa0aaa0303ffffdddd000057775777cfffcfff57575757ffff3300
  | 0, 11 => 0xf500f000f000a000ff00f000f0f00000aaaaa0a00555ffffc888c888ffaa0000
  | 0, 12 => 0xfeee0000aa88aa00f8880000ccccfcccffee0000ffff033355445544ffff8000
  | 0, 13 => 0xfccca8a8a8a81111ffffcc33cc335fff5ffff100f10011113333eecceecc
  | 0, 14 => 0xeeeeecccff0000ffccff000005550555ffffaaaa77777777cfff00000505ffff
  | 0, 15 => 0xaaaaa888aaaaafafa000ffff4ccc4cccf0a0f0a0aa00aa00ffff1111f0f0a0a0
  | 1, 0 => 0x3c3c3c3cffff22220000ffaaffcc000000005555eaaaeaaa0000fcfceecccccc
  | 1, 1 => 0xeaea00005fff0000f000e000aaaaaffff111f111fffa0000f555f0000000eeee
  | 1, 2 => 0xeccca000aa55aa55aaaa888855555fff0eee0eee00003333fafa000022222222
  | 1, 3 => 0x50005000ffff0505ecec0000eaaa0000dddddddd44444444fffc0000fffffccc
  | 1, 4 => 0x54445444f888f888f00ff00f00000ffffaaaf000ffff05550000faaaf555f555
  | 1, 5 => 0xeccccccccccc800055555f5fffff55555555000011111111eaaaaaaa00005fff
  | 1, 6 => 0xf0f0f0fee00ee00f0c0f0c0fcccf0000f000f0000ff00ff0000ff00c8880000
  | 1, 7 => 0xf0fff0ffffa0ffa0f1f1f1f100aa00aaffffff005f5f5f5f33003300ff0cff0c
  | 1, 8 => 0xe0e0e0e0f000c000fffffcfcffccffcccc00cc00c8c8c8c8ffff8888fafafafa
  | 1, 9 => 0xc0c0c0c0fc00fc00fafaf0f0fffff0f0ffaaaaaaf0f0f0c000550055ff00ee00
  | 1, 10 => 0xf300f300abababab0c0c0c0cf050f050f0f0f000fa00fa00fc00f000fffffafa
  | 1, 11 => 0x545454543030303080008000f0fff0f00f0f0000880088005577557705ff05ff
  | 1, 12 => 0xf800f8000000f0f0ffaaffaa000000fffaaaaaaafcfcf0f0fcfcfcfcecececec
  | 1, 13 => 0xeeeeaaaaaaa0aaa0ff00fa00f5f5f5f5ff0fff0fff03ff03f030f03003ff03ff
  | 1, 14 => 0xffff00ffff0aff0acfcfcfcf00ee00ee05050505f0a0f000fff0ff0000fc00fc
  | 1, 15 => 0xaaaaa8a8ffffc0c0ffff0f0fff88ff88cccccc000000f000ff55ff5555005500
  | 2, 0 => 0xccffccff00cc00cc00330033fffffaaafff0fff0000f000f00ff00f0cccc8888
  | 2, 1 => 0x50505050cfcf0000ccccc000cc88cc88ffccff00f3f3f3f3eaeaeaeaff33ff33
  | 2, 2 => 0xf0ff0e0f0e0ffffa0a01f1f1f1f0000aaaaf0fcf0fcf0faf0faff05ff05
  | 2, 3 => 0xec00ec00a0a0000000f000f00f0f0fffffff003355555050a0000000fffffff0
  | 2, 4 => 0xfffafffafff00000ffcccccc33ff33ffaaffaafffeeefeeec0000000e0a0e0a0
  | 2, 5 => 0xffc0ffc0ccc0ccc0ffeeffee0f0a0f0affffeeee888800003f3f3f3fafafafaf
  | 2, 6 => 0xffffffaaffffc000fcccccccff00ff0ffffcfffcff00cc00c0c00000ff55ff00
  | 2, 7 => 0xa0a0a0affaaff00f8f8f8f8ffffffccffffcc00ccccc0c000ff0000ff00aa00
  | 2, 8 => 0xfff0f0f080808080faf0faf0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x3002033010041660202828c0a010498080a0830101c0660201818c0a0401980802003
  | 4, 0, 0 => 0x940a0101a0003c051200d0002302804448000e06c0209400084020310200002030f83d0001e0280c3a80001070360840000834030ca0000405008610001702804068000285802034000540a030a20000a1301849000110800c1e800028041c0d4
  | 4, 0, 1 => 0x80a0119a0000a030f85100002190c42880002804600d4000bc0a0101a00034050800d000100183c5c80016804060f4000080a01162000562a0185100002008a41e80002804500d400014020306a000340508039000021380c288000289806144
  | 4, 0, 2 => 0xb40a030a20000a01019010003f028046a8001f0c802314000680a10182000043d1e00d00001080381e80001004063b4000080a011d2000041c008e5000051c098068000101452144000080a011ba0000405008d900002028046a8000101406344
  | 4, 0, 3 => 0x80a012720000a1007051000050093406800010f0064c4000080a4b01a00092010183d000270080c1a80001014024a4001240a0124200004052380d000022300c1e80000840060f4000080a0122a0000a1308111000020080c868000110806414
  | 4, 0, 4 => 0x1600a0107200092050185100005008a41a80001004ae5640001402032aa0000a54008390000202804a6800028400614400008264407a0000452018b900032008c41a800010147a0e4000080a0128a000343c01835000500280c2880202804064f5
  | 4, 0, 5 => 0x80a6401a000c6050080d000620280406800010147a304000080a0130a00004030a03d0006002804068000117c020e400078020307a0000a5e00889000052a00406800010147a034000081c1407a000ba5c0096d000050080cb480001004b2314
  | 4, 0, 6 => 0x1c4020307a0000a01019c10001e0280c2880002804066f4000080a013720000a01019b5000020d9b0068001f004060f400008640135a000046a0080d000020280cd280001014d04440019c0a0101a0003c05070510000500840cc8003281402034
  | 4, 0, 7 => 0x80a7701a0000a132203500005008406a8001f01406144001d8360101a0000a750080d000020e06c14800008381e0d4000087a2701a0000401189d1000010183c2480039814022840001402101620000405099c9000021c00c1e8000100478304
  | 4, 0, 8 => 0x80a011420000a0e0a0350000202a00068000280c28124000080a013fa0000405009f9000050080cfa800010c87a314000080a033e2000b07b009e90001102898068000080c1e0d4001e40a0101a000f0050088900002028041c80001014ee284
  | 4, 0, 9 => 0x144c010720005e05018510008602804068000a814020e4000080a131820000a0101a1500002028046080042014020e400014061406a0007e05008a1000050088906800010046a0f400009040118a00034100183d0002b2f004068000280406814
  | 4, 0, 10 => 0x14020e0fa000562a008a1000020d0f01c8004501402034000084e0101a00004890083900042028400680008814200e4001cc022207a0000a3d0800d000050080d108000107006874000b40a01372000562a0083900002028d4288000109c020e4
  | 4, 0, 11 => 0x87a0307a0000a010187d000730288828800010c80231400008343c01a0009205008c5000050080d1c80002840064c4000080a3d222000048d0080d00002448040680001014028c400040061407a0000a2a008a10000245804068000a81402304
  | 4, 0, 12 => 0x80a014a2000b005018510001e018501e80002804200e4000682a3c01a000040101a4d000050800d248001309c0203400014200317200122050092100005008d41a800010687830400160020307a00004051224100005478040680002804206e4
  | 4, 0, 13 => 0x15380101a0000a3d0b00d00002008381e80001015369a4002640a0101a00130050800d000020291806800028042028400014021001a0000a970080d0005002804068000106c02964000f80a011120009205008390003e028f4068000101426954
  | 4, 0, 14 => 0xa8020352200004a3008c5000030a03c1a800010141c144000780a0107200144050080d000050080d4280001004500f400008020307a0000a3d01835000020284c888000e06c080340000940014fa0013c050080d000054e804068000280420304
  | 4, 0, 15 => 0x80a4455200004055480500002028a0288000101406144000f80a010720003c050980d000050080d508000101402a740009c021001a00004a6008c50001e0280406800010684e034000680a2601a00004a50080d00002008c01e80002990060d4
  | 4, 1, 0 => 0xc8920118a000041313911000050989888800028041c124000084e012220000a015700d00002028c0288001f01402284000f80a0101a0006401080c50001a0280c3e8000d04078034000080a380720002a010183d00002028055a8005601402ab4
  | 4, 1, 1 => 0x1402030920000a015800d0000202abc06800010147003400014e20101a0010c0501851000260080c1e8000f01420034
  | 5, 0, 0 => 0x101402035e2974360101835434050084006a0250014020355d8080a0101a8080a0101ae9404050080ce4a020280406b95012e002035ba86c4cb60080d4041c5a80452a00028041c0d4010703601372ad00a010800d4040101acd64a050080c1ab15
  | 5, 0, 1 => 0x12d98e0101a8080ac60080d436050080c1aac50101402035398080a010728080a010703d404c40db0c52a020e00584485608080a0101a80838c02405157e0101ac81aa1e0e06c06145010c80a0101a8097c050080d4041c5e80406a020e1ec020e5
  | 5, 0, 2 => 0x2804064806a87002100183d5985d2e00406a020e1ec020350132c0a0101a814020322035436260080d64a0002804060d401070361339280838ca0080d5763f0280406abb1f80406b750106c027a64a809901b0080d43c020280c28a020d06d86035
  | 5, 0, 3 => 0x1344360101a8098e0101ac94341b0284006ad0010140203562014020306a8080a01678394e6020280406a0202804060f5010706401242808020307add456020080c1ea026706c06145013100ac301a8080a0101839404cd0280406a026230c06b75
  | 5, 0, 4 => 0x10717e030a28083605008d5404d20d80c28a1c0d9e0022250101402036aa80838d4008394041c0d8041ca000d014200340e06c264406a80838d3018514041a0080c1ea730e014022253987002225ba8703601080d5404c06900490a110d84006b25
  | 5, 0, 5 => 0x10041cb75928080a0101b694041c6680490a02028059e0350107036016ca8000405008d500405008393ea1b0080c3eb250107180015d28080a01018a1580050080c1aa020d80406d850135c360101a808381b00b594041c0096d6ea790e06c02035
  | 5, 0, 6 => 0xe06c020340a80838d40080d4041c0d80450a020280406dd50e2d4021001a8700a10018514381b070501aa1c0800c28b75013700203592808360114ac94381b0185024a020080c1e0d50101402036da8080ab60080d4041c0d804fca02028041cb25
  | 5, 0, 7 => 0x100406b75928080ae00080d4041a0280c28a1c60004900d50107036016fa8b4360101ac95881b0830c06a0202804063050101402034fa8087e05008394040501851bca025a814020350101406145ba814023c01835456020280c28a020080c1e565
  | 5, 0, 8 => 0x101402034828083801072cd4041c0d80460a022e86c025b5010140203722809c6050080d5081c0d8041ca0000840060f471014021001a87036030a035404052f00406ae116814020350e06c022241a80838051e80d40a010800c28a020280406b25
  | 5, 0, 9 => 0x1004ae0307a86d6c010800d436010803964a020e00c280f5011080a0101a84404050083959c1b0080c1aa020d814025b543070360101a800e605008890381b008409ca02028f4020352c0700a0101a960380101add40405018501aa1c0d80406855
  | 5, 0, 10 => 0x13a8360101a8717e01018355a41b0080c1aa020e06c6a14501071d2030a2808360101ba1404e70d80406a020d9a1860350e06c4c010728080a0101b99438910280406a020e00406b350e24402035bab94b0050080d5981c2e00c28a0202a6c020e5
  | 5, 0, 11 => 0x887036100728096c270080d4041c638041ca020280406ee5088080a1301a8083805009b94381b0080d10a1b0084006b25013b4360101a809d80500839422020280406a1c1686c026e50001420030a2009d61b0083940401018501ea024201402035
  | 5, 0, 12 => 0x128c0a0101a80836135b111456050080c1aa020e06dc044502804200318a808360101bc14041b5b00488a02028a8020e570814021001a878380501851404057780406a023d804067a50f07006145ba8080a0101931404150280406a0202a6c02035
  | 5, 0, 13 => 0x1015ea0101a8086401018c5404ec0280406a0202898020350280420c301a808360101bd140a010183424a027586c020350e06c020e0fa80834056180d404ce00b3c06a020280406f3501071e40101a809e2050080d40002028f4068050080d6e0d5
  | 5, 0, 14 => 0x13f00a0101a8080a017d80d4041b0991164a0202804062950101402037d280802031103d4005802804068027c86c02f8501071c2cf072bdc04050080d404f60d80406a025301402035010718e0101a8080a011112143c050080c28a1a02804060d5
  | 5, 0, 15 => 0x106c020380a8700203078354040500c0006a0270804060f50e06c02103728083805008394041c0d805fea020e0041cb7566014021001a8080a0118911404050080c5cafe0101402035011e00a0101a9cc381b1105140002018501e8fd0e00406db5
  | 5, 1, 0 => 0x191240a0101a8080a0101c15404016180c1ea0001014026e4013940a01072c1004050080d40503028041ca02028040702501070362448280836b601851404050080d24a020d83828b250106c0a013728c80a010800d4041c70b3c06a020080c620f5
  | 5, 1, 1 => 0x106c0614592814021001839404050080d06a1c3d80420035013000248592878360101ac94041c0280450a1c4886c02485010700a0101a8080a031105140405098041ca020e00406b75000780a030a2009d60101acd4041b8380e0ca1c0d8046a0d5
  | 5, 1, 2 => 0x101406310a280864050092143805018501aad10d804200350e00c28b706a808ba1b00839404e10280c28a1c0d8400692566008020307a8080a0101a55404e50280406a73028042003502804200307a8080203078814047b0280406a028181402035
  | 5, 1, 3 => 0x1014030c01a808381b09a554050b0280406a020e42806de56206d860306a8080b090080d404056180c28a0284014020352c07036030a280864010183d442020280406a980101402035010700a01182870360108039404bf0083964a020284c02035
  | 5, 1, 4 => 0x420700a0101a8080a0124039400010183c1a83e028040631515870b80101a940381b0080d404050083a1ea0202804880e501174360101a809a60101ac94390e0080d6ea02028061a035000080a0107201402030a03540405008401ca1c6024402485
  | 5, 1, 5 => 0x10721201242814020306c4d4360101ac824a020e06cdc14501072240101a9cc04010183d438150280406a022e804064855d8fc36011aa809880500839598020280c28a020d8e006b2501004060e07a80a220101ac9405100d80406a025f80406b25
  | 5, 1, 6 => 0x11240a0101a8080a1301911404050080c90a020e4580203501014020387a808381b4da69404050080c88a0219014061458a870360111286d6c01018354000202804508050084006b25000080a0101a06c020e590354021001add64a020e00407145
  | 5, 1, 7 => 0x8d870360101a86c0203590354041c0d84c88a020e06c031a5013ac0a0101a8000a030a03513c1c0d80406a2b0e0a80203548b48360101a8080a0101c65630020280406a02620140203501014020355280838270080d438051300406a1c2e00407175
  | 5, 1, 8 => 0x1014022401a80826270080d438010800d66a050080c620d50101402038ea808380101c7140a131300406a027e06c027a5398080a030a28080a030a03d404050080c3aa02622d586035088700a1001a8080a030705140002028046080202804780e5
  | 5, 1, 9 => 0xe3845acf01a8080a011e00d404050083934a11028042003501072400101a80108050080d00a016180c1aa020dc7c0203501070360e0a28700a010187d4041c1900462a020e068780354206c0a0101a8080a0101c7943c1c0d8041ca020294802035
  | 5, 1, 10 => 0xe0b402035ba808381b01851404c40d80e48a1e0e06c2603501338360107280838c00092143c1c0d80406a021f804060f501068023c01a8002a050080d00aef0084006a0202804064150106c03235e280a44050080d4040500c8406a020e00452b75
  | 5, 1, 11 => 0x100c28b7592808381b00ab5405270280406a3202804060d556070360155a8ace6050080d4041c0d91154a000109c02034014980a0101a8000a260080d005250280406a1c0d804dc0d50f0080a0101a8080a0101a695d61b0084006acc02804060d5
  | 5, 1, 12 => 0x158080a010728080a012c80d43805008401ca021f814061450e06c2626222870360107049404050080e52a020280c28905000440a1001a04404010183d47c1c0d80406a0202806500350107036380728099c1b0080d404b50080d64a00158a802034
  | 5, 1, 13 => 0x11740a0101a8083405008395081c0d80c28abb010140235539814020306a814020307835404420280c28a0002804061f44307036030a28000432008c500a01018381aa0202804066b500008343c01a0080a0101ca947c020280406a1e0e06c20035
  | 5, 1, 14 => 0x88080a030a2c5404050080d4052d0280406a0215004060f5158080a011428ac04050080d4381b0980c24a020e004072c5958080a0101a8700a010800d4381b008381aa1c0d804061250107036013328083801679b94041c0185166a020d804b6b25
  | 5, 1, 15 => 0xe06c4c030a280834050980d4041c008381ea1e0e06c48035010680a0101ab940a010800d43c1c0d80c3aa025a0140203501004060f172c0c0a010800d40405008381aa020db0c070550e1240a0101a8098805008a5404050080c24a02028065c035
  | 5, 2, 0 => 0x101454030a280838010183d4ba1b0084006a020280406565010680a011828080a019880d404051e80c62a020280406355000140210072008380509911402035bac81aa029806c020e5014bc0a0101ab30385c0083940a130084006a2b1f81402035
  | 5, 2, 1 => 0x14c80a0101a8000a010800d0041c0d8046caac01014020e5010680a1001a808380507051404e50080c1ea0202804067450107036011aa80a06010183d404050980488a020e06c023350e06c061f0a2afc021001ac94381a0d84006a020280444315
  | 5, 2, 2 => 0x10144e0101aab004050080d404011e00c62a020e01406145014d0360101a8080a01070514383f0d8046aa1e0e01402035001240a0101a0682a050080d4380101acc1aa2101004060f502804200324280a66050080d40a010800c88a0209804060f5
  | 5, 2, 3 => 0x1f0700a0101a80802100183d404050980c28a0202804904450101402030a280004050991105ace0d80406a027281406145013940a013d280a0605018514e6050080c44a2b028a80203501014025701a870361308111422050080c1aa00010041c0f4
  | 5, 2, 4 => 0x1014020389a814020306be9400020283828802028041cab501014022207281402101e00d40401019201ea028401406145010c80a0118a80834051e00d40401019101ea0202a08020350e06c200e0a280004010183d0041c0d92c06a023d80406b25
  | 5, 2, 5 => 0x2c07036010728080a1001851404520080c1ea020080c1f1d501014020355a8003c050080d00405008c41ca029a814020350e014020e06a870365400839438050080c24a1c0d84006145012fc061459280838051c00d4a01c0d80c28a1c6000420485
  | 5, 2, 6 => 0x12800a010728080a030a075404050080d48b0302804060d5660080a010728007c050080d26c020280406a02028040631515808020318a808023c0183d404050080c32a020280c9014501070363d01a8080a0322051400020280c28802028e002035
  | 5, 2, 7 => 0x1014061420a8000a0101849004051e00c28a020280406205000080a3801a0ac0a010800d4041c0d80cd2a1e0e06c1c1450284c020306a8080a240185140432028041ca022c01402035
  | 6, 0, 0 => 0xe06c0210018398041c0d804068360006c0a0101835438c04886c0203601072701b0080da6e020e06c02036010703603110518041c0d84c020e600078381b018514041c0d804447a60000864050080d4041b8380406b26002ec04050080d4041c0d8040705600008381b009b94041b0080cf4b26
  | 6, 0, 1 => 0x80a010183d4000202804060e50107036130080d8e6020d814020360106c0a010183d800020e1ec0203501071c21b018518000002804060d40106c0a01018398041c0d8040695601394381b0080d8e61c0d80420036010700a0101ac98041c0080d6eb2601070367b0080d805030e06c02036
  | 6, 0, 2 => 0x106c0203594e5800020e06c020e501070360101ac58381b0080c280d60e06c02106780d8041c0d804200e60107036018600d804e16706c0203601070360101c198050b0e06c020360107037090080d8041c0db0c06146010707e050080d805080e06c02036010707e0101add800730101402035
  | 6, 0, 3 => 0xe06c021001ac9800020e06c020350880838050080d8381b0080c1b1360107036030a2e5822020e00406b7601070b8050080d8041c2e00406b760107036019d00d804c40e06c020e666008381b0185180002028059e035010703601240398041b028059e0360107036010743d8041c0d804880e6
  | 6, 0, 4 => 0x87e050080d4041c0d80c1c1469d808381b0080d804eb0e06c020360007036030a035630020e06c0203601310381b0080d800020280406b2501070360101aa9800020080d6eb250106c0a0101ac98041c6006c020e6010703613019118041c0d8040648601070360101c3d8041c0d80406446
  | 6, 0, 5 => 0x107036011e00d8041c0d8041c9a6010727a1b0080d8221c0d8042003600210381b0080d4381b00b0c060d601071800101921a78020e06c020360107036011200d8041b0080d640d601070360101c758041c028a8020360e06c26260080d8e6020e06c061465d80838d30080d838e10d804060d6
  | 6, 0, 6 => 0x107036c70080d8041c0d80c28b260149c381b0080d8041c708059e0360007036260080d405250e06c020360f008381b0080d8041c0d804069a6660703601018358001b0084006b250004404050080d588840e06c020360e06dde010800d8041c0dc1c020360107026c70080d800020e00406b35
  | 6, 0, 7 => 0x10703601072dd8041b0080c28b26010707e1b0185180002028a802035010700a130080d8041c0d8040729601070260101add8041c0d80c2890600044381b0800d400020e31c020350107036019400d804e50e0140203601394380101add805030e014020360140c380101add800027586c02035
  | 6, 0, 8 => 0x14b4381b0080d856020e06c0203695808381b0080d800020e3859e035010717e0101ac98041b00c8c06b267e808381b0080d8041c2e86c02036000083805008394041c7086d9e036000083801072dd576020e06c02356398703601018358001c0d804061f50e06c0203070358041c0d814020e6
  | 6, 0, 9 => 0x7287036010800d800020e0140203500008380101add6061c0d80420036010700a010800d8041c0d8041c0d601070021001add8053e0e06c0203601310381b008a58041c0d8040612601070360101b798041c0d8065c03608808381b018518041c0d814020368a808381b0080d8041c0d80406b76
  | 6, 0, 10 => 0x8587036010800d804eb0e00406b7601070360101c5d804c40e0140203600009ca050080d404c40e00406b76014bc381b0080d8000281814020350000836030a2c94381b09804200360139436050080d8041c02804064860106c0203112c98041c0280406446010700203222dd8041c0d06c02036
  | 6, 0, 11 => 0x10700a011e00d8001c0d804200350107002033d2dd800025f80406b2556008381b00839800022e86c02035010703613009118041c0080d6eb36000000405008390041b00b0c06b2601071800101add8041c0d80406356000703601080394041c0d804073f60e06c020359035800020284c02035
  | 6, 0, 12 => 0x106c0203592f18000202804064455d808360101ac9804f90e06c020e601072801b0080d9881c0d804200360000004050080d0041c0d8041c146000080a010800d4381b0080c1ae6666008360101ac98381b0084006486014cc381b0080d8381b008400644601072641b0080d8041c02804067a6
  | 6, 0, 13 => 0x1070360124111804f90e06c020360006c0203590354041c0d8040614600008381b099114041c6706c0203601394381b01851804e50e06c027a60140c381b01851800026201402035398703601018898041c0d80406c960131036050080d8221c0d804060d6000080a0101921558020e06c02036
  | 6, 0, 14 => 0x1070360101d05856020e014020360000838c0009214001e0e06c020350106c02cf01ac99fa020e00406b76000080a011e00d4041c0d8040713600008381b070514041c0d9a002036010703601072ad8041c0d804440e639808360101ac9805080e06c061460106c0203072c98041c0d84c06146
  | 6, 0, 15 => 0x107036030a0759ca1c0d804060d6818703601018358041c0d80586036010700a0101835998020e06c020e6000099c1b0080d405420e06c02036010703601018c58041c0d01402036010703603240518041c0d80c8814601070360161839800020e06c061450107036380080d8041c0d84006146
  | 6, 1, 0 => 0x1301a41b0080d982020e06c02036660083801019218041c1906c02036000ac04050080d4041c0d80406ba6010703601019c98001c0280420035000703601070354001c0d8040612566008381b0080d8381b028042003600008381b1c00d4041c0d804066e60e06c2601018358041c0d89006146
  | 6, 1, 1 => 0x8381b008d5400cc0e170020350000838010183d4041c028040614639808381b0080d8041c0d804060f6000080a01018354041c0d804060e60e06c020324035804cb0e06c020360e06c0203220358001c0d804060d55d8707e1b0080d83c020e06c061460000834050080d4e6020e06c020e6
  | 6, 1, 2 => 0x1070369b00839822020e06c020e6001cc381b008894000001004060f40107036030a03580002028040614501070360101a418041c028040631601071c20101add8381b0084006146000083805018514041c1f86c020e6010700a01018898041c0d814061460107002cf01921800000280420034
  | 6, 1, 3 => 0xf0703601018518000202804063150e06c0203068498381b02804060d6000000405018510041c19014020360107036ef0080d8041c0da6c02036000080a01018894041c0d80406ee65d80838050080d822020e06c2603608808381b0080d8001c0d840061456600838050080d8041b0080d65066
  | 6, 1, 4 => 0x5030e06c020e601070360101c098041c0d804069260107036018000d9981c0d8042003600160381b0080d4041b0280586036
  | 7, 0, 0 => 0x4050080d0001c0d8042003501070360101835800020e0140203500008380101add4041c0d8140203601070360101add804c40e06c02036010703601019218041c0d8040644600008381b0080d4041c0d8042003600008381b008394041c0d84c0203601394381b0080d805030e06c02036
  | 7, 0, 1 => 0x8808381b0080d8041c1f86c0203639808381b0080d8041c0d804060e600070360101835598020e06c020360107036016180d800020e06c06145010703601018898041c0d80406146
  | 8, 0, 0 => 0x20e06c02035
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 31
  | 4 => 49
  | 5 => 49
  | 6 => 58
  | 7 => 58
  | 8 => 49
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xcdcf7bf323084c00e84033237bf3ba16b6fff1084332d8c4fbafef6
  | 0, 1 => 0x3ff17bfc45e949000ef7bc00073b0450109f77318d3baf9cd088ce72
  | 0, 2 => 0xff210843321084f321084ccd273b3badef6000c840fffd8c43321084
  | 0, 3 => 0xccdef7bfff37bfccd0000fc0ff40c3ce8f8f32f8c4fff37bf3ff17bf
  | 0, 4 => 0xc8403ba1084fff1787fff37bffff16843ba1084fff17bf3ff1084
  | 0, 5 => 0xfff30843321084f3e10843321084ffff8c4c0000003b216843ba1084
  | 0, 6 => 0x3bf16bf3ba16b43ba1684ccd273b3ba16b4fbafef600000003321084
  | 0, 7 => 0xfc01000fff1084332d8c4000c8403fc17b8c45e840f86fe4e3bad8c4
  | 0, 8 => 0xccd273b3321084c45e9403321084fff37bfccdef7bc0020000cdef7b
  | 0, 9 => 0x45073b33a10b433210840cd073bfff37bf3ba1684fba108403800b0
  | 0, 10 => 0x3ff17bf3ba16b60c1ef7bf771084ccdef7b3ffdfffcc5ef4bfff3784
  | 0, 11 => 0xc40e840c000000fc0f840c3c00803ba10b4045ef7b332d8c4ffa1084
  | 0, 12 => 0xfba10843b21684f321084332f8c4ffa1084fff17bfc40e940fff1084
  | 0, 13 => 0xe84033a10b4c45ef7b30dd87bfffffffc40e940c45273b3b2dec4
  | 0, 14 => 0x3bad8c4fc0103b33f10840450109fff16b6ccdef7b3ff1084041ef7b
  | 0, 15 => 0x3ba10843ba17b7000ef7b332d8c4c38e8f03801600fff318dc3c00b0
  | 1, 0 => 0xf0e303cfff16b6000ef72ff21084000e9493badef6000e8783b2d8c4
  | 1, 1 => 0x3ba1084fff1084c00c8403ba17bfc45e949ffe1084c45e840000ce72
  | 1, 2 => 0x332108438516093ba1084c45ef7b3ba16b6000273bfbe10840880632
  | 1, 3 => 0xc00e840fff118533a10843ba1084f77f9cd000c840ffe1084ffff8c4
  | 1, 4 => 0xc00e840f32f8c4c03e847000073bfbaf8c4fff118d000ee72c45e949
  | 1, 5 => 0x332d8c43321084c45ef4bffff9cdc450000c4521093ba16b6000ef7b
  | 1, 6 => 0x3c31707380de40c30e8c0f32f8c43c0170003f00bf000ef403321084
  | 1, 7 => 0xc3fe8ffff8fff0c7de9f903a00b6fffffc4fc7ff4fcc02700fc2ff44
  | 1, 8 => 0x38c8f0c00c840ffff8fcff2ffc4300d840332d8c4fff1084fbefefe
  | 1, 9 => 0x30c8c0f00f840fbef8fcffff8fcffa16b6c3ce8c00050009fc0de40
  | 1, 10 => 0xcc0ef403fb17b73021004c04e848c3ce8c0f80fe40f00f840ffffefe
  | 1, 11 => 0xc04e848c0c20380000000c3fe8fc3c310043001000c4de97b07f01bf
  | 1, 12 => 0xf00f840000e878ffafff6000003bfba16b6f3ef8fcf3ef8fc33ad8f4
  | 1, 13 => 0x3ba16b63b816b0fc0fe40c7de9f9fc3ff47fc1ff43c0ce8780ff07bf
  | 1, 14 => 0xfff10bffc2ff463f3dfc703a00b60410101c38e8c0ffcffc003e00bc
  | 1, 15 => 0x3ba10b4fffd8c4fff1787ff2ffc4332d8c4000e840fc5ff49c40e940
  | 2, 0 => 0x33fd8ff032008400d003bffffef6ffcfff8003000703f00bc3321084
  | 2, 1 => 0xc04e8483f31084332d8c4332d8c4ff2ffc4cfdeffb3badef6fcdff7b
  | 2, 2 => 0x703c38e8f0fff10b4fc7370f0000632c3ee8fcc3ee8fefc1ff41
  | 2, 3 => 0x300d840038008003c00b83c3173ffff10bfc45e8480000000ffffffc
  | 2, 4 => 0xffefffeffc1080ff2d8c4cff27bf3bf16bffbafef60000000038c8f0
  | 2, 5 => 0xff0ffc0330d8c0ffafff63c21706fffdef63321084fcf373f3fb17b7
  | 2, 6 => 0xffffff6fffd8c4f32d8c4fc0ff43ffefffcfc0d8400300080fc5ff40
  | 2, 7 => 0x3821606ffaffc4f3ef8fcfffffc4fffd8c4332d8c403f0084fc01600
  | 2, 8 => 0xffcf8f80300080fbcfef8
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa20c0005df3fffea8e420b77a4206a876b6fff8000b77dbdf8009296
  | 0, 1 => 0x1571bdf95789490007fffea89bdf7ff6d6922052966a80949ddfad69
  | 0, 2 => 0xfe88000fff8000fff80004882420fffffff0005bdffffdbdfb778000
  | 0, 3 => 0x4887ffffffa4204880000fe8ff20ebce4f8fffffff5df3fff6a876b6
  | 0, 4 => 0xea8e420fff8000fff80006a876b6ffff6206a80000fff9bdf1570000
  | 0, 5 => 0xfffa4201571bdffff80006a86420fffe420ea880006a876b66a86420
  | 0, 6 => 0x6a876b66a876b06a8762000000006a876b6ea8f6b66a864206a876b6
  | 0, 7 => 0xfe88000fffe420fffffffa20c0001541bd89578000814924efffdbdf
  | 0, 8 => 0x6a86420b779bdf957890022052961571bdfea8e42048824200007fff
  | 0, 9 => 0x1571bdf6a864b0a34800000000006a824206a876b6ea880006a864b0
  | 0, 10 => 0x7ff7fff00012960007fffb7780009578949b77dbdf9578949fffa420
  | 0, 11 => 0xfe8e420ea8e420fe8e420ebc80006a864b01577fffa20d296fe88000
  | 0, 12 => 0xfff80006a87620ea88000b77fffffff8000fff80009578949fffc000
  | 0, 13 => 0x7fff6a876b60007fffb60db009579bdfea8e4200002420fffffff
  | 0, 14 => 0xffffffffe880dfb7780001570949ffff6b6ddfad69b7780001437fff
  | 0, 15 => 0x6a876b66a87fb76a87fff9579bdfea8e4b06a87620fff8000ebce4b0
  | 1, 0 => 0x5cb3f27fffa4200007fb6fff80000000949ea8f6b60007ffffffdbdf
  | 1, 1 => 0xebc80009578000ea8e4206a87fffea8e420ffc8000fffe4200007fff
  | 1, 2 => 0xfffe4206bf76696a852969579bdf1571bdf0002420ebc80004882420
  | 1, 3 => 0x8008000fff8901fff8000ea88000b77dbdf9578949fff8000fffffff
  | 1, 4 => 0x9578949ea8f6b6eabe4270001bdfea8e420fff894900076b6fffed69
  | 1, 5 => 0xfffdbdfb77c0009579b4ffff894995780000000000ea8f6b60001bdf
  | 1, 6 => 0x1431b07fe8ff20ebce4f8fffe4201401b0001700df0007f20a208000
  | 1, 7 => 0xebfe4fffe8ffb0ebce4f80000096fffff209579b4f4882420febff27
  | 1, 8 => 0xebce4f8ea8c000ffffffffffffffb60db00a34d2defffd296ebcf6fe
  | 1, 9 => 0xa34c0d8fe8ff20ebce4f8fffe4f8fe8f6b6ebce4f80170049fe8ff20
  | 1, 10 => 0xea8e4206a876b61431b07ebce468ebce420ea8f620fe8e420ffff6fe
  | 1, 11 => 0x957894948824202204000ebfe4f814300002205200957894915709df
  | 1, 12 => 0xea8f62000064f8fe8ffb600000dfea8f6b6fffe4f8ffffffffffffff
  | 1, 13 => 0xffff6b66a876b0fe8f620fffedf9febff27fe8ff20ea8e42001700df
  | 1, 14 => 0xfff80dffe8ff26b77dbdf01700df1430901ea8e420ffcff2001700df
  | 1, 15 => 0x6a876b6fffc0d8fff9b07fe8ffb6b77db000006420fffff699408900
  | 2, 0 => 0xb77dbdf01700df0000000ffff6b6ffcfff8003000701700d8b77d296
  | 2, 1 => 0x8148048b778000b77c000b60db96fffff20ebce4f8ebcf6fefe8ff20
  | 2, 2 => 0x1b07ebce4f8fffe4b01431b0700076b6ebfe4ffebce4fefebff21
  | 2, 3 => 0xfe8ff206a8000001400d81431bdffff800095780486a80000ffffff8
  | 2, 4 => 0xffcfffeffc8000fffdbdf49f24ff6bf76fffffffffa208000ea8e4b0
  | 2, 5 => 0xffcfff8b74dbd8fffffff1401b06fffffff22000005cb3f277eb7fb7
  | 2, 6 => 0xfffffb6fffc000fffdbdffe8ff27ffffffffe8db00a348000fffff20
  | 2, 7 => 0x1206fe8ff20ebcf6feffffffffffdb00b77c0d80170000fe8f620
  | 2, 8 => 0xffce4f82204090ebcf6f8
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 28 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 28 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 323 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 323 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 323 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 323 then wireAt i else 0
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
  | 4 => 29
  | 5 => 80
  | 6 => 37
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf01ca787e027bdabca2403b4b63df3e09da4dab29d422715992e122095be6edf9168f25a8e79c09689ebe0fe89aa2bec7bc6bb1d758cecc85ee89e755d13b7244e5d45634c9bb8034927d9bb48a126d9485f0c5a363d14452f6795e42eb471a32b5c88271fc2eeff18f5ca8711fac71c0727722b
  | 5, 0 => 0xc27f15ccc18e71f3c153ff1fbf55ea1abb841261b96dd4f1b41bdfa3b0b0bd70a5ec9609a2fae844a2a6acac9ff28ba39a767ce799a5f2cc9972c59383550a2c7c86c4c87bf5cdb67bec798b7b51a6d874a09a9a73ad4ef97368a1d670e143926f4ea54c6d225d3e5fc73f25569419895304520852c27b054d7085b74c801b45493a5854480952b3472e25f7451038614182401c40d04a5c3f47ba243af23d9f38030bdb3760bd9936846c813610233433752c43333377313311365a317ea1062c4e5789255006621f16380d1caf6bb31ad256f217273acf0ebb1d5b0c8825600b1e2a3b09a7fd0909a642300871e9ba069d026904f932e6025dc5c7002a5a39
  | 5, 1 => 0xf6250348f2b12500f2667fe4eec56d5aee4f6296ee322970e64bff42e6495a79de42d677de3fffeadc585c29d8f0e129d861dc90c684489cc61e1820c36bcc95
  | 6, 0 => 0xfc4bc64af609668af2c3a399ee22fab7ea5995a1e0ea08dee00db7c6d5d7a2ceb61170a5b32f8d75a18c65939befcb2997d8addb97bb74b59069c14a8fd54a8787cc21bc839f2b3c6e312aad6b17bd386add4a6465d9036662f720364c8433894bb75dea49a52f423f4a3df72fe39c9c2cde55712c56ab272610100d24daf21d1e2ba0b81e29e5df16aba8830728aace001d64ce
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x8c100c8100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x100400100100
  | 5, 0 => 0x88a92a46aa812aa
  | 5, 1 => 0x868a8aa0682a8888
  | 5, 2 => 0xa210028a
  | 6, 0 => 0xaaaaaaaaaaaaaaaa
  | 6, 1 => 0x2aa
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 8 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_15 roots_15 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_31 == dom_31) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 9 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_64 : ∀ i, 64 ≤ i → i < 80 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_80 : ∀ i, 80 ≤ i → i < 96 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_96 : ∀ i, 96 ≤ i → i < 112 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_112 : ∀ i, 112 ≤ i → i < 128 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_128 : ∀ i, 128 ≤ i → i < 144 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_144 : ∀ i, 144 ≤ i → i < 160 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_160 : ∀ i, 160 ≤ i → i < 176 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_176 : ∀ i, 176 ≤ i → i < 192 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_192 : ∀ i, 192 ≤ i → i < 208 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_208 : ∀ i, 208 ≤ i → i < 224 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_224 : ∀ i, 224 ≤ i → i < 240 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_240 : ∀ i, 240 ≤ i → i < 256 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_256 : ∀ i, 256 ≤ i → i < 272 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_272 : ∀ i, 272 ≤ i → i < 280 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 272 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 280 → Z 4 i = true := (range_split (range_split (range_split (range_split z4_0 z4_16) (range_split z4_32 z4_48)) (range_split (range_split z4_64 z4_80) (range_split z4_96 (range_split z4_112 z4_128)))) (range_split (range_split (range_split z4_144 z4_160) (range_split z4_176 z4_192)) (range_split (range_split z4_208 z4_224) (range_split z4_240 (range_split z4_256 z4_272)))))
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
private theorem z5_368 : ∀ i, 368 ≤ i → i < 384 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_384 : ∀ i, 384 ≤ i → i < 400 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_400 : ∀ i, 400 ≤ i → i < 416 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_416 : ∀ i, 416 ≤ i → i < 432 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_432 : ∀ i, 432 ≤ i → i < 448 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_448 : ∀ i, 448 ≤ i → i < 464 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_464 : ∀ i, 464 ≤ i → i < 480 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_480 : ∀ i, 480 ≤ i → i < 496 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_496 : ∀ i, 496 ≤ i → i < 512 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_512 : ∀ i, 512 ≤ i → i < 528 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_528 : ∀ i, 528 ≤ i → i < 544 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_544 : ∀ i, 544 ≤ i → i < 560 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_560 : ∀ i, 560 ≤ i → i < 576 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_576 : ∀ i, 576 ≤ i → i < 592 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_592 : ∀ i, 592 ≤ i → i < 608 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_608 : ∀ i, 608 ≤ i → i < 624 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_624 : ∀ i, 624 ≤ i → i < 636 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 624 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 636 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 z5_96) (range_split z5_112 (range_split z5_128 z5_144)))) (range_split (range_split (range_split z5_160 z5_176) (range_split z5_192 (range_split z5_208 z5_224))) (range_split (range_split z5_240 z5_256) (range_split z5_272 (range_split z5_288 z5_304))))) (range_split (range_split (range_split (range_split z5_320 z5_336) (range_split z5_352 (range_split z5_368 z5_384))) (range_split (range_split z5_400 z5_416) (range_split z5_432 (range_split z5_448 z5_464)))) (range_split (range_split (range_split z5_480 z5_496) (range_split z5_512 (range_split z5_528 z5_544))) (range_split (range_split z5_560 z5_576) (range_split z5_592 (range_split z5_608 z5_624))))))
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
private theorem z6_320 : ∀ i, 320 ≤ i → i < 327 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 320 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 327 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144)))) (range_split (range_split (range_split z6_160 z6_176) (range_split z6_192 (range_split z6_208 z6_224))) (range_split (range_split z6_240 (range_split z6_256 z6_272)) (range_split z6_288 (range_split z6_304 z6_320)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 26 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 10 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 26 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_31 goal_31 := by
    have h0 : isConstB dom_31 goal_31 = false := by decide +kernel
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

end S_31

theorem low_31 : Lower dom_31 roots_31 goal_31 9 := S_31.noCircuit

namespace S_47
def pairsG : List (Nat × Nat) := [(0, 2), (1, 3), (34, 2), (35, 3), (4, 6), (5, 7), (5, 13), (5, 37), (14, 6), (38, 6), (8, 10), (9, 11), (9, 13), (14, 10), (42, 10), (43, 11), (12, 13), (14, 15), (33, 37), (35, 39), (36, 37), (38, 39), (41, 45), (43, 47), (44, 45), (46, 47)]
def r1sG : List Nat := [0, 1, 34, 35, 4, 5, 5, 5, 14, 38, 8, 9, 9, 14, 42, 43, 12, 14, 33, 35, 36, 38, 41, 43, 44, 46]
def r2sG : List Nat := [2, 3, 2, 3, 6, 7, 13, 37, 6, 6, 10, 11, 13, 10, 10, 11, 13, 15, 37, 39, 37, 39, 45, 47, 45, 47]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [47464405139970]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 5 => 4
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xcec1e1d57bde9db20feec94e058fe465
  | 6, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa0000aaaa333300003333a0a00000a0a0ffff00000000ff000000ff00f0f00000f0f0cccc0000cccc555500005555
  | 0, 1 => 0xf0f00000f0f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x431785432765432155432105
  | 6, 0, 0 => 0x432175
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x33263a9551cf30000383fcc20cf0ff4033323f0aab8c33336715
  | 0, 1 => 0xccdc0f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffe63a95510c0ffc4383fc0080f0ff103ff13f0aabbcfc006715
  | 0, 1 => 0xec0f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 9 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 9 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 9 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 9 then wireAt i else 0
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
  | 5 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd3305f71
  | 5, 0 => 0xddfd62dfd975ad84790991c93bc75c353b576e791f8672b6
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x180100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x969
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_39 roots_39 5 s ws hint
  | 1 => checkCutEntry dom_15 roots_15 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 4 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 0 = true)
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
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 7 := by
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

theorem low_47 : Lower dom_47 roots_47 goal_47 7 := S_47.noCircuit

namespace S_55
def pairsG : List (Nat × Nat) := [(0, 2), (1, 3), (34, 2), (19, 3), (35, 3), (4, 6), (5, 7), (5, 37), (38, 6), (23, 7), (16, 18), (19, 18), (20, 22), (21, 53), (23, 22), (23, 55), (33, 37), (34, 50), (35, 39), (36, 37), (38, 39), (38, 54), (48, 50), (49, 53), (51, 50), (51, 55), (52, 53), (52, 54)]
def r1sG : List Nat := [0, 1, 34, 19, 35, 4, 5, 5, 38, 23, 16, 19, 20, 21, 23, 23, 33, 34, 35, 36, 38, 38, 48, 49, 51, 51, 52, 52]
def r2sG : List Nat := [2, 3, 2, 3, 3, 6, 7, 37, 6, 7, 18, 18, 22, 53, 22, 55, 37, 50, 39, 37, 39, 54, 50, 53, 50, 55, 53, 54]
def mpG : Nat := 0xfffffff
def pool6G : List Nat := [25387937694210]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 4 => 14
  | 5 => 464
  | 6 => 357
  | 7 => 29
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfbbe5e61ef703036cfbbcf90a004e9df845c07ba825659f479dab5c9623b418159b5965952abf21d4a973ae63f220d95312c96e1196eb7f7
  | 5, 0 => 0x250e8fe2250279672454b027242293fe23ac06d5233bd76922b25769220c0fcd21dc2aed219d163e206e8fd21ec068cf1e87e6341dd04d181d40c8971c5a950c1b0ce9d91b036c2a1a5b5eb719f6a65f15ae28cd14a9551b1486021e13b6041c13586861132574d212229516121055a211a1cfc611927a6110f1d9f410d7a64f101bad780fbb1d040fa078d00f60a4d10eae125d0e60d90d0e5993040e1cb8e90e07f4520d751e1b0ce4dbd60c8e1e120c8ccfdc0b9f53600afb9ab909b7aed1093d037708bf6c3e089ae14208881aa3080fd4eb06e251ba04d7f95f043d4430033abe290246cc4501b905af017897a3010323bb00e2d93300698a1a005678fc
  | 5, 1 => 0x4b286c834b0633854b0381e64aa7bd6e4a254feb49a574a348b7ef8b48af5d5348a8bb04488a72014728a9cf4636e30245d0699245773634453857c84464b83a43fe3f314318247442f922e940e3965f40b4fd453f7164293e6c27083d7fff453d20050d3cf84aff3ca844f03c3431da390146ef38ad748c378355923767498436ce09ea36050f2a3583f288356a32e5352be3f5345eddf3344ff69f344df4d8343037f5336650243217f7b031d366d830d2d2b9304642882f2061032f01460c2de730c82cebe7b32c599ef42bcad2352b8ba1be2b5278d72871ee69282aa735280ec88127b801ee274a1f2e26d2c37226413505260cdc3225b22e8925920885
  | 5, 2 => 0x6b6c3f126a6279476a30989d6a2ca3d169c9c4ab6987f927695c9b0368768046682b9c81681c07a168111a2b67ba10b06765cd5b669a4d42653c8b0664f790eb64aece676411762e63f25c0d638cc47f6256d04c621df32a615b8a63601622d55f06a8df5d5b3ac55d10b3f05ccd382d5c6c741c5c44b3c55bc1ea825b9cbdc15aedabc05a8a3fc7597d0ce3593dac0158edd3ed58d845e6576178fd5751e74e570ef66156c63b88567cb6dc564c945e56438df5563319775629b3f4562535af54e621bd540c4f1f53984ed853458c9a53371376518c533e514045ce50f30c7e50a067ed50020ec14ee082824ed095eb4d851dbd4cf391774ba2cc374b3602d6
  | 5, 3 => 0x940885de9367956491bdccfb90321ade90203f518f4b2bce8f028b4c8e4a26098d0c9a338c46f8e98b9995088b7f76988a4af6148a2849c8885206a28844de64880a2882880798318701cd4386fc4d1886b2ffa0864426f9860eb651845a9dcb8434ec55842ec11f83e0d78383bbc38d822b93ff81f9508681b750a680cf00267f936ed37e36a1b87df8d9917de0bd8c7dc689e77d3e057f7ce5968a7cbfd4cf7c030c487bd105337a36fdbb79d197a0785acab77843df297825724277f4e050773eccab766d659075f748a375960c81744eece27335e43e71820bf470d051ed6eafe3d76e0939926da08c216d6cc1456d156df96c191d906c060c726b7d880a
  | 5, 4 => 0xc21350e4c209c611c1df1102c16f853cc0e11911c0691b3ec02c59b9c02275dbbfae3707bf750e20bd24aec9bd05d016bc713771bc1b317dbb91b5d8bb624e53bb58d893b8eb7453b84d1557b7c7f19ab77c56d2b59fecddb59c0c79b56a2eecb4955a42b43c02efb3d7163ab396c14eb2f3760db2ba4d26b157d460b0de8765b08ce0d4af5dab68af4377c3aed68da0acd33f4baca377fdac9329d5ab49fdafa9ae1726a92f92bba8cbea64a680ae8ba644f84ba52812d9a46c1a02a40601bca33974dfa31eeae0a1540c8fa05d0137a02d61569fa5681b9d95e4829d2df7a29cd8872d9b5a91a89b04e7039a065f1098967b39988db0ba96190a0395698512
  | 5, 5 => 0xdf7434f8df28c8cede4107d2de2e0fd7dde6883edd319f6adcab91a3dc5ba00ddc04ff38dba725ffdadc5238daad60e9da84f07fda6f98c2da3a6357da398ae5d9f00b22d9a8ae12d97df6d8d90d3357d851d1dfd835f070d818a8f8d73ab9bdd718b8ead699d6f8d6628a76d60cdfd1d580fe3ad56563ded4985d48d477795bd406fb6cd3ecc7c7d3cdd285d3b39ee0d393f972d297d6f4d25632a8d14c2529d1429a56d139ec44cfa1ef83cdcb7877cdb85b98cd23dc38cc82dbe2cc75e86dcc6e51bacb9cd634cad0e089ca9b2298c9dd57eac852cd3ec7be11c7c6d93878c6b26861c6763253c6123ee7c4d60b58c487d95cc346c10dc24d5e49c22c4a52
  | 5, 6 => 0xfa74912cf97d1eb1f96e662cf9620cfdf93b1d44f8340b77f7f7315cf7e1c165f7cc63a6f79fc622f75bdc30f53e49baf4dd7f38f3818d33f369ed96f3261c64f3177beaf2df37faf1ccad8cf012570cefe47fcbefde5495edc30a4eed67a374ed66e41ced60414aec37944aeb937e22eb3dd37deae8d0d1ea0248ffe9e6352ee9a86d07e8be5d17e7ecbdd7e7d28a32e79e3ee7e793b512e771acb6e76821e3e6cba475e65ea7fde5ea7228e59b5ebbe58f5a5ce5812b16e572aa0ae515a1c7e43e3e14e40a2998e3dea7a5e3677003e30ca29ee30317cbe2d9b364e2c63db0e2b6b98de1db7a85e1bfdbcde1a6dc19e17ca09de1626cf8e085f5a2df866f60
  | 5, 7 => 0xffcdf494ff753e18ff554ea1ff541501ff419536ff276191fdb93c9ffda9df5bfcfe50f2fc99158ffc792f15fc6186b5fbc0e648fba6b2a3fb68ea7cfaeab9cc
  | 6, 0 => 0x2dd1c49a2c7c9cd62b4844bd2afc17e62acabcd62aa13bac2932dee328ca3172284bd6bb27b801ee25dd97ca25cd91e9235f847f2352f7d622afdb2821ce839f2182bb76216887d120430dda1e286fb21dd04d181c0f70781b6867671b3fc8261b2a45141b036c2a196f7ac4186a9eb31831440d180b7bd41760dd5a1617511115704800153da8bc14a6b23413e4127213a671bc12bc9db911927a6110aca41e1085cab80ffabc5e0fa80a5c0e50dca60d29f7110cc71c2a0b0410e409fa3b3c08c0a32105c2aad805874d20049f74ca046f0bf60354b9ec02faf5b50259a61c02524f2001e5f44700d1709f0096414b007a1d53006f3617005678fc003c1023
  | 6, 1 => 0x5f99754d5f214d135eeb8f225ed935a35d68cb145d5db0445d0008a45cb2cf545c4907235acf0d6c5a81f5595a3bd4ed59a155e658d845e6572b65df56da9a8256baafed568436f9567cb6dc566a035456438df555bbd1f4551d18f754cfd6d55496adee53cdca9853a251f453083dc55246f9235159c67a511544f24f3d47dc4dd5ab314ae1062c49a9e3904973cb5a47cf14f8459eca2344dd4d5e44a985df44608fe2441b941343306d57422b7294416dcc4a40c6c3393f9a6a393f1df3553ed527903d7cca673d22f5d73d08c2323cdfb9a43c61b9213c111c863c031f5737b848e43570b19a355327d8336d847a3262073831d366d82f7892332e43f622
  | 6, 2 => 0x811e803b8092c707802b286e7fe3eaac7fcce0a17fb17ead7f8e40077e36a1b87df95a5e7df8d9917dc654b37dac210e7cb261947c89c1b17be4219c7b7b47137ac3fa8c7a847ae57a37419579ebcb4579d197a0792c266a790761c878d1490b7878b005783eeb3e7824b7997806679a75f748a375a9ceb274e14ff774c71c5273a322927325903172c2b7ec6ff792896f7eb70a6edab9be6ed249926ebff4bb6e2182756e0939926e01e2966de3f2776ddf7d246beba3996b8b26476a627947696d904e68c866b268111a2b67d0cec266643a24659306e06553873964ee17b563f25c0d63e626d963cc237f63069edd62457c0660888b92602887c15fd736de
  | 6, 3 => 0xab525bfcab07f9e6aa84bb06aa8483f1a974081ba912d827a9108defa806a7bba6bd2373a6a2efcea60ddcc0a542467ea52812d9a46c1a02a3f876e6a2fe7ee7a13b8999a0dd3c66a0d74f139eda41989e5364229b4be6c19adf2fac996aad23990c61559553c75a954c8cce9519b07394a79c29941ee1eb93679564928aab7392645f0e91f62c13910e8eb590e9821990aa02728fd40b788f79c49e8f3cef368f1cbef18f028b4c8d251d198cef5f288c8478018c5f2bff8c3a9fe38bf2a1508ad5df288a5d2de18a3b609887ac813386b2ffa0869f6fdc863cd90785a99e14856379f18544b8f784f7d11f84d010b8842ec11f82112b268202ddc981b750a6
  | 6, 4 => 0xdf866f60de1e2226dd1e0fa6dbfaeb30d9d115ebd9c7a2bed8f9f269d8b524c4d7dd32b9d76890fed75302a0d70844bdd54afb05d3806238d3461684d33328e8d32be2dfd2bf3f61d1707197d1024eedcfc39190cf4fe8d5ce7d3e72cc65f649cb1e7674ca9841a6ca21c25cc65f6010c635aae5c5933e73c53e9485c4a0223fc4478df3c224e873c1ead472c1d0a0cdc1bbf05bc1975700c16b656ac0aa4293bf98b147bf6f1de2beed521fbeb385e3be98f3a0be4f6e8cbde63789bc5f6c20bc45387bbb232ffcba7ef3f2b9d46f75b9c2216cb710b62fb437223bb2329125b1913521b14e5d99b0102358afbb20acaf4f0081ae08dd4bad92100dac3a71be
  | 6, 5 => 0xffcdf494fea998f5fe41c9c5fe3581f2fcc6ecd0fc6186b5fc39995ffb295814faeab9ccfab4a6aefa7716b0f93dd9c5f8c743faf861e2b8f7570b67f2ad2002f0ed9ce9f0447a19eff69d78ecb5009bebabc705eb919360e9d907e1e9a5e9c5e96d8581e80e2744e7e4b306e7878000e758b1cae6a16543e5da9ff9e590b258e55b1352e540dfade3e3d251e25e28a0e0ba0062
  | 7, 0 => 0xfc6186b5fab4a6aef7570b67f150752ed8f9f269d1cd36f1bf98b147bef1a836ba2e0454a5e2e6eba3f876e6963660d17af1d1cd6e21827567d0cec255bbd1f444608fe23ed527902932dee327b801ee236d2b7b2352f7d61249c6e811927a610f1467160ed4e76f0322b61c0259a61c003c1023
  | 8, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00000000ff000000ff0000f000f000f000f099009900990099f000f000000000cc000000cc0000aa00aa00aa00aa00000000cc00cc
  | 0, 1 => 0xbb00bb00bb00bbbb003300bb0033a000a000a000a0cc000000cc00cc66006600660066ff0000000000ffcc00cc00cc00cc33003300cc00cc
  | 0, 2 => 0xaa00aa00880088aa005500aa0055cc00cc00330033aa00aa0055005555005500aa00aacc003300cc0033ff00ff00330033ff003300ff0033
  | 0, 3 => 0xaa00aa00a800a80f000f000f000f00000000ff00ffee00ee00ee00eeee00cc00ee00cc55005500550055f500f500f500f5ff003300ff0000
  | 0, 4 => 0xf000f000f000000a000a000a000aff00ff00cc00cccc00cc00000000f000f000c000c00000ff000000ff33003300330033ff00fc00000000
  | 0, 5 => 0xff000000ff005588000000880000bb00bb00330033f500f500550055f000a000f000a0e000e000e000e0ff00ff00ff0000ff00aa00000000
  | 0, 6 => 0xe000e000c000c011001100330033f500f5000000003300ff003300ffff000000000000ee00ee00ee00ccaa00aa00aa0000ff00aa00ff00aa
  | 0, 7 => 0xff000000cc0000f000f000f000ffaa00aa00880000cc00cc00880088aa00aa00000000ff000000aa0000b000b000b000b0ee00ee00cc00cc
  | 0, 8 => 0xaa00aa00aa00a0f000f000fa00faf100f100f100f1aa00aa00bb00bbff00ff00aa00aaf000f000a000a033003300ff00ff0a000a00000000
  | 0, 9 => 0xdd000000dd0000ff00aa00ff0000a000a000000000550055004400448800880088008855005000550050f000f000f300f344004400cc00cc
  | 0, 10 => 0xaa000000aa000000005500000055a800a800a800a8f000f000f500f5ee00ee00000000ff00ff0055005555005500000000ee000000ee0000
  | 0, 11 => 0xff002200ff0022ff00ff00cc0000dd00dd00dd00dd44004400440044000055000000ff0e000e000e000eff00cc00000000a800a000a800a0
  | 0, 12 => 0xff005500ff0055ff000000ff00ff00000000ff0000ff00ee00000000ff00ff0011001155000000550000ff00ff00030003aa00a000aa00a0
  | 0, 13 => 0xcc00ff00cc00cc0f000f000f0000000000000000ff55005f0055005ff500f500f000f00000ff000000000000cc000000ccfc000000fc0000
  | 0, 14 => 0xaa00aa00aa0088f000f000fc00fca000a000aa00aaf500f500ff00ffff00cc00ff00ccff00ff00ff00cca000a000ff00fff000f000ff00ff
  | 0, 15 => 0x2200220022002200000000550055ff00ff008800880000ff000000aa57005700570057f000f000c0000003000300ff00ffff000000ff0033
  | 1, 0 => 0xf000f000300030f400f400f400f400000000ee00ee00000000fc00fc0000ee000000ee55005500ff00ffff000300ff000377007700770077
  | 1, 1 => 0xfc00fc00000000ee00ee00aa00aaff00ff00550000e000a000e000a0aa00aa00aa00ffee00aa00cc00000f000f000a000aff00ff00aa0000
  | 1, 2 => 0xf500f000f500f0a000a000800080cc00cc00ff00ffff008800ff0000cc008800cc000033003300000000ff00cc00ff0000aa00a800aa00a8
  | 1, 3 => 0x54005400540054a000a000a00000aa00aa00ff00ff00000000aa00aacc00cc00cc0000f000a000f0000011003300110033f000f500f000f5
  | 1, 4 => 0x3300000033000000000000330033cc000000ff0000ab00ab00ab00ab550055005500ff0f000f0000000055005500550000fe00fe00000000
  | 1, 5 => 0xff000000cc0f000a000f000aee000000cc0000aa008800aa0088f000f000ff00f00000330000003311001100ff00ff55005500770077
  | 1, 6 => 0xaa00af00aa00af0000fc000000fcff001100ff0011f000f0005000500f000f000c000c11001100110011a000a000f000f0e000e000000000
  | 1, 7 => 0xaa00aa00a000a00000aa000000aaff00ff00fc00fcc800c800c800c8fa00f000fa00f0fc00fc00fc00fcfa00fa00fa00faff00f000ff00f0
  | 1, 8 => 0xff00fc00ff00fcff00f000000000ff00aa00aa00aaff00ee00ff00eeff00ff00ee00eef300f300f300f305000500050005ee00aa00ee00aa
  | 1, 9 => 0xfa00fa00000000fc00fc00f000f0ff00ff00ff00aafc00f000fc00f0ff00ff00f000f0ff008800ff0088f800f800f800f8ff00cc00cc00cc
  | 1, 10 => 0xff00ff00ff00f0cc00cc00c000c088008800000000ff00ff00fa00facc008800cc0088000000000f000f03000300030003fe00fe00fe00fe
  | 1, 11 => 0xff00fa00ff00fafa00fa00f000f0ff00f000f000f000000f0000000fcc00c000cc00c0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x7050916406051501406050914406050913407051201411030201407100f0d407060e0d406030c0140706050b40a0509014060501084070605044030201004
  | 5, 0, 0 => 0x62309011d52928050901507062701215100501211d50706091a265250624010d507230901225071001211e520060509015070605091f50902011e1d50710051c0150706051b1a5071909020150718050901507060509175
  | 5, 0, 1 => 0x70619012152933050931507060532315062b09011d52906030121529300309015030901221d5062a09011d507090201265072f05090150706090d2e50706052d0150701211e22507062c09015072b0901225072a0901225
  | 5, 0, 2 => 0x7063e090150710050901507270901225070605093d50605093c3b5073a09010d5070639012150706031b015250623240150706383701507060501365070635091a50705091a345070605012150601211e1d5050121221d5
  | 5, 0, 3 => 0x64609011d5070645090150703090134507060509445430642093b50603090141509011e221d50706090140507190901225073f05091a529030901225062709011d50706050c01525070502015070601212650706090f0d5
  | 5, 0, 4 => 0x709020d1a5074e09014d506051b011d5070605094c5070609310d507061c0d4b5430605383b5070605094a507061b011e5060509011d50706490901507050134215061909011d50706050148507060509475073f0509175
  | 5, 0, 5 => 0x73f0501215074e05091a507050902585070509575650705090255507065409015073f0309015070605384b5293309010d5060901261d506051c534b52506052401552060509515070550091a507054f091a507090126225
  | 5, 0, 6 => 0x70509026050702010d21507035009015075f05090155e030902015070638010d50706055d5c51106030901507060d1a215050901341d507061c2a4b5070509015b54306093b0d5070901341e5070609015a559060309015
  | 5, 0, 7 => 0x30901226a50709010d6950768050955507670509625074e050957566050901655074e030901564060509015073f09011e56306050901511070502015060538530150706090d625070550012156106050901507060555215
  | 5, 0, 8 => 0x706056f015070609016e52906030931506090d1a1d507060560215330509016d50706570d215073009570d5070605096c507066b0901507090d1a22507100502015070627093153f0509011d5060553094b5074e0501215
  | 5, 0, 9 => 0x77305021a5060509551d5720705020150902010d1d5060901711d5070509021a5071909021a5075009011e5253f0524015065309010d5070605093150670091a1d50706051c4b507062a094b52933270901507050955225
  | 5, 0, 10 => 0x60901751d507010d21225430605093b507302b095750706740901507062c091a54e0509011d50502011d005070605320150706090d5c5074e09011e50705090217507051c01695700902011d50710010d215055009011d5
  | 5, 0, 11 => 0x70509017c507060538015070605097b5077a09020150605090179507060309175060509601d506010d211d50778050901506532a090150706051a215070605097750609570d1d50706191a215067609011d507050960225
  | 5, 0, 12 => 0x66060309015070509023d5070509016950706090d805250705021a50706050f7f5071005091a506050924175076805091a507050201215077303020150605093b7e57d0605093b50718050121507060517215067001211d5
  | 5, 0, 13 => 0x7061b010d50605091a1d507067009015070609171e507050917225700901221d5060509018450619091a1d5070509018350733050931509010d221d50705091a2250719091a225250705021754306050982507810509015
  | 5, 0, 14 => 0x7060f0d21507060901895250703020150706051c80507100501215730502011d5880603090150706870121507100309015050902011d50768050121507068609015060509171d5077302011e50605530901506050901855
  | 5, 0, 15 => 0x7060509905060501211d5068f05095550709010d345074e050931506058e093b507050121225250524020158d0605091a525060524175078c09020150706050e015070605098b507051c504b5250605241a507058a09015
  | 5, 1, 0 => 0x70646090150710050f0150709020d4b506050c011d5073f09010d5250502011d5434e05093b525060553015100509011d5250702011e525060324015680509011d591060309015071009011e5073a05091a5060309016d5
  | 5, 1, 1 => 0x7060d4b215250624011e525052401225075009010d507940509015073f2309015075f0501215073a05012150705099301511060301215073a030901507066b091a511060501925050901221d507061909015074e0538015
  | 5, 1, 2 => 0x603099b015074e9a0901507060501995070638014d5880605093b5293305091a505535009015068f05091a5074e09010d507069809015070697091a5070609179650705090231507051c024b54306093b4d506059501005
  | 5, 1, 3 => 0x7420902015070309021a5073005093153a0509011d5070605381a5430509023b507502a09015070605099f5070603093150706031c4b5073a09011e5070609319e50605099d9c5070642091a5070635090158f050902015
  | 5, 1, 4 => 0x7090201a250509a5011d529330501215068f050121507060509a452933030901507060509a350705380201506090d4b1d50706091aa2507060509a15070605381750705021a21506a0050901507090d4b22507060531215
  | 5, 1, 5 => 0x70609311e50705093122507061c4b1e507051c4b2250706033801507060509a8507056f01225070642012150706031a2158f6805090154306053b21507100501a75060309016a5430603093b507050201a650705091a695
  | 5, 1, 6 => 0x7050201aa506050901a95077302010d507060509585060509311d5060553091a506051c4b1d50703020121507060901715250705013450709021a1e5060309241a525060501415070609170d506030901005070670091a5
  | 5, 1, 7 => 0x7280509575070309016950705020100505530902015070623091a50710051a215293309011e58f0509012250309240201507060121a25060538240150509021a1d506ab09011d507700902015070686091a5073a05093b5
  | 5, 1, 8 => 0x5e06030901507062b091a50723090201507067609015074209012250703091a2250706090175507062a091a5070538ad01507062309175070609ac0d5070501216954306093b1e54305093b22506052401a65074e0509015
  | 5, 1, 9 => 0x7067001215072a0902015070638011e5070538012250706054bb2507300557215064209011d50603091a1d50706051c175060901b11d50653b00901507061a211e507050901af507051a2122507060901ae507300309575
  | 5, 1, 10 => 0x7062301215250702010d5060901a21d5071009010d507100301215050201211d507060901b35070901a222506055301215030902011d5060538011d5070201211e50603240121506035309015072b090201506051a211d5
  | 5, 1, 11 => 0x7050901b65290603091a5073009571e50727090201507062b012150703012122507062a0121506230924015050901691d507b5050901507091a1e225250705500150706b4091a50709011e695070627091a50706051cac5
  | 5, 1, 12 => 0x67009011d52903090201525072302015073a4209015065309011e505530901225300509571d5433a05093b503092401225060301211d507060509b75070605091a506091a1e1d505091a221d507700901225070619091a5
  | 6, 0, 0 => 0x70605093b4b60706bb05090165e070509020160706ba0509556000773050201507060538013b60706059509016000705090201511070605090160706b9050121607060509017e607b80605096067d0706050901607051c090201600070605091750730060509016
  | 6, 0, 1 => 0x7b80605091a60706050901bf67207060509016070609013b0d607b90509012260705090122be6000706050121507063305091a6bd0706050901607050901226a60706051c0121607060509bc0160706031c0901625070605020160706050901ac60710060509016
  | 6, 0, 2 => 0x7061c09011e607051c09012260706c205090160706050901c160025070502015077305090201607b8050902016060509011d0060705c00902016000710050901507060924010d62907060509316000768050901506b90509011d6070619050901607730605091a6
  | 6, 0, 3 => 0x7067009011d607c5060509016077306050121607c4060509016070609010d1d607b8060501216070605090121607730603090160706ba05091a600060509011d5070633050121606051c09011d6070633030901600070509012250706058e09016c307060509016
  | 6, 0, 4 => 0x7060509013b60706ba050121607730609011e6077305090122629070609010d607b8050901226076606050901606330509011d607063309011e625070509020160706050901b26250706050917607060509019c6002506052401525070605091a607ba050902016
  | 6, 0, 5 => 0x43070605091a6880706050901607c7060509016250605092401607060509021a6070605090f016000706090d4b52507060501216070605092401607ba680509016070609010d4b6250706030901673060509011d6b8060509011d600073a050901507c6060509016
  | 6, 0, 6 => 0x7300605091a625070609011e600070605093152507050901226000706051c4b507060509011d607060501217f607060509013160706051c014b6430705090201606ba0509011d60706050901826060509011d6560706c9050901607c806050901607ba050901226
  | 6, 0, 7 => 0xcb07050902016002933050901500068f0509015290706270901607910605090160706cc050901607060502012160730050902016070605099d01625060509011d6070603090201607060509016d6cb070605091a600070509021a507050902011a607ca060509016
  | 6, 0, 8 => 0x730060309016070605091a226000706051a2152907060509016070605011a21600070603091a507060509571a6070605090169600430605093b507060309011a60728060509016430706050121643060509013b64307060309016cd070605090162507060524016
  | 6, 0, 9 => 0x706055d0901606050902011d606700509011d60007060901a250706ce050901607060902011e6cb07060501216076706050901607060509014b6000705020121511070605012160706051c094b607061905091a6073006050121600070309020150007060538015
  | 6, 0, 10 => 0x706030121507060501572160730050901576000706091a1e5000705091a22543060509011d607061c09010d60706050901516074e0509013b6070609011a1e6070509011a22607060309015760007050901695071006050121643070609011e64307050901226
  | 6, 0, 11 => 0x706d00509016cb07050901226070605099b01600070902011e506051c5309016070605091a2160006030924015000605091a1d50706050121226000706700901507300609011e607300509012260706cf0509016060509011a1d600073005095750706030901226
  | 6, 0, 12 => 0x6ba8f050901607061c2a0901652070605090160706050901a66000710050121507060509015c607060509d301607050902012160706050901d260706050901d16cb060509011d606059509011d600050902011d530060509011d607060538090160006055309015
  | 6, 0, 13 => 0x70603090121643070605093b643073a050901600060309011d506050901571d6070609011e226070605090192607063309010d600070601211e50007050121225290733050901607068f0509016000703090122507060901571e6070609013b4d60706c20501216
  | 6, 0, 14 => 0x706050901d56000709011e22507050924020160706050901806071005090121607050902013b607060509241a60706050901006d407060509016070605093b1a60706050901be60706050901aa607730609010d606050901221d600060501211d507060509016a6
  | 6, 0, 15 => 0x7060509d601606050901211d6070605013b216000706051b015070605093b576070605093c0165e0706050901607060309013b607060901211e60705090121226077306051c016000609011e1d500050901221d500070619090150706051c090160029060309015
  | 6, 1, 0 => 0x70509013b2260007050901345250706230901607cc05090201607060509015664307064209016060509011d9c607050902011d600070609012650706050f012160706052401216070605530901606050924013b625070609010d60706030924016070605091a1d6
  | 6, 1, 1 => 0x29070509020160706051b0901607060924011e607050924012260706050901d9607060509d801607060501211d6060509013b1d60773060509016250706051c01607060309011d6070605c009016d70706050901629070605091a666060509011d6070609013b1e6
  | 6, 1, 2 => 0x7050901221d629060509013b6000706090d1a52907060309016070609010d1a6070605091a516074e06050901643070609010d600073f050901507050902014b60706055d091a607060902010d606050924011d6070605091a62607670605091a6070605094b1a6
  | 6, 1, 3 => 0x74e05090150605099d011d6070605091a5c60706050121a76070605014b21600070550090152507060509016000706050955507051c500901600070902010d507060309014b6070605090155607300609010d62907060501216070609011e1d62907300509016
  | 6, 1, 4 => 0x70509014b22607da06050901629060509011d607060509017f607060509014160730062b090160007060509605070609010d226000706010d215070605090160600070609570d529070609011e6290705090122607060901570d6070509012269652070605091a6
  | 6, 1, 5 => 0x70605091a50759060509016070605012192600070619091a507060509011a60706051c091a607061909011a607dc060509016000709010d225430706050901607b905090201607067005090160706db0509016060509014b1d60706b905091a6070609014b1e6
  | 6, 1, 6 => 0x67009011d50706050901176070609010d21625073f0509016000609010d1d5
  | 7, 0, 0 => 0x7060509014b6290706050901607060509011d6070605092401607060509013b6070605090121600060509011d500070609011e500070509012250706050901226000706050121500070603090150706050901576cb0706050901600070509020150730060509016
  | 7, 0, 1 => 0x70605091a507060509011a64307060509016070605090201625070605090160706ba0509016077306050901607b8060509016070633050901600070605090150706051c090160706b9050901600070609010d5
  | 8, 0, 0 => 0x7060509015
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 52
  | 8 => 44
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff0114fc0fe08c38f3e0f4cde39c380100300ca08385eada000ca08
  | 0, 1 => 0xfcdfefbfc9feeb000e2c0300ca080b321c6fc000e3336cb1ccc9ca08
  | 0, 2 => 0x385ca183baeb2d33635f73851431c7aebce309caebfff35f7fc9feeb
  | 0, 3 => 0x385ead83c70c1f000feeb3b7ebde3b6eb1cc7a1525c7af7e5fc9fe08
  | 0, 4 => 0xc38f300385081afffcb1c3360114c38c30003f01f7cc934e3ffe0114
  | 0, 5 => 0xfc0fe29300ca08fcd34f3c7a1525c00f2c0030e3c0fffff1cfc50010
  | 0, 6 => 0x30c300c4834e3c7a0104cff35f7fc000003b7eb1c385ea18fc5feda
  | 0, 7 => 0xfc0ca08c38f3e3385ca18336cb1c3850010fc0ea08c08f2e03b7cb1c
  | 0, 8 => 0x385ead8c38fbeac78f7e1385fefbfffebdec38e3c0cc9feeb3850010
  | 0, 9 => 0xf40de08fc5fe180000000c7a0104304ca18c781520c38f7e3032cb0c
  | 0, 10 => 0x380ea0803a0125304ead8c38f7e13b70114fff1535c7a0104380ea08
  | 0, 11 => 0xfc1fecafffcb1cf7edf3d032010403a01e7387081eff60114300eac8
  | 0, 12 => 0xffaff2dfc0feeb000fe08ff70114fff1535c401400fff0517380eac8
  | 0, 13 => 0x33fcb1c3c70c1c00000e3c7f1537c7af3e403f01140360114f00fa08
  | 0, 14 => 0x385ea18c38fbe8000eacac7affefff6ff1cfffff1c000feebc38ffeb
  | 0, 15 => 0x8120c20001421fffcb1c03f01d6cfb1527c38c3000c1feebfc0feeb
  | 1, 0 => 0xc3831e0c3af3e4000eaca000fae803701d6c7affeffc1fe0bcfb35e7
  | 1, 1 => 0xf3e01143b7ebdefff1514000e2c0385eafb385ca183c7081efffeb1c
  | 1, 2 => 0xc78f7e0000c200336fffffc4fe18304ca18cc90000ff6ff1c384ead8
  | 1, 3 => 0xc3a1124000e200385fefb000eaca336cb1cc00f200c4914e3c3af3e5
  | 1, 4 => 0xcc0340000034e3300fe083c5eedbc7a15e73c70014c7a1504fbf0114
  | 1, 5 => 0x3f01143c50c1a380ca08384ea18c38ffe800900e3c48feebc7a35e7
  | 1, 6 => 0x387eadf03e01f4fc8fe29c3811203c7081cc481421000f2e00300100
  | 1, 7 => 0x385e2d000500d2ffffbfc334cb18fb8fbe8f3efbfcfbdfbfaff8ffe8
  | 1, 8 => 0xffefffcff80100fc5eadaff7ffdefffebdecf9f7e30420405385eada
  | 1, 9 => 0xfbd0110f3ef3f4fffffdef38fbe8ffff3f4fc4fe18f3cfbf8ff6cb1c
  | 1, 10 => 0xffffffc336c3143040010ffffbfe304ca180000c0b0c10403fbffbfe
  | 1, 11 => 0xffdfffafbdf3f0ff8f3e00070017330cb08
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffa080fe2fc00ebdf3e0214825aebda080b62dc0069da2da0005f7f
  | 0, 1 => 0x69da2da689a08069da2c0b62df7fdeb7da5fe2a37fb76df7f4897fff
  | 0, 2 => 0x69da2da680a125b76800069dfda5962025ab6bdc80fffa080febfc80
  | 0, 3 => 0x69da2da1420c1f0005f7ffffffffff6ff7f9625d25fffffe5febfc80
  | 0, 4 => 0xebdf080000001afffffffb768000ebdf3e001d03ff4892080fffa080
  | 0, 5 => 0xfe2fd25200800069da080ffffda5ebdf2c0ebdf3e0ffffc80fffa080
  | 0, 6 => 0xebdf3e00000000fffa08049d23fffe2a000fffffff69da080ffffeda
  | 0, 7 => 0xfe2fc00ebdf3ff69da080b76825a69da080fe2a00069da2c0fffffff
  | 0, 8 => 0x69da2c0ebdf3faebdf3e069da2dafffa2daebda2c04897fff0000000
  | 0, 9 => 0xb62dc00ffffc8069da0809625d25214825a9625d20ebdf3e09625f7f
  | 0, 10 => 0x680a000000012569da2daebdffe5fffa080ffffda59620000fe2fc00
  | 0, 11 => 0xfebfc80ffffc80b76df7f9625d25000037f1420c1fff6a00069da2c0
  | 0, 12 => 0xfe2fd25fe2ff7f0005c00fffa080fffa0809625c00fffa08069da2c0
  | 0, 13 => 0xb7fdfff1420c00000037f9625d3fffff3e001d0080014037ffe2fc00
  | 0, 14 => 0x69da2daebdffff69da2dafffffffff6ff7ffffffff69dffffebdffff
  | 0, 15 => 0x48920800005d25fffa2da01d02da9625d25ebdf0800005f7ffe2fc00
  | 1, 0 => 0xebda080fffffe50005f7f0005f7f01d03ff9625f7ffe2fc00deb7da5
  | 1, 1 => 0xfffa080fffa2daffffc80ebdf2c069da3ffffffc80142001afffa080
  | 1, 2 => 0xfffffe069da2c0b76df7fff6fc00b76dc004892080ff6fc0069da2da
  | 1, 3 => 0x9625d2569da08069dffff000025ab76dc00ebdf0800090080ebdf3e5
  | 1, 4 => 0x48020000000000b62dc0069da2da9625f7f14200009625c00fffa080
  | 1, 5 => 0x1d03ff1420c1afe2fc00694a25aebdffe000900800005f7f9625d25
  | 1, 6 => 0x69da2df01d03fffe2fc00ebdf1a01420c1f000000069df3e0ebda080
  | 1, 7 => 0x69da2c001d02dafffffffa34d37aebdf3e0fffffffebdf3fafffffe0
  | 1, 8 => 0xffffffffffa080fffa2daffffffffffffffebdf3e01420c05ffffeda
  | 1, 9 => 0xebda080ffff3e0ffffedafffffe0ffff3e0ff6fe5aebdf3faff6ff7f
  | 1, 10 => 0xfffffe0b76d3602148000ffff3fab76de5a0000c1f0000000fffffff
  | 1, 11 => 0xffffffaebdf3e0ffff3e0000001fb76df60
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 28 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 28 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 221 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 221 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 221 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 221 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 10 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 188
  | 6 => 155
  | 7 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x601e2a465fc4b3415f214d135ef7f2b45eeb8f225ee665c65e2317735de73fc95cfe866e59232f3d573a180d5725de1957066707563f6954517ea54c50b9002b4fbf1e6f4ea5e27649c7bb3149c6ff0849841e57451f143f44dd4d5e4231847d4207718941e6a4ef418c2a683f9a6a393e4624383b7902e13b5db95e3a5b975c39fd607633fa7a042f22d5d72c1b4d0e2b66a2db2815916327f494dc2697b06525dff1a22425c285236d2b7b2352f7d61e3727311e2da31e1c18706718ab0a551831440d176902e41635af2f14aae8070f9514680f1467160db5e4a00c6c00250ae500af0a16086d0872f20406fb4322046f0bf60259a61c015ba87a0087c73d
  | 5, 1 => 0xa0dd3c66a0610c409e5edf6e9ceb4dcc9ac725729802b98295eb9fa195bb889d94cf060b9471df0e916a2f6b90e982198f8c825e8f1cbef18d8b89ce8d82742d8d0525538c8478018c479de689993957895626538767e8748732770f8660ed79826a125a825ce2408162c43880b7ab8b8085bea27fe9b5387fe3eaac7f8e40077f47ebde7df7d8287be4219c7b44a7de7b26855a7af1d1cd7ac3fa8c7a33f4f379ebcb45751d7a417101a02e70b8702970b27d536ff792896c6dc0076c375ab36c0bd3996b8b2647695b9b0768bfa94c66b70d036613b432659c91b3659306e06511c49064898cfa63c2382f6300c343628dfc446243048961afc0da61039b11
  | 5, 2 => 0xfcc6ecd0fa81412df9c6a3c5f861e2b8f814f39ef4e43a9bf3485f3ef2af764af141aa86ef18f161eec746bdee1ca843ed402eefea623ca5ea324f5ee946fc18e7878000e6a16543e6800c21e63755a9e50ca78fde693fc4dc7e75c1dc75d3b2dbdd0898db15d7a1d9c7a2bed9808ff9d8b524c4d8a1c139d8a1bf30d76890fed743b641d1707197cc7ec2d7cb1e7674c968eaebc81d0f4dc3dbe2e6c281578ac0912a16bd3895d6bd33dacfbc966ae2bbc0772cbb232ffcbad3905db1913521b0e96bdcb0261a32adc40fa6aaac672faa8483f1a9fff9b7a9c47264a8d66ea8a824ae4fa5e2e6eba542467ea2fe7ee7
  | 6, 0 => 0x6b4ba6a06b454bb36adaf0ae663d2296659c91b3650a9fb563a4733160769a715f12804e5996289b588575b05798c2a257227ddb5627daf54f577b814e181c254a5d5456479e5ac5446534ef3e5066413c7becc63b4c0d783afeb71c3aa3c6ac39f23b4437f33d3e379e153f36a95e29362910ed342935c632abd2bd3135faf82e91394b2b02e9f02823286126f831bc2659db28236d2b7b1bda94ab183709d616a4c38515f3423f13d1ffbe13c0a5611376847512c3ee3b128b312f1249c6e80fe011240f9514680f1467160ed4e76f0893e0840728131f0690be3f066ea6de03f2196303de45710322b61c021182490176ab710087c73d00804d260011d4d2
  | 6, 1 => 0xc7af0354c5095a34c0df46cbc053fe06bfb70f65bfb5a7e5bef1a836bb2ae187ba2e0454ba154586b8d0b775b7d210b6b4d44326b1452999aff00714aeadde77aa19ff0ea82ef62ba6dc21d3a5e2e6eba3c9ec13a2103d099e3895129ceb4dcc997e9dea970843d39661eed3963f7cf2963660d19553dd509469fc6f94009318929fd01e92096e9e91225c208ffb421a8dfb50e08dacba298d8b89ce8c479de68c44f85a8a68fb8787e8588e8767e8748603f16f82d09a5982092a6e81ac4a3180acfaac7cd87af27af1d1cd744373fa704b57ba6fbbb0286f149ea96ec086196e98fec86e1b257b6d263ee76d23998e6cf22bba6c5436476c172eb56b56a610
  | 6, 2 => 0xff793b59ff67e0fcff3c613eff1c5b1cfa5cabccf365db08f3485f3ef2d8ae04f283035ff150752eede69525edb8bde4ece08e9dec090fb3e114841cdfe6ef12df4f67d6de7fe99fdcae0ac0d891550bd887ca38d831a0fed7593dc1d1cd36f1d071de20cf6ea2c1c8be71d0
  | 7, 0 => 0xede695259661eed382092a6e2659db280893e084
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x4101c91010a101c41010e1010610184101021018010040101000008010100001
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x69087322260225206252000040322210
  | 5, 1 => 0x222798616002532160258a3243822012
  | 5, 2 => 0xa277071589a20976642450510942220
  | 5, 3 => 0xa20062265b884706aa0200b008692269
  | 5, 4 => 0x32761502692a8231a20005392720208b
  | 5, 5 => 0x83ba250279856a441793c2192623
  | 6, 0 => 0x200000282ba022220002022508070000
  | 6, 1 => 0x20200620571000026050000000282202
  | 6, 2 => 0x272202002800a600050728222070000a
  | 6, 3 => 0x2222300002800a00020000260
  | 6, 4 => 0xa00a02069207522006005000202
  | 7, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_39 roots_39 5 s ws hint
  | 1 => checkCutEntry dom_51 roots_51 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 14 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 14 0 = true)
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
private theorem z5_368 : ∀ i, 368 ≤ i → i < 384 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_384 : ∀ i, 384 ≤ i → i < 400 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_400 : ∀ i, 400 ≤ i → i < 416 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_416 : ∀ i, 416 ≤ i → i < 432 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_432 : ∀ i, 432 ≤ i → i < 448 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_448 : ∀ i, 448 ≤ i → i < 464 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 448 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 464 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96))) (range_split (range_split z5_112 (range_split z5_128 z5_144)) (range_split (range_split z5_160 z5_176) (range_split z5_192 z5_208)))) (range_split (range_split (range_split z5_224 (range_split z5_240 z5_256)) (range_split (range_split z5_272 z5_288) (range_split z5_304 z5_320))) (range_split (range_split (range_split z5_336 z5_352) (range_split z5_368 z5_384)) (range_split (range_split z5_400 z5_416) (range_split z5_432 z5_448)))))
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
private theorem z6_352 : ∀ i, 352 ≤ i → i < 357 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 352 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 357 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160)))) (range_split (range_split (range_split z6_176 (range_split z6_192 z6_208)) (range_split z6_224 (range_split z6_240 z6_256))) (range_split (range_split z6_272 (range_split z6_288 z6_304)) (range_split z6_320 (range_split z6_336 z6_352)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 29 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 29 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 9 := by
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

theorem low_55 : Lower dom_55 roots_55 goal_55 9 := S_55.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(0, 2), (1, 3), (34, 2), (19, 3), (35, 3), (4, 6), (5, 7), (5, 13), (5, 37), (14, 6), (38, 6), (23, 7), (8, 10), (9, 11), (9, 13), (14, 10), (42, 10), (27, 11), (43, 11), (12, 13), (14, 15), (14, 30), (16, 18), (19, 18), (20, 22), (21, 29), (21, 53), (23, 22), (23, 31), (23, 55), (24, 26), (25, 29), (27, 26), (27, 31), (28, 29), (28, 30), (33, 37), (34, 50), (35, 39), (36, 37), (38, 39), (38, 54), (41, 45), (42, 58), (43, 47), (44, 45), (46, 47), (46, 62), (48, 50), (49, 53), (51, 50), (51, 55), (52, 53), (52, 54), (56, 58), (57, 61), (59, 58), (59, 63), (60, 61), (60, 62)]
def r1sG : List Nat := [0, 1, 34, 19, 35, 4, 5, 5, 5, 14, 38, 23, 8, 9, 9, 14, 42, 27, 43, 12, 14, 14, 16, 19, 20, 21, 21, 23, 23, 23, 24, 25, 27, 27, 28, 28, 33, 34, 35, 36, 38, 38, 41, 42, 43, 44, 46, 46, 48, 49, 51, 51, 52, 52, 56, 57, 59, 59, 60, 60]
def r2sG : List Nat := [2, 3, 2, 3, 3, 6, 7, 13, 37, 6, 6, 7, 10, 11, 13, 10, 10, 11, 11, 13, 15, 30, 18, 18, 22, 29, 53, 22, 31, 55, 26, 29, 26, 31, 29, 30, 37, 50, 39, 37, 39, 54, 45, 58, 47, 45, 47, 62, 50, 53, 50, 55, 53, 54, 58, 61, 58, 63, 61, 62]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [65125579096578]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 46
  | 6 => 758
  | 7 => 1250
  | 8 => 301
  | 9 => 21
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xfadf2db3f0b89d84edaca4a6e1e2ea60e1656550e1262e87df092518ddb5b907dd1a5b1cd4ab8b88d0c8e70ac76c7d6bc41a3223b7bad9f3b434601db11f9b36adf57aeea7e2ec0ba798be06a6cc712fa08a055b836090af7b5365da77cb72c477c0c6b572488fa57209c5e570866e196bfb22506bcedebf6100b81b5f77576d5a28175a534e837447c492f24482e2533d4f6ad736915c6e36250ec823c528b2211e4b261ede97f31843770c16b6fe42069bb40600a4c504
  | 6, 0 => 0x15458b5f15268f3614d95959146a442613b89a371266ee2a1204e72a11c6165511c2ca8e1171be9011598431110c79011045723c0f5b56a20f3aec1d0f30aac10ea10fd80e9fc0db0e79a70c0e6880cd0e5d2c3d0deb341f0db34d9d0db32e660d5091710d213aee0cf9cfce0ca3b5de0c4514960c1e936e0bb7f2590b3f36650b1419d90ab1918c0a321d590a29e4d6099f8682086919d607f5c407078dd3db076aee610759c822073c0d49071bcfcd06c31f250651ab92061ca52d05ff187405e376d105b37318055ceed204ebb28c03d578f103b2984c032e490f02fcfba802bacbba02798c1a01f7e56501cb0ba00169000d00d8b1670068a47a00149251
  | 6, 1 => 0x2e82f8dd2dd1ad8b2daef09c2d93ce0e2d555d492bae7fae2b6a58a129d149bf29c88c4229b9b9dd28ff499f28b03df828ae128a27f758ef2791efa1275b92052730553e2664fa922640d438258427b924ac9449249b79c9245558ca23d157e922cc354022aad8372204d48e21b57918212acd6b20ffd9202037153c201efaa41fcbe20a1f5aed031f232a691f1bb63a1e1608841e08e4c21d96d5ae1d810fad1d1ec09c1cf976941cd53bc91c7283ac1c2cb26d1be57baf1b63bd291a71d50018d1833918d0389b18c510ff1820ea1f17c756cc1790729317585d291712743716ab8c8d1681d507165f39dd162c9eb51615b49115f51c0615a298ce155284f9
  | 6, 2 => 0x447eb3464459c9ea43a6031e43a5743a42b3a3fe42ad9c65417ecd7640caf4d94064dfc4401fce323ffcb1d23f72537e3f08c9923ee0c4373eb0fa1d3e9a4cb73e171c363e12c7723df398b33dc4b3953d6089e83c6a22e83c331bbc3b3d39543af777873acc60b43aaaf6cd3a4727663a151ed139feb07539fb5db839e98aa939c5ed5e398ab25039562719390ef05b388ba8d2384e102a38436d0a383a77d137d1bf1f36c282c936bc1f8b3683894b3543c16a352f749434f66049349dfaa8349572c334636cc33462eab933ead22233d88edc339958133394d5d833049af5327bf9a5325951f632530d613213d698319aa6ea315af5bb2fcbc7242ee47111
  | 6, 3 => 0x598b8b3b5956b601593f5cf65908014e590258e958cda01a589b9a1a58878f9257b5c5d757b3939256ef620a56e3265956c687de564852af5638febf556ce1b654761e8b546dc32653eef6f7533535615317ee9051f9fb6a51bee76f51a2f14a519224e1518ce16f518a1b895113488b50e448194f8270bd4eeb0a4a4e875dd94e08c2864d97b7d34d3776f64ce86b4f4cb4d40e4c8ee16a4c4ca5f74bce48e34b7565ca4b6882954af740144aac26554a993d914a08c08b4a0026a449fb99ac49f1bf6949e704fb49b288a0494735504931c4c8490dba36485d112a484083f747b0d43a46b285a246b0c40f4628be4b4611b61345d9b2a445187c364514b96e
  | 6, 4 => 0x7007f5d46fae46c06f66580d6ee453ac6e3cbd376d26cd246d257b046c0945676bed265c6b19de816ab6a0986a83250e6a3527986a326d2b6a2c09ed6a0153b269fbc9a369761aa369311f1d6929058e68920031680de50a680282f567d59b016794205c66ad06a5667e9740667b89e266427f57661467a165da706065bc3d04657e37b664e818556434df29639bfd7663282a456307a40662373455620312fa61a85c2560d304d960479a635fd329105fc62c505fc3552a5f961bd85f932b0a5f66f0715e716ffd5e671c3d5e4de1e55dfe1ab55df1e7da5da858db5d915def5d26267e5ce861725ce704d55c7b9a615c0439a35b0a17b25ab12b4559df37c5
  | 6, 5 => 0x8798e6a7871cbb828712b6d986e020bd8667ca5d85978f49851dd98984d83f7f84bd950883bae20f83bac368836f48d583204da28305193682cb21f582872eca821cf30481fb3b2c80d6d68b80519ef17fda4eaa7fba106a7f540cc77f147bfc7ef3c48f7eed42a27e5fcb207d8e09817d30fc317d0ceebe7cc86c177cb729807caf1f007ca423e57c9df7527bf9ce927bedf32e7baad5997b5b0bff79b3a7307907641378956bf5785d857377fac94777eb6b6e77ad25c176360b0a75f1ffcc75be51af754b75e275300ff774df3a8374c6941774719107741a967b73fa5a797397e238732b29a3726174b271eabe56712ac2907084d34e7076f805702a9f06
  | 6, 6 => 0x9c1eaa479c1a15d69c18e74f9b9bfb7c9b726d579b6c2d699a75c6029948e88c985928729852c3d297e7c1fa97c16bca972a7c9e9720d3ca9700bb9196c139cb95fe23e695ab1932956a5a7b9562efe795521fb294e3193a947f766c946c0be3944b700293584a60934c3598923c2777915efa7b91440b2790584bd48ffff02a8fd610858f85af878f4b88a18f2f69968ee932258ee057838edb6feb8e54373c8d856d128d5a5e888d0741a58cc62f038cab5a258c1caf088c06b2478bd505418bcc4db38b7e39d68b56aae48b33be8b8b047cde8abac17d8a7619e08a5041d08a36724089ef1e0c8944ae14891e1227891774c288f6bf958898385488792609
  | 6, 7 => 0xb34ebff7b34239edb2a918f3b25b0c10b242d147b13b43d9b06e2521b03e1758af0122bdaecac303ae4fac10ae274b63ad8b6c6cad7cdb6bacf0a1bfac2af63eab898a85ab4ae430aa793a69aa45d825a9b30168a9b25feea9b1b8a3a94a4e01a8bcff48a86e9b8ca85d3337a7ed6f8ea7dc47e0a71bde7fa71892b8a6f506a8a66e22c0a649c501a5c1ad00a5857a0aa4f15f3ca4d67837a46b4d85a43c2b85a41cad35a3b7a139a387c9bca31fed0da2ff1743a2f84800a2eda4e0a26cb75ba24f97f8a2274967a1698f59a143bc1b9fd9ac6a9f4667b09f43a1ca9f0da4999e8126029e0249be9d290ee49ccc00a99caac1ff9c7ae5fd9c4138ae9c242258
  | 6, 8 => 0xc5b44f88c59a4039c5981038c4bbb931c41e7b54c40c756cc37339adc345d1f0c33637b6c2e99638c2aa9590c255a32fc231b1bac1cb0b2ec0c020cbc05fca4bc021bcacc017198cc010a957bfd81a8bbfa03409bf53aa4fbed149e0bea3a8edbe992ecdbe4073e1bd558511bce12a73bcbc907cbc691f45bc371945bc18b1c3bbb7c15fbaab0c7bba19c079b914d3edb903f315b8a094e2b88005dbb83183a0b8156495b80280cbb800a061b6f6ddcdb64b8672b5f9120bb5cb4dddb59b51c9b58cdd66b57273e1b5437567b52a1dc5b510e819b4d803ceb485d5c8b461afb7b45d867ab4351023b434601db40f2c7fb3f16d26b3ef3f6bb3af79ccb39d4d71
  | 6, 9 => 0xd8e6f50dd8cb44b5d8be031fd8886d67d7f56e8fd7d874afd7d48127d6b37d3dd5bd946ad581c8ddd522cb00d50ae36fd4d641c3d4205279d3fbf2d7d3f09480d3df73e7d36dacd1d3670f9ad24db2f9d1af4a74d1746850d12fc961d125c1b8d084a836d00fe3f2d000bef7cfe5bdabcf9efaf3cf6ae6fbcf1bb588cec1f621ce64b885cd8addbacd16893ccced1a64cca6c8e3cc0061bfcbd0f0e2cba431a1cb4742dccb2d33ffcafbb001caf1d239cac674ffca81f258ca706426ca6d8d00ca0dd08bc9d24619c9c0c485c9409a4cc915bab1c8538b4ec83b95c5c76d08f5c76272e6c75cfad5c7573f68c725d237c6d218f2c66735e2c614cfc3c5e4488f
  | 6, 10 => 0xef7727a5ef2de1d9ee993d78ee839dc7ee828bceee6641b8edbe6ae6ed881ce0ed095bbceced3cb1ebeb02a1eb3d085aeb01a236eaee4e27ea4179b5ea305376ea1c8760ea073ad1e9d26d90e9977a78e9920241e92bf398e90b3c2be902994ae8fa658ee8d88633e88af6b4e888233ce80a176fe77f3a88e772a3ede74fc394e6a40668e659e571e4921c69e489a61be473d73ce453247be32a43fae3188785e2c3b4e5e283b555e21240e3e105bbd9e0fda162e0195cd3dfda47cddf7fb7fddf3ccd25df3a5626debbf901de94fcc8de11d215dd2430d8dd1a5b1cdcb9649cdc00339cdbdb95e8dbcd1d99db312576db2f0b24dac0c7e6da3f734bd95330bc
  | 6, 11 => 0xff9a2a89ff7b3cefff2ee50eff256868fee322fffeae66dcfe96ee08fe909fc7fdf66d6efd0617a8fccdb276fc813e75fc539f13fc516273fc1cd521fc02cecffbb75b1ffb0283aafad3ffe0fac729caf9973a58f98217e1f8ee09e8f8ec3fe5f8eb81c3f854d9caf832c0aaf82fa4e8f790e489f78cfc7ff6b0ea1df685e050f6768589f64434f9f5ec7cddf5dedc51f5aeb4b4f49955e2f44d2426f353e2dff2dd70fcf2ab5983f221ca1bf1ecc207f1b05e43f1954d76f17edc87f0f6740ff05d95f5f0263d9cefdc0a0cefb7e551efb15abdef96949c
  | 7, 0 => 0xd11308e0cd494d50cb2e1170c4deed10c1f09b30c00178c0baab07b0b71f4c70b6f2f220b14e3140b1419d90ae213d90a75aa570a668a080a3a77c00a0eeb5709fb99950993718c09646595095022a3094b9571092f76660801277907e5086e07ce1bcb07c8d1c207c64465074a9e190712cede070b6e2706c644d90668e29f0661f081062c153d0612365d05ff187405a82a2b05a7c763055450540529ce7f04cd92c704b1bc0e0471c2e403fa650703f5a31803df157e03a7a7ad039a82b7037feef9034547c702e42d53028e4848027b432e024afa510233d51401dfe0b301b60d15018f91e40129179e00d64fc300bd6281009978f50024707000149251
  | 7, 1 => 0x1929eff61907eea119006e1d18f7b2bb18da7e6718c510ff18bc18ae18a297e518a064fc189eabce187627b3185ae160183e413117ec8ed5178e4e9e176810541714a0de16f1fadc16ed244d16a0d74d162c9eb515d9f9c515aaf6f5158ad4da156ea4041515e26114fb6e2714dd7302149a4ea1146a44261460b5921425a526141f8fdd13fda56313e34d8013de5f02139e8f96136538ae12f1c91312d4145e1288b0461227f09d1204e72a1185825a11664cfb113c00b61117f30010f31c5810bb35d610987933104494740f7a95470f62df150f44efe30eeac9300ed4fd100ec214200e8ac5720dcca99c0db9bef30d5091710d1a20270d17b2ad0d16ec7b
  | 7, 2 => 0x27bf8f03279dd7492791efa126c65b7f2640d438262615ab26057a5825c7bf3b25b3d89d2579079a252f53232507dd4b24d5ba032485e17f2457de7a2431381523efb98523c4c63823b6f66e23aa1339237b121b233bab092310346722e9b86822cb4d0d22c0922a22afc1f522af2a8322abddb322a97567226d7d3c21ea34962195a69b212acd6b20dc7ec92070a08e1ff874121feea6f71fec7aff1ebc9cbe1eb906901e69adb71daf8ff81d5d926d1d48e0fa1d134ea11d0c61251ceeaed11c9476741c8242da1c7283ac1c3444581bf318101bd07d241ba9074c1b50f3c41b28d2581b0c122d1a76b50e1a6c125619f944a419f12749194d07b4194a9f68
  | 7, 3 => 0x3535d36d34d143a234c7ce2534a4da4f346f952c34636cc333f8b6f933c8045833b2c29e33a2dd7433945ad233725b2e3318b5dc33036e71329818b032681bf43260b7ac32008a2931828063315af5bb313eddd2311656bb3107d3ae30e763cc30dd2abe30d3ff1530b6d8d530b123c53098c3813092a0e2308ead5a305329772ff00c9c2fb4080e2fa75c792f843a0a2f2664432ee6a1a12ee471112ea15e5e2e346ced2e2cb24b2d8a2b0a2d0147e32ca409f32c1701f52b93415e2b343acd2b32ee6b2af61e482ae3339f2aafe6892a9e670e2a389bcb29dab51829d53e9629c950112981c49b297cc0d428d62a62289b697328997e9b2898a3ce288b90f0
  | 7, 4 => 0x4332b75243174d5442dd4d4942ce609e42b870d042a5c7fd4258c7cf424669e9423d7198423d3c4e422b97d041842d45417604ab40e06b1a40c9256840811af0406e7d3740557fc2403aa2ec3f9f06203f96f1e83f1caf903e12c7723da0e8c73d927cff3d68e4823d4fed473d35d18c3cfa499c3cc98e253c887e7e3c5fea2a3c2865463b4b55433b22fa393ada7dae3aa0418d3a2919be3a12271c39df606639a6d15b39737e133944bdf93935d58238f9f1d038f267cf38c12eb9389e3ae43899b8e13861526238610513384e102a384577a03839e43038168c5938019ffe37f131a53763510936936f6836727dff365b88e6359ae37e3572de9c3537df6e
  | 7, 5 => 0x503e3f22502599395013ea855011dd49500480924fe6377d4fc4320d4f85907a4ef588884ee29ddf4ed6a6994eabf50f4e7331f84e6a9c174dae62e54d7c1ea04d4eb5524cc3be474cba213e4cb2d9fd4ca53e9f4bf1bf454bd380b74bafb81c4b9e16244b9c124d4b9779ef4b7565ca4b6d7f204b4ea58c4b341f324a993d9149f1f97849ec05f449b6faac496fffe14947355048c91b3648699d504860daab47ef23c547b0d43a47a969a647a0981e47989971477294e646f5e80846e757da46a5aa934698bcb6468dba0f464f4da145df76c645bec02945b5059c4543327145379532451733524512459e4488eff6443b9bc643a5743a43660d614362abf2
  | 7, 6 => 0x5e74deda5d97f1e35d915def5d4631575c46243c5bef74535b9966485b791fcb5b10def85b0a17b25aca5d735a742b7f5a5f46385a55be6c5a4238f35a13f9cc5a046b2659d88ff459d2e0925971658659166efa58ce6955589b9a1a588ad6425874c9ef58304ff056c321db56590b9556572be5564e40b5562c126855eaa36555dcb79c55825803557784d655733494553ebd9155073dee54cc551f54b21510549ef257548e179a548cc5b55483747a5454029e542a9fec541b76c2538a35da5385f47e534cfb7a534c3a7b530dd69552dfc42352d5d4c552b817965273a25751c4dc13519909d8518ce16f5148472e50fece0850a37433505da39b5047ce89
  | 7, 7 => 0x69716f056936857068fcf56368e2589968bee2ec689eda76688e3dd568377a746821e50d6814c4b167fcab5667e9fe8b676ae4a96732ab5767068df5670425a966dcb78966a84d03667b89e266759eef665c40e96658320f664bccff6625f673658d85756564da556539ae46652af4f564a6aa8e644d152063b72ebb63aa72a863965c286381bd986376351f636680266354dce7633e4e9d61d9161e61b265a161ac3cee6184e4f5617a36ee616dfee3616d20b061113cc2610981d060fd5a8260eba85360e5b79460ab4f54608f820d606dc522605c2bfe603482b5600403e25ff7d54a5fc3552a5f8feac15f83829a5f66e6445f44c29b5f1837695f16df6a
  | 7, 8 => 0x74b81d8a749f65397419a07b7404923d739446207394312f73596b9772ab5f4f72579b0d7206812871e21fda71c5b78b717d774a7147cec77141ec5270f3edd070c9baa870a7275b7098f8c17086eda0707740f27068b0c4706563f47062fba870397887700bae0e6f9d17036f7c69036f658ee36f1bfaba6ef35a186ea5f1766e9fdaee6e6dbd796e19f0676e0a48e06dbdca856dabeb1f6d7b8cdc6d4f0de56cfba4ef6cee2f236cb4bf456cb455396ca5bfe46c66891b6c42b8326c40dc156c24c4ee6c0945676ba8875c6ba70ca76b9ca6a46b6f74586b58ac7e6b408f3a6b05862f6af75d956aefe1a56accd4e26ac5e7666a2c09ed69b46fdc697828dc
  | 7, 9 => 0x80b1852280ab324480956617806c43f780458e7c80223f317ff297e37fd996ed7fa5a5fd7f5d02fb7f2d59fd7f295a5c7f0e00867eed42a27ec9c7b37e5eb0787e4c27237e3c6a4c7e2ed4767e2a12b67e151cff7de5e2f37da992dd7d908acf7d73adbe7d6e825a7d66c07c7d384bf87cc86c177ca027e27c9f7e7c7c3f68397bb243c27b8055d47b5f89e47afcd7057afac6a87ae5bf237ac9b1e87ac3e1087aade3e47a3ea7287a0d16eb79c469a4799d34767976ef16796c4bf67906e96478ecff3a789dce8f788c2ff577b2125f7772fc08773d6e7877300fd3771e382076e48b8376a6eed2769ada32768fb0a3768995db76332793758c4baf75300ff7
  | 7, 10 => 0x8fdd99d38f98755c8f533e868f45f7d98f2f8aec8f0e9a808f0950aa8e6b60fe8e3270a98e1d627c8dfa8a278dce6e0a8d9225708d7584e38d5962598ce6acb38cac4f718ca1c75b8c491a168c0f8f5c8be51f988bc200e88b3b80918b34a47b8b33bd8c8b226ac38b047cde8ab7b71d8aa2abe88a88182a8a7aa7d08a5e23ca89c21aea89284873885bec338820d2418802c7ca87f637c487e5a18a87e29fff87b9eaef87b698fb87886c4b85fefde183f73f8a83caa13d83b377ea83665084834f6b1f833c7e948339f19c83324e8f82b7dc9882b6236a828b485b828ac9e381e5535e81a91615819c32b281975c238167be34814ae3fc8130b74080d3e754
  | 7, 11 => 0x9b3cd8b89b2dce579b2c44b59afd8f8d9aeb76b19ae20b659aa70c819a9a44729a8d7d6a9a56ee569a3d974f9a28bc039a158b9b99fe87bf98f04ae198dbb86e9874b75a986826a9984429e79839f57d981060a6980f33cf97e4107297d861f897b23759979e95799754ba5196fce5c696f5fc8f9691a5db967edfc8967c8c2e9635ae2396305e1095dd264195d6492b95cc8b0495c7433b95c31af8957a19a9956a5a7b954d6df69540c468952c1b27952591739522500394abd64a939c8143934c35989336f6349296efa9927a1df89244de839242763791f2313691e1923691d7069f919509529180cfe59129b391911f93a290a405ea908d554b90584bd4
  | 7, 12 => 0xa8e6f272a8aeb2e7a84a90f6a8255610a7ed6f8ea77db8c7a76199bca7147ac5a711e3b9a6efdb44a6877131a632cacda59a5c9ea4f8a110a4d35194a4b7b929a468f3e0a44539f2a42ac53aa3f6d802a3e70f89a3dc1f1da39c9fa5a383d1a0a2ff693aa2f843d2a2abd7d4a27497a3a26ac316a25c45d6a24f97f8a23bc818a214873fa2101e12a1e53f60a1abc75ea08f5b06a037bc70a02d2898a02300249fce969f9f7bf9f09f1dec7a9ecf60d39eb2adcc9e91afe89e6a3a109e58602e9e48f74f9dc2edb29dabcbb79d3f16bb9d1c0c8f9cd5fbe69c5e759b9c18e74f9c13384c9bea9eb89bd7494f9bc623109b726d579b65def89b65540b9b5baa0a
  | 7, 13 => 0xb7d0812db7aef41ab791368db732dc51b6e2d1dcb6b24b4fb6af85aab65b783fb62da85bb60a28a2b5aa49adb5a3a78fb58cdd66b57154edb4bbb986b4aeed90b4ae3bd5b4432c12b4265a72b4097114b35f22cfb345a3a5b274a0a9b26a3914b25b0c10b21cccbcb2069b61b1ea3e9eb1b90588b1b80fbab1918fb0b15de361b0ff93c3afa392a4af8ad50eaf7c994caf6a54ceaf470c66af3327ccaee9412bae49084eadf473f8adda0e1badcd7a96ad94b77faccfe86cac8c31a1ac6a27a0ac203c81abc121e9ab82cb53ab735d3eab17e77baaf860f8aaf7e2b6aa82d705aa820f7faa6baa8baa687f22aa4f8b80aa32de0caa303209aa0b2f28a9faaec3
  | 7, 14 => 0xc2172a5fc1bb4e67c18b69a2c16eae9ec165695cc158b17ac14fc581c14db770c11a504dc11499b9c10adb92c10593c9c1009540c0c020cbc0b195f3c0aefa8cc09fd083c08bbe84c0828f42c011214ec00038b2bfc90f13bf653cc4bf52f044bf33842fbeee72e6bea58f36be6b7a3abe302c54be14a030be0b803ebdf12a3abd9c4f7bbd63b217bd56c4b9bd569d44bcf80b4bbcd46e29bc6f13e9bc2a8e21bbd376a8bbc6376dbbc3cf21bbbb2494bbaadf54bb82aa29bb657160bb35131dbabaebcfbab5d615ba844867ba6ddb7aba2fc850ba1aaad3ba042ecbb978f1bfb95bf854b91232bfb90d0024b8fa157bb88ec8b7b88aa994b85605a0b7f8ed28
  | 7, 15 => 0xcf1bb588cef74cf6cee27a34ce6b0b63ce4ad0efce2bf56ecdefb0f9cdc18071cdb04a42cd7fbe86cd18a10acce6e03ecce0ba88ccbf29a0ccb28c15cc80c224cc5b0663cb957383cb17fcf8cafc3a61cabe2c2bc9f8ee7ac9c55d56c97ce336c966dd57c95b1a9dc9409a4cc93615f1c928a34fc8ea1c45c8ac3fffc88c5676c8833829c87d6749c84d79bec8144c74c7f170b4c7e9128dc75da8f3c75c52b8c758fffbc72d24a1c7049024c6e85493c6b0bde5c673f56fc66f5291c66c1ee5c629c73fc61b1e54c5d82793c57c39f0c53b428bc4d7be61c4cf2a05c406c3f6c400ef93c3b8384fc3b30390c368bb42c2ef53cbc258eb7ac23da4f7c22b236a
  | 7, 16 => 0xdd29ad5edcc2d6ebdc8e32f7dc52b190dbace4cedb94eee6db73afb5db6fd9b3dac5c427dabae9dada951939da36c061d9fde2d5d9c9159dd95402cdd8efac19d8ed43cdd8d386a4d8c624d8d8b6e902d825c4b2d80e38fad7fb9027d7f9dca0d775cce2d75e8d0fd74e570ad719f753d6ca8d5ed5fe0fffd5eb2864d5cf0959d5b41e40d57f7a4cd55ef992d548941ed5340983d52c7513d4f151f6d3ed0375d3eac63ed3cbe778d388e184d3571d07d342f70ad31e59f0d2f50777d2b65212d2a6e32cd27d8efbd24ce525d1cce4d6d1816841d16ca0bed1644545d0ff11b1d0f8af51d06fa9abd036f19ed000bef7cff609b7cfbaf8aacf6ae6fbcf49ee88
  | 7, 17 => 0xeb7e1f2aeb5bbcf8eb556a1aea9ccfb9ea2c176de9e1f97be9d93ca4e9d791d3e928e2c0e8e13f4fe8c459f6e8391ceae818f2fae7eb30e7e7d82b47e7bc1e00e6eed202e6b6f618e63d6335e62b425de626c786e621aceae61c5f1fe60e7e17e5f93c5de5f37bbee5e95733e5dd1d52e59d96b3e56e18dee5059c48e4ae95b3e4a7316be4a07e89e4386609e42f31a7e3c8fa22e3acdb17e3106e12e2cbffe1e2a3a791e244b55ee221226ae1d47cd2e191b347e1560784e12a643fe10c9b80e0dc783ce0cb2df4e0b0c46fe0462ef4e0448e40df9bd708df85cadedf625560df2ba297df250079df0fbfd0dee561b0dee4c313de8ede08de49630fdd926bb2
  | 7, 18 => 0xf80539e8f789ac30f782419cf7717167f770d9f5f7568747f713d73ff6d430b7f6b5bc52f651af0df635a2a4f5e05daef561eef3f5373f08f5303f75f49f418ef49a8ac5f4782ca3f3eb797df3dc3983f37209e4f353e2dff2b10a64f2ab5983f2810ca6f27b317ef26b752ff26422c5f22bae07f20daf60f1ce1097f1b6377df15784b8f1167821f0f73096f0799319f047ce9cf02d76b9f015cc17efed77cfefab2029efa703a7ef3e65bdeeb4623aeea663e9ee60f2f9ee2e8df6ee28865ded7dc820ed557aeded53f630ed2ee0bfed1c0faeed095bbcecdc5d87ecaefd5decabd4caec4ffe10ec452a34ec41d777ec027d90ebd12c0febaed3bfeb9e1ad9
  | 7, 19 => 0xffbcfeaeff945926ff7df0b5ff560e20ff486099ff2ee50eff0a3806fdb3f8dffdaefc54fd88ea39fcfad091fcef1659fcecae0dfc8bca0cfc02cecffc021a49fbec75b6fbafb367fbadfa39fb563036fad3ffe0f9f779d9f9ef0f4bf9b38880f98fd556f983ac7ef97762a1f9552142f91ec8e7f8ffd0fff8ec2452f8677c43f82aba96f82530cc
  | 8, 0 => 0x3a0064ae380b1a5e376a4f6936209e1535a8333934d1c21a335495453092a0e22ff00c9c2ee5f83b2cf45da32ad2a9b42a9cb8fe2a339e2928f2496d27819342268e2ccc24f1d90e23fc0e4422af2a83226d9e5f225227cd220a9a9b21f40ce01feab86f1f505e561f28e87e1d4bffee1d42c60e1d0c61251cc1ea541c8d2d2f1ae554351a52295d19edd2a919b15e68194d07b418bc18ae189246be18035660178028051723715416ed244d159b56a614f312d41439cce4141f8fdd13cb5eb413b478a212fd05a5128177ed126ac74e11f546a611c9fc5910dfc44d0f970d4b0eccb7400de1f81f0b8daa5b0aeb16150ae213d90801277906d33f7400f26ece
  | 8, 1 => 0x6999900368f8c50e6874221a67d35725679e3ab867360e8c6722ad006689a5d164ede01564d6e24c64bb1a68644d15206438425e63ff7f4763d8096f6013f4555f938c875ed2ab605d3edab75a910ab55a44828156713ef953d94335533d435d52d41b94516466394fc5f4ae4f85907a4f1c75a54ed13bb34dabcdca4d2885244cd3f7294b36c4a04a258bc54a0c99e049e5240847c0936847b0d43a477294e6470ecdb246e757da4488eff6440fed924307780a42ea7fa942de0743417604ab412582f040c925683fd89f2f3fd242ec3f643da43eb72f933e0800243da3a9703da141243d7b1e3a3d4337b83ce83b323ca49d893c79d3023a2919be3a1aa6c2
  | 8, 2 => 0x9a31aaa698fd6fd79839f57d97e4107297b3be83967edfc895a70165958aec45956a5a7b9542aab194ea2150941af6919353153f92a935379244de839242763790c13cd38faa1b9f8f9730f68f0950aa8ed4acb68dbf9f568d4f66ca8cac4f718c29f8e18c0b847c8b9a7c8c8b3625d88ac1d3288911bc2488f2ca4188a3b6dc87abe572859d96c684fccbd184135e9583b31a7d820172698128f3f3810644fc80b185227f2d59fd7b7c8fb07ac3e1087ac297f576abcfae764d3db57596bf2d74e1c74f7414985b73a4843a739f2b3971e3fb21700149d46f321f156e7107e06e0cb12c6d7b8cdc6cb455396bbf6b7e6af4746f6ad542766a866f276a20792e
  | 8, 3 => 0xdae1e332d80e38fad7a6873cd749a837d6363344d4b4a79ed45050ead428db12d4034cd6cff609b7cf352890cedaf033ce904c00ce16f6e3cdef810bcd9702facd52d7cdcccd458fc753aa54c6b0bde5c66c1ee5c6579413c629c73fc5742e9cc5164b1ec11b76cfc060a091bdb86e86bd541193bd15572dbb969c62ba2b822db9a45e1db940c30cb90cbe98b750509fb5e0fc76b5c668b8b3c7f7b0b35ff266af359018adf62d26adf473f8ad70b361aa6baa8ba99d0106a9536d8da92e1f67a906a98fa8fc3611a7de7870a77db8c7a70cc526a61c3eeda59a5c9ea57263d1a558841ea4aa9c84a3bd12ad9f9b20929f36c9de9bce994c9b237b579a7f96a9
  | 8, 4 => 0xff89d50dff257e59ff0a3806fdf4a2a0fdbbdf89fc327fb3fbadfa39fa359d84f98cef47f8ec2452f8350b36f7a272fef4c886ecf4643038f3caa704f26d989ff24622c7f1de1c4af179c596eee28738eecba126ed6973f8ece124ddebed4b1aeb406b8fea5d0618ea36d74ae9f6ba3be9e3dfc4e9a9cac8e8a202a5e62388c3e5f93c5de4ee680be44b50b2e4386609e3c8fa22e1f09bdde0cb2df4e0b0bd65e042b81ddf47c1a2ddb2f137dd44ebefdcf66048
  | 9, 0 => 0xf9554771f92dd199d43a869fc43bc065c02871deba47a138b749d50ab03b1c5f9437159c9311a7b38ff96af68f8b65ae62a89ff744efaef6448b58423ef2c9303e51fe3b3d084ce7242a74e0196926bf167ebc1d
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0f0f0f0cccc0000cccc00006666666666666666ffffffff03030303ffff0000ffff0000ff00ff00ff00ff00c3c3c3c3c3c3c3c3aaaaaaaaaaaaaaaa
  | 0, 1 => 0xffffffff11111111f0f0f0f0f010f010cccccccccccccccc99999999999999990f0f0f0f0f0f0f0fffff0303ffff0303eeee3333eeee3333ffffffff00000000
  | 0, 2 => 0xff00ff0fff00ff0feeee2222eeee2222bbbbbbbbbbbbbbbbf0f00f0ff0f00f0faaaaafafaaaaafaff1f1f1f1f1f1f1f1e0e0e0e0e0e0e0e00000ffff0000ffff
  | 0, 3 => 0xff05ff05ff05ff05a5a5a5a5a5a5a5a5cccc3333cccc3333fcfc0000fcfc0000fffffffff050f0005555555555555555ffff3333ffff3333f0f0f0f0f000f000
  | 0, 4 => 0xffffffff55550000f0f0f0f0f050f000aaaa5555aaaa5555ffff1111ffff1111a8a8a8a8a8a8a8a8eeee0000eeee00003333333333333333a4a4a4a4a4a4a4a4
  | 0, 5 => 0xff0fff0fff0fff0f0000cccc0000ccccc0c0c0c0c0c0c0c00303030303030303ff03ff03ff03ff03ababababababababaaaaa0a0aaaaa0a0ff11ff11ff11ff11
  | 0, 6 => 0x5454505054545050eeeeeeeeeeeeeeeeff0cff00ff0cff000000dddd0000ddddfefe0000fefe0000ffffa8a8ffffa8a8aaaa0000aaaa0000ffffffffff03ff03
  | 0, 7 => 0xffffffff0c0c00005454545454545454050505050505050555555757555557575555505055555050a0a0e0e0a0a0e0e0ffff3030ffff3030eeeecccceeeecccc
  | 0, 8 => 0xfafafafafafafafaa0a0a0a0a0a0a0a0f3f3f3f3f3f3f3f330303030303030301f1f1f1f1f1f1f1fffffccccffffcccc00f000ff00f000ff1111333311113333
  | 0, 9 => 0xfffff0f0fffff0f0f0f00000f0f0000055555f5f55555f5fffff2222ffff2222aaaa8888aaaa8888fcfcfcfcfcfcfcfc1111ffff1111ffff8888888888888888
  | 0, 10 => 0x333300003333a8a80000a8a80000c8c8c0c0c8c8c0c01111111111111111ff00ff0cff00ff0cffffeeeeffffeeeeee0eee0eee0eee0effffaaaaffffaaaa
  | 0, 11 => 0xbbbb3333bbbb33332222222222222222ecec0000ecec00003333ffff3333ffffff0fff0aff0fff0aff0aff0aff0aff0afafaf0f0fafaf0f0ecececececececec
  | 0, 12 => 0xffff8888ffff88888888000088880000f0f0c0c0f0f0c0c0a8a8a0a0a8a8a0a0aaaaa8a8aaaaa8a8ffffffffff11ff11dddddddddddddddd4444444444444444
  | 0, 13 => 0x7777777777777777ff0fff00ff0fff00ffffbbbbffffbbbbcececececececece0c0c0c0c0c0c0c0c00f500f500f500f50000eeee0000eeeeaaaa2222aaaa2222
  | 0, 14 => 0x8080808080808080a8a88888a8a888885f5f0f0f5f5f0f0ffffff3f3fffff3f3f0f03030f0f03030c8c8c8c8c8c8c8c80e0e0e0e0e0e0e0e00f300f300f300f3
  | 0, 15 => 0xfcfc0000fcfc131313131313131300000f0f00000f0f0404040404040404eeeeececeeeeecec8888808088888080f5f5f0f0f5f5f0f0f8f8f8f8f8f8f8f8
  | 1, 0 => 0xf0f0e0e0f0f0e0e0f5f50000f5f50000ff0eff0eff0eff0eff0aff00ff0aff00dddd1111dddd1111ffffffff00000303f050f000f050f000fcfca8a8fcfca8a8
  | 1, 1 => 0xf0f0ffffcccc8888cccc8888ff00ff05ff00ff05aaaaa2a2aaaaa2a2bbbb0000bbbb0000f5f5f5f5f5f5f5f5fdfd0000fdfd0000ffff1313ffff1313
  | 1, 2 => 0xff0fff0cff0fff0cffffffff0f0f0000ececccccececcccccece0000cece00000a0a0f0f0a0a0f0fffff2020ffff2020ff0cff0cff0cff0cff02ff02ff02ff02
  | 1, 3 => 0xfffffcfcfffffcfc0f0f0e0e0f0f0e0eccccc0c0ccccc0c0ff00ff03ff00ff03ffff5050ffff50505555000055550000fafaf8f8fafaf8f8ff00ff11ff00ff11
  | 1, 4 => 0x303ffff0303ffff3333000033330000f0f0fcfcf0f0fcfc0000f0f00000f0f0ababafafababafaf5555777755557777fcfc3030fcfc303000000000aaaaffff
  | 1, 5 => 0xff55ff00ff55ff0050505050505050503333222233332222dcdc0000dcdc0000ffffffff0a0a0000ffff0101ffff01010000555500005555cfcf0303cfcf0303
  | 1, 6 => 0x5757575757575757fefefefefefefefeff08ff08ff08ff08ff00ff88ff00ff88ffffffffff0fff000000cfcf0000cfcf2222ffff2222ffffcccceeeecccceeee
  | 1, 7 => 0x3030fcfc3030fcfcbbbbaaaabbbbaaaaff01ff01ff01ff01ccccfcfcccccfcfcb3b3b3b3b3b3b3b3373737373737373700005f5f00005f5f0000ecec0000ecec
  | 1, 8 => 0xffffffff01010101aaaaeeeeaaaaeeee0000aaaa0000aaaafffffafafffffafafafa0000fafa0000ffff5555ffff5555aaaaababaaaaababff04ff04ff04ff04
  | 1, 9 => 0xff03ff0fff03ff0fffff3232ffff32320000888800008888dcdcdcdcdcdcdcdccececccccececcccfbfbfbfbfbfbfbfb05050f0f05050f0fdddd0000dddd0000
  | 1, 10 => 0xfefefcfcfefefcfce0e0c0c0e0e0c0c02222eeee2222eeeef8f8f0f0f8f8f0f0ffffffffff55ff00ffffffff13131313aaaaaeaeaaaaaeaeffffa0a0ffffa0a0
  | 1, 11 => 0x55555454555554540000fefe0000fefef0f0f1f1f0f0f1f1ff15ff15ff15ff15ffffffff02020202eeeee0e0eeeee0e0ffff0202ffff020257575f5f57575f5f
  | 1, 12 => 0xa0a0a0a0a0a0a0aff13ff13ff13ff133030ffff3030fffff0f0a0a0f0f0a0a0ff00ff0aff00ff0afafac8c8fafac8c80000c0c00000c0c0ffffffff00001111
  | 1, 13 => 0xff44ff00ff44ff0000aa00ff00aa00ffff05ff0fff05ff0feeeeaaaaeeeeaaaa0707070707070707f4f4f0f0f4f4f0f0f4f4f4f4f4f4f4f4aeaeaeaeaeaeaeae
  | 1, 14 => 0xddddccccddddccccffff0c0cffff0c0c0f0f0c0c0f0f0c0cf2f2f2f2f2f2f2f20101010101010101ffffffff44440000ff07ff07ff07ff073333303033333030
  | 1, 15 => 0xfcfcccccfcfcccccfafaaaaafafaaaaaececa0a0ececa0a033333f3f33333f3f0f0f00000f0f00000808080808080808f3f33333f3f333330000fafa0000fafa
  | 2, 0 => 0xffff0505ffff05053232323232323232a2a2a2a2a2a2a2a2c4c4c4c4c4c4c4c4222200002222000044440000444400000000777700007777ffff4444ffff4444
  | 2, 1 => 0xa0a00000a0a0ffffc0c0ffffc0c0fefefafafefefafababababababababaf0f0fafaf0f0fafa0f0f0a0a0f0f0a0afcfcf0f0fcfcf0f0ffffeaeaffffeaea
  | 2, 2 => 0x3f3f00003f3f00000c0c00000c0c4040404040404040f0f05050f0f050503333777733337777ffffc8c8ffffc8c8fffffefefffffefeffff0a0affff0a0a
  | 2, 3 => 0xfcfcf8f8fcfcf8f8fdfdfdfdfdfdfdfdfffff8f8fffff8f8cccccfcfcccccfcf1515151515151515eaeaeaeaeaeaeaea00004444000044440000222200002222
  | 2, 4 => 0x2020202020202020ffff7777ffff7777ccccddddccccdddd00001111000011110c0c00000c0c0000ccccc8c8ccccc8c8111155551111555503030f0f03030f0f
  | 2, 5 => 0xafafaaaaafafaaaadddd5555dddd5555c8c88888c8c88888cccc4444cccc4444fffff5f5fffff5f5ffffececffffececb0b0b0b0b0b0b0b00202020202020202
  | 2, 6 => 0xffffddddffffdddd0303333303033333d5d5d5d5d5d5d5d5cdcdcdcdcdcdcdcdf3f3f0f0f3f3f0f0cfcfcccccfcfccccf5f55555f5f555550a0a00000a0a0000
  | 2, 7 => 0xaaaafafaaaaafafaf0f0f3f3f0f0f3f3aaaabbbbaaaabbbb00000a0a00000a0a5555444455554444f0f0f5f5f0f0f5f5cccc8080cccc8080eeeeeaeaeeeeeaea
  | 2, 8 => 0xf3f30000f3f30000fefeeeeefefeeeeed0d0d0d0d0d0d0d00000030300000303f7f7f7f7f7f7f7f70000050500000505eaeac0c0eaeac0c0aaaa8080aaaa8080
  | 2, 9 => 0xf8f88888f8f888880505555505055555e0e0a0a0e0e0a0a0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x405c280d00282006020881541002038582aa0801004001050400c040505a82004140684d410030104818a0801808220c5040080c0100282004070284141e030703400a0801808180b504028040100282004070480141002038180aa040180802005
  | 5, 0, 1 => 0x400c0407062820480203831410030100446a080101c440c50400c041e10a820060206881410020687820a08010340c1e50400c3e0d0f2820041d0002d410020a03434a0801070020050d80c0e0d0d2820320208855408030c03400a0f018080e0c5
  | 5, 0, 2 => 0x10020383020a0801050002150400c560100282004070e869410030100434a0801808022a504008280d14a820040703031410030101c0aa08010344a0b5040080e2202a82006280383144e031303434a080101c4a215
  | 6, 0, 0 => 0x400c50120680181002038e0441a6040080e0d030dd810030101c6c0c60400c6a0d0002d810020380042346040086607000858100315800420b6040080e0d148b9810320101c1a316180100607068018102f06800162e6040080e1600085810190101c0c1a60400c042d118b18101901000420b6
  | 6, 0, 1 => 0x400c04070684d810022391842106040088a0600111810021103400436041080422088018100306800164160406404070010187e0301034000b6040080e0d1f0418100208834341060400c040d0f0f5810030101c1a3c60400c040d1d82d8100206800742e6040081a1a058b9810390101c00216
  | 6, 0, 2 => 0x4008380d0d02d810520101c444860400c04071f0858100301044342160400c0e5106801810501781c1a3160400c5e071c0018104f011381a4d604130040706801800080101c3a0050400c04362582d80008018080200504008664a168018100206800920b60409004071b121810020e01c1a296
  | 6, 0, 3 => 0x1380c040d0002d810030104834216078080e22068018100203800422e6040080e582e92181002250b4005c60400c04071c069810032d834000b6041681a000584181003011648c216040080e5803121810020387400576040c80407069598100301034aa4660400c500724151810032981c1a006
  | 6, 0, 4 => 0x400cb4001082d810190101c2a4660400c040706991810191781c1a0060406404110008581003011285a3e60400c04071c18d8c40f0181c1a006040080e61300418100a0101c1a2360400c040d2410d810030101cbe006040080e152f0418080301000420b60400844001082d81002088340c486
  | 6, 0, 5 => 0x400c0e0d001a9810031581c1a1a60400c3e0d230f5810031581c1a2a6078900407068018100203834346960400c04070a9a181002250b4002e60406404070d181810670101c6c666040080e0614885810190101c1a1a604008240d030018102f03000420b60406404071c00181003011941a236
  | 6, 0, 6 => 0x40081a06230f5810020e01c1a3e6040081a002e02d8100203818905460400c04360892d810500101c1a256040080e36031bd8100208834004960400c04361688d8100337000420b60400c50071b1218106d0101cd02160780c04070680181003011b0006b6040080c1a1082d8100219834000b6
  | 6, 0, 7 => 0x40080e5824041810030101c6c056040bc0e22068018100a01000420b60400844110008581003011e06c7760400c040d1f02d810030101c6c7660400c040d3a86981074011cc00216040081a06391198100206818007160400c0e0d001c181003010441a2960400c2e0706801810022280088106
  | 6, 0, 8 => 0x40080e0d0304d81002038340c2360780c5007068018101901054000b60400c042d0d0b181003010b4542c60400c0407241f98100227034267d604008220d2404181003010348c7c60200c040706869808030101c1a2a60400c04073d9e98100206800162e60413004070d08581003011e41a1a6
  | 6, 0, 9 => 0x40081a061482d81003010449021604008240d000418102f0008416106040080e830680181002038d80c486040bc0e0d03069904030101c1a0060400866110680181002039741a236040640407118858100303a041a1a6040090007068c5810032d01c1a1a60400c040d000798100203834467f6
  | 6, 0, 10 => 0x4140040734085810030101c1a2a604008220d0017181003010441a15604008342105841810880101c1a0060400c04870692d810240101c1a1a60400c0401000b18104f012181a1a60400c04613002d810034281c1a0060400c04152f02d81002038a4421060413c044e0d0858100342034000b6
  | 6, 0, 11 => 0x400c048a068ed81002069187a1060780c04070d085810030101c1a6360400c04073d9218100203920a8106040080e363784181002038d8342e60400c04120008581003158b4002c6040081a060010d81042010440c0060400cdc0706869810190101c6c15604009120706869808031581c1a006
  | 6, 0, 12 => 0x402804070686981003178d8900b6040280407068a98100203834006960400d1a07068018100208834002e6040640407001818100203854002e604064040706801810190101c1a8c6040080e362412581002069c88c106040640407458018100206800e2106040080e0d000958100203960002e6
  | 6, 0, 13 => 0x400c04871b1218100301034349360400c0472230858100301000427160406404070b001810920101c00216042440e0d03001810034801c1a006040080c001082d8100301118423d6018081a0005a3d81e02038340c0060400c5607068018104f011381a3b60400c04471c1198100203a38002e6
  | 6, 0, 14 => 0x400d300706801810190111c1a4660400d2e070680181003011941a6360200c042d000b192c0301034340b6040080e0d09841810030101d2a236040083811068018100203834461060400c50070686981017038340c0060400c0407308558101727034007d604009280d0002d810030101cc05e6
  | 6, 0, 15 => 0x40089c0d4e8a5810034e01c1a006040080e002a0b981002038d82c0060426c040706a69810030101c262160400c04071188581003012641a46604008f00d0311981019010d8000b6040081a290584181002038d91c3160400866070688d810020300016576040285607068018102f0383434106
  | 6, 1, 0 => 0x400c04071b289810025081c1a0060410804070308d806020383434a060400c04291082d81003010348c3b60427c046503001808030101c1a006040081a00218418100203834465c60400c040d00279810031781c34216041080407110698104c0101c002160400866071b12180008018081a1e5
  | 6, 1, 1 => 0x400c04363782d8100203aa01a0060400c04001090d810030b81c1a29604008220600085810520101d1c3160400d220d0d02d810020380042a760406404070d29981002038d8905c64b00c040700085810025283400a460400c3e0706869810030101c1a4d60400c040706a8d810030101c1a0c6
  | 6, 1, 2 => 0x40088e220691981091038340010602028040706801810aa0101c1a0060400c040706a318100203834347f6040080e0d118b981e020383400106040080e0d030a98100301120a80b60400c040732085810240101c1a006040089c0d0d1f581002038c442a96040645e0700085810030101cbe466
  | 6, 1, 3 => 0x40080eac068699560301034000b60406404360880181e030101c002160405c0e0d0004181002038340c636040086c222402d81002038d8002e6040080e36240b981002250b400a7604028042d000b1810500101cbe0060400c04580892181002039741a1a60406404070d085800080101c1a255
  | 6, 1, 4 => 0x400c040d0982d810030b81c0021604028040706801810023c0348c106040080e0d0d2c5810020e01c6c486040ac0e0d030018100200170420b604008280d001f58104c0101c2a5e6040080eb0000b9810035781c3421604009140d032b9810034881c00216040a00e2206801810190101c00ad6
  | 6, 1, 5 => 0x400c04380d02d81003012d85a2360400c04790d085810035a81c1a0060400c047823085810035a01c1a0060400c04072c12d810241401c1a0060400ca20d0002d8105017834620b60400c5e380002d8104c01034000b6040080e9d000b99669601834000b6040080e0d0d125810020380042b26
  | 6, 1, 6 => 0x40080e0611885810020383400b860400c045f0002d8100208800421060400c0447068798100203888342160400c04110692d8100200084162e6040081a0005a9d810030101c1ab760400c041124151810030121c1a1a60400c0436089bd81003011141a2360400c500706801810500121c1a316
  | 6, 1, 7 => 0x400838001082d8101901034340b6020080e0d0300181002251940c006040080ebc000b9810190101d760060400c041224151810021b08822486040080e0d15041810190101c1a2960400c040d119ad8100301034c80b60400c040d232e981002068c416a96040645e0d0002d810020383462b96
  | 6, 1, 8 => 0x400c04071508581003010442a2160400c040d1699181002250185a2360400c3e07068018100203834343460400c1a00059a98100203834c6106040086607068698105a038340c006040080e0d03135810035e81c1a006040080e0d0328d810240101c34216040080c2d000b1810030101c1a056
  | 6, 1, 9 => 0x400c047906ab9810030101c965460400c040700031810030101c184860400c040706b058104c0101c2a0060400d5e0d0d02d81002450355c106041085e0703001810036001c1a006040e4040706869810020383400bf60400c0479068ed810190101d7c006040bc0e0d0017181e0301034000b6
  | 6, 1, 10 => 0x40080e361112d810c40130c1a4660406404070008581003012295c2160430804074d08581003011285a2a60400c04002002d810190101d1821604140044a168c5810030680016706040080e0d001fd810030b834000b60400c0407318858102b0383400106040080e0d0d1718100203818c8216
  | 6, 1, 11 => 0x40080e1a300b998e030101c1a0060400c0407068ed810021c088000b6040080e0d0d0b981002038358cc560400c044a1698d81002038881a296040bc440d0002d810031581c002160400c04121b121810030f91c1a4660410804070318d8102f03834002e6040080e00109a58101901018000b6
  | 6, 1, 12 => 0x400c04071b12d810190111c8c2160400c564a168018104f01138522160400cb40d0d02d810020388c421060400c50070d0858100206818460b604064044a16801810190101c2a1a60400d5e070008581003010348cc9604008440d0d02d81002438881a0060400c044a008018100203b2034216
  | 6, 1, 13 => 0x40080e0d2684181028038340c006040085a0016041810030101d986060400d0a0d0002d81003010d8e44660400c0436241c58080203834001060400c040737815810020e01c1a2a60780c041106801810030132c000b600020041406801410021b018900b6040bc1a060d02d81003013281a466
  | 6, 1, 14 => 0x400d9e0706801808030101c002160433804070680181e03010481a0060400cdc0d0d02d81003011e41a466040080e0d63335810020e01c1a6360400c040d1502d81002038340cb7604008942d1184181003010e0000b60400c047900085810032d81c1a006041680e0d0004181002068185a236
  | 6, 1, 15 => 0x4008702208801810030101c1ad160413004071b0018101901034000b604308040d4d02d8102f038180021604310044e068a58102b0e01c1a0060406404070d151810d00101c622160400c040d3182d810032d01c002160406404070a979810030101c9a216040081a063202d810025081c00216
  | 6, 2, 0 => 0x40080e060d0858100301114344460400c560d0002d81003011941a2960413c04730008581002068185a6460407c0e0d0300180803011285a00604008441106869810240101c002160002006020383141002250885a006040081a00059a59a4030101c1a006040080e160680181e030101c90546
  | 6, 2, 1 => 0x400c04362410d810021b0440c4860400d5e0d0002d8100264034340b60413c044e0684d9a6270181c1a1a6040080e0d0e801810030101c000560400c0407240158100301034020060400cdc07000858109106818000b60400c040746085810020383400346040080e220015d810020383446a76
  | 6, 2, 2 => 0x40086c48058418102f06868161060400c040706b6181050010441a3160400c043808801810030135dac0060406404450011181002250185a1a60400d2e0d0002d810020e01c46216040080e0d0035581003010441a6060413c044e1b121810020684c16106040081a230584181003013501a466
  | 6, 2, 3 => 0x413004001082d81002038340c3b6040080e0d5b841810020e0b4002c6040081a2d1184181002273681a006040a00e0d00041810030108c420b6020083807068018100a0101c0021604364040706801810b4038340010604008664706919810190101c6c1a60400c0407068f9810020381834576
  | 6, 2, 4 => 0x4064041106801810420111c0c4660400c04dd06801810190101c2a0060400c2e070684d81002238348c5c60200c040d0002d81003010481a1a6040080ec8000858100203800c02e604008941c1688d8100317868420b60400db8070680181e030101c6c4860406404072c0019b6030101c1a006
  | 6, 2, 5 => 0x40bc0e00108418100227034527d61380c04070d0858100301034264660400c04075b8858100a011285a006040080e360312d810020883400696040080e0d0037981003010b4462160406404074700192c0301000420b60400c044511885810031401c002160400c3e0d0d02d81003010349a0b6
  | 6, 2, 6 => 0x400c04072c1bd81002238348c2e6040094a0d0038581002438340c0060407c0e0d00041810190101c522167000c0407068018102401034000b6040645e001082d8100301128224860400c0407309818100342834007160400c5e0d001c5810030101c2a5e6040080e0d030a5810030101c1adf6
  | 6, 2, 7 => 0x405c1a0005841810b403834002e60400c3e07000858109f011393a0060414804070312d81003010441a6f6040086c1124041810021b000162e60400c044a16add8104f0b9381a0060400c04e206919810cf038340c00604064041a1082d810910680016106041b40407069a1810030103434716
  | 6, 2, 8 => 0x400c5e071b1218100227000427d60400dcc0706801810030101c70236040080e1a2e085810020380042e5600020060203815410c4013901a316041d0047306801810030101c1a37604008942d0d041810020e034460b60400d22001082d810390101c3421604064040700151810037181c1a006
  | 6, 2, 9 => 0x400d6a0d0002d81002090881a00604008380706add81003013a81a1a60400c04e906ab98100264034000b6040080e5d00085810020e0345a236040080e0d1d841810420101c3a006041300407068698100203800427f60400c040d7439d81002039859060604028040d0002d81002110441a486
  | 6, 2, 10 => 0x4008942d001fd84e0301034340b60400c04071d88581003010356e0b6040080e0d033618100203868422e6040080e0d0d29d810190101c1a236040080e362584181024010441a0060400dda0706801810190101dd80060400c04073795181003010348ceb60400c500d0002d92c030101c1a1a6
  | 6, 2, 11 => 0x40090e0d000418100203800424960419c04071b0c581002038d890696040080e36111bd810021b044002e6040080e0010ac581002238188c2160406404071b001810190101c6c4860400c56070688d8100301034344360400c04b608921810030101cbe1a6040080e0d030f981002088340c1a6
  | 6, 2, 12 => 0x406404072f801810030101c5221604008440d001c581003010481a0060400c0407061518104201088000b60400838070d0858104f011381a6360400c040d16add810037781c1a1a6041400407069a181003013288c216040081a001d041810030383434ee6040080e222415181024010481a006
  | 6, 2, 13 => 0x409004072415181002038182a5e60406404074e80184e030101c00216043380407000858104217818000b60406404005302d810034881c1a1a6040bc1a002e02d810030121c002160400c042a1082d810190101c440060780c04070686981050010c4420b60400c3e0d0002d8105a06818000b6
  | 6, 2, 14 => 0x400c04070d10181002038881a236040081a00059fd810037881c1a0060427c041c168018104201018340b60400c2e0706869810420121c0c006040640407003c1810030101c905460406404070a9a18100206868b80b60400c04071b1bd81002250705a1a60413c04140680181002039840c606
  | 6, 2, 15 => 0x7900c04070686981002038344aa960400c040d001c581003140441a0060200c04070688d81003012d8e4466
  | 7, 0, 0 => 0x400c04077600042e0801809e80706801c1003010351c0005b820060206800162c70002004071b08890c0828064040706801c10030101c1a9d14b820040700084205770400c0407068685ce080101c1a060012dc1003010342a0005b82004071b034901070400c040706801d6e08018080e0d003cdc1002250700e0d11b800101901000420b6
  | 7, 0, 1 => 0x400c0445068008ce08010cc0e3606801c10030111c1a0623380010390101c002160414806024383400e087b00c040d0002dc10030101c1a6f0d3820060225034460b704028044a0383400e083380c040706869c10034881c1a0035b820060203834462170400c040706801eae080101c1a00520b9c100301034621a05b820060200084166b7
  | 7, 0, 2 => 0x400c04790680034e08018080e0d0d315c1003013280e0010b800100203800b82160400c0478068008ce0801808f00d23121c10030101c6c0010b8200602038d890217040096c071103400e083680c040706801c10020680016e70838200407580340010704064040706800bce0004008942d00041810022381c0c0010b82098020383400217
  | 7, 0, 3 => 0x400c044a068b446e080101c1a9d00041c10030111d140d0d382004071b034005c70400c04071b0342ae084f80c0407068a5c10190101ce60010b8200407030008c217040080e650681800e080c8080e0d000b9c0008018080e0d09b00010030101c1a2360400c040d1680058e08018080ef706869c1003010700e0d0d3820060222834002c7
  | 7, 0, 4 => 0x400c04071c00016e08278089c0d00085c0008018081a2905b0200407068180023704108062f0383400e08018080e5f00085c10030101c1a1a3eb82006020008416e7700020062f0383434c0801808940706addc10420101c6c06003820040703054002170002098020383400c080101c1a00083e1c1002038881a000d3820a4020383400107
  | 7, 0, 5 => 0x400c04b60383400e0801034002105841c10030101d3a0010b820040706818346070400c044706801cee080101c6c0600121c10740c8080e0d0038200602038d8005770400c040010a9816e08018081a002a02dc0008018080e380d30200602038358c0070400c04360883434e08018080e2200085c1003011286c2d003820a00203834620b7
  | 7, 0, 6 => 0x400c040700085e0e08018080e0d003e9c10030101c1a001eb8213e0203834001070002006020397c00c080101c1a06001ddc1003013e40e0010b820320203834342170002004110681800c0801808c20d0002dc10031781c1a00243820060203834de5e70400894070686820e00040080e00108b981042018080e1a303820a4030101c00217
  | 7, 0, 7 => 0x400c0407068a800e082100c04070698dc1003011640e0d14b82004071b000202e7041400407068b462e000400c040706991810030101c1a720038200602038e05a007040086c220680016e080c80c040d0002dc10500101c1a3124380010020383462a960400c04071c00090e08018096c0739001c1003013a40e0d00382004071b034002e7
  | 7, 0, 8 => 0x400c04001082df6e086800c040706869c00080c8080e0d0d302006023c01c1a1a70400c04800383400e08018080e060d085c1003011280e1a10b82004075e034001070406404070680016e0801808942d000c5c100203834341054b820980203800425e70400c040724068c0e0829108040703001c10030101c1a480d382006022281c1a1a7
  | 7, 0, 9 => 0x400c04fe0383434e000780c04070680181003012d88e0d233820060276034000b70400c040706868d6e08018080efd06801c10020e01c6c0d00382006020383400637040080e0d0012c20e08018080e0d003f1c109f018080e0010b820040706818006470413c0407068005ce0821064040706801c10c4018080e0d00380010020e01c00216
  | 7, 0, 10 => 0x40088e070008420e0801809ae071c001c1002238340c0005b8200602238348c3d70427c84020381800e08018088e0d23041c10190101c1a2d003820044a03834007f70002006910383400c0801809140d002b9c10c20101c1a004d3820044a038340c0070406404070680090e080c8088a0706801c10500101c1a060d382006027f81c1a1a7
  | 7, 0, 11 => 0x2084020300016c08018080e0d25919c00080185c0e0d0030213e03011285a00700020040d0017016c08018088e0d23069c000801128382d003020060203800962170413c04070681852e08018088e0d39119c10190101c0c0010b82032022501c002170400c04360692016e08018080e3630869c10670101c1a0018b80010035781c1a1a6
  | 7, 0, 12 => 0x400c040706869cee08210080e3600041c100203854002108382006022c81c002170440006020383434e08018080e7b068a5c1003010441a002a380010030101c00406043100602238348ce080101d900d00069c10030101c220d0d3820060203834905e7040080e002308420e08018080e0d2a801c1002039941a0008382004070681800a97
  | 7, 0, 13 => 0x419c06020383400e08018080e0010c0dc10030101cca0010b82032030101c2a0070400c04070686a04e08018080e0d0d299c000801808f20d0d30209e0227034002970002006023c0348cc0801808440d0002dc10030101ce60010b82004077601800217040080e0d0008c20e0004064040703001810420101c0c0025b82006020383401017
  | 7, 0, 14 => 0x400c04070041442e00040080e220686981002038d80c0010b800100206800162e60400c0407001bcc0e082900c040d0002dc1002038343460083820a0030111c1a4670400c04470383446e08018081a9d0002dc1002038881a0005b820060203836081a70400c041206800a8e08018080e0d001bdc1002038d800480838200436110441a007
  | 7, 0, 15 => 0x400c0407270d890e083a00c040706801c10030111c0e362438200602039601a2370400c5e0d0300016e00040080e0d0308d81107018080e0d0038200602038548c2170400c04070008c42e0836864040700085c1002250700e0d0d3820060203834007a70400c5e070680042e080101c1a003b841c0008010441a0008302006020380043067
  | 7, 1, 0 => 0x400c044a0686816e080187c0e0d000f5c10025281c1a000838001002038d80c486040640407068014ce080101c440d00121c10030101c346010b820060203835d00070400c04474503400e08278080e0600085c10500101c1a3110b82006026181c1a1a70400c04071c00042e084f808380706801c10420101cca0600382006022501c1a297
  | 7, 1, 1 => 0x434004070680062e080101c1a060d02dc1002038004210523820060203834004d70427c06020680016e08018080e0d001f5c10030101c007710b80010020e034000b60002006020880042c08018080e3623121c1108018080e0d003820060203834462c70400c04070d08420e08018080e0d0d3edc1003010340c1a05b8200407110345a007
  | 7, 1, 2 => 0x40080e0d030007ae08018080e0033085c10020383400103fb82084030101c006070414004070686820e080101c1a0600181c0008018080e0d15302004b6038340c0070400c04071b23800e08018080e0d002b5c104f01809140d0d38208402038340c1a70400c040730800a8e0801808942d0008dc1003010d8220d24382006020386842447
  | 7, 1, 3 => 0x40080e0d030b434e08018080e0d00335c104f0101c1a29083820040706818901a70400c040d0012c16e08018081a0005c29c10190101c00210838001002038340c646040080e0d031c800e08018080e0d0d15dc10030101c1a4633382006028481c002170430806020383434e080111c1a0005841c10190101c1a0010b8200602250345a1a7
  | 7, 1, 4 => 0x414006020386842e0801808220d000c5c10c40101c1a06003820060203c30002170400c04220883400e080c8080e0010911c100203834001054b820320203800342170400c040700120c0e080180a160706801c1002199280e0d00382006022281c1a0070413c060206801cee000400c04070698d81002038340c002238200602090d81a007
  | 7, 1, 5 => 0x4009d80d0300016e082780c040714885c1052018080e8e00382004077e8340c00700020040706800d2c082900c041106801c100203888220d003820040706868202e70400c04470008416e00040640407068018000801809140d57302006022c834000b70002184020383534c0801808f00706801c1003014340e0d00382006022501c00217
  | 7, 1, 6 => 0x400cb40706801cee08018080e0010aa5c10030101c6c482a382084022501c0c0070414004077203462e08018080e0d0d0edc110e0101c1a0600382084030111c1a4670400838070680046e080c8080e0d0015dc10030101c1a003e3800100203000420b60400c04070d084bce08018080e0d57181c10022501c1a002e380010031581c1a006
  | 7, 1, 7 => 0x40080e0d0d0418ae0801808940616801c100203834001087b82006026b81c1a0070414032020380042e08018086c0d001c5c10030101c6c6100382006024501c1a1a70410806021b00016e08018082a001082dc10025281c1a0017382004071b00042107040086c0d0300016e00040080ec806869810030101c6c0d25b820060203b901a1a7
  | 7, 1, 8 => 0x400c04073603400e080c80c04071b001c1003010e01a0005b8200602039bc342170426c06020383434e08018080e0d5d801c10670101c1a00333820040706818005e70444006020383400e08018bc1a0005841c00080101c1a230830200602238348c4870400c04f40380042e08018081a001182dc1003011280e0d1f3820060200084162c7
  | 7, 1, 9 => 0x440006020383400e083680c040700085c00080101c6c48083020060203834521a704064040706800d0e08018081a1a3002dc10190101c00212f3820060203b301a1a70400c04070883490e08018086c002402dc104f0101c0021083820062f06800340b70413c040d0300016e088880c040706801c100301114004610b800104f011381a296
  | 7, 1, 10 => 0x400c0407068016ee08018080e360a885c1052018080e0d25b820ce02038340c0070431006020383452e080c8080e00108b9c0008018080e2310b0200602068b400237040080e0d0d02c20e080101c1ac600041c104f018081a460d3820060206868163d7040080e220680042e08011280e0d000b9c1112018080e0d00382006020686816107
  | 7, 1, 11 => 0x400c05090680016e080101c1a001e841c0004018080e0d003020060206800cc0b7040080e0d0018020e08018080e0d82001c10030101c6c0d11b82006020901c1a0070400c04070686a2ae0004130040700085810025b01c1a0008389c060203834001a70410804070686820e08018080f1406869c10030101c1a0089b820040706818006f7
  | 7, 1, 12 => 0x40080e0d0306842e08018080e0d00459c10740c8080e0010b8200407068008810700020065a0383400c080101c1a2d0d041c1050018080e0d14b82004b61981c1a007040080e0d2406820e000400c040706935810030101c1a003b3820060203868420b7040080e0d3900020e082800c5e0d0002dc1e030101c1a002a38001003010b4002c6
  | 7, 1, 13 => 0x414006020686816e00040bc0e0d03001810500111c0e0d18b820a0030121c1a0070400c04070018042e08018088e071c001c1003012d80e0010b8001003011285a2360413c06020383426e08018080e3123085c104f018080e0d11b82084030101c342170400c047806800eee00043400407068c5810030101d160010b82004070680020e17
  | 7, 1, 14 => 0x413c0602068a416e082100c043608801c0008120080e0d0030200602039c8002170400c0509068b400e080c80c04001082dc10500101c003110b8200436088340c0070400c0407068c446e082780c04071b121c0008278089c0010b0200602038348c6070400c0407000847ae08018088e0706869c10c40101c1a00083820040706818007d7
  | 7, 1, 15 => 0x400c0407068022ee08018080e0d002e5c110e0101c1a00083820320203800420b70400c04071b08890e00040080021058418104f01809140d0038209e02270d81a007041400407068c48ce08018080e5806869c10030101c1a0038b8200602038e0004670400c04071686842e08018086c0d0010dc10030101c901a10b82006022281c34217
  | 7, 2, 0 => 0x4140040706a3862e00040080e36000b981052018080e3624382006020383401187040086c0d0002c20e080101c1a000d171c1003011288a0d0038200602038342a1a70400a12070300042e08610080e0d03069c1003012d8942d00382084190101c002170431006020380042e000406404070d0858100301034000b54b8200602038d862487
  | 7, 2, 1 => 0x400c040d0002deae08018088ec306919c10190101c9c0d0038200445038340c0070400c04070680232e080c8088e0706801c10030101c1a002bb8200602250b4001070400c040706a3834e08210080e0600069c10030101db40d00382184030101c1a0070400c04070686858e08018080e0d150b1c1039018080e0010b82006021b04400487
  | 7, 2, 2 => 0x406404071680042e08018080e0d0046dc10030101c1a1a1f380010020e01c1a2360400a1a070681800e08011280e0600085c10190101c004810b82032022281c002170400c044a1680034e088700c040700085c100203834005e083820060203834527a70400c04470691842e0801a441a00059adc10030101e340d0d3820040706b18002e7
  | 7, 2, 3 => 0x40080e0d03000d6e080c8080e0d0a801c104f011381a9d0038223a030101c1a0070400c04078e03400e082600c040706801c10030101c1a232b382006021b000420b7040640407068008ce0801808940d001adc1e030101c6c0d00382006024c81c1a0070413c040d0002c20e084f80c04070688dc10d00101c1a060038200478038340c007
  | 7, 2, 4 => 0x400c56070680058e080101c1a060d2b9c104f01808002105b82084030101c6c4b7040080e0d000b9c2e080101c1a0037841c10030101c1a001db820060203834006870400c0407068a49ae080180a3c0706869c10670101c1a00083820060203920425e7040080e0d000685ce08018080e0d149f5c0008018081a2305b000100a0101c1a006
  | 7, 2, 5 => 0x400c04110681800e08018080e0d0d291c10030101cc20d30382084030101c1a297041400602250b400e080111c1a0600119c10030101c1a152f382006024501c1a0070400c0407000845ce08018080e0d242b9c1042018bc1a0005b82004b60e01c1a0070400c051f0383400e000400c04362402d80008018bc1a1a05b020048a038340c1a7
  | 7, 2, 6 => 0x400c0407001bc42e080101c220d03001c1042018090e0d0038209e030b81c1a007040080e0d0d08420e084f93c044e06801c1067018080e0010b82006020383401217000200602068b446c08018080e0d00481c10030101c6c0025b8012c0301034000b60002006280383400c08018080e1a10a99c100301000622105b82006020383434547
  | 7, 2, 7 => 0x400c04070680052e00040bc0e0d00041810030101c1a29243820060206800172370400c040d0018016e08018080e0d231bdc1002038340c0073b820060203984346070400c5e0d0012016e001380c040706869810030101cc20d0d3820060203836440070400838070680034e000400c040706add81003012d81a0005b820840301034340b7
  | 7, 2, 8 => 0x40086c110680020e08280081a001882dc10022381c440d00382006020e01c00217040080e361103434e080c80c040706869c10030101c002162b820e8030101c002170413c06020691890e080101c6c3811001c100301034000b7d3820060206800163d70400c04070680248e08280080e0d000b9c109f018080e9d003820040706800207d7
  | 7, 2, 9 => 0x40080e0d000419ae08280080e0d00315c10030101c002193b821840203834341070400c040d4e8008ce08014241a060002dc1002038881a00233820060203800427d700020062f0380042c086200c040d0002dc1126018080e0d00382032020380042a670400c040d2406816e086800c0407068a5c10030101e4a0d0038200602069c8000b7
  | 7, 2, 10 => 0x410806020380042e080101c1a8e000c5c100301128382d003820060222834004470200c04070680058e080142c0e0d00041c10030101c6c0d30380010500101c62216040088a070680020e08018080e0010ab5c00080187c0e0d003020062f038d81a0070400c040d0d02cd6e08018080eec06869c1032018080e0d11b82006021b04400217
  | 7, 2, 11 => 0x400a120d030b400e08018080f2900085c10030101c1a00943820040730b201a1a70430806020386842e080101c1a002e02dc10030101c6c0d0d3821a00203834001070414004071b03462e08011e00e0d00041c10030101c6c380038200447038340c1a70400894070008420e000400d220d0002d81002250340c0005b80010190101c00a66
  | 7, 2, 12 => 0x20040706800fec08018080e5806921c112a018080e0d0038200407068188c1a70400c04070012042e08018088a0700085c100203834002e62b820040706800d61070002084020381834c08018080e36241ddc0008011381a003eb0001003010d822486040080e060008488e080101c0c000d085c10420101c0c0005b800100203834345c6
  | 7, 2, 13 => 0x430804070681800e08012280e0d0d041c100301034340b73b820060203836581a70414184020383434e080101c1a1a57041c104201808942d003821a0030101c002170002032020380042c089580c040706869c1002250340c2d00382006023c01c002170400c04070680144e000400c044a16869810031781c1a0018b820060206800bc0b7
  | 7, 2, 14 => 0x41080407030b400e080c8080e3606801c10030101c440d0d38200602038351c0070410804070300090e080111c1a0023041c10030101c1a001638200602038d8906670400c04790383434e08018081a00058b9c10030101c1b2d00382004070681800577040080e0d16800b8e080101c1a0024171c10030101c1a1500382006025b0441a007
  | 7, 2, 15 => 0x400c040d001bc16e082900c040706869c1002038881a002a3821ec030101c1a0070400c040706a7434e0801809fe0700085c10030101c1a0611b820ce0301034000b70400c04fe0380042e08291400407068c5c104f018080e0d31b820040706800162e70400c04078d03490e080101c6c0d001a5c10030101c002135b82006020883400107
  | 7, 3, 0 => 0x413c32020383400e08018bc1a001082dc10030101e5c0d0d382006024501c34217040080e0d0039c20e08018080e1a57085c10030101c1a005d380010030101c1a3b6041080407068005ce08610080e0d002a5c10030101c1a001f3820060208834001a7000200407068685cc080101c220d00041c10500101c0c0010b8200602250b400487
  | 7, 3, 1 => 0x400c040d0d08416e080101c1a2d000b9c1003014780e0d003820040706800902e70400c04075d80042e080101c1a0017335c10020381800212f382006020e034000b7000200447068188cc08018081a0005b15c10030111c004610b82006022c834004670400c0407068a442e08018080e3603121c1003011280e36243820060206cbc000b7
  | 7, 3, 2 => 0x4090040706800a8e08012280e0d03001c10030101c002173b80010020e01c1a1a6040089407068014ee080101c1a06002b9c100301034340b7db820140203834002c70400c050903834c8e080c8080e0034085c100301035d00005b820060203844002170400c040d0002e60e080c8080e0d000c5c0008018080e3625b0200407720340c007
  | 7, 3, 3 => 0x400c04071c00080e080101cc20d03069c10030101c349a10b800105001034620b60002006021c00016c08018080e0d00151c10030101c1a482a3820060203af800217040080e0d0300242e080101c1a0600481c105001808220d0038200602038d81a6f70002006020383452c080180a620706869c100301034000b3eb8213e030101c1a1a7
  | 7, 3, 4 => 0x430806020686816e08018080e380012dc104f010340c00233820320206800420b70400c040730800c0e00040080e2200085810022381c1a1a083820044a06800161070400c04070a800bce08018080e6106801c1003011280e9d0038200602039841a487040080e0d0300052e08010700e0d00121c109f018080e0d31b820060299034000b7
  | 7, 3, 5 => 0x400c3e470383400e080101c1a460d041c10030101c1a0034b820060203cd41a1a70400c04c30380042e08018080f3406801c1003011141a0005b82188026181c1a007040080e001091020e080c80c040706801c1002038d8440d24382004070006842107040081a060006816e08018080e0d25869c1002250700e0010b82006029981c00217
  | 7, 3, 6 => 0x400c04076403434e080101c0c001082dc10020383400102bb8200407760340c1a70430804070680020e08018090c0706869c10030101c9c1a10b820044a068b4001070002032020680016c0801808f00d0002dc10030111c0e1a10b82006020380042fb70400c04060008416e0801808b20706869c100301128002105b82072020383400217
  | 7, 3, 7 => 0x400c04070688c20e08018080f3806801c1050018080e0d25b8204802038d81a007044dc06020383434e08018080e460d085c10030101cca0d0d38209e030101c1a4d70410804070300042e08018080e0d00325c10030101dd80d243820060284834004670002004070306842c08018096c070688dc10030101c1a009b3820040706800b8217
  | 7, 3, 8 => 0x400c04070688c34e08018a00e0d00151c100203985900d00382184030101c002170400c048a0686816e08290080e2206801c1003011e01a2d0038200602250b4002170400c04b6038d890e0801808944500085c1042018080e360d3820060203854342170414004070008420e080101c6c0d03069c1050010340c0005b820065a0680016e77
  | 7, 3, 9 => 0x40080e0d0311890e08018080e3806869c1042018080e58003820040700084bc1070002004470691820c080101cb00d03001c1110018081a0005b8200407030b4002170406404072700042e080101c0c0024085c10022281c0c0010b8200602038d8901070400c04ca0383400e08018080e0d4d2b9c10190111c0e0010b82006020380042577
  | 7, 3, 10 => 0x400c04075803400e089580c040706801c1042018080e150038203202038008c217040080e0d0305400e080101c1a00108b9c100203b901a00083820060245034003d7040080e582e83400e08018080e0d9c801c10030101c6c480d38209e02038340c1a70400c046c0680016e08018080e3639001c104f018081a292338203202039cc1a007
  | 7, 3, 11 => 0x400c048a068b434e080101c1a8e03001c10030101c1a5f003820048a0383400107040080e0d0300058e080101c0021080b9c104201808220d00382098030101c002170400c0407069dc34e08018080e0d96001c1050610080e0d0038200407068015c10704108040703000aee000400c0407068f9810030101c70d60038001003010441a1a6
  | 7, 3, 12 => 0x400c040706a7400e08018080e1500121c1002039841a1a083820a0030101c1a2370400c040d0d26816e08018080e0034085c10030103400a605b80010030111c8c2160400894070681846e000400c0459069198100203c681a060038218803013901a0070400c04072c00090e080c8080e1500085c1042018080e8e00382004070686820a47
  | 7, 3, 13 => 0x400c04070a884bce0801809140700085c10020e01c1a0010b8200602038015c2170400c04f90383400e0004008440d0002d810030101c1a660d3820040706800521070413c044e0680034e080101e5c0d03069c10030111c6c0d23382006020883400487000200407068005cc08018080ee400085c10030101c1a007c3820a4030101c1a007
  | 7, 3, 14 => 0x400c04c30680016e08018088e07068a5c0008019681a0005b021884f011381a007040081a000d02c20e08018080e1a10951c10031781c1a06003820044a0e034000b7041400602038d890e08018080e0d003c1c00080c8080e1500302004070008420c570400c053a0383400e08018080f2e06801c104f01034004608382006028481c1a1a7
  | 7, 3, 15 => 0x2004070681852c08018088e0d0d02dc100301000420b083820060203800522170400c04071b000bce00040bc1a060002d810030101c1a009e3820060203834353b70400c044a0383454e08018a00e3606801c1050011280e0d18b820060203984342170400c044a038e000e081200c040706801c104c0101c1a002f38200509038340c647
  | 7, 4, 0 => 0x400c040d0002ce2e00040081a060d02d810030101c6c00173820060200068420b704108060203800a8e080101c002105841c1002250701a2d003820040706818005470400c0447068c48ce080c80c04070d085c1003014c40e0d00380010030101cc26060427c06020383400e082780c040023085c0008018080e152f3020060206800d6e77
  | 7, 4, 1 => 0x40080e360686820e08280081a0005841c10030101c1a464d3820ce030101c6c0070400c04070680080e083380c04071b121c0008019b81a0005b0200407308340c0070400c040706cf400e08018080e0d0d2a5c10030101c009a10b820840203800421070400c044a03834c6e08210081a060002dc10500101c1a3154b80010020386842106
  | 7, 4, 2 => 0x40088a070008420e080101c1b3f00041c10030103400461eb820040d03000900b70400c040d0002caee08018080e0d0012dc10030101c1a008538208402038d8440070406404070681800e086100c040d0002dc1019011280e0d003820060203800905470400c041c0383446e080180a7c0706801c10030101c6c0037b8200602038d8906f7
  | 7, 4, 3 => 0x40080e0d0a80020e08018080e360d085c105001808002105b820060203834014070400c04070684cfae08278080e0d0d041c100a018080e0d00382004332381c1a007040080e0d2312020e08018080f3506801c100301034e400233820062b2501c1a007040080e580680020e08018088a0010911c1002038b4002108382004070012042107
  | 7, 4, 4 => 0x40080f1a0680020e00040080e060008580008018088a00223020060203d041a0070410806020383446e00040084411068018109f01808ca0d003820040d03000166b7040080eec0681890e08014241a0600119c10030101c1a003f382188030103400467040080e0d4700020e080101c1a0016041c100206800161017382004071b08800487
  | 7, 4, 5 => 0x400c0407068020ae080180a860706801c10030101c2a0010b82084030101c6c487040080e360681800e080101c6c0d03121c10420111c0e06003820060203834014270413c06020386842e08018080e362402dc1137018080e0d00382006020391890217040088e0706800b8e080180800212f02dc10022501c1a2308382006020396000217
  | 7, 4, 6 => 0x400c5e070680020e08018080e310d085c10020383400462e382006020383426007040081a00058418ae080c8080e3600085c10030101c1a00a238200602038342a4670400c04070680046e08018080e8e00085c106d0c8080e0d003820060203834464870400c04070008458e0801809140d0002dc1003010441a0010b82006020383401067
  | 7, 4, 7 => 0x40081a0005840fae08018081a001482dc000817834000b083020040d0300016e770400c04071b0b490e0004008940616801810031781c1a000d3820060230834340b7040c806020383400e08018096c0706869c1003011e00e0d11b82006022501c462170413c044e06800fae08018080f1a00085c0008018080e5824302084020381800467
  | 7, 4, 8 => 0x400c0407069c834e0801809140d16801c10500101c1a310d381006022501c1a0070400c04071c00034e000406404071b001810022501c440d00382006023c01c6c487040088e07068005ce0801809d20706869c00080101c1a29083000104f011381a1a60413c32020380042e000400c041106921810030101c1a1a1eb80010020381800576
  | 7, 4, 9 => 0x40080e0d001185ce080101cc20d00041c10c4280080e0d18b820060206801340b704108040d0002c20e082100c04074e801c10190101c003110b820a402038340c007040080e0d4e81800e00040081a1a05841810030101e8a0d0d38200602250b4002c70400c04070686888e0801809c40706801c10030101cf60d003820040706800a8107
  | 7, 4, 10 => 0x4140062f0383400e08018080e0010a91c1003015180e0d00382006020383400647040080e0d000c552e000400c0407148858104f018080e0d1db8001003010481a0060400c04ff038d800e08278089c0d00121c100203cb81a06003800100317800420b6040080e360680092e08014240e0d03069c10c4018080e0d0d382006025281c1a007
  | 7, 4, 11 => 0x406404070680088e080c8080e0d00069c1003012281a1a573821840203834349a70400894070681834e082100c04001082dc110e018080e0d0d3820040d03000420b70002006020d08416c08018080e36068a5c100203834001034b820040d00120161070400c5e360680016e08018080e0010951c10020e11c0e0d00382032020383400107
  | 7, 4, 12 => 0x406406020380042e08018080e0d11addc0008018080e3637b0200602038d8224870400c0407068c55ce08018086c0d0d02dc10030101c1a003fb8200602438d81a0070427c04070681800e08018080e0d0a951c100203d201a06003820060203834013b70414006020383434e080180a8e0700085c10030b81c1a003eb82006020398400217
  | 7, 4, 13 => 0x200602069c88cc08018bc1a001882dc10035781c1a000d3800100301034007160400c04070680152e08018080e0d0d179c0008018081a461eb020041c03834002c70400c044a039c800e080180800481082dc100301114002105b820040d0002cd610700020060203920a8c08018081a00231f5c10030101c1a00a4b82004071b08800217
  | 7, 4, 14 => 0x1003015280e0d0038209e0301034340b7
  | 8, 0, 0 => 0x2084030101c1a1a70400c040706800424480400c0407068003421804108060203834000b8000200602038006221700020060203834340b70413c0602038d81a0080400c040706800421080000010030101c6c486000209e030101c002170400c040706800906f80419c060203834004880000010030101c1a236000200602038d800217000209e0203834001070002004071b03400107
  | 8, 0, 1 => 0x10020680016106041080602038345a0080410806020383400488000200602038345a1a700020060203834901a700020060203834e400700020a00203834003170400c040706800900b800000104f011381a006041480602038d81a00800020060203834003d700020060203834006070400c04071b034003180400c04071b0881a0080002006025b01c1a0070002006020383462467
  | 8, 0, 2 => 0x427c9e030101c1a0080002006021b034000b70400c0407068180046800020044a038340c0070400c04780383400488000221c030101c1a0070400c040706800425e800000100301000420b60400c0407068b4004880400c0447038340c0080400c044a2381c1a008000200509038340c00704140060203834002180002188030101c1a0070413c0602038353a00804308060203834001a8
  | 8, 0, 3 => 0x10031781c1a006041080602038340021800020060203834342170400c040706800420b80400c040706800349a80002006020383400c5704140060203b901a00800020060203834006f700020ce030101c1a00700020060206800620b700020060203834002e7000209e0301034000b70400c048a03834001a80400c04070680034ae800020060203834005e70400c044a03834002c8
  | 8, 0, 4 => 0x400c0407068008c108000203202038340021700020044a03834001070400c040727034001a80400c044703834001a80400c044703834e40080400c0407068b4002180400c040706800902180400c044503834002180000010500101c1a3160000010030101c700060400c044703834003d80002006021b0441a0070400c0447038340010800020060203834007d70400c04b62381c1a008
  | 8, 0, 5 => 0x2006027f01c1a00700020060203834006b70414006022381c1a0080400c04071b0340c0080400c044a038d81a00800021a0030101c1a0070000010190101c1a0060002006023c01c1a00700020060203818002170002006022501c002170002006022281c1a0070400c0407068008c1a80431006022381c1a00800020040706818001a704108060203834005780002184030101c1a1a7
  | 8, 0, 6 => 0x427c06022501c1a00800020044a0e01c1a007000001002038881a00600020060203834349a70400c040730834001a80002006020383400e770400c044a03834003180400c04070680042a68041400602038351c00800020060223834004670413c06022501c1a0080002006024501c1a1a70002006020383434ae7041400602038340046800020a002038340c0070002006027f81c1a007
  | 8, 0, 7 => 0x410806020383400468000200602038348c1a7000208402038340c007000001002038340c1a600020060203800424470400c04071b03400108000200602038003421700020040706818000b70410806022381c1a0080400c04b6038d81a008000200602039381a1a70002006022381c1a1a7000200602038004210700020060206818000b700020060225034000b70002004070680034107
  | 8, 0, 8 => 0x41400602038d81a0080400c040706800621a8043109e030101c1a00800020040706800202e700020a0030101c002170413c060203834001a80400c0407068008c488000200407068185a007000200407068180048700020060203834005770002184030101c1a007000200602250345a0070400c0407270340048800020a00203834001070400c044703834004880400c04071b034001a8
  | 8, 0, 9 => 0x400c04476181c1a0080002084020383400107000001002038343410600020060206800340b70002004070680016107000209e030103400467000200602068001610704148a0030101c1a0080002006020383400297000200602039841a1a70002004070680020c570002006024501c1a0070413ca0030101c1a00800020060203800425e70000010030111c1a4660400c044a0383400238
  | 8, 0, 10 => 0x413c060203834007d8041080602038d81a0080400c04070685400218000200602038d81a1a700020a00301034000b70400c04071b034000b80400c0407068008c2180002084030101c0021700020040706818002170000010030101c34216000200407068b400107000200407068009010700020060203800420b70400c040727034002180400c044a038340c0080400c04470383400218
  | 8, 0, 11 => 0x20060203c681a00700020060203834621a7000200602038351c00700020060203834002c70400c040706800620b8000200602038342a0070400c04071b0345a0080413c84030101c1a0080000010190101c002160400c04071b03400488000209e030101c1a1a7000200602038348c487000200602039601a007000200602038b40021700020060203800902170002006022281c00217
  | 8, 0, 12 => 0x400c044a03834001a800000100301034340b60002006020380042a67000200602038340054704064060203834002180400c044a03834001080000010030101c1a2960400c04071b0441a0080427c84030101c1a00800000100317834000b60400c04b62501c1a0080400c0407068b4003180400c040706800624880414884030101c1a0080413c060203834004880002006022501c1a237
  | 8, 0, 13 => 0x414006020383400a980413c06020383400218000200447038340c007041080602039941a00800020060206800166b700020060203bb01a0070414006022501c1a0080400c04071b0340021800020060206800900b70002004071b0881a0070002032030101c1a00704108060203834004b8000200602039841a00700020840301034000b700020040706800421070400c040706818001a8
  | 8, 0, 14 => 0x20060206800420b70400c040706818000b80400c0407068009077800000100203834002e600020a4030101c1a0070400c04070680034108000200602038353a0070400c040706800346080400c044a0e01c1a0080002006020680016e77000001003011285a00600020040706818004670400c040706800622180000010420101c0c00600000100203834005c6000200602038d81a487
  | 8, 0, 15 => 0x200407068008c10700020060203834004b704310a0030101c1a0080413c0602038340029800020044703834001070400c0407068185a0080400c040706818004880400c044a038340048804140060203834001a8000213e030101c1a0070000010020e01c1a0060002006020680016fb70410806022501c1a008000200602038340c1a70002006022501c1a1a70400c04070680090668
  | 8, 1, 0 => 0x209e02038340c007000200602038e01a0070413c06022381c1a00800020060203834002370400c04071b034004680002084030101c6c00700020060203854002170002004071b0340c007000200602038008c21700000100203818002160400c0407270d81a0080400c0447038d81a008000200407760340c00700020060203938002170002006022381c002170002006022c81c1a007
  | 8, 1, 1 => 0x400c040706800901a80002006028481c1a0070400c040706818002180400c044a03834002180400c0407068b4001080400c040706800901080400c0407068006246804108060203834001a80002004070680020a470400c040706800340b8000001003010441a006000200602038343410700020060203834346070400c044703834003180400c04070680016108000200602038d800487
  | 8, 1, 2 => 0x41400602038345a00804140060203834004880002006020383400a97000001002038004210600000100206818000b6000209e030101c1a2970002032030101c0021700020060223834000b704108a0030101c1a00800020a0030101c1a1a70400c04071b0340054804140060203834000b80400c0407068b4001a8
  | 9, 0, 0 => 0x400c04071b03400e000400c040700085800080101c1a00083020060203834004670002004070681800c08018080e4e06801c10030111c0e0d003820060203834002170400c0407068b400e08018080e0d00121c1042018080e0d00380010030101c1a1a60400c04070680016e082800c040706801c10030101c1a000d382006020383400107
  | 9, 0, 1 => 0x200602038340c0070400c044a0383400e000400c040d0002d810030101c1a0018b8209e030101c1a007
  | 10, 0, 0 => 0x10030101c1a006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 76
  | 9 => 67
  | 10 => 58
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc30e38c3f388fe030c000338820808082cf308631e7c6ffffff0c0457417fff000fffc20808fc0fc0fc03ff2000c3c710f870fe0338e1453be8669da
  | 0, 1 => 0xffffffc414d1435c30e38c0138862030cdb6338b78e1cf7d30cf79ce18393cf1c73c0c7701ffff041fffc2780b38e2493be8a79ebffffff000050414
  | 0, 2 => 0xfc0fc7fc03ff21738e0413be8269cafff34dfffce79fbc301c7c3f05781738e1c73be8779dfc71e38c7f789fe1000c3003e308fc0000fff0003df7f7
  | 0, 3 => 0xfc1fc2fc07ff20504108207e4119c530c2493388a79ebf3c000f3f820808ffffffc013d8614c71ebac41799625fff249fffca79ebc30e38c00388600
  | 0, 4 => 0xffffffc41450414c30e38c0138860038eeba3bebb9e2dfff208fffca182930c10433e8609d838e0003be820808cf3249cc74871e300008203e0109c4
  | 0, 5 => 0xfcffc7fc0fff21f000db6000358614000c30038308e000c30410c0407003fc3fc1fc07ff2033cf1453fec679db38e0003be8209c8ff1fc8fc17ff221
  | 0, 6 => 0xc30e38c0138862038edf73beb7efdefccfc0fc0bff208000fbe0003d9635fbe000fbf820808fff104fffc609d838e0003be820808fffffffc07ff617
  | 0, 7 => 0xffffff30087041cc30ebac01398624041082040411005c71efbc4179f627c71e38c41788620000c3003e308fc0fff208fffca09e838edb63beb78e1c
  | 0, 8 => 0xfbef7dfbfbeeffa00000003e0009c0cf3e79cff78ffe3c30208c070801e0fff3cffc1cf703ffffdb6ffff78e1c03003f03f000df7c71249c414871e3
  | 0, 9 => 0xfffe38ffffa8fe8c30000c3f000800c71fffc417df637fff041fffc269ca38e1043be860818f3cfbef3fbf8ffcc71fffc417df7f730c104338860818
  | 0, 10 => 0x2490000871e330c00033e82080830cc30338b28e08c71208c41481021fc0fc6fc03ff214fffdf7ffff7efde38edc7380b7e21efff145fffc669da
  | 0, 11 => 0xfff249fffca79eb0820410860061c230c00033e820808cf3fffcc77df7f7fcffc5fc0fff21afcefc5fc0bff21afbee38fbfba8fe830cdb633eb78fdc
  | 0, 12 => 0xfff104fffc6081830c000338820808c30c30c3f308e0030c00033e8209c838e1043be8609d8fffffffc17ff635f7dfbef79ff9e3d000cb2000318604
  | 0, 13 => 0xcf3efbcc779f7e7fcffc0fc0fff208fff34dfffce79fb38edf73b8b7ee1e30c18630087001c03103a03f400de5000df700035e7d638e0413be8269ca
  | 0, 14 => 0x3800080030c10433e860818fff1c7fc1c7701ffffe79ffffaffebc30208c3f0809e030cd34338b68e1838e1c738087601e03303903f400de3
  | 0, 15 => 0xfbe0003d87f4cf3249cc14870230001c700005701700008200001000438edb63beb78fdc30c000338820808c71e38c7f788fe0f3cf3cf3fbe8ff8
  | 1, 0 => 0xc30c30c3f308fc0c71000c7f400800fcefc7fc0bff21efcefc0fc0bff208f7d208f79ca1829ffffff000057417c30e00c01388200f3c104f3f8609d8
  | 1, 1 => 0xc3f38fbe330c104338860818fc0fc2fc03ff20538e0413be8269cafff000fffc20808c71ebac7f799fe5f7d000f7fc20808fff249fffca782b
  | 1, 2 => 0xfcffc6fc0fff21cffffff3c0c7041c30cdb633eb78e1c38e0003b882080838e1c738087701ffff000fffc209c8fccfc6fc0bff21cfc2fc1fc03ff202
  | 1, 3 => 0xffffbefffff8ffc3cf1c73c0c7601e30cc30338b28e08fc0fc1fc03ff203fffe38ffffa8e28c71000c41400000fbef3cfbfbe8ff8fc0fc8fc03ff221
  | 1, 4 => 0xc3fff0c07df7f7cf3000cc7400000c30fbec3f3d8ff4000e380003887e03cf1c73fec779dfc71efbc4179f7e7f3c208f3f8a09e80000003bebafbeb
  | 1, 5 => 0xff1fc0fc17ff200c30e38c01388620cf3041cc74061c2f3c000f39820808ffffff38087041cfff000fffc21809000eba0003996253cf0413f8c2780b
  | 1, 6 => 0xcf3efbcc179f627fbeffffbfbfeffefccfc4fc0bff218fc0fc4fc03ff210fffffffc0fff61c000df700035f617082fff0863df7f730cdf7338b7efde
  | 1, 7 => 0xc30fbec073d87f4fff145fffc669dafc1fc0fc07ff20130cfbe338bf8ffccf3249cff4879e3cf32cbcc74971e7000fff0003df637000db60003587d4
  | 1, 8 => 0xffffff04045141538edf73beb7efde0001450000461d2ffff7dffffeeffafbe000fbf820808fffebaffffb9e2d38e1453be8679dbfc0fc2fc03ff204
  | 1, 9 => 0xfc3fc7fc07ff217fff249fffca69ea000104000040010f3cfbef39bf8e3c38edb63b8b78e1cffff7dffffefffb0411c7040457017f7d000f79c20808
  | 1, 10 => 0xfbefbefbfbf8ffc000c3003e308e00082df708635e7d6f3ce38f3fba8fe8fffffffc17ff614ffffffcc14d743738e1c73be8769defff000fffc209c8
  | 1, 11 => 0xc71ebac41798624000fff0003de7f6c30e38c3f389fe1ff1fcafc17ff225ffffff08005641638ec303beb28fc8fff041fffc2680acf3fffcc17df637
  | 1, 12 => 0x38e14538086601aff3fc9fc17ff223c30fffc073df7f7c30000c3f0009c0fc0fc5fc03ff212fbed34fbfb68e18000c30000308600ffffff0000d1435
  | 1, 13 => 0xfc0fc0fc03ff20000e03f03e800dfffc1fc7fc07ff21738e1453be8669da0c30c30c0417007c30e38c3f388fe0c30ebac3f398fe438e1c73be8769de
  | 1, 14 => 0xf7ddb6f79f78e1cfff186fffc7081c3cf1863c0c7001ccb2e79cbf38efe2041000040401001ffffff000050414fc3fc3fc07ff207cf3208cc74801e0
  | 1, 15 => 0xf3cdb6f3fb78e1cfbe145fbf8669da30c00033e8209c8cf33cfcc74d71f73cf0003c0c2000830c104300860018cf3249cff4879e3000f7d0003ce7f2
  | 2, 0 => 0xfff082fffc3180dcb2249c870861e20820410be0069c2000cb2038318e04082000086000000000000000000000000efb00039f7e7fffcb2ffff38e0c
  | 2, 1 => 0x1c0fffc30ffff28e08fbef7dfbfbeeffafbe34dfbf8e69fac30f7dc3f3ceff23cf1453c0c6601af3ce38f3fba8fe8fffd75ffff6efda
  | 2, 2 => 0x3cf0000d71f7000186000050014000c30000308600c30e38c3f388e20cf3efbcc779f7e7fffd34ffff68e18fffffffffffeffefff145fffc6681a
  | 2, 3 => 0xf3cf3cf3fbe8ff8f7dfbef7fff9ffdffff3cffffe8ff830cdf7338b7fe1fc7128ac4149102538ed753beb6efda000cb20003186040000410000061c2
  | 2, 4 => 0x60001c0fffefbffffbffef30cfbe338bf9e3d00020800008102130c00030082000830cd34338b68e18c71ebac417996250c31c70c0457017
  | 2, 5 => 0x3cf1453fec669daf7debaf79fb9e2d30c10433886081830ccb2338b38e0cfffebaffffb9fedfffdb6ffff78fdcc30208c3f0809e0082041080006002
  | 2, 6 => 0xffffbefffff9e3d0c32490c04871e3c71ebac79799e2534ddb6378f79e1dcf3e38cff788fe03cfdb63f8f78e1cc71ebac7f799e2538e000380820008
  | 2, 7 => 0x38ef7d3bebeeffac30e79c3f38ffe338e34d3be8e79fb000145000046012c71cb2c41718604c30ebac3f399fe530c00033882080838ed753beb6efda
  | 2, 8 => 0xcf3000cff400800fbedf7fbfb7efdec30e38c39388e20000041000007003cf3efbcff79ffe700008200001100538ec303beb28e0838e0003be820808
  | 2, 9 => 0xf3c104f3f860818041eba04079962500000003e0009c0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xebaf7debf384fe0b6d8a2b79e00000df7aebdcfe9d7a5ffffff024000100fff8a2fffe00000fc0fc0fd23ff080a28d34a39300e6069a75d6b61e69da
  | 0, 1 => 0xffffff024000100ebaf7deb6384180b6ddb6b79f7be7f20851423016285a145082140c7b01ffff8a2fffe00000fffaebfffe84180ffffff024000100
  | 0, 2 => 0xfc0fc0fd23ff09ffffaebfffe8418069a75d6b61e69daeba820ebf27b01f69a75d6b61ff9dfebaf7debf384fe0ebaf7debf384fe000075d0001fffff
  | 0, 3 => 0xfc5fc2fd2fff0857df7df7f6d9d9c5b6daebb79e84180fff8a2fffe00000ffffffebf3841809658a2949e19625fffaebfffe84180ebaf7deb6384180
  | 0, 4 => 0xffffff96de00100ebaf7debf38418069a0006b6019625fff8a2fffe0000069a75d6b61e69dafff8a2fffe000004922494860841807df7df7f6d9d9c5
  | 0, 5 => 0xfc5fc2fd2fff09f00051400017be7fa28d34a39300e60000000000000000fc0fc0fd23ff08069a75d6b61e69da69a75d6b61849c0fc0fc0fd23ff080
  | 0, 6 => 0x9658a2949e00620ffffffffffffffffc5fc2fd2fff08000051400017be7ffff8a2fffe00000ffffffffffe69da69a0006b6000000ffffffff63ff180
  | 0, 7 => 0xffffff164c001009658a2949e19625145082140c190059658a2949e196259658a2949e0062069a75d6b6184fe0fffaebfffe84180fffdb6ffff7be7f
  | 0, 8 => 0xebaf7debf3e6ffa69a75d6b61849c0ebaf7debf384fe0492249486084180145082140c7b01ffffdb6ffff7be7f03a03d02d000f7f000249000084180
  | 0, 9 => 0xffffffffff84fe0eba820ebf2000009658a2949e7b63ffffaebfffe8418069a5146b616285afffffffffffffff00075d0001fffff20851423016285a
  | 0, 10 => 0x24900008418069a0006b6000000a28d34a39300e60000000000000000fc0fc0fd23ff09fffffffffffffffffc5fc2fd2fff09fffffffffffe69da
  | 0, 11 => 0x69a2496b6084180492249486084180fff8a2fffe0000049275d4861ffffffc5fc2fd2fff09afc0fc0fd23ff09aebaf7debf384fe0fffffffffffffff
  | 0, 12 => 0xfffdb6ffff6285a208000230000000ebad34ebf300e6069a75d6b61849c069a75d6b61e69daffffffff63ff180b6ddb6b79f7be7f9658a2949e19625
  | 0, 13 => 0xdf7aebdcfe9d7a5fc5fc2fd2fff080ffffffffffe69dab6ddb6b79f7be7f145082140c7b01f03f03f02dc00f6500075d0001fffff69a2496b6084180
  | 0, 14 => 0x20851423010084069a5146b616285a9658a2949e7b01fffffffffff84fe0ebaa69ebf284180a28d34a39362e7a145082140c7b01f03a03d02d000f60
  | 0, 15 => 0x75d0001fffff00000000000000000000000007b01f145082140c19005fffffffffffffff208514230100840ffffffffff84fe0ebaf7debf3e6ffa
  | 1, 0 => 0xebaf7debf384fe0fff8a2fffe00000fc5fc2fd2fff09ffc0fc0fd23ff080b6d8a2b79e00000ffffff024000100ea0f60e9b384080ffffffffffe69da
  | 1, 1 => 0xe9b3ffeffb6ddb6b79f6285afc0fc0fd23ff08569a75d6b61849c069a0006b6000000ffffffffff9dfe5fff8a2fffe00000fff8a2fffe00000
  | 1, 2 => 0xfc5fc2fd2fff09fffffff164c00100fffdb6ffff7be7fb6d8a2b79e0000000000000007b01ffffaebfffe84180fc5fc2fd2fff09ffc0fc0fd23ff080
  | 1, 3 => 0xfffffffffffffff145082140c7b01fb6ddb6b79f00e60fc0fc0fd23ff080fff8a2fffe006209658a2949e00000ebaf7debf3e6ffafc0fc0fd23ff080
  | 1, 4 => 0x75d0001fffff492000486000000ebaf7debf3fffff00075d000184fe069a75d6b61ff9df965aeb949e9d7a5fffaebfffe841800000006921ffeff
  | 1, 5 => 0xfe5fe2fdbfff080820820809200620492249486084180b6d8a2b79e00000ffffff024000100fff8a2fffe00000000000000019625b6d8a2b79e00000
  | 1, 6 => 0x9658a2949e19625ffffffffffffffffc0fc0fd23ff09afc0fd4fd23ff8daffffffff6fff18000051400017be7f49275d4861fffffb6dfffb79ffffff
  | 1, 7 => 0x49275d4861fffff69a75d6b61e69dafc0fc0fd23ff080b6dfffb79ffffff69a75d6b61849c05d72cb5c6c9d18500000000007b63f00075d0001fffff
  | 1, 8 => 0xffffff02400010069a75d6b61fffff00075d0001e69daffffffffffe6ffaeba820ebf200000fff8a2fffe1962569a75d6b61e69dafc5fc2fd2fff085
  | 1, 9 => 0xfc0fc0fd23ff09ffffaebfffe8418000051400016285ab6ddb6b79f7be7fb6ddb6b79f7be7febaf7debf3e6ffa145082140c7b01fb6d8a2b79e00000
  | 1, 10 => 0xfffffffffffffffebad34ebf300e6049275d4861fffffebaf7debf384fe0ffffffffffff180ffffff02400010069a75d6b61ff9dfffffffffff849c0
  | 1, 11 => 0x9658a2949e1962500075d0001fffffebaf7debf384fe0fc5fc2fd2fff085ffffff024000100ffffffffff84fe0fff8a2fffe000009658a2949e7b63f
  | 1, 12 => 0x6201afc0fc0fd23ff08049275d4861fffffebaf7debf3849c0fc0fc0fd23ff09aebad34ebf362e7a000514000100e60ffffff024000100
  | 1, 13 => 0xfe5fe2fdbfff08001a01d024000f7ffc5fc2fd2fff09fffffffffffe69da145082140c19005ffffffffff84fe0ffffffffff9dfe57df7df7f6dff9df
  | 1, 14 => 0xb6ddb6b79f7be7ffff8a2fffe7b01f145082140c7b01febaf7debf384fe0000000000000000ffffff96de00100fc5fc2fd2fff085492249486084180
  | 1, 15 => 0xfffdb6ffff7be7febaf7debf3e69daffffffffff849c04922494860ff19f145082140c0000000000000006201aebaa69ebf28418000075d0001e6ffa
  | 2, 0 => 0xfff8a2fffe1900549224948608418069a75d6b61849c0b6ddb6b79f19e654920004860000009658a2949e0000000024900009d7a5fff8a2fffe19625
  | 2, 1 => 0x75d0001849c0fffdb6ffff00e60ffffffffffe6ffa69a75d6b61e69daebaf7debf3e6ffa145082140c6201affffffffff84fe0ffffffffffe6ffa
  | 2, 2 => 0x2490000ff19f00000000007b01f820820809200620eba820ebf20062049224948609d7a5fffdb6ffff62e7affffffffffffffffff8a2fffe6201a
  | 2, 3 => 0xffffffffffe6ffafffffffffffffffffffffffffe6ffab6ddb6b79f7be7f145082140c19005ebaf7debf3e6ffa000000000019625000249000084180
  | 2, 4 => 0x492249486084180fffaebfffe9d7a5b6ddb6b79f7be7f000000000000000145082140c00000b6ddb6b79f62e7a00000000001962500000000007b01f
  | 2, 5 => 0x7df7df7f6de69dab6d8a2b79e19625a28d34a3936285ab6d8a2b79e19625ffffffffff9dfe5fffffffffffffff69a75d6b61849c0000000000000000
  | 2, 6 => 0xfffdb6ffff7be7f000249000084180b6ddb6b79f19e65b6ddb6b79f7be7febaf7debf384fe0b6ddb6b79f7be7ffff8a2fffe19625000000000000000
  | 2, 7 => 0x69a75d6b61e6ffaebaf7debf384fe069a75d6b61e69da00000000006201a9658a2949e19625ebaf7debf39dfe5b6ddb6b79f00840ffffffffffe6ffa
  | 2, 8 => 0xeba820ebf200000fffffffffffffffa28d34a39300e60000000000000000ffffffffff9dfe5000000000019005ebad34ebf300e6069a5146b6100840
  | 2, 9 => 0xebad34ebf36285a145082140c19625ebaf7debf3849c0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 60 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 60 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 331 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 331 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 331 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 331 then wireAt i else 0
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
  | 5 => 40
  | 6 => 1358
  | 7 => 2884
  | 8 => 801
  | 9 => 25
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfa210620f935eaa9f6874ecaee83ca36e913cebce66532dde416aa1cdf4cb610de61ae49d69b2cd9c8373744aed958c79ea694959c55d1e59bd84cd599a736069929b0f693c40a2a91a3b17291262c6289e2f8a9822e75997ed278f56c4ef2136ade0f2b69a05634619cd1a060fcfdaa55ec7df651ba902c4d0bc2944368f71440ba5b353cf59fa738b6d6a13233ae3a2f85125b27818dc71a077bf20bb9718b
  | 6, 0 => 0xc3a36550c2133e40c0bba520be6965e0be427c60be2fe130b733dba0b486ca20aea1fe70ae213d90a7c8e9f0a6305e50a56f84f0a5242330a4f764b09f9a8d609d61b6709cf589909be471009b1bf8f09806107095022a308c070ee08ab860d0863363e0833a7bb080a3e6d077295350768eced073aaeb3072b8745070c6cf5064b3dd805fcea2e0559ff55052da8c80504cd6b04c0e2a604831d92047b02f80464a6ee03d6d761036fb926036cfe0a035a47ec02f4eecb02eecedf02c95a9b02a306e4027b432e024022630212fae0021246c701f6244201c0354901b60b0f0198ba72017b73030167beda014ae29b0138b9810127120e01236b3600c78cfd
  | 6, 1 => 0x19ecd0ff19b9c86819a4c687196ca7cb18d1e2f418890a61185ae16017ceac1c17cdba0a17ba9f9317802805172e1b2316e82dd0167b58e816597d231658ec56164e746c1642f6d3163e5b09160be5361603466915e4d57e15c1237615ac2a15156ea40414eb9f3414dac258149bf4b21490f1a414498cb914230f8813f2ead713b01bb81344de6f1344276f128e1422123f0b7911f7fb6711a84b35116923371123dc5510e5e7b810de114410bbc7a41044947410241e6c0ffb78280fec37ea0fb71aff0fb606520f86f3620f343e280eccb7400ec214200e5cf1d20e4951230e21d9990df6d63f0dc163400dc001ce0d9ceb350ca844b50c8860980c3c6173
  | 6, 2 => 0x249261992456e6fa24510d232435e1a12426b6882417a42e23a8da942374b2842356c7972315db4222d4d29022cb4d0d22b2f47522b125d5229311152280cc8f21f40ce021f0559321a84b1b211520d4210b9d9620b566dc20a6759120a5607b209b5dd3205e4a882039fdd71ff4e3db1fe5a0601fe40c9d1fe205301fd230b01fb469791fa49a0f1fa1ccd21f8ce2cb1f27bac61ef8d5a81e7d06331e5d01b71e06cafd1dffe20f1dafaea91d998bf21d83ca841d7550671d423dc31d2538f01ceeaed11cde46ec1cd098531c9c49da1c1b43aa1b9c1f8c1b84586a1b2f0cef1ae554351ae042511abed4631a8ff4961a88d7961a693b721a59d46c1a50b283
  | 6, 3 => 0x32008a2931cbe82831cace2031c5695e31bfdf9c31ad60fd31842eef30fe791c30f1c3a630984fe3307cd31a307263ac30209e242fe7dae92fd1cef52f7ad77c2f6cd2222f6607d92f4793a92f032d962ed593102e9eca8c2e346ced2d77d34b2d07191c2cf6ecc32cecc2542ca7cc942c9ef41c2c80658f2c6fe6122c5491b72c1701f52c05dd8b2ba9dc9c2ba11a442b86667e2b4fd7bb2b4d7e462b449a4c2aa7044e2a836b2f2a41dc492a1cd3222a0608f6299109a42963ab01290e566528ae58f3289ee26728794e86281d3cc027f8686f27ae3ca32788d4ea273651b226e159d826e0329026d20e7c26c6f053263f8ca3256e61e7253a55a1249ef172
  | 6, 4 => 0x3ee107283e832efd3e51fe3b3e4618253e2fddfb3df2511e3def2f623dec393f3dd105283d7b1e3a3d4fe6f03d4337b83d2a8b303cc637593c394efb3bf5e13b3ba67adf3b8640143a7e649b3a7c57573a2cf7ef3a2a2cb73a0f53ea3a0064ae39df606639d7892e39c149e839a6d15b393f505138d4220938c2cc773860a14c382b0c473802995b377e5c103759ed07372278543722068536dd829436cb19c335350ac33504537134cef39534c9c58c34c425b134ab512834736aa6345b65d3341a0694340b27be339a36b6338f24783387c5c4337c555e3333a868332b6ef932e1d16a32de478332b99430329818b032951f29322057b6321069ad32092078
  | 6, 5 => 0x4cb07ed14c9646ce4c6b89114c2ca2424c1409894b70540d4b47045c4b3334694b30d16f4ac407dd4a9e414049dd73e949bb56c149a58d67497e066349635e1a48e4b99d48bfad1f4891cbd948893a7a483aaed348354be147d9102947d3629f47a969a64798997147741cc4476b24b947527a77474cc984472f7da24702b57b46f6a95146a2bb7f4613feb145fc619445ce0eb945aef5db4542974f4531711044c1745d44690c9c445c4c58440ace844407b5d1432fedd242b5338a426ebeb5424669e9423c51f54232f8084212d87e418fa307417a81cf4126cadd406d72a74027ee413fda45403fadf79f3fac35253f83c2aa3f313b653f2786f23ef2b380
  | 6, 6 => 0x5768ff625744fb3f5738c896571da9845700057f568d2d9a561cbc7f5602fb7755e554dc55c6956455c4d39e5594f79c558736755506dcd0549bf6a4549a7fe15483357b54703f9a546f0da5541329e953ed5d7f53a4ff79539e2c0c53569780533b5aed5336b8fd52eccf4652ae6bf2528981965282631d5262fa2b51f33a3851a5ece7519642d451733a1151437b4050e8303c50af376650acb275508cbf0e5078a62f504483b2503e33675023ca0e501cadf04ff4b7c24fe391834f9a737c4f85d0be4f6f88a34f46d6e14f1835854ef442cc4e6a9c174e3e364d4e3cf9254dd2cb024dc310d04db290ff4da861dd4d461be34d34f5a44d2a337e4cc6026d
  | 6, 7 => 0x632b41c662783ea462671865623d605b6232d19661f37b6561eae90961b225f261a210066185c10461113cc260fe64b060ae963b60882eda606dc5225fa9c95f5fa5e51f5f77f5955f76091d5f6fde955f61d1765f3c4d2a5f3555ee5f26e13f5f19c6fe5f16df6a5f038a135eb484ae5e9f7df25e7a8a095e504c7f5e177c725d97b4845d81099f5d43ac935d3edab75d091eae5cd76c4b5cb15bad5c86ba0f5c440bac5bf0e2135bec13055ba1b0a05b208f905b18a40e5a85e4375a69c52c5a22c19f59efac055973c87a596c9ae7591d44925901f2e358f9470658c465aa58afb4c0587531435865c9fb585233eb581e0aa657c0fe8557ae785757a5cc03
  | 6, 8 => 0x6fe55b666fd7e09e6f91d3996efc35346ed06dff6e646fff6e5339d36df384186dee4efd6d9fe8fb6d9b8b716d7798196d51290c6d4d3eba6d36bf876d293e1e6cb25be96c704b8d6c5aa1cb6c42f2486c21d2206c1e71dc6b3ae2d26b2ed6a86b02a04b6af8b8256adc05ab6acb5e986a53a82a6a471a2069ef4aab69ddf4ba69a1306669904ec96944bcec686f9e9f6868dbbe685f39ef6821830468135aad680a38c4680487e767ed7c8967d3572567cb5035679f896d67734ea9675761d86738953966c490a2668cd2c6660ab14265fe598765f535ca65baa7e5654da47865333af364f9bab1642c2a2764201dfd641e4d8c641d45fc641272976381bd98
  | 6, 9 => 0x7ad2b1d07a3090507a12efc479bf63cc79a8eca5798f56d4796c4bf67916907278eb4ea278cb254c78c7d28f7863ba0b7857272778435cd0782415f177ea519077daeb0877d65963779590227758a99a772dd007770cc23e770a4f9f76e6994976e41f85769fd8347667f493764d3db576343a8c758f3ea7758c4baf75441ea474d7ed0374b1b01a7499b8d1746e6feb745e265f745bf7657435acd474297a2b7402aff973bf063b7397d8a3737f043873795b7272f3ad0c72b0ab21725dd5a472404b7071b8dcd0718bd240717f7b38712304d470fa58cb70ef3c8970d3d36170c7a0b870c44dfb70b02e3b70a9504a70800c2c7053a2937020915d6fffc4eb
  | 6, 10 => 0x8620b41b85ea534985ded79e858f9630858e135d852dfc9384fccbd1849708d58485fe9884682a1f8464003e843355b684073d218400673983ee054e83e1f6b683b15b92833bb76a8323fc7a82efd65982d62f53828879d682834bcd82707825823172d882064d6581dff07a8153f4e181414c0580f382ad80ba614480ab3244808545537fd9ddf77fd89b127f6c39c97f5676647f39b5777f3959137f31549b7edb9a9e7e92c19b7e69eac67e1ba9fe7def16457de1ec3e7d73adbe7d5a6cf37cd33e0b7c75d25e7c3df2b37c2cfebf7bfdc61d7be6a5ae7bd83eff7ba536437b79c12b7b766e6e7b4845a57b3b493a7b3832d67b15ef617b05c3067aec9402
  | 6, 11 => 0x8f648a5d8f5b968a8f508dfb8f4929488f013e468ec179958eb287ac8e9732a68e637c058e3f9c948e33b0768dfd480d8dd299278dc7001e8d93cb818d8949e88d7584e38d5638b28d3f102a8d31cbf38ceac1a68ce6acb38ce3934b8c9a8d698c6474958c3cb53e8c0b847c8c03ebcd8bb4e0268b8de4ab8b8b46c38b3765c68ab797c68a8c3d068a818ef88a62711d8a58cf848a34f76c8a18015f8a0896d789fd17fc89f2d53c89b5630c89904920894db45b8927abbd88fcfe5588a39e31888918058888c9e7886fe80b882c14f7882b9467881f883d881dc30087f545e287f351e087e66eab87b9eaef8759faf8870cce2886fdb9b28666763186665327
  | 6, 12 => 0x9ed629319ea165819e8ae2429e154c869dbaeca89d4787839ce633969cdd57e49cca8f8c9c98a9c49c8c1db99c8528689c2d8d179b4287b99aaf15399a6f3c869a48b0d09a16aad099f11a8899d68c8999d1f9499959be179904299798ecbaaa98dbe36c9899c99c9884b99a986dda2b979a14f19774dd0297680ef1972141e596e1342996b0156196875dae967cda38964586169640051e95d61dbb957846259570bdb99533af6b95198630950c00b894c70af894858c639463775c9391693f936920fd93448aa49311a7b39285138c927cbed591d307f591afda2591aab7529180cfe5915f21809129b39190b9e8c090a834e08fbe575f8f96905d8f6aaa97
  | 6, 13 => 0xaa9b5389aa87f0dcaa847d16aa74db97aa4ba25ea974a9e9a9550891a9313c76a92d66d3a8fc3611a8f87ec4a8de5be5a8cc5a0fa8cb6c5ca8b3ae99a85d8fc1a8423f27a7f9a7f6a7e45e4fa7b7364da79c9d6da78f7857a74dc391a73d3e48a6b9a4e2a6428ec8a5e01c3ba59a5c9ea56135aca54b0c17a51cc68ca4e0dc78a4aa9c84a4a6ab5ba4a33afba4336107a40d5a75a3f6d802a3ce607da3b30acaa39edb1da2e8117fa2b299cda28bb227a27adb1da1f49f1ca1ccb02aa1745b98a1712555a1397e21a130b1cda10c3c9ea0f4fa30a0f03f3ea0e702e7a0d4561ca00cc293a004e4a59fd24cb89fc0948e9fa475839f792b6b9f73f7109f6036f9
  | 6, 14 => 0xb749d50ab726c1ddb71a8f34b6f425fab6c99751b6c5d4eeb68300adb65b39aeb62261ffb5dd6c3fb5d8941cb584a2a0b5756b2fb574c2ceb56e3fb3b53b688ab53a114fb49e51aeb4658e97b4458a1bb3d97076b3bd0503b3ae3899b3742e26b366e795b2cf5ffdb2c6cf50b2b6e371b2ac7dddb2a94375b28b7570b24f5845b22a735bb1f140f5b18b9460b17daeeeb0997879b0512c3aafa67aadaf43e0bbaf08af4aae62d9dcae57b51aae4b13deadb0c883accc37b2ac9a31b2ac637b96ac420587ac2b7f37ac2345c8ac146625abf7829babf1d10fabc0a752aba71aa3ab942333ab41f29eab16eba0ab08407caaf860f8aac34abcaac2a4efaabd402d
  | 6, 15 => 0xc4d40b42c4ceb1b0c4acc54ec448c592c3e3198ec3b8384fc39803bac343f675c2e2eb44c2b1b8dec2953df6c25f196dc2374191c1ccafa7c18bc2e7c1352120c0e967dbc0cff91bc0b8461cc0aefa8cc08f8cb2c060a091bffa8c4abf955eabbf746d33bf390179bf1e13c8bea6ccaabe90789cbe868541be61d6eabe2aa185be2947dfbe190808bde0f0d3bd6903e4bd15572dbcd086aebc8af9adbc5d60ffbb969c62bb6a6c29bb4b98ecbaba6805ba7d2ed8ba760891ba5bfb4eba12ff39ba02015cb99d485ab931e345b924f23cb921473bb90c96c2b909d58db8e5e347b8dcef74b8d1ed15b8c66859b89cfd0db8459233b7e4bc8eb7aab166b77a8cdd
  | 6, 16 => 0xcf1ab5a1cf171212cecc6501cebcaa6dceaf6068cead08eece86ccaace2bf56ece29d713cdd1de6ccdcf1fcecdc9abd4cda8d4bccd57a29bcd475e69cd2507f6ccd2d707cccb81b1cc334abecc2be02acc1b0ff5cc185312cbbb7498cb8d5c6fcb74888acb7135cdcb647589cb4b1321cb17fcf8ca98c28ac9b598bdc977acdcc9683370c913f75dc8db6852c8897092c882ccedc857821bc827eabec7f8f211c7ec199bc7e9128dc7b35684c7b29091c7adf1c2c79e5043c782a721c77aaa0fc75cace6c73218f3c7174307c70806fbc6c8e06dc6b0bde5c6655b7ec63e5f4dc62ccc73c629356bc607d091c5e72888c56ee417c5416d45c538072cc4fa9fa4
  | 6, 17 => 0xdb261fa9daf0972fdae03706daad28aadaa9fcc1da383ba1da062e03d9f9fb5ad9b46e59d9a66d0ad927d397d8c42e3bd89dbbeed88a24d6d87bcc47d86ab16fd80cac5ed7fb60e2d7d47c79d7b76097d6e56b31d6de009dd6cd3068d67c7d24d6676959d6296e4cd61b8a9cd60f57f3d6066420d5cd3068d4c63881d4503689d436cf52d42f64bed41e9489d3de0a00d3ccfb48d3b8a802d39be04fd3808fb5d35c3488d33862eed3131394d2ed129bd2da0b31d2aa18ebd297b45fd2834135d221b060d1e84691d18fbae2d18f0343d17b00e0d16ec878d1424602d102e522d09da2d2d09c8eead07870dcd064dfbbd02b6f52cff7dc4ecf352890cf1bb415
  | 6, 18 => 0xe7d03111e7b1908ae79b72b4e79012cae7772d12e7764d0ee75e9919e6f28cebe6e625cce6c9023be66f6ee8e634dc25e59a4bdce593b346e580f6c7e5799238e55d9213e5219532e516adb7e4f03ba6e4dccb30e4db98e8e4ac1bcde445cbaee440d274e3fe87c2e3bca898e39955eee3412337e2beccd1e1fd7feee1bb05bbe175b772e0cb2df4e0c17866e0bbe7c1e0b4aa59e0b0c46fe01030f2e00a1c14dfcae54bdf8c8e36df60b63ddf5a5d1cdf221a95dec927b6debcc174de4103b4de12dc87dde79403ddba6133dd9f330edd2f9183dd2400f6dd1e109edd151ccbdceb3ddfdcc9e4eedbf2177cdbabcc45db80865fdb7868cbdb5eef34db3059f9
  | 6, 19 => 0xf1257916f0f66ff4f0e6fc98f08bbbebf0508069f045d3b9f022b9f0effcf153ef9ca2e0ef97af03ef73f2caeef7ec21eef7bf38eeae8071ee983d24ee8f2be5ee500a9aee4b7661ee3c5afaee3860b9edfc1596ed9737daed8e5467ed399139ed2d83a3ed2150faed055d2deca5e3edec8faf72ec495042ec452a34ec0dca4febed4b1aebeb83dbebd12c0feb9e1ad9eb9cda82eb556a1aeb5178f1eb1a9bc8eaff5329eafe0066ea43bbc7ea43782fea3eaea9ea176e26ea175907ea11722fea0bd545e9e1f97be9bc24cae986d3dae968f213e952a116e950b74ae941c7bee92f85eae9119382e8aa3937e88dea35e804341ce803160be7e0fc3ae7d82b47
  | 6, 20 => 0xfdaefc54fd774b2efd6000eefd0ce8b8fcc2358bfc6aae66fc4b8f41fbe63620fbd7a947fb642096fb3ddc5efac582e7fa872d69fa59062ffa571f61fa53b7f3fa14b28bfa0ec233f9b2867bf960a0e4f91f6502f8fb78dff8ae7a8af88f407ff86a8a06f84f9455f805289ff7d3716df7b69cf8f7a0aa37f7840b79f72fa2aff6f3cc6ef6b20505f686a70cf6514843f60fd2ddf6045e65f5b020d9f5a67af9f524d58ef5096424f4fbad49f4a3b4a2f49d0d12f4998b8ef47971c7f46e453df424cd48f3ece6c6f3ccd4a1f3c7c120f3803ce8f344ff48f30184faf2764c7cf26422c5f25b3195f236ffd9f20ac97cf1bfa95ef1a5fb7ff1601fd8f145765f
  | 6, 21 => 0xfff0e45effbb8497ff7df0b5ff5e4d00ff497bc8ff0d80a2fe72aae0fe5ae3befe5a8348fe3ca734fdf9659afdf4a2a0fdeec27afdbbdf89
  | 7, 0 => 0x5eb793805eac08505e4af2405e066a505dc741205dba0bf05cad42105c6c8a205b79d2005b2eac505ab6a770583d1110581d4ac05640497055fb027053be41f0533fba60532d23705032bb404fdb9ef04e70ca904ddb57304dbe27c04a90eb504670a8d03dfcc3803afd08103a901fd0387d652036514f1035efaa80359d3360331cac60312e37b02f5b12502d3c23002d338cd02c4fbd30298e12a029758200294dda5023de7c802210919020eb91801cc122e01b3c5c501ace79001a61b810195bb81018e690b018c5de90183aeef017f2b12015f40100143b54c011f2433011892180118105d008ac9390084b00c0045ce3a0025265100161144001528ba
  | 7, 1 => 0xb64c0700b486ca20b24a2690af1588d0ad79ab60acc9fe20ab126a70ab0e2e70a98adaa0a2d480b0a2c3ff30a200d4a0a0778440a02080a09f877ff09f7460b09d0162a098b74fe098a34cd097f4255097b206e097a53e009691cef09565891094b711c09426d5e090422d808ea402b08dacad908bd92c008a584ed089c5ce70895d519086df8bb084975360841c3aa083591010828fed70821c8800812e9d208028ac807f8197307e60fd707ccb65107a1618d078c51520749dc2007344a2106b6b95906ac907606a93f060694c2350686615c0683e8ed0677b9320674bcee067338410630021d0620bd3c060d9687060532f905ff9a5405f6b71805f06037
  | 7, 2 => 0x119a20571194d57e1182c6e91168de38115a8b5e113c4ee911360960112ec5f5112e07291127b80a10fafe6d10f5763010deced510b2702e10ac6f65109959ad108dfb00106e2b61105d8aea1056c74b10391595102925b9101cf3100fe61c190fc4cf050fb89c5c0fb19ba80f8f22d10f8655e90f713d840f573c4f0f505f990f4449ac0f33aab50ee047db0edabba70e876d810e86711a0e82cf3d0e791c2b0e6c73120e68f5ce0e61f0f40e5684bd0e4dee2b0e499dbe0e4468b30e3c2cda0e2d6bf20db766cd0daeef0b0d7862cc0d37803a0d2f75e70d0fc52b0cc285ab0c9328990c8d604f0c3207be0c3025590c2d1daa0bf762420bd38b9f0bb35515
  | 7, 3 => 0x16c4ecbb16a7a1ad169411ed168e4be6167ebc1d167b58e81642038616295c7e16202697161b6076160e528215ef008615e78dfc15cc3d4a15c20c2115bf0bfb15b01190159b56a61585bdc915653d68155fc4db1557491214d22dbd14c6220014c1c47914b7c4bd14a46d62146dd678145be6f114498cb9143162c8142e49d61419704e13e889c513cc3ac313b009e013ad7a42139c18fa138bc72e1357233a134ffb8f1347f58c1344de6f133bd6551332ca0112ed65f812e7b17412e220cf12dd98a112d12eb212af8f0b12a5b21f129e49aa12819f61127ef21a125667471238304e122ebf77122391de12235b8f11e861ff11ccceba11c9fc59119bc962
  | 7, 4 => 0x1b5e8fd81b5e255b1b5aa7ce1b401b731b23c71b1b04528d1b01564c1adb9ef91adaf36e1acf13831ac426e21a939d131a8dde0a1a8c40601a7cb64b1a6abccf1a528cec1a28899f1a0fd8341a0c6a941a0397ba19f66a1f19ecd0ff19e4b47719dee4d419c4d8d119b9c86819b45c2419ac22b51990580c196c97d4196926bf1958781419524f05193d834c1936fcc819324a89191d9692190f233f18aff3f9189d6d1518917f9418911d691863ed87184b81dc182077a4181c66c017d900ce17d58bc317bc20f0179f5fdc179a106d1779933a1769b970176707ad17496d561747ce4017345874172e4496172babbb170706f516fd86d616f8c3a616c75507
  | 7, 5 => 0x21da3c2021d28361218a64562179757a21770d2e21701c68215c2f81214d3e852142aef32125b16721125065210940e420e577d620d1d0a420b14afe20a0f1a920583cea201d447c2016bee31fe205301fd910571fce16b31f975d991f2f304f1f020d2d1ecad99b1ec8714f1ec420c61eb4212a1ea89fbe1ea11a031e63a9eb1e3de7a11e2227861e0943ad1dd9276e1dd8bf9c1dc9b08e1d815c911d7fe65b1d7550671d4bffee1d491a0a1d34ad891d1ff9bc1d1e25bd1d0839f91cfddd5e1cbc6c011c8ea6f71c7bfee11c6ef0421c6686f61c3932451c1d526b1c0feb111be0e6681bb8628c1bb5a1481bb028501ba123781b8f4bc21b8240731b67bfdb
  | 7, 6 => 0x26b7a5be26b4e9aa26a27124269d048526804281264e1b392613f6fd25fb5ca025f197ff25d07e9b25cd4ba525cb7c6e25c5d19325c57f8825c57df725b7586925b376bf25836aef256b385625630fd725613c15255eaa502525ce5d2521fe0625044d2724f9dce224cde72424bff095249ef172247870ae246a0b8a2465f4e22461748c245dbecd245478e6242a74e0242944c22424fbb6241eb84723e95a4623bab69823b508f123ab3eec23a8da9423a12dde234f8d88233e83e62305e8be2304dae022e111cc22d543ba22a39c5a2287ac362269a2fb2254b62c225227cd223fc74c22272e9b222383cc221bd38f21fcd0dd21f0559321e3ed0d21ddcc2e
  | 7, 7 => 0x2cf45da32cee43b12cd48a3e2cafca952cadaf6d2ca651be2ca016f22c85fe972c79f1012c770a0f2c60eef42c51898f2c35d6762c2fa9972c1be5ab2c05dd8b2c002f4b2bdb5fbd2b4228192b3e9fc02b351a482b32a9b92b1ceac42ae9294e2ada82fe2abf74ef2a7126642a6bb0532a20277c2a1cd3222a14a16929ebfa5729e09a2c29b42da029b0a1112966419d293e105d2935e746292d13082920d6ee28f2496d28e13c0c28ca225b28c3a7c328938c3a2885da4d286eb3dd28688a6f2862a65c283f1c4d283206ce2817f98f27d6774d27ccdec927c003a92773e486276e8c7427600cab275a273d2755b49f2726dd472718a769270591c126be4e09
  | 7, 8 => 0x33b5a960339b148f33702fda3357f35b334de1f8332b6cf0331102a832f5b1f632dfc4cc32dfb21b32b0148932a1551e327951d13278a3aa3276ea7c326f6bb3322057b631ef11e031bc3063318eb2df317bab92314b3006312ec51630fab30230f28d1230f1c3a630ec4ec230c16e8330b4684030984fe3308cca8f304cf6a4304a086b302f8f99302c87ea2fd90f922fae3fae2fa0d4092f775b232f52df4e2f4cd03b2f33f4072eee210f2ec626e02ea3657f2ea07b222e80ed852e73ac012e65c3952e646d4a2e2d1f6d2e1f778a2e1b0bab2e11824d2de216ba2ddbe4da2dd5e4112dcf806a2dc3a2552d8369372d81375d2d7eac952d7195362d529a65
  | 7, 9 => 0x376a4f693738bfb7372278543722316637130f6736fc90e836f9bbb636f1a5a336b24fbe36a23f29368109a13664453f366071743651a62f364f253836287075362670f83622fc1e35e7bfcb35d968a535d3146a35d151bd35c4726635b6e27935ac22d83592eb57359077123588daac358231293578c84e3574f68835747c40355f5546355ab1d03551a029354c0f9d3545db6c350d1855350b331835017f8434ea9d8534d1c21a34cef39534c3851934aeaf2434ae4d7b348e20d4346c53a434647388346153103457b94234481f543434cfff340e40b13409b911340587f83403b3df33fcfc5c33fa941033d28ccb33cb70f333be834033b9b7a933b8069c
  | 7, 10 => 0x3d2ac41d3d290aef3d084ce73cd54ec73cc6e37d3cc208833cbb43653cba8dcd3ca49d893c83af333c54033b3c4e2a8a3c4b2c0a3c37b4823c33c6be3bed95723be9c87f3be89f973bd827d03bd23dc43bd1ee373bbb8b303b769f903b6671ed3b2204c23ab58db03aa265f23aa128873a9e17353a87e35f3a7c283e3a7a6f103a75749a3a728eb63a6372fa3a48df3c3a1fbb533a1ccf353a046aa13a0064ae39f2135639e75bbc39a04182399c2e4b3977cb6c3946c7173929bb1a3928b26a3924d043391f6c3e38d197fd3888048438879a073872f208384ed6f03836fda13830cd08380d96e9380acf4537f910a137e4209d37cf471537c08b4037ac804e
  | 7, 11 => 0x43a70ae5437e9152434430ef433b59b643327a6c4328f2a34313322443063dc342fc4e1d42ea7fa9429bb67042856e2f4266f78e424c735b424c63d0424b72b2423ae50a42334ca541df900c41deef1b41d7fe4d41bf15a941be98b941b769044197cdb1418491fc41814761414e706240ffb3294070448f401912e6400c1e223fe0c39e3fda45403fcfecc43fbcee743f8fab6c3f5b35893f4ff09c3f4bef103f43650b3f313b653ef2c9303ee60e733eadf8b13e832efd3e7a10813e6a270f3e686bb03e51fe3b3e4848ff3e4480d63e43b4d13e3948983e294fff3e24e9a83e0301fa3dc5aefb3da22b0c3d8f351c3d7b3eea3d6f2a1f3d4cb79e3d4337b8
  | 7, 12 => 0x4861424c485e935b485d290d4859eb604852601f4841558f4832d9ae481c977a47d4af5047c9c35d47c2ddf347c0936847aab26147527a77474faf68470ecdb246f3f1d646f27fda46da305e46da15bd46ba482546b17d4546a31a04468e8ff9467f3648466217a94646e00c463514bc462698db462101e5461df00c4613499f45e42abb45dd1c1545d0f49d45ce452445c38cdd45bd00e645b2ffb8459ded53459a7aba4592b9b04591ff1b458c1b0845843dcf457ce10245750b4045361a9f453113c3451c5fcd4515936d44faffaf44efaef644e3171544d8eb5a44b0b53e448b58424485ab77447f138f446609b6444e189143e12dec43b24b3943a9e289
  | 7, 13 => 0x4ef8dc934ee201a54ed160d14ebdb7684e83f48d4e7332bc4deb64974dabcdca4da171e74d737d174d2885244d05e0e44ced57874ced057d4ce69ba94cd3f7294cb5b6454ca0b7c64c9ad3b34c980e0e4c8b8f134c740c7a4c49ee244c23c8644bef9b8c4bc432324bb6a0f34b979ccf4b7eba714b5b950a4b551edf4b550f714b4480574b36c4a04b3334694b237d8b4b225d2b4b0b8b664aee95694ae0c4aa4acb33594ab453ea4aad2e1c4aacdde34aac3dc34a9df9b84a5fe4354a3e699e49da573b49bb56c1499b5245499696494988577f497e8ab74965d1f749601924495faea7495a2b5d4935d6a0490997204904d46948b7e8114880087e486b9cc5
  | 7, 14 => 0x5542d75a5539a68b550f9dbf550d954954d4d23254bff8aa54bb1162548235c2547d82545478803b547155cc546f02b9544656545438ec19542aa9325423306253ed427d53b79f1453ae93755396465d535d66b75336b8fd52fe543752f219fd52b8d9aa52afc25752afbfc352aa721f52996d675288c9f2528577355271f78f5270f6e452368d01521c2316520a8f83520551e45200f47051fb152a51e1ba9751db4f1a51d54e5151cea8ce51bb968e512fe88d50fc017750f4e59f50edadf150b00b3f509d684b508bf31550816807505919fb50500dc65048a4f0500d7a314fb6c13c4fae4aff4fac91d14f9537884f88446d4f47ef4c4f25ad804f1c75a5
  | 7, 15 => 0x5bb789ce5b6d297d5b60eb4b5b4487ad5b3466665b31e90d5aef23a75aedf30a5ac4dc715abecab35ab8a9c85ab660905ab5abb15a9cf1fb5a910ab55a85e4375a762c4a5a757c235a64b4d15a5fdbb45a24f22f59d8d2e5599470e75982dca9597460c8596f80cb594545ac5943b165590e083a58fc5c9c58cb110658c2ef5958a7bd2d58a40ae158a0143c586751255830b8815813abce580aba2258039e4a57ce496857b0cc4c577e86915718f8f75710d06857106ce85702d8b156f51c3656ed834756b59cc5569515865675b68d56713ef9566c91085656652455ec56f355e554dc55af346c55a0b5dc559d3e9555784b9c556115e6555e5e3655590dfe
  | 7, 16 => 0x622d0e0961fb068261f7222a61ef1f5f61db876d61c7627361b0ce8d6178d6cc6169902161597ca76158bd676130d0bf61233947610ca97860d35735609ba710606da59b606980db602bde886013f4556006ceba5ffb7b935fe0e3785fa2262d5f708c5f5f6459b65f4c913f5f48864b5f3adfb35f2aa0ae5efa21385ed434e15ed2ab605ecd75065eb20b5c5e71f8f65e69bf875e531b045e2d20ca5e2767d55e1f89135e0f872a5dd95d565dadbc415d6ed9405d4eba3b5d4b8dda5d3edab75d2da2335d257fcd5d2418025d0c7e285d091eae5d03b9ec5cff8ca15ce665d55c90af7e5c876ec45c8704475c7c04cf5c10fc105c0aab315be3a0065bbb23a8
  | 7, 17 => 0x68243cbe67e20fe067e1e51867dc94e067d6a2c867d44f0c67d19928679e3ab8677e5f12677c5e4667729a9d6767de4a6742cff16722ad0066f41fba66e4cb6d66c9cc5266c490a266c18c796689a5d16684cbfb667cc29c6678e4496673126166606e58664adcf265e93dc065e5a9e965de297b65dc67c365baa7e5659a5792656aca3b655e6589655c4e5a655258d6654da4786515d9bc650c780064d9641d64a72b81649fdc346494341264770da4643c9fe5643bf4796438425e6430b85d6412729763dc693963ca382663ac53e56397fc726387108f633cbe4b631b9b4d631a3e7162ce0a6862bc2e5c62adb27b62a89ff76245d479623567bb623465e0
  | 7, 18 => 0x6d0d50876d043ea96cfa59176cf10f6b6ce7882e6cdf4af96cd1684b6cb058c66c7982e66c7367036c6b07056c6767be6c453e1d6c3eecd66c2af73f6c2962e86be1a7606bce1fe76bcdbcba6bc738476bad69396bacf0ba6b7a5d706b78b4ba6b21f2666ae8dddb6ad99ffd6ad97ffd6ac1901e6ac0491a6a8d10a46a7eb5736a7bb2e16a55e1356a4b76f66a38ec4f6a167a296a0822086a05ecf069de091c69d6d8ac69cae70769c1909169be6e3d69bc6b26699d81266991695b69904ec96986998d697c5b6069548d2469273a4169183bbd68ff83c268f8c50e68e6746468cdc73668badc8d6897a6ed688509b66868dbbe685a9ab6684bb6fd684b70a6
  | 7, 19 => 0x732b86d672fd911972dc8f7572db844772bc21e472b36323727f37757241060971fe46de71ebea7c71db444a71ae27907199924471541dde71519d7a712532d471155ac471045df270ed466970e324d970d8105170d5313b70d14bca70be612170ac39d170a9d22a707dcbb870754ac0706fc19e704ef53a704b1802702759d96fffc4eb6fef05cc6fd9346f6fcf14bc6fc2e2136fa79ee46f93c2616f6d0f5f6f53468b6f43ea976f0af5a66ef09bc76edf7c9c6ebac4046eac48236e991aae6e7c58996e7696f56e74d7686e6656486e2ca2d66e2c414c6e0c2cba6df384186d8dd8eb6d72199c6d6cbf2a6d51290c6d2896db6d25116d6d2479296d113c85
  | 7, 20 => 0x795b686a79227995791876bb79125abc790cff8978f708f978de61bf78ba6f2e789de8b678734632786dfc597862d689785ddb12785978f0784d1d8877ee511d77dfd53c77d8b58c77d6999c77d62f1f77c708b577c666a777af7d4477ae613576e3013076d220ec76b13fc476abcfae76a9de0e767a28457677772d766eb0717669dadc765550137630c279762fc5e0760ed9de75d1f9dd75917a1c7590c5d1755f4484753c1a05752dd3547527fdbd74fb6bb774f8aee274f44fdf74e4177e74cc570674c6a80d74c4f4bc74947084748985367480d24774653a047438a39874197fa673d2f705739f2b39739605b4737fe7a973722950736cfd007334bc72
  | 7, 21 => 0x7f34c9357f1dbf9e7f18940b7f020d067efd09c87efaab3c7eee8de77edfd0f47eb814087eae7e217e9e811e7e7ba7e07e75968a7d6e9ad67d4a419d7d291a647d15cdf37cfa45237cf9986b7cbd2ffa7cb3b30f7c9e0aef7c9a010b7c9266867c8d73057c338dfe7c2e85b57c2395e47c1ebfe47c17aa447be686bf7bdb22907bac4d1a7b8acdea7b7c8fb07b38ee6a7b3759e07b21e2117b1dd25f7b103aa87b07922d7ae56f737aa4be5f7a831aff7a7502867a6bf5b27a5ac6337a5716df7a5120837a372d217a32935a7a2c29837a20e58d7a1e53c87a0fda817a0b0fd079fd2fbd79f15f8f79ef6f1079cbc2de79c656d379c3f69f79a8eca579919d0f
  | 7, 22 => 0x85437c80850b95fe84f3169584c9baf484b7032484b6a26a84a52c198498b90a848eec4d84831b26846d0fdb845b963e843f18338437049b8428a1a984135e958412639f83ee054e83e60dbb83cbd3c083c636ee83bf71ac83b31a7d83a8b9b683a7f6e483a64b19838cb9c8838cae8a8387f403836543f0834096fd83114e2f83079e2782ff3dfb82e41c9182e3654682834bcd827719248243cba1823e560d820e3f918201726981f3a52c8145bc3281414c05812d517a8128f3f3810ac0a18103242c80ffdf7b80f9bccb80f382ad80b8c97c80b4f63780a4e2c7806943d18050a21c8032d812803070bd7fca39d47f7cb5047f6c93bd7f6b0f107f68f9c0
  | 7, 23 => 0x8a5a207e8a58178c8a41daa18a3b11f38a201d6f8a1fe8d98a1656d28a0bb91589f3be1789f2d53c89dd480289cf4ea78991ae11896e589c896a347b8952d794894e9e1a894b51d9892bfd1c89148cd388db8b0388d6051288b87acb88a97277886fe80b8869664f8847b1508833f5518820bb4987f2185f87bb934487ba31dd87b15a3687a82a1f8795d2088778f3be875b509f87592602874f8de98744881887428a31873c288b8738fb498737715886c78a4186bb989c865fd91e865cf899865a60268651125b864f43ae864f2f8686453eb986036e8b85f6bca685f083e285cf5b4385c3ca7585ae8a6385940efa858117fb8574e55285721f6a8562cae2
  | 7, 24 => 0x8f648a5d8f5b968a8f46728f8f295bc48f2191d18edf64cb8ed340a08eb6e2ca8e588eff8e3ecefd8e3c73528e3337608e032ec18dbdf8cf8db99b488db211478daaa0f98da5d4788d9ebf6c8d9ceb668d7869e68d3c43d68d3009608d2939978d19555c8cfc5fa38cf889688cf0a16a8cf076808cbb13f68c8d2a158c8473f68c839dfd8c7cbb378c764e5c8c6c2dc88c6c29718c5fd6378c3afb688c29f8e18c1523f18c0605448bece6c98bd60d088bb803958ba1dbf28b9bfd9d8b90331e8b832ba38b76bbc28b6a2f168b6716aa8b61e8a18b55b5f88b3227778b2f2b7f8afce5448ae435ad8ae291308ac1d3288a9f1bda8a9de2f18a7a9db88a753539
  | 7, 25 => 0x94f20c5594ad7817949410e39490138394872291947c97ec9475b1e3945c2a619437159c9413414f940baf2d93db5acd93d352ba938b73e2937ec4bf935f620693593a8c9353153f934f2dc493384e8a9311a7b39309a0c392fe575092fb6e8992d1721092c2ab7292baeec892aff38b92a935379281b4d39274f2959274a52892646ea3925aa1b39227ce5f91ae8ff0918b8cb4911c7a099113ee3f90f916c990f46bf390ccfe88909887c3909647579091e73c909197af9071a97c9061903f9033b524902705c5901c386b901bee028ff96af68ff0a8ab8fcffd1f8fcc35dc8fbfa2c28fb464b68facd3798faa2cc78f8b65ae8f7932808f6f7fe28f6a7ab5
  | 7, 26 => 0x9a4707359a43ff869a3db8bf9a3d99a19a31aaa69a1dcd2a9a16aad09a0181f199ed80b299c9a77399bcd2b79996391b9976ff8e995d02aa995097ba992c9f8b9929f73199151b4b990ffb6b990e95b2990b8d2698fd6fd798dfa50a98c4c27c98b5e8a798a4197098a2066198a0d7649866b45d984dd5389836ef26981bcd0c97eea95497e6f80697b291b397956ff49773f44297680ef1974a5a399747c8749735be7097356364971329b99709d5519702333596fae5b596ed6b4b96e4c09796dbefa196ac7d51969c8921967933609677bd2a964c72dd9607d66b95dce18f95be33659582c4dd9570bdb99556175c9553881e95522fc3954c91e49500b1f1
  | 7, 27 => 0xa06a0ba9a05bb1f0a05159cca03a73baa03751b7a01eb416a010042b9fe8dfc29facc0799f75beff9f73fd629f67cab99f4b06189f2debc79f248ff19ed629319ec9c6e39e7b41be9e6f30de9e59eb029e5912e49e5702349e56811f9e4ff7719e3bb3879e33d4ec9e31fd9a9e014e379dfc23f69dfb72369dea9d8c9dcf7e389daa7bcd9da9a9399d89fca29d6618129d3e8f329d168f169d14bd429cf729b79cacdfc09ca61f269c926e6c9c6d66999c6395789c0945a09c029e899bb404629bab3d6d9b9c0f759b751e6d9b6f9ad19b52b2589b345e369af4ffc09af3a5179abbbe959aa4422b9a91b62d9a7f96a99a759f419a72a9309a67f3379a5e5fd5
  | 7, 28 => 0xa5592595a5514052a54213c6a5295b17a51841d6a50738fda50155e6a4cfed9da4c7070ba4ab5541a4aa9c84a497a2f7a488eb17a4626ff5a406231da3f9c68da3d38329a3c6d6c3a3b74bbea3a5dd34a3a12717a3a09916a3731f65a35426d4a32d150fa317fe4ba2fff5aba2f38b05a2e90f99a2e072faa2ad26aea2aa8ca7a29f09e9a296fa28a28a69a4a283e794a2664e8ca22151bea219d787a20f8e61a1e31c9fa1de28c2a1ce7672a1c22db6a1b60c82a18ed7a9a1745b98a16e18cba1607947a14a8c27a1492d27a13bd84ba129dd9da12496a4a0fe9350a0cfbfc5a0c255dfa0b62e74a0a58af5a098813da08d8ed2a083dbaaa07a6a93a06bbb55
  | 7, 29 => 0xabb8bae8ab7b52adab65e7feab51733aab16eba0aadb85f3aaaeaa64aaadf602aaaa4cddaa9488bdaa4ba25eaa2e3a96aa19eb2ca9f95003a9ed9ce1a9d1fb06a9b94552a9925c3da9907e58a974f4a6a9744f92a9536d8da944cd73a8e5f55fa8d0e661a8cc5a0fa8becbdba88b5d4da8819eaba8757e8da86f31f2a85b9c23a84315e6a837e8f9a826f6dca81c76a6a7f0afa5a7de7870a7c6ddb5a7b5d4dca7afa488a778c454a76b4f4da75d1072a743d37ca7352dc1a731a107a71daad5a7070867a6e386d1a6d49e51a6bea662a6b4befca697cd48a6768364a65571c8a6375980a621bb44a61de4fea600dd48a5f66f26a5d302cca59a240ca57de989
  | 7, 30 => 0xb128a3d7b11cca9ab0e12fb9b0e0351cb08e6291b08687b5b084d519b0772feeb03e1077b03b1c5faffef67faff0b358afec201eafe9653dafe5bcc0afd780a7afa67aadaf9bb56baf9a15f8af552038af50b42daf427483af35259baf2fe34daf25680daf2022c0af07cceaaf009061aedcbf88aed822e5aea90596ae9c0b6cae7a07f8ae61e737ae541a5fae45eeb5ae43e66cadf95653adf62d26addc392fadbb5be8adbb0c5bada685f3ad9e7681ad8298d1ad74bff1ad642a73ad444677ad412c15ad31ac4fad09eef0ad0806d3acf52806acca639aacbf819aac9a31b2ac8096e5ac7e3138ac5efcdbac40f81cac11e4e2ac08d977abd61055abd01660
  | 7, 31 => 0xb6b1624ab6836d7bb662d8edb657f013b6537e22b63e8ff7b61f16c7b60754e6b605cce0b5ffd712b5ff4747b5e0fc76b5d7adb6b5cd2c2bb5ca4c10b5c668b8b5ba85f3b5a0c1abb5902909b58b1f69b5837c8db5784485b574c2ceb56c967bb554a760b53b688ab5151766b4ddd1dfb4c9c506b496566bb47bed3ab4728320b4660b32b457cd60b4267005b4122ae2b3f02373b3d6fdccb3d5df57b3d5dde5b3d1d119b3ae3899b3ad647fb3842a74b3821a32b369e4f5b3686ebfb33dffa7b320141eb3129c5ab2df328bb2cd5eebb292ea5eb26acb3eb254ea37b24a514ab1f1e989b1e52945b1e3c17ab1a60c98b186bec4b177d426b176d427b165fce9
  | 7, 32 => 0xbbf2c6b6bbecc5edbbe6e79bbbc9da20bbc7133abbbca07bbba3605bbb969c62bb9554cdbb6bf353bb697c41bb49c479bb475f2cbb067030bb05258dbade97aebac6d6c8bac6ac71bab76194baa8cd21ba743687ba601c8cba4a6497ba47a138ba3e134fba395bbeba21ee6dba0740abb9dd9279b9cdd598b9c6ad7bb9a5abf7b99d9155b97a58bbb9720104b954389eb91637dcb8f64ab0b8e29d7cb8db78a7b8b4c543b8a54226b8a2641cb8a23c8fb826e064b802dc33b7fafb32b7ec80c0b7ea4c53b7d2bcfab7c51bbdb7bc432ab7aa7e56b79c1ddcb77e2effb758a4ccb753747fb749d50ab7401fceb737b8cab73008afb72bfc32b6fad8c9b6c99751
  | 7, 33 => 0xc2a65918c27ec8c1c26e9b1ec1fd94bec1d9b175c1ce592cc1c5ae3cc157bd32c127140dc11b76cfc10c93d2c0e82d6ac0c437dac0a7fd53c091d8acc072b2eec02871debfcca165bfc737d9bfc1787dbf9201d8bf8fc338bf654938bf24a393bf1361a9bf0cc1abbf041dc7beec49cebed77046bec47efebeab9042beaad687be9f0fa5be937088be82db32be813a09be78817dbe672923be381453be1a8f32be196fedbe159bfbbe14369cbe04ba19be014fb1bdfcbc5bbdc47c07bdad5056bd603f2ebd5c6ceabd2dda18bd189bfabce0ee17bcd904bbbca06b93bc9d720ebc8cd216bc7ca571bc7607b4bc57fc22bc4e049dbc28f49abc030dbdbbf8394e
  | 7, 34 => 0xc8f98b0cc8f0dcb9c8da031cc8d9291ec8d4c5a5c8a3aa22c8964421c8897092c861da35c8357a45c8195b3ac7eb7b10c7e4a5b2c7b58e37c785491fc76cf62dc754dc80c74cab47c722c4afc6fe3e7cc6d9a3e1c6af14d6c6a9f6e7c6a708a9c69ee660c69e7be3c690441dc686c8f2c6478a4cc639be5bc631c44cc5f87b2fc5db10d8c5c197f6c576664ec56be349c55fe387c54bde02c54b9becc53eb494c52e1fb3c4f17c22c4e571b1c4cdd82cc4bc0901c4775350c46975e9c467485cc462aae4c45b15b3c43bc065c4134879c40a45a6c4065911c3f04a81c3ac2ab9c38bd864c3827a75c35cbd48c353aa7fc34cbe6cc34759aac3248b03c2daf057
  | 7, 35 => 0xcec2ca99ceac7b7cce87419dce846d20ce6b659dce5b4dccce317d5ace07748ecdfbffc3cd66305ecd52d7cdcd4f2080cd286b2bcd083060cd054e22cce560caccd70c5dccc52a17ccbb9347ccafb531cc7a28d9cc77ceafcc6e980bcc684041cc5e9a47cc4309eccc334abecc2a050dcc231894cc0378cbcbfe47a3cbf50b6acbd93480cb914436cb7d8f0bcb7d4e04cb7c3922cb69ce5ecb50d9e6cb4b1321cb349801caea07e8cac93eebcaac0d7dcaaa6746caa5b369ca802be9ca54dc08ca537f57ca04774eca011952c9f3d846c9e8e892c9d21f1bc9c932d0c9bb152fc9a3c0f6c99de77ec95db0b5c93653c2c92a98a1c92a3b87c90b667ac902d8de
  | 7, 36 => 0xd3a2fce4d39eec29d39be04fd39a4900d394c8cad36d52f2d36c2b26d35e178cd338bdb8d2fc88f4d2f274dfd2d200f6d28c47b6d281ea23d2818fffd24abebbd24a03a1d248728ed24558f5d22e444ed22df939d227a095d21f16a0d21a4e1cd209eb15d207a687d1bac628d1ba769bd1b941e3d1aafba8d1a82a75d15fd15ad1566dadd14d1c7dd10eeb0ed0f3126dd0aa9ba2d09e1614d08e006fd062548ed0412371d01d5aded012d5cdd008a737d00843b7cffdbc5fcffd51e2cfcfe420cfb93b24cfb83305cfb6afd6cf9d6ffdcf91bb8acf73c5f6cf707ac1cf65523ecf352890cf2aecf3cf171212cf0e9df1cf0d3626cf07a581cf073097cedaf033
  | 7, 37 => 0xd98f9349d964d591d95b6233d959f241d9226d42d91b3fb6d8c3bfbfd8b7b395d8ac13ecd88e73b2d88b7d38d85d2fefd858a21bd854e6dad823951fd80f767ed80bf947d7f17e9ad7bcbfb8d7ad4458d7899138d71bb645d71460e3d6f52a5fd6e56b31d6e2b88bd6e1497fd6a72bddd6951e9fd689dff3d687bc3ad6827ea1d64364a9d61d569cd61beed1d61a4d78d5fede1cd5e6dcbdd5a576d8d55aa58fd528ed49d509016fd4f2818ad4f26931d4f0f799d4ec409ed4d98ad4d4b0fdb3d466f399d4468e80d43c5e7cd43a869fd436cf52d430d163d40806fed3fcff7dd3f88ffed3f580b8d3f472add3d3e2c2d3c5c492d3bd86edd3bc9f88d3a8e0f7
  | 7, 38 => 0xdf130c3cdf0bc77bdefb5591deba2771deb1fadbde9849e3de914563de83f433de62cc22de5cbb62de5a11f7de510c9cde4fcd98de1706d8de0db03bddf7daf6ddea6151dde79403dd95649fdd8b140bdd70ab49dd32b8c1dcf66048dcf61870dceb956adce064c1dcc9e4eedcb7a023dc5d1c1bdc508e93dc15be7adc0b8b92dc088e20dbfbd550dbf71ad0dbe13797dbaaaeb5dba270bddb9bd890db9b881cdb96031edb8a5ef3db657adadb61de09db3dab48db27b5cbdb24685edb1f8296db04e831daf3b57ddaf1b18fdad423eedacbece6da7ea9a1da7c2b47da6b5b97da3ee0efda31c8e2da2fd49dda2eb777d9d3059ed9c9b650d9ae803cd9a14ef6
  | 7, 39 => 0xe6029dcae5a5d5f0e59a4bdce53549fbe504fe09e4db98e8e4a63fcce4a29d82e4966ad9e437c9cfe435cb64e42b2858e414a759e38f2d78e37f5dabe37cbfd9e364a704e3609dbae35521e4e32e2284e3247725e2f73a11e2e75c7ce2e43991e2d452cfe2ba3832e2b96760e29557f5e2814341e277a43ce27552aee25c94dee23a123ee1fa81cde1f74cd8e1edd638e1c1513be190bd08e17abd6ee107e125e0faa4e0e0e0bbd7e0b7dd91e098fd30e0763318e061856ae057fc0ce04d6edde04c5b18e032063ee02e78d6e02d5405e02322f2dfec8c63dfe154a0dfd0a4c9dfca1832dfb96348dfa83d6ddf739b43df5e7ba2df47c1a2df333c13df138139
  | 7, 40 => 0xebe840e4ebd032e7ebbb66bdeba52384eb58a678eb576e8feb535dafeb4c0913eb44c916eb406b8feb222eefeb1d37caeb1a9bc8eb0c1c55ea5d0618ea51b237ea31a50ce9d0ea74e9c71df6e9c5a1ace9c4d5cfe9c148f5e9a9cac8e9942c9ce984f115e9840b59e978b141e96d3b16e968f213e964c3aee93d90ece93b0ce9e935373ae92ab2bfe927bc4fe9060583e8f74890e8cf8ba4e8c6eb8be8bab8e2e8a78d9de8a202a5e89f75b3e881f5cbe85a7ff3e82b1c81e818e661e817cb7ce7f71fe2e7e5d496e7b96d3de77e47a3e75621b1e74840b9e7253829e71705cde6e489dbe6d3c175e6cd35a2e6c8900fe67043e3e65bb776e6417406e6410dcf
  | 7, 41 => 0xf0857a5ff077f6f6f07657baf05e0487f041e202f0296f4df01156c3f00a08e2efa2a6e3ef95be8def901e62ef82c92eef63eba3ef57b8faef488b4cef335fc1ef06b0adef03a8feef015542eeea3911eee2b68feee0a2fdeea09446ee8c1502ee894606ee848777ee769129ee706ec4ee5c06f3ee33f0d4ee21ebdbee074257edf34286edf00c4ceddbee4ded8629efed7b3b92ed6973f8ed62bae4ed19da12ed115675ed09f100ed03d35fecfead04ecf958ccecf6989eeceee279ece2a26cece0124eeca6a17eec99ef6dec834d24ec7371aeec6e369fec58a0dbec55cda9ec489e51ec452fadec20b13cec15bfe8ec1226f1ec0546f3ebf52873ebed4b1a
  | 7, 42 => 0xf57ec026f56e4c46f5582ab5f4fbad49f4fa1d32f4d0f0ecf4c930adf4a423e9f4668ff9f459523df42435d0f4081177f4037259f3efb15ff3ee0630f3caa704f3b1fbf5f3a8a818f3a77070f381ac17f3733036f36d6c95f36d449cf36cd955f34e4c97f334163ef32a4c71f30fa0e9f30ca066f2f37e64f2e7d52ef2e2e158f2d7cacef29bf981f28f27b0f280ddebf264db82f25261f5f245a6a0f21bf636f1fe0360f1de31ecf1ca0bb0f1b84c83f1b6d32ff195bf85f17c7acbf1784439f16ad3a3f165d328f15f3f41f153f5cff153a027f1411580f13dae53f136cbbdf12d1011f11de759f101fc6ef0df01ddf0d4937ef0d31038f0c49457f0be3d76
  | 7, 43 => 0xfa92ac44fa4e962dfa3d9301fa33b007fa09d96dfa0187f4f9e3ad78f9dbef63f9c5922bf9c44b15f9611aa0f9554771f93a5051f935f608f92dd199f9208f7cf9158fc7f8988515f8745101f85c491df848f742f8456696f82e5cddf82d5c05f82ca004f8295cd2f8272205f821a1bdf81aa65df7dd5dcff7c46fa3f7c43d1bf7b1d95df7ab9a5ff7a8b911f79cbb55f7778d82f7712f20f768559bf75b3d8ef73761ebf72ec109f707ee1cf6d37512f6d2d1aff6af865bf6a9cb55f6a2c617f69beb92f68e4a3df66671a5f65743f7f644b462f642186cf60892c1f5f16f3af5ed84a4f5dbf51af5c50b11f5be3cc8f5b4f1e4f59e44bdf59c783ef58549d4
  | 7, 44 => 0xff703f49ff58e3f3ff57afedff4c5aa3ff46578cff3d1588ff083ac1fef6f890fedcbe71fec52e67fea4321afe9a8516fe770e46fe69f639fe554becfe534461fe24198cfe236c5afe09c814fe01f6b1fdfd4d15fdf0164bfdeaed64fdd8ce53fda59ed7fd9d02e8fd8afa16fd774b2efd76d9a2fd6000eefd536d0dfd414823fcda230efcc3aa8ffcb34f47fcb023d3fcaa14ddfc7593d5fc71364efc49288efc3bbf7bfc327fb3fc20dd5afbe8ec30fbe1b6edfbb45d77fbb3721efba0a51cfb995e04fb88fb78fb668744fb5bab6cfb50f6a5fb42bf99fb350750fb2e4632fb26bad0fb185e60faf702f8faf40275faf397f8facfb439fac3d065faa4bae6
  | 7, 45 => 0xffff0634ffc10572ffaa18f5ff86098a
  | 8, 0 => 0x144456111435991e140ddc3212c7ac7e12b5374512a036a6126f593f116093e1111d5c611106cdc710eee49c10bcd6ce10af5719109989db108a8de810739a89106602d20f741bf20f52f7e70f1c517e0ecd7e060eb2ba8a0e9187990e62c7b30db3a33c0d7862cc0d4c5b2b0d359d660d2e3d660d2c2e290cda57470cd4669f0c5bdf350c041eab0bedd9ed0b8bbf6b0af1fed60ae68dfb0a9f6c030a5133e10a4a180909efeca509d69a710907828d08cb2a3507f0d02407e641970790ca2a0769545207540f0806c8af8105c078cc0544cdf604e56c6204be9b5d0499b2c10460bdd00402104d02c7e1c6025a06d3020fff7e01c0cf2f01737d88002f4827
  | 8, 1 => 0x23937e85236bac932358f6eb22f2b39022463eaa2238b79e2209c14921da3c2021d460ea21b4474221a9023c2136416c212bd53220bd10b42039fdd71fbe639e1f97a2cb1f96edc61f2e01ed1ebffca51eb180c41eaec2be1dbf2e791da0f8bb1d22f2e51c91f0b51c7f660e1c3bd1d81c1d526b1c1a73291c1160c61c02e4e51b9b06e31b54b30e1b36540e1ad3e37a1a6beff41a51558f1a4426601a28899f19e4b47719c2d805196926bf18b98c201867ad1417c02815179ba56817941e371773f9151742223f174164871703b38d16ff67ae16c885cc169f5cd9168319a4167ebc1d167506e11658ec56155b070714c25be7147be17a14755aa7147387c8
  | 8, 2 => 0x3c394efb3bcc4b8e3b9517d93b6b92a33aefec363aa5adab386dc6753860df7e382614fb37fc88ca37a8b67b37a1d1e436aa157735ef33753578c84e34c9c58c34bd92e334bca48e33e83ed833c0c90033ac49493387c5c433513a6032db8bcc3265f7993263f9b831c32ec331b30d7c31b188cf315f0dca31438387313507a630c2219f30a6803d307f0a6530797d6f30452eee2ff1212a2f21b87a2ea7d59d2ceb381e2c9d909e2c33b3742b5379482aa9504829e93d172990644b293de185292e66d9292c0d9728b52a302818739c27a4a978276f815f26c74c0625956519257200952521fe0625029ba3250036df24ba3ed6249d63ef2492319723d4986c
  | 8, 3 => 0x505960925046c44250429db54fed6a864f5d08d54f4e6d214ef3597f4dcff4e94d476b1d4d2e4be94cae6cf64c8d80f44c50a0f34c1021324be20cd84bba97004b5b950a4b550f714b43cfa04a93910d497c382f48bfad1f48be36e94749554c4716cec646f3f1d646cd9c50467e6c0145d1eda1458b6160455fb1d04541e84844aae86243fdcee443ee7c4343cfd02243cc419643a4cbbe434d744142d860fb42a809fe424b4c734167ad0c414c63494125de8a411da5b740fd5c8940f62fdf409e34a44004728e400015073ff1a89f3fc0243e3f6fb3563f521ef63eca17bc3e0da1cd3d9f9c853d9cd9ed3d084ce73ce7d84a3cc117773c8ae61d3c5cd091
  | 8, 4 => 0x61e08fb761b0ce8d619f6a456131850560f5b64260c081b760965ffb608a602b603fd01260364b426001d5a75fecffb25faaa4325f10dd595ebd6c475e6214035e4f53365e471a635dfdbd4f5db7a25f5bffbf115bf8a09c5b8b47325b8a9b545b7badac5b1760205ab5abb15a9a33625a24f22f59bf3e1359428c4e5901f2e358bcfd2358652e3d57c46348572b3dcc56cff38d56cdce4e56a65876567ab1f4564fc878562852a05619d07f55fdc57d55e7a0d655da7180555e780a552f3dc754bb11625400b90d53fc1e2653ad13b65370575c532b31af52c6dafb52b2351452652dd551f33a385111b38450c1bb7d50ba5f8b509f8ca3509cfade506e3a1a
  | 8, 5 => 0x76e1ad9c76b73a477663a7c6764401fc75f2a47875b7bbb075a3370775910ad3759045d87584e273749a204b745985b3742c1b03740279ad73f742fa7391a15173793d24733d135672675a3b724ff73c71801e44712a2db970f1504670e422b070821968705ab05b6fef2b266f9675c96f1f7e7a6ee55b736ea16f056e3ca8b56d97aec66d42739e6d16df326cd46e566bf5ec266bf2d3266b58cb236afb3f026aeac5db6a0e5a8069904ec96986998d69415288690b8184685bd80f67af13ba679b211f67108e5267103ec5664b1a3365f3de3e655e0be1655be55d6525ac4a6430b85d63e020e463716914636f1d96630363cc62a89ff7620d6f8d61fe3406
  | 8, 6 => 0x8c27a7848b659dc48969c355895dd9a188c8f8608889de688863d05b8862689087a84624877f470c86bb27768682d83b8646d6de861a5c8185db428985cf5b4385b3ccb1857f3777855c728484d2c17584d0ab2d8402ce3784013fe783974926838f9fac836a9b7e83490ab082fc96368260f229824f20f6824ebd7681f4635f81a2fbbd8124f5e7811ec7de811277058077f719804dee4d7f82a65d7f1e4fa97ed5e67c7e67abc27dd7bdf57dc3c7c37db0481d7c40e7c27c3a52057c1b05047bdc910e7b9abeb87b4367897ae964887ab727867a7938dc7a5ac6337a51c30479fc07f67985c09778e4f5a278d7caf178ba6f2e77b25d08779b444e770282c0
  | 8, 7 => 0xa1a94993a185d949a184c90da156df12a14d2a6ca08ce91fa07a6a93a039bc45a022680c9f57d0349ee8568d9e34edaf9deb9d439ddb52d89dc6e8679d717a869d3b975e9c6b500d9c08a19f9bed4a379bea8a5f9bca85189ba44aeb9b87d20b9b4c7f429b0d654a9b0132a19ae5ef729a8d182a9a80d3c49a02cdee99f9d8c3999e3acc97eea95497a2ad889790a9e0977c745d97181da9964fc4fc960bbbd995cb9afe959b5dd2956af0e494ffe11f94dbd1b49492ddb294213f9093a06ffc92e1305c923c767591ffdd07917f8e9790dec3a2903af60b8f95124e8f66a91b8f0252678ef8c9ee8e5c135a8e349d828d8425078cb80d3c8c5ba5cf8c53b688
  | 8, 8 => 0xb5f481dbb5bdd37bb5611d4db536f93db535655eb51da5ecb3ef6d88b399a266b35f0bd7b275c1e6b19f34c8b19e29acb1838f47b141b29ab0bd8805b0b06ff8b0316723aff87daeafe37ca7af99e6ccaf0a244eae9fb3e9ae6ff2a8adb8d1c0ada97aa9ad1f9a1cac840cc0aba7945fab8e1314ab858806ab75d046ab7128a0aabb0592aa7319c3aa70fe3da96bd003a91c00b9a8fdcabba8f48ae1a8dc75baa8aceb64a89dbdb6a888922ba837e8f9a7cbc393a7697e48a7420870a6ea9da8a6bea662a64e8b36a648124ca643b4c5a5ef21d7a5b35314a54e664ba4c92733a3dc3944a3bebdf8a3ac4ce7a304b735a2729855a26835d3a203df1fa1ea2ffd
  | 8, 9 => 0xca8c625dca62e07fca1e5d15c9ad816cc98e47ffc972257ac92fe007c90dcec6c8bac5fac88323f1c8357a45c7b80108c7abb727c77d5d96c74aa3c2c6dc9e7ac6457565c613a061c5e292b9c5af49adc58557c3c5825014c5547d17c52d073fc492f2f4c3827a75c3753fb4c3254894c2d474bfc1ad5ec7c18ac36bc1645d2cc1522335c0edcc81c09467eac08ae272c02126d4c016ba9bbfd6d0e9bfa320febf75efa6be769f18be2c3e52bdf9dc12bc41653bbb553d6fbb32f41dbb214498bab4727abaa031c9ba322c81b9c192a0b981579cb97ac3e0b96ac126b93140c9b8db3bf4b836d9f6b7f96484b7ba7b55b7acf0edb7aa7e56b7794bf6b6e02c80
  | 8, 10 => 0xdec06ac0deae0fc1de7c5035de139a83ddf5fcc6ddce86eeddae2572dd88a1d8dc5b1b28dbff73e2db7c6105db27b5cbdb240d4edada05f9da8a437ada70651bda5e734eda067d68da025fd3d9f67adfd9e2caf7d99ad6ebd992242bd7fdd228d7c1c93cd753c3f4d71460e3d7000549d6a4388cd69e5019d676da41d519e096d5053b33d48d31c6d42445edd3f99519d3f12e28d3bfef39d3ba0645d358ca24d277431ed23eabb7d20f18d0d175aa0ed118e234d111535ad0bc3a17ceca0d03ceb7c1d8ce63f497ce276027cdc8ba32cda49f1acd869532cd216d2dcca5cfb7cc3ce3decbd6d1cbcb884e68cb78c448cb694c08cb41d630cad7f953cab0ad57
  | 8, 11 => 0xf1dccc71f1af9c79f198da04f13196a3f08a2e90f029aa86f00c28baefb5a3deef2e9b0feeca28f2eeb98278ee9b0dd6ee18b783edbd194fedacebaceda087bded71f1d3ed070007ed03ec8becf3ebfdeccf062fecc677f9ec9f0221ec85e6b5ec663512ec58a0dbec4ae460ebe13684eb7d2b56eb500845eb1c83beeacf38b1eace13c6eaa4dc92ea2a9a5cea15c0d4e9430aa7e892c0b4e7baf5ffe78c552be7311744e72b167be7125d9fe6c3db03e6a7cccfe6a45857e6918e0be643761be604fcffe59e6d1ae5685c65e3cc9162e3412cc1e286305de27df1c3e2760958e2182b15e1edd638e1c02f6ee0aae709e03fa7b4e00a1c14df1b03fddf0b1436
  | 8, 12 => 0xff33d146ff123350fee73185fee14d72feceb7ccfe87aae0fe09dc14fdb187fafba0a51cfb8cf931fb25dc2ffb1f7172fabb6945fab21684faa3a2ccf8437cc5f8037aa5f7af6be0f78cfa2ef779aaaaf6b22f67f63e7977f542c7dcf4da989ff4b6683ef452118af3c7c4c5f3c7c120f303e5cdf2dc4118f29f8f19f29bf981f1dd36ee
  | 9, 0 => 0xfe971ab2f8c4e5c0f61649e1ee12c54deab44034e5f2c308c708d5a6c68acfd0c0a94172bc1d1430b40748eeb158ad0fa4234630a0e187958302b3d677cbd18269904ec95d017f514e31041e46d957713ba45360358f846f1957081117a485a00b486ca2
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x82200246020026416304c0000c010a05180000845008530100000001082040036416214c00006c828051808001a500c9300001320100c6000036416104c04004c98801180000d91500a30100192030146000060485008c03b28002c80a00f648005881400ec9000b102803d530080019003b26202c62a007648405885400eca080b20a803d921016215007b02082c2020076041058404010a9aa4000c801d910016105000000000000001f644005841401ec9900b192801d942016425004000000000001764c0058c1400
  | 1 => 0x130208806000021140214c00000000005081001193500a300001aa030146020062505028c0400c498a62180000411000a30100000000000000036416104c00000c82c42980000c1214c03000012a620806000015485300c00008228042980800991050430100082200146000041002018c04004c8a807180001802140a301000000000c2060045514214c04008c82c42980800d82140a30000034a010a6020006494038c000040900031800018532406300000000101440000354c0200c00006c81409180800d810440300
  | 2 => 0x2320b0826020035140214c00006a90a031800011545006301001aa6a08260000650c1028c00000c82c4298080000000801020020242a006020046041028c04002a90a801808010140006301001b20b1026020020402038c00008c88282180800d420002300001b20b10a6020010454038c00000000003081001803548530000230428146020026041310c00002088007180000d921484300001aa0100c60000464d4008c00000d280429800018121002300003004281c6000032480100c00000000040081800060280e300
  | 3 => 0x18a6200460000264d4008c00000102c621800009525002300001aa6a10a6000020040018c00008200405180800191500e3000022a4280c6020006854028c0000caa08031808008521002301001aa6a00c6000010454048c0400ca10a09180800c130006300001900b1926000041140424c040082a08011808018045485301001020100c6000035504028c04008402c84980800000000a103001302088060200624d5018c00000102c8218080041410023010000000000002000000000840c0040080071800019520002300
  | 4 => 0x2284a0826020046416214c0000429a8209800009531006300001aa6480c6000010540414c04004a92803180000d925402300001322a0046000026440038c000040a08401808018021412301003108a8826020026441048c0400408824018080180514c9300000002a01440000264d4018c0000c010a0318000195310063000010a4200460000314c4200c0000ca21201180800021501230100312628146000065085038c00004a9a820980000d905909301001aa4080c6000020016310c00000a900031800004131002300
  | 5 => 0x10a620046000010402048c04004202c429808018445406301001b0428046000026041018c000042a282098080081500c9300002302080c6020015504200c0400000000108100041500c530000000000802040020441200c000080a0005180800d92048030000132a01926000016500028c0400c21aa03180000991000630000232208246020060085018c0400c290203180800801500e3000032a8010060200204c4200c00004c082071800008405885300002304a88260200650c9008c00008c10a01180800021500e300
  | 6 => 0x1b0a29026000036406028c0000200a80118000099300063000018a6a0826000030016304c00004a988011800009905406300000820101c6000021504008c040000014071000009810402300000820100c6020061481200c0000c0a0a82180800d81040630000232030146020036495018c00004098040180000003100a200001826001460000164c0028c00006498840180001054504130100302429086020000000010408004080405180000c8500c93000030a8080c60200654c0200c00004c282621800011815480301
  | 7 => 0x30a84a106020016480048c0400209aa03180001944141230100132601006000061541310c00006c90262180000991000a300001024000c6020026500200c04004c88205180800c5204c4300001024001c60000324c4008c00006c882621800018032480300001020b1886000065085008c04004c08201180800c932006300001884000c6000026406038c00008a280429808004100806300002828a10a6020060095310c00004c82c209800004145406301001880100c6000020480048c04008aa80429808018550504301
  | 8 => 0x1a84a0826000032480018c00000d1a820980000850081230100004030246020035540214c00004c828031800008500806300001aa0a80c6000010402028c04004c88262180000000500a200000aa2a0046020036041028c00000a828031808005920006301003286281c6000041016414c040020a8084980800d815480300001aa208146020032480038c0000408a8071800009931006300002322081460200000d4008800002a98840180000850080e300000348a0826020045415018c040000000648810019421402300
  | 9 => 0x30a4aa086020025494018c04006480407180000d91040e300000040a0146000016414018c0400c2992641800009915402300001000301c60000600c5200c0000a098842180000410080a3000010a6a80c6000000806038c00004a92820980800c40080a3000010a0100c6020045504018c04004c0828218080185254c4300003106a8826000015454008c000020a8064980000150500630000282a01926000031140324c00004c98005180000990080e300001b28a0146020036085204c0000ca80c09180800000180a200
  | 10 => 0xb24000c6000021402028c00004c882071800004120040300000820b1886000045441018c04004a9000318000181314c4300001024a8046000060109048c040084a100118080085500c93000010a821086020006904028c04002c82803180000993100a300001b24080c6000021441210c04002c900071800005920040301001b04a8826000032402018c0000c2982031800008131006300000006a0144000041441410c040082a080518080041059043010010a8a80c6020026406028c00008a92820980800d92040e300
  | 11 => 0x3006480c6000036141214c00002082c20180800995008530000282a010a6020026402028c0000c090807180000020280e30000230428826020021402028c04000100c05180800d42004030000230208046020061481018c00006c0aa01180000d510406300003006481c60000324c8008c000042a8084980800c4058c5300001320a0146000060109018c04006ca280118080099058413010010a2090860000214c4210c00002ca8084980800c935406300000b240080600000080a048c040062882621800011921402301
  | 12 => 0x102400046000060095410c04008c88220180800d921402300000b24a00c6020061081200c00000002c429008004005841300001020301c6000032402028c00006c88205180001185048530100102620146000020016204c00002082c20180000c5214c4300002302088060200620c1008c00006c10a2098000188304c03000010a0b1886000025402018c0000c210240180801812100630000328208146020000806028c00002092a201800018121484300001000b1026020026441100c04002c928031800004005841301
  | 13 => 0x1320b1026000041006028c0400caa0003180800c020006300001b20a00c6000021454048c040020902201800000615012301000320b19260000104c4018c0000ca90020180000991040a300000b2800046020065406038c000040a8042980001804240a3010010a4201c6000036494018c00008c828031808014135085300001aa010146020021454038c00008290a8218080019059093010032a400806020021416410c04006a92a03180000414100630100328208146000021484048c0400c4982051800011925006301
  | 14 => 0x132200046000036085210c0000c090a011808009525041300000342aa006020046416104c00000002c20900000810180a30000132a09886000035480018c00004298803180000410181230100230429086020010504028c04006c10a031800001a0500a300000b2a010a6020032454038c000040814071800019530006300002304280c60200304c0200c00008a80403180800061500e300000b2601006000035494104c00004a900201800000005881200000b2600046000020054008c00008002c80980801803240a300
  | 15 => 0x826208060000264c4200c000084a10209808001a25041301001b2208806000010540214c00006228042980000d810480300001322a98060000324c4018c00006c082011800009810406301000142a01c6000010504100c0400c0a0a011808008005840300001880a0146000061501400c04006a988031800004150085301000800a00c6000026041048c04000d0aa601800000a1501230100102400806000010406038c00002098805180000c53100a3000010a8200c6020026514008c04000d188051800009520040301
  | 16 => 0x820501c6000026441100c00004280c0918080095450413010010a820146020010406028c04002ca8064980000c93204130000302649906000065041048c0400a0a80429800001a25041300001920a0146000026454048c04008c82c8298080095250023010022a8a0046020031080008c00000c9280118000098054063000023242a086020021406038c00004298805180000c1204c030000082050246020015481300c00000002c64900000595008530000292a41826000026455400c04006492a011800009930002300
  | 17 => 0x30a6a08260000204d4104c00000d2284298080115400803010023242824602002140a038c00000d28084980801893048030000082428806020032480008c00006c90a621800001a350853000030a8a0826020032406038c00000302805180000c93100a300000322a02460200620c1310c0000a2a80849808005920002301000000b10a4000010485100c00002080c05180001154504130100210a02126020031006028c00000c01407180001941040e300001b20b18a60000354d4008c00008c0aa01180800d820480300
  | 18 => 0xb240004600003240a038c0000c418207180000c42004030000232429086020006454008c0000c099201180000850180a30100182209806000015441300c0000c4982601800018941504301003026280460000204c4008c0000c29826018000145500c93000012a648046000020002018c0000209922018000085028123010000c050246020061509018c04004280c05180000990500e300000322a0046020040441400c040064a80429800005510500301002128400c6020061481200c04004c8aa01180800800080e300
  | 19 => 0x8a90a402000008501880400000826210000000314c4200000008210840200000164108040000188011000000025402201000000b18840000000c9304800000002803100000001501220100000a290240200001150188040000280649000000010440201000002a8044020000002038800000008001100000002540620100000a021240200000941048040000004091008000020504201000008080c40200000d4214800000010240100000001500e200003106080c600000001610480400ca90803180000d92140e300
  | 20 => 0x828244020000114104804000019205100000002140e200000006499040000001014008040000128031000000015500201000006290a40000000020188000000004051008000000806201000004280440000000852108000000028071000000030080200000004a804400000000602880400002284290080000424802010000064004400000008100880000001aa05100800000180e200000000a00c40200000c42108000000208401008000032406200000000502440200001080088040000102401008000025041200
  | 21 => 0x8290a4020000104028804000020a031008000021402201000004280c40000000840488040000188201000000010012201000008000440200000c130080000000820310080000154c0200000000b18a40000000c0028800000010a201000000035402200000008200c40200000852108040000200031008000051109201000004a9884000000000028400000020282100800003040e2000000084824402000014532480000000aa011000000042508201000006281440000000140488040000100011000000032480200
  | 22 => 0x608144000000015018804000010003100000002040a20000000848044020000041018800000018a031000000050085200000006200c4000000080100804000010a62100000002100e200000002a9004020000040038800000010a201008000021006201000002000c40200000d5018800000012a8010080000150022000000082004402000010541080400001a820900000002000e200000006080c4000000041008804000020205100800004240620100000428144000000144324800000010a09100800003140e200
  | 23 => 0xa2a10402000010510480400001800110000000504c4200000004a980400000008000880400002886090000000058c120000000648804000000015018800000008207100000002140a201000002a00440200000840088040000100201000000015480200000004200c4000000140214804000008003100000002540620000000a090840200000c93148000000082401000000032402200000004098840000000411008000000288809008000005881201000008a88040200000d520080000001aa429000000010402200
  | 24 => 0x840824020000081104804000008005100000002040e200000006000c40000001151048040000102031008000010002201000006a00c4000000115008804000022a40100800001000a2010000084a084020000109028804000020a01100800004140a201000004082440200000060488040000192621000000025441201000008a00c40200000c8018800000008282100800004000a201000004a004402000010104880400000a80510080000304c4200000006080440000001002008040000282821008000050484200
  | 25 => 0xa090a402000014830480000002826410000000200062010000042a084020000108018804000010a4090080000500c520000000400244020000140414804000010a40900000003544120000000a29024000000081028804000010260100000003240e200000006490240000000c42008000000082091008000045002201000006408240000000410288000000208201008000035481200000000a0144020000081104800000012801100000002040620000000209004020000101008804000012a82100800004500a201
  | 26 => 0xa210240000000c5200800000028a80900800004548120100000a2102402000008540080400001aa421000000042485201000004298040000000851048040000292629000000005840200000006490a40000000c1200800000010a209000000005901201000004a88240000000d5100800000008260100000002500e20000000648824000000141324800000018a011000000052505201000004a0244020000016100804000008280100800003144120000000a299040000000410288040000212209008000025006201
  | 27 => 0x42000000000320400000000009080800000004110100000000822000000000018400000000080880800000000610100000209084000000101214804000028a8490080000504c5200000002090840200000c121480000001a840900000003044120000000a49824000000145304800000002c82900800004044120100000408804000000095100804000018a40900000000590920100000408044020000141214800000028282900800002544020000000609024000000141420804000022a421008000021002200
  | 28 => 0x2144040000000420800000000100101000000010020000000004244040000000628800000000084101000000010220000000002004040000000200808000000104101000000018220000000004204040000000600800000000105101000000010220200000000284040000000648800000000040100000000018820000000002144000000000070800000000002101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x3c0c0040d0380b0280d0300902c0a020030240801809020040180701404018050100200c0200400
  | 5, 1 => 0x14110001103c100400a
  | 6, 0 => 0xc02f0b8210b42c0ac2a0a42809c260942408c220842007c1e0741c06c1a0641805c160541404c12
  | 6, 1 => 0x128491200511c461143711043108411003f06c3e0ac3d0f03b0e82b0e4380dc360d4340cc320ac31
  | 6, 2 => 0x1846017c3c178141745c16c5a1345916057158551500514c52124231445009c4f1384d1301c12c3b
  | 6, 3 => 0x1d4051d0731c8051887106c701bc6e068011b4631b06b1a8631a4371a06706c661946418c050ac62
  | 6, 4 => 0x2148420c65208812007f1bc370fc7e0ac3713c360ac7d0ac7c1706810c2f1007b1e8791e0541dc76
  | 6, 5 => 0x25874254940049300492004912408f1388e234711008c22c461b46922845224670dc8821c620dc86
  | 6, 6 => 0x2b4370f8ac2ac62224aa220a92a0a729816294a428ca2284682809f2789d2709b268990e09825c75
  | 6, 7 => 0x188c02fcbe2f4b526878014bc2ecba0bcb92e0b72d84d2d4952d0732cc621f8b21c0b12c0af2b8a6
  | 6, 8 => 0x18837340b1230ae33cce3348629ccc104cb3281c324c831c7f0dcc6314a10fc2b3103d30cc21f4c1
  | 6, 9 => 0x37837374683706706cdb288da104ca280d918cd835c62178d62dc630b8d51a0d41a04d104d3348d1
  | 6, 10 => 0x3c4f00acb33bcbb3b8ed0b8ec3acea2d0e93a0e7398e5390e333ce20ac68384e00acdf0740506818
  | 6, 11 => 0x340fe158e23f437014fc0accc3eccb3e8ca3ccf9114373e0f73d82c0a43f2d4623d43e308f43ccf2
  | 6, 12 => 0x4302742d0a425080dc2525c683ec6a070ee3b41941d064149a41062095030dd0218901400d406cff
  | 6, 13 => 0x2d4e346c561e51a465183f11745893454010ad1444c4d448de445101b82b3dd0f3d86a438b3434d5
  | 6, 14 => 0x1892d219124b02b4ad2a4a52849d264943d004b30152448d22485202d11f189021891e474b73311c
  | 6, 15 => 0x4e500350a32cd3846c79341371041708d36451354d0164ac414cd3244d3122c4d4c12f4452e1b868
  | 6, 16 => 0x448375140143d441a143508d9355301d0410ac015040550005104714fcbc4f83f4f53c27d3b4e8cc
  | 6, 17 => 0x4f8215512027d53549512ed5053ced2b4212654e2054d5301947d4b5294952117188410f54701546
  | 6, 18 => 0x354565913258c3b4c16214d615815f1c95e5755c56d2a569594a15855d26559551bc4d0ac67438bc
  | 6, 19 => 0x439085cd725c57008d531b16f5b8620fd6d5b14b5ad6a5a4d45a14c59c3b1a0a1598f3594622cc05
  | 6, 20 => 0x6017f1897e5f4375f0e5589121057b5e8c62cc4e5e431569785dd201a17655955288415d57419c05
  | 6, 21 => 0x18d756358c62d245e0cf2d58a1a14c06d890158861d86614636116a2b43760d825a11f604010dcd5
  | 6, 22 => 0x401a16819f679926757d6719b6696306c05664621899818197659956503f64d92481916418f6381b
  | 6, 23 => 0x69d14130cf081706244a61da61896f485a56903f23d6c2cc370ac2b60cde27c174c99a68da218980
  | 6, 24 => 0x189b46cc1447da26c805015a06c57f6c063395af3b9ab2b5ae0ddad63dac1a1780fdab6a9a96a005
  | 6, 25 => 0x18dc470dc26619e0adc170037645ad6fdbe6f5bc6a1a74b5bb569ba6e5b80ac67485866ddb66d550
  | 6, 26 => 0x354374b42058c62189706e005731c50fc4a3780572db30f5ca725c868dc718805719c5715b05a001
  | 6, 27 => 0x119d37481b005d1394017417811c62005805a46225d9e0ddae5f5c1051cf1a04d7396f6f4e6734da
  | 6, 28 => 0x398d9775914b8050dd8f6eddc76d26769b76d5d9515d872c8461dd7295c91a9d6015b20ad52755d4
  | 6, 29 => 0x7ac4a7a945014635cde9721e868de7548053303774de6795e4599c36fde3788ba785e0661df778fb
  | 6, 30 => 0x7d1e27cde05b1f254c010147e4b9c539805188da005f11a0200ddf076c317bcb37b9ed005cc7b0d4
  | 6, 31 => 0x7fdfe189fd1a0410c5fc769fb1644d4b5ea7e9737e5f87dcb57a1af7d83d01559295d10ddf512c47
  | 6, 32 => 0x1a04b7d20d8320b1b1e1828688260881c3d7ca068146681058679f30a2032ea0218a010dc62800b3
  | 6, 33 => 0x4900539a1a48c4d864cc862177b616006151661484e128461083c4a161e95bd6e8380545035319e4
  | 6, 34 => 0x88c7c8883706df5014371b4377ce211b2203557f628830161f67868879af8747e8721b131be0a04f
  | 6, 35 => 0x8b9718b62c6fa2b7fc1f689202722a8a6288586589e26768158461083c3747c177e494896241a0a5
  | 6, 36 => 0x8de26250b31604d310230d5ad7aa36299738d63410c378ce21366322aa318c06306ce6694b52ea2f
  | 6, 37 => 0x2a9148fdbb2d63e0063d7450b7d01c0163c8ec6a1308d7c8198e86307e39014e6318bd84a2712638
  | 6, 38 => 0x296492cc2b290d5922478905f919b76b42b27a459101b90e4288e41888a52d4377d6401a84d254b3
  | 6, 39 => 0x93c3d070722ea3c5c5de939cb702397fdc91a02d7f8bd0dc3e934229304189a4b0dc1b9281810462
  | 6, 40 => 0x1447970ea8582317e5b100e996a599606256a4395e56954371a0430d8634825494e523b22f94650
  | 6, 41 => 0x2d4059845e6ec583ce602cdab1c8b797d241048d9782c0a5c9105d674c4e2d65d1364b1604100449
  | 6, 42 => 0x890e92ce6327a621a1f95c0370e0406ae26
  | 7, 0 => 0x9d6710de74996731a2729c6709bc059b8639b4011066c9ae6a332699926899c0599a651066400423
  | 7, 1 => 0x18c0100687a1a2ba167033284a0e82a042ba027f9ae7e9c27d9c27c0041b1627b9be7a9e6789de76
  | 7, 2 => 0xa5694a4ccca0e92a366ea4690004052d67ca3c2b004b30168ea368c01423a2c379ba77a2a8908e88
  | 7, 3 => 0xa00371a2a4a4aa3a8aa1a80059f29fa7a9d9e037a727900669a6e9a006990169845297a58010141b
  | 7, 4 => 0xa3ab30f69aa82b2ac664ac0689be83abeaeab6ac99aab356aa9c696006a90dea89ca88a9ccca9aa5
  | 7, 5 => 0x6839b801016bea32bd01664af0b5aee68abc23a5037a0e8235686aea6bae6b8adeb6a1ab5ad005
  | 7, 6 => 0xb2ac9b2272016c7b1ac501695a3ec4b0eaea0c01016899dc05b0ac12cc0118c05b00050067208ebf
  | 7, 7 => 0x9b063006ce35401006cbb352018c4d9e67c01695006cc1a28e00664a7ecb18a879a8019c0059a67c
  | 7, 8 => 0x816da9d2b9b66d89ded7b5a969de75b56d4abc05b4ed2aaacba4823a2289482d1332d0a0666006cf
  | 7, 9 => 0xabed7b7e942d401b7868b76baa68b59f298006b8004019f0b39a68e9ca99a96ce016dc99a7eb6e6e
  | 7, 10 => 0xb1aeab1692ba664ba2b70deabb9e91a3a8db9863b9401a3ee4666e3016e2af4052d514b86e0a2023
  | 7, 11 => 0x143da3acf9b2e8016f30deeca52baa96f29baf1a006218837bc005016efbbaedbb0ccbacd5a2441
  | 7, 12 => 0x9942bb62f899068b6c62bde7999001016d69aad4bd8d5a269db4e711a001016f5bd29a9aecea62d0
  | 7, 13 => 0xc026ea26b6a0266a06ffb32fe014230f6750dd20b7afd356fcb8295bec05bea720aef99ca8f8ac63
  | 7, 14 => 0x16eeabeeba7adaa24d59d44d99b05b5c630070406ee6aded0b8e90a5b03b9702c06c0a5599b6271
  | 7, 15 => 0x992d2136d499801aec58482abc2e72c2a660143798b09b5ebec200100664c1e699cb0508e6bbbf06
  | 7, 16 => 0x6d20c4a8ab4c2b2d6c9014639be7918c05c467fa0ed9aab10abe72b5f0fc3ac3a5b0dc3295a26d4
  | 7, 17 => 0xa0001a02af006929bac000401a4405a5a9e9caf39c69ec4c05a34b3aba67a6c05a6ae0a62afb7e8b
  | 7, 18 => 0x104059fac6c3abebc269c66919ae6908ef09d318c5eef3540101716c56de766edbb2cb9a2efad314
  | 7, 19 => 0xa5aabb3ab3c2f1b06ea598ae8bd280b4aeeb9437006a300688bc6ce016920171a18cb308c05a728e
  | 7, 20 => 0x171cc1701a5801b66aabe6799be2bb2805bac370dc05c430ea20d5332f6a56777667ab5eaf01405
  | 7, 21 => 0xa7a7235692b631fa3677a02bbc7b0b51ed8004d5c0005b3a94b1b1d0ad209cafd0066bbce9eb26ce
  | 7, 22 => 0x993099f322c848fb4c0501405ace9a9c0379ab14aba6e18801b5e7cc8063a56d718e68006ed10405
  | 7, 23 => 0xa5aceb9c0518c019d280482790040123e81bf005a16eea7801a12981a31ab2a92c9068c8c629ea71
  | 7, 24 => 0x728016be01688b8327a4ae7aa03d3303db60639cacbc1701b52aeb8423b481bc9b25b26c6a3c1b
  | 7, 25 => 0x996741372118e68332779905801401a26710142b00405cb30ec1ee6cac05c040571326ca8059c329
  | 7, 26 => 0xc388f9d06201688c6ae99e823b5f30ab114cbf2eb627d9f3179bc4da0270b984d76405cb48f01688
  | 7, 27 => 0x18b27a926ec4f31b14054503d016ceb5e85a4805a42c71340118ecbb2aa59baa1ada8dad277a8c05
  | 7, 28 => 0x683b2863017330142bcca8e0de840de69c3f1da7a7a0070e99b27af837a3ec9b3aaebc26c014b5
  | 7, 29 => 0x7112d688332be0044d0067fa266698a9eb2c3daca8d9c681c8264a5b349f2c206ed8b2c4118abc
  | 7, 30 => 0x188630ac68c9c3da5319ad6cebf2919b823006a3adab4b9805452b9992ce9d037c68053566bab2d8
  | 7, 31 => 0x9d28851ecb3304da2281b9e9ec3ccc0167918801106930171dc5d202d735b0c05a3ae6bb863bba95
  | 7, 32 => 0x99a7c18edca340599dd9a5b20a02f3bba77b2c05abea1af30eb572da072ecda8e482e145001b9a66
  | 7, 33 => 0xa22d8a6ed78af19016cd9ca70ad2a0b3a6b0f44dc7001ac26e0dc019c738cbb3718e9b0067f01674
  | 7, 34 => 0xc3f2135405abe8000463006c9ce2d8abe8da2147ad6fbc04050168fae0059e29ec70d5a2269ceb39
  | 7, 35 => 0xcd04db0ad8a2265bd84db3b24006c8cda969c2f5c0005188cc004b50173c01468a6ee6b2ef3cec05
  | 7, 36 => 0xbbb3db3f0acdecac9ccc0af24af28148269b7c37016fba5299bc0682d437bfade00405992d831b09
  | 7, 37 => 0xdf421a341ceb4001462c66744833fb9b3eb34cccdb27bf2e6a9c41b242b01437aa68ecec01666be
  | 7, 38 => 0xabc230f6799a6930ac0506e8e4828fbcf2fa769bc06dda4a70cd31318eda18e83d0ed7bba87a6280
  | 7, 39 => 0xb5f09a782bb1272b630d35747c86e19ae69a273cd1b4599a650aee6d12f6a52890dc1b9aa7da7aae
  | 7, 40 => 0xb98050170d9e6af9ec6801462bbab4a569bccb49a6863992981368e01748ba001992d2bfaa4b7b1a
  | 7, 41 => 0xb88019c0584827cc4c01bf6809a69435699c871c35468a62b4ada6e01671b334bb26750174a9d2d7
  | 7, 42 => 0x9a401a46740066ab1423bf34dbb7409a74cc970ecd005a72c99f6beb2272a0e62d32cece285016f3
  | 7, 43 => 0xa84d5a2272c9005480ccccafb18b3a16322a4c01cd2a12d74f9ab47b234ebeb04cb005c5a89afac9
  | 7, 44 => 0x9a721b066bb5f0eb3abe00401a2679aeebe35688d0afc16001b9a6b0de95aae969c805a5120c2acb
  | 7, 45 => 0xadab418a719a8b3beae7006e5b70b5d440501423188050168a00665356dd01405b9f509c735b2863
  | 7, 46 => 0xb62839eaaca330c0deee01714b5e941a2dc2d4584500106c01a5744016f641837004019f72dc0c01
  | 7, 47 => 0xad2923326bd5353a5309b7a7ea8805b38cccc8d5cea89ca6ca9c8059c6ada3c68bc6cec8ab6d4ab4
  | 7, 48 => 0xad43d00462a6eaeaf2d7b32d8aa92016294b9af801666ac26bc36a701670b2f2a9c920bb355a2037
  | 7, 49 => 0xbb914a6a7cd32d706e8e9e35018b571a2af0ac059deb40f695bd405aaf0e014019bb56afae8a2468
  | 7, 50 => 0xb102bb3a74006cbbf805bb83700672abf099912051f2d332d8c2ae6a606899405c4801c72ce01730
  | 7, 51 => 0xb984dada9eb6aa9a6ab4b2005d64050144d014cccc0019c26e332ae9cb0ed62beaea74137019d692
  | 7, 52 => 0xad2939af1d0ded8bd683ad405004372ceaacdf5aabe7000684ab695a9c01aa6ab016cba570bade72
  | 7, 53 => 0xa5adbad272006f3bba80b86d016325d2ea818e660dc2ba0c2b9ac629ea649aa9bc3309b5f02c4689
  | 7, 54 => 0xd72ae006ced6ec4a68b5b5c639a695004d5a926ab3862b62e4b9a8dd12b6ad303016d8ada7da12ca
  | 7, 55 => 0xa7c05a43499ea8e006eea235d3328300401b2c63b3b1b9b837b6b33a3823006f2b0e70cf0d59c718
  | 7, 56 => 0x9fe809bb5e9e6ccd1f01a868dc871cb2b5c014050174799862ab5c4a5405be31cd3ebcb9b2e016c7
  | 7, 57 => 0xb0a9ed7eceadac9abaf3006ceaa805bf288a6e749c001c3acea528a7130ca3d20c0b5fc46ae06ef5
  | 7, 58 => 0x1401a26f1d6c2ba6ac9b5abd35716ca32dcec01a56f4d874ca90d5a3ab8d82e4c2401d5a6dc2296
  | 7, 59 => 0xdf6218a7401405af8051a01b00405a0eca1a2abb6b2801405d0a88c2af2c9001bb330c600513405
  | 7, 60 => 0x4836306e69ad70eb2462c3b2d48281afa87b3eca9ea8db8715aaaaf08ed8c868da635cafa88188cc
  | 7, 61 => 0xa3b6001665006cab98b5b80d59f6d8a0cb5b2f510de79a13120143db541ba9af29ea79b3b5918ebe
  | 7, 62 => 0x16c9d0af8014059c68daba8fc6c3708e9dc228b1a106b5c05b7801a2679a6f2ecef06d872a9d005
  | 7, 63 => 0xaae7ba25991342bca4051a0011a08fd3e80cb40518e65a22f6a427501749a5037d1863ad706a8ae3
  | 7, 64 => 0x33264016a2106d8d904d99dc4bb2eea1f2218e6a01401d9063016f50069db32880ac239969aa3805
  | 7, 65 => 0xd9e9418b649975bd98059c2b2d832a9b0639b687bdb60b26eed7ecbadaf5d96c99d312a68412d698
  | 7, 66 => 0xada70a273b9cab40df0818e65abefda02b0006c89d2dfadb54b9ab5a04d501695d38589a674c0689
  | 7, 67 => 0xa346208e9ad3270a62919a914d270c99683a540181401d1b059c66e006e39e271aae79b2f28da2da
  | 7, 68 => 0xa82dcb9aaf1a2799c8010df2818e79b766dc42d59dec1aca72d66a2a5920a4c05a5001b572d00727
  | 7, 69 => 0x35401a070db3801b268a480012cc3713688b3acb10401a7c63d3e05ca805a529618c05d7eddb1b16
  | 7, 70 => 0x9aaaf0f42b0067e9f005d0a83d3e839d4012cf142d423adb0e13677ad2be9f001da26aa03699b001
  | 7, 71 => 0xdae64a3c05a3c05af44dac265482cebd405bc4019c66e9ca9a0169899005a73159ca6ea0441cef6a
  | 7, 72 => 0xd8a85bb36cc5ab29a8b5162ccb828848272b38ccc1401004011a26e9e4b5016c9016c8b0401a2468
  | 7, 73 => 0x2d70701401b5ebbbb328a5a80a92b61369adab54a604da56a9016e6b2c05b5405a3b4206effd382b
  | 7, 74 => 0xabedd9f805c8281b166bafa77b5c01a5264b6037db6e2abcd5b38689e2cad9279cba969966c9af03
  | 7, 75 => 0x48285a533da581bba037a6005b9f53bb001cb36e0dc0123ede9a6c6017159ca6fbbb6ad3e919f296
  | 7, 76 => 0xd8a89abe05b07259972ad84b5b4e71c38010dc1bafb27a97709c266dbf059e70413401a4b42d0e9e
  | 7, 77 => 0xc5f67ad278a9294b7805b26802cf079cb6623f1799437016ee99ace016d89aea918e72bfc059ba8f
  | 7, 78 => 0x2d4059b801a7a9cc3437ceee69ca81a72af9ca95b94059d67199005b38010142b189069aafcadb2c
  | 7, 79 => 0xcc3270172200463356799a463b2c019a423a903700693a36b0a59149aa64816729fb0eb38019babe
  | 7, 80 => 0x9bb64b06969e767b5f0e99805aeebebd2ee016ce9c801aac419fc3701506a0f0cb033f004012ceec
  | 7, 81 => 0xdc6aebfa9499ab4d4001b2e6ec42f9b1abeb327801742a272cb24010169ba9296b8a6ab3acea0837
  | 7, 82 => 0xa3863b6405be8059c405a129801401356ca23c05c92d59bacea78b5006cb18805d0270af29101401
  | 7, 83 => 0x330050dec3ab8239c441bbb3498aeec13069a69cb5f13014b50f743a973d0ae8acdc01a3c2bdca8d
  | 7, 84 => 0xdd005ca462b3a83a7a88db7680077306f1b9a82b0df0eb6270c628ba3f16afac800462c968a08e88
  | 7, 85 => 0xa8775ceee09f005a930eb2a79a65209c682a0405caa969f36708e700170ea02be0acccbd27b9eace
  | 7, 86 => 0xabb0bb28639ca659baa8a2700b2f76d029b0172e18b3799e940f6bba784da5ae6b3abec7005d133c
  | 7, 87 => 0xae43db5e79c1ab31881b0dedba38ccac264a730e006e8b54680f692a0efab75149ae74188051a350
  | 7, 88 => 0xb2f249c76d1a30101506d2a71a93160dc050dc05dde95016ccc6801b9a87a8805a1aaea4a810168d
  | 7, 89 => 0x99a92136ce9e28e006c9a00b3cc2caa5ac7016eeb04019ea74004b50af019ef3cc38059e6ec13729
  | 7, 90 => 0xa8841bd283
  | 8, 0 => 0xe2b89e1f86e2005e1780e1f7dde386de785e1383e0b8100780dff7edef78de837df77cdef7ade778
  | 8, 1 => 0xdeb83e1f83e4b82de37bdfb91e437ae3f8ee3779dff8c18eaaaab89e177ae0401e2f81df787e037c
  | 8, 2 => 0xe0389e500500786de8010078fdff8e0077bde78ce037be179500794e138ce040518f93deb8ae1b81
  | 8, 3 => 0xe238e01780e339001405e3789e1b890df930dc05e0c01e2b87aa80101785e1463dfb8801792e3eaa
  | 8, 4 => 0xe2b8ce5b86e1f81e2378e137ddeeaae0001e438e0078de0f8cdff90e1b79e0c0518f8ae0796e1c01
  | 8, 5 => 0x18f7818f7be538ddeb90e0b8d00405df39301783df77ae0f82de0370df7fe2f88e02aadfb81e3eaa
  | 8, 6 => 0xe4b8ee277ae0f820178caab93e3385e0f8318f82e538c01778e2b7de1f7cdfb8fe2eaa01781e4b80
  | 8, 7 => 0xe3382e3805e4b7ce0f7d01791e177fde390e339601405aa805df037e5378e5801def7800405e277d
  | 8, 8 => 0xe1b91dff8adeb83e0aaae0f82de37d18f88aab9200405dfc05e5395e138be1b81e0789e037be1b83
  | 8, 9 => 0xe1405e3f7fe06aadff7cdf78edf6aae378ce2f95e0781e137adef8adfb87de78f0178501463e537a
  | 8, 10 => 0xe078a01787e038b007790077c0dc05e1b7ddec01e0378df393e277a017830177f007860077adfb8a
  | 8, 11 => 0xdff79dff88aab8ce0001e5b91e2b86e1f94e0405e040500789e3805def7adff8ce480118f7ae2f85
  | 8, 12 => 0xe2f8b0178fe2001e578401782e3005e5b90df77ae3792e2f8ee078300782e0791dff8e0078caab93
  | 8, 13 => 0xe4805e477adff8ce4f96e3aaae478cdf37fe0c05e0b7f00401aa805e18010178ade38701781aab7e
  | 8, 14 => 0x1405e077ce438de2791e0394dfc63df778aa801df78501788e0394e1b95e1383e3396df795def84
  | 8, 15 => 0xe4f84e537be0f79017860df85df37ee0379e3f92deb91e5791de37fe1001dff83df782dfeaaaab78
  | 8, 16 => 0xde037deb7ee338fe5b94de780e0801e3b83e0b7d006aae3005dff7de2f920dc05df781e4f95e1395
  | 8, 17 => 0x79001783de37f01792de77801401e1b7c0df8b0177818c010dc01e037ce4f7ae0f86de37daab7a
  | 8, 18 => 0xe438d18c63deb91df37adff81aa801df788e1b7fe00010077ae2c05e1b79e1b81e1795e5005e5863
  | 8, 19 => 0xdfb8ce3f81aab90e038daab7b00401e1b7fe2b87df795e2f84deb92e3396e0405e2382e0391e1b95
  | 8, 20 => 0xe3c01e4388de78ddef80e278be1b9501784deb9301785e2381e0f80e4c01e1b96e3b91e0f82dff84
  | 8, 21 => 0xaab930dc05e3396e27830df930dc01e3383e3b7e18f7fe3f9001785e3437dfb8f014010178ce5b93
  | 8, 22 => 0xe0405e0f8ce2781e1b7d18f78dfb8ee578f01784e578ce037a18f8adf6aae1c0101791e077f00778
  | 8, 23 => 0xdeb93df393e0f79e0c37de837e2378e0005aa801dfb91e3f7ee1b8ce5b8fdfc01e4405dff93aa801
  | 8, 24 => 0xde83700789e278000405e5005df785e040101781de38de4b80e2eaadef90e377d0df950078401778
  | 8, 25 => 0x37
  | 9, 0 => 0x6318c3718c3718c370dc3718c370dc3718c370dc3718c6318c3718c630dc37
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_55 roots_55 9 s ws hint
  | 1 => checkCutEntry dom_31 roots_31 9 s ws hint
  | 2 => checkCutEntry dom_51 roots_51 6 s ws hint
  | 3 => checkCutEntry dom_47 roots_47 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 10 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 46 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 46 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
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
private theorem z6_720 : ∀ i, 720 ≤ i → i < 736 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_736 : ∀ i, 736 ≤ i → i < 752 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_752 : ∀ i, 752 ≤ i → i < 758 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 752 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 758 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176)))) (range_split (range_split (range_split z6_192 (range_split z6_208 z6_224)) (range_split z6_240 (range_split z6_256 z6_272))) (range_split (range_split z6_288 (range_split z6_304 z6_320)) (range_split z6_336 (range_split z6_352 z6_368))))) (range_split (range_split (range_split (range_split z6_384 (range_split z6_400 z6_416)) (range_split z6_432 (range_split z6_448 z6_464))) (range_split (range_split z6_480 (range_split z6_496 z6_512)) (range_split z6_528 (range_split z6_544 z6_560)))) (range_split (range_split (range_split z6_576 (range_split z6_592 z6_608)) (range_split z6_624 (range_split z6_640 z6_656))) (range_split (range_split z6_672 (range_split z6_688 z6_704)) (range_split z6_720 (range_split z6_736 z6_752))))))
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
private theorem z7_1248 : ∀ i, 1248 ≤ i → i < 1250 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 1248 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1250 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 (range_split z7_192 z7_208))) (range_split (range_split z7_224 z7_240) (range_split z7_256 (range_split z7_272 z7_288))))) (range_split (range_split (range_split (range_split z7_304 z7_320) (range_split z7_336 (range_split z7_352 z7_368))) (range_split (range_split z7_384 z7_400) (range_split z7_416 (range_split z7_432 z7_448)))) (range_split (range_split (range_split z7_464 z7_480) (range_split z7_496 (range_split z7_512 z7_528))) (range_split (range_split z7_544 z7_560) (range_split z7_576 (range_split z7_592 z7_608)))))) (range_split (range_split (range_split (range_split (range_split z7_624 z7_640) (range_split z7_656 (range_split z7_672 z7_688))) (range_split (range_split z7_704 z7_720) (range_split z7_736 (range_split z7_752 z7_768)))) (range_split (range_split (range_split z7_784 z7_800) (range_split z7_816 (range_split z7_832 z7_848))) (range_split (range_split z7_864 z7_880) (range_split z7_896 (range_split z7_912 z7_928))))) (range_split (range_split (range_split (range_split z7_944 z7_960) (range_split z7_976 (range_split z7_992 z7_1008))) (range_split (range_split z7_1024 z7_1040) (range_split z7_1056 (range_split z7_1072 z7_1088)))) (range_split (range_split (range_split z7_1104 z7_1120) (range_split z7_1136 (range_split z7_1152 z7_1168))) (range_split (range_split z7_1184 z7_1200) (range_split z7_1216 (range_split z7_1232 z7_1248)))))))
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
private theorem z8_288 : ∀ i, 288 ≤ i → i < 301 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 13 288 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 301 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 (range_split z8_112 z8_128)))) (range_split (range_split (range_split z8_144 z8_160) (range_split z8_176 (range_split z8_192 z8_208))) (range_split (range_split z8_224 z8_240) (range_split z8_256 (range_split z8_272 z8_288)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 21 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 5 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 21 → Z 9 i = true := (range_split z9_0 z9_16)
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
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 11 := by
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

theorem low_63 : Lower dom_63 roots_63 goal_63 11 := S_63.noCircuit

def target (x : Fin 6 → Bool) : Bool := (16493484348222516428 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [7, 5]⟩, ⟨.not, [6]⟩, ⟨.not, [8]⟩, ⟨.and, [1, 9]⟩, ⟨.and, [2, 0]⟩, ⟨.or, [4, 10]⟩, ⟨.and, [12, 8]⟩, ⟨.and, [13, 11]⟩, ⟨.or, [14, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_131933__k11_aux

theorem PEqualNP.Outside.V_meta_131933__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16493484348222516428 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16493484348222516428 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_131933__k11_aux.upper, PEqualNP.Outside.V_meta_131933__k11_aux.lower⟩
