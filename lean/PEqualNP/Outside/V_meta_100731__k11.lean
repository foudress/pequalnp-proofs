import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_100731__k11_aux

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

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffa0ff00aa000000a0a0000000000000ffa0ff00aa000000a0a0000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffc0ff00c0c00000c0c0000000000000ffc0ff00c0c00000c0c0000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffe0ff00eac00000e0e0000000000000ffe0ff00eac00000e0e0000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_125
def pairsG : List (Nat × Nat) := [(21, 53), (25, 89), (29, 61), (29, 93), (37, 53), (40, 104), (41, 105), (44, 108), (45, 61), (45, 109), (49, 53), (52, 53), (56, 120), (57, 61), (57, 121), (60, 61), (60, 124), (72, 104), (73, 89), (73, 105), (76, 108), (77, 93), (77, 109), (81, 89), (85, 93), (85, 117), (88, 89), (88, 120), (92, 93), (92, 124), (96, 104), (97, 105), (100, 108), (101, 109), (101, 117), (112, 120), (113, 117), (113, 121), (116, 117), (116, 124)]
def r1sG : List Nat := [21, 25, 29, 29, 37, 40, 41, 44, 45, 45, 49, 52, 56, 57, 57, 60, 60, 72, 73, 73, 76, 77, 77, 81, 85, 85, 88, 88, 92, 92, 96, 97, 100, 101, 101, 112, 113, 113, 116, 116]
def r2sG : List Nat := [53, 89, 61, 93, 53, 104, 105, 108, 61, 109, 53, 53, 120, 61, 121, 61, 124, 104, 89, 105, 108, 93, 109, 89, 93, 117, 89, 120, 93, 124, 104, 105, 108, 109, 117, 120, 117, 121, 117, 124]
def mpG : Nat := 0xffffffffff
def pool6G : List Nat := [84856161252712, 84787707865177, 111382818796904]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 4 => 1
  | 5 => 2
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x96b4deb0
  | 5, 0 => 0xf2d1af5667c369aa
  | 6, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc0000cccc0000cccc0000cccc00022222222222222222222222222222222cc00cc00cc00cc00cc00cc00cc00cc033333333333333330000000000000000cccccccc00000000cccccccc000000030303030303030303030303030303030888800008888000088880000888800033003300330033000000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x1f582ba8c5
  | 6, 0, 0 => 0x1fab46
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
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
  | 0, 0 => 0xf83f81fc0f3683ec675f003c7ff3eefffffe0000ffc001fff0c733718b9d300380640f003c7e0000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc3fa5fd1f7697ecef5fabfdfff3eeffffff52eaffea5bfff5d73371af9d7417a4ed1fabfdff52ea
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 40 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 40 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 8 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 8 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 8 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 8 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)], [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_125 == dom_125) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 2 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 0 = true)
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
def pairsG : List (Nat × Nat) := [(22, 54), (22, 86), (30, 62), (30, 94), (38, 54), (40, 104), (42, 106), (44, 108), (46, 62), (46, 110), (50, 54), (52, 54), (56, 120), (58, 62), (58, 122), (60, 62), (60, 124), (70, 86), (72, 104), (74, 106), (76, 108), (78, 94), (78, 110), (82, 86), (84, 86), (88, 120), (90, 94), (90, 122), (92, 94), (92, 124), (96, 104), (98, 106), (100, 108), (102, 110), (102, 118), (112, 120), (114, 118), (114, 122), (116, 118), (116, 124)]
def r1sG : List Nat := [22, 22, 30, 30, 38, 40, 42, 44, 46, 46, 50, 52, 56, 58, 58, 60, 60, 70, 72, 74, 76, 78, 78, 82, 84, 88, 90, 90, 92, 92, 96, 98, 100, 102, 102, 112, 114, 114, 116, 116]
def r2sG : List Nat := [54, 86, 62, 94, 54, 104, 106, 108, 62, 110, 54, 54, 120, 62, 122, 62, 124, 86, 104, 106, 108, 94, 110, 86, 86, 120, 94, 122, 94, 124, 104, 106, 108, 110, 118, 120, 118, 122, 118, 124]
def mpG : Nat := 0xffffffffff
def pool6G : List Nat := [85959984428648, 50707698182198, 85891531302998]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xc2407d36
  | 5, 0 => 0x473ace3d
  | 6, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa0000aaaa0000aaaa0000aaaa000141414141414141414141414141414142828000028280000282800002828000044444444444444444444444444444444aaaaaaaa00000000aaaaaaaa0000000154015401540154015401540154015402020000020200000202000002020000055555555555555550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x35605
  | 6, 0, 0 => 0x1f5a06
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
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
  | 0, 0 => 0xf83f81fc0fc731738b9fc03101880f368cea675fffc001fff0003e7df3ec000000000ffffffe0000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc3fa3fd1fd735f3af9fd435a3ad1f769deaef5fffea5dfff5abfe7df3ec5415a2ad1fffffff52ea
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 40 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 40 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 8 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 8 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 8 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 8 then wireAt i else 0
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

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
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
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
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
def pairsG : List (Nat × Nat) := [(21, 53), (22, 54), (22, 86), (23, 55), (23, 87), (25, 89), (27, 91), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (37, 53), (38, 54), (39, 55), (40, 104), (41, 105), (42, 106), (43, 107), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (49, 53), (50, 54), (51, 55), (52, 53), (52, 54), (56, 120), (57, 61), (57, 121), (58, 62), (58, 122), (59, 63), (59, 123), (60, 61), (60, 62), (60, 124), (70, 86), (71, 87), (72, 104), (73, 89), (73, 105), (74, 106), (75, 91), (75, 107), (76, 108), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (81, 89), (82, 86), (83, 87), (83, 91), (84, 86), (85, 87), (85, 93), (85, 117), (88, 89), (88, 120), (90, 91), (90, 94), (90, 122), (92, 93), (92, 94), (92, 124), (96, 104), (97, 105), (98, 106), (99, 107), (100, 108), (101, 109), (101, 117), (102, 110), (102, 118), (103, 111), (103, 119), (112, 120), (113, 117), (113, 121), (114, 118), (114, 122), (115, 119), (115, 123), (116, 117), (116, 118), (116, 124)]
def r1sG : List Nat := [21, 22, 22, 23, 23, 25, 27, 29, 29, 30, 30, 31, 31, 37, 38, 39, 40, 41, 42, 43, 44, 45, 45, 46, 46, 47, 47, 49, 50, 51, 52, 52, 56, 57, 57, 58, 58, 59, 59, 60, 60, 60, 70, 71, 72, 73, 73, 74, 75, 75, 76, 77, 77, 78, 78, 79, 79, 81, 82, 83, 83, 84, 85, 85, 85, 88, 88, 90, 90, 90, 92, 92, 92, 96, 97, 98, 99, 100, 101, 101, 102, 102, 103, 103, 112, 113, 113, 114, 114, 115, 115, 116, 116, 116]
def r2sG : List Nat := [53, 54, 86, 55, 87, 89, 91, 61, 93, 62, 94, 63, 95, 53, 54, 55, 104, 105, 106, 107, 108, 61, 109, 62, 110, 63, 111, 53, 54, 55, 53, 54, 120, 61, 121, 62, 122, 63, 123, 61, 62, 124, 86, 87, 104, 89, 105, 106, 91, 107, 108, 93, 109, 94, 110, 95, 111, 89, 86, 87, 91, 86, 87, 93, 117, 89, 120, 91, 94, 122, 93, 94, 124, 104, 105, 106, 107, 108, 109, 117, 110, 118, 111, 119, 120, 117, 121, 118, 122, 119, 123, 117, 118, 124]
def mpG : Nat := 0x3fffffffffffffffffffffff
def pool6G : List Nat := [66105273365814, 99451917396057, 87063807997288, 126784873326681, 66217026737717, 65005845637174, 86995358070358, 111382818796904, 93661682886709, 85959984428648, 126577976882518, 80509688036712, 86995358201174, 93592642545750, 128038786193717, 66105391015989, 51811522795829, 86995354609753, 113383633676374, 99159241025590]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 1
  | 5 => 19
  | 6 => 625
  | 7 => 2327
  | 8 => 1295
  | 9 => 62
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x8cd68f8
  | 5, 0 => 0xfe3dfa45f6b69a2cf537fae2eefde004d61b7949a8db7705a07664669c35b50b95d6d8ae8f5537957e51ff837138c55768d3b2b8581d60e154905ad24f8bcef54726bc562a762cfa0665ae80
  | 6, 0 => 0x1b5d869319b3c8181894164317f6bf5a17f2eab217a785a817a6e83e17578d7516896630161e515315c65e0a1369fe29133958aa12f62ab612855b04127b53d9123f87e111cc76e711ba4b96116679a4107f6c67105499910fa9bf150f92200b0f16fb550ef893db0eebc1070e740f3d0dfdc9e40db140450d1abe440d0cc1e90a2f024c09d210e409a901a908056100078f617e077eb0bd073d956806d7368306c5cab80660ad89052f299d047c4d100453b61d042f17ec03eb20ac03aff35603aa6b8f0374470e034f3f9f02869e59027f8c210239c64c01ecd2db01c6b55201b1e6520164417d010b2f6d00c3299100a964a9005ac100003fdc580038a88b
  | 6, 1 => 0x37e1ea7f37a6a9f93768ac97371337773701c37136b32cef366fd6a235aa303935a915c73501c7d9347b67a433c5ecb5339013f3335b1ff933354f04321f646431d7ff4d31c4123131b11639316da8763148512c30d6b87e309c92ae2f55647e2f210d512e5b5ba52dec34132db1fa702da74bb62c2dda752c0753bf29c81c55299b9be9295071f8280315b1277a34ae27480484273d6f48273c54d626d84d46265faba326399c4025f62e7d25c3925825bcc28e2559e91024b15c21248b124423c328a623b2a373236fbfbe232f8d6f222fd1bd21fe232b20ee335520e0b261207dcc2e1f45397f1f0378b11eec2d581de152401dc119841dbe93d31b5e1607
  | 6, 2 => 0x4d21f2fd4ccfb5004cad93404be6a6fa4aa60e8c4a722e714a219f00496d719648c8d4dc48c727db489638b747f5aff147d4021947b0c79447a6ae6b4776b153473dd5be4733439046fd14e246d9b8fa468b5957462302e246194a9e45d45e4f451fede04444989d43d3521c43d19833436ce6d04320af3f42befc8f427626614248348f41f8eb4d403d35b24030d3223f9d54fd3f91e78d3f9176583f65e7f43f0a38233ee3005d3dd8cb843dc2256f3dbefa493db8981a3d98843d3d6d9c853d3eb9ae3c7af0b93c4a03b63c394d9b3c140ca73ba8bb903b605ea73b27d86e3a7f1702399e1cfe393f09dc391049ab387a0fd8386e5ce6381e986637eba0b1
  | 6, 3 => 0x6be3239f6b5677d26a05e9ef69ad6b9969810b76696f94b1693f9a5e68e3c37e68507c0a67d056d0672b6edb670415d9647e84a4644ddc6164442cdd6387b70163672396636591d66321b8f462c38da1628b6c5f624384bf61be9b4060b668d460a0770f608a7e655f8e76cd5f5eeb5c5edf06845e0cd01e5dd03df25dcbf5205d7662ae5d3febd55d2448d55cf97a5b5cf1de105c13d39c5bcd175f5960bc74594311d4591270ca58701b4957ff88bc561d88855607dbb354404ed554320ca6540329cf531e286452435b0751d9a7c151c871dc51b53401515b57ab50cf14dc509ab57a506c7a84503694b74fcf62524fa316924e8cb96a4de094e54da82803
  | 6, 4 => 0x8756b3688666e3e18647d49085ee5414858cb4b38574c6cf855682a28517d38b8500852684c06748842a9ca082f3c59a82c45cdc820cdccf7f54d1e87f3781967dc885fa7d95e9d57d5575007cbf41307c7f357f7c1f55087b18275f7ad33f027acd4feb7a9fdb987a9aee3b7a2327a6799b9cfb7957b7b378f6d5bd789afcba77a6c0cb76f40fa176e9c1b176db589376ab129a75904616757ecd2a756cf26373277a8972f633eb72eb459572e7fcca72df4b3a727b8fd272799727719e4bcd70ffba66708bd74a701fac837009635a6ff683156f930b7c6f5bc5096efad6816ee8b40f6ee615686dd1b6b56d4bc7756d040aab6c3cfee36c3c62a66c2e2d4a
  | 6, 5 => 0x9e731fde9d6332709d588c439d2c5f5e9d166c8d9c70574f9c33501d9c229a029b8f1bdd9b48935d9a7fc92499a7d87c998769659766a44b9705b5da96a8090c966320af95932e609581d44894f379a4945b15059419083b93d41fde937ce1dd92c9b2409283f14e91f822e591f7b69991c9b7e8918796dd91698826915a94a6915047f3914bf73f90ee38c19098da1c9014557e8ff4f07d8f71b9278ebc85228ead082a8e4273158cf978fa8cdb9e198ca733d78c84f7148b9614318b72df238b0157f68aeba6b68adb39318a8c15f989687401893ffff3890e09fe88b5da2788a0d7338880aca4885ca5e588412aec88325f6d881d3a278808bb6887944a83
  | 6, 6 => 0xb85fbaf0b78beb57b61603f7b55aab0db4e0049fb4765bc3b37d4853b36cc8c7b297fff9b21a17efb2067f89b1c02771b1a7c703b123c648b10ade8bb0803153b079b265b0678527b054fd83afbbc5cdaf610b45aec4b88eaebf6d90adf4fb33adb63f87ad40f7d3acf99bbfac28bbc9abebf1e8ab4e54f2aaf7b49faab446dca9fbdccea9eb71b1a999baf8a91a7aefa915365aa8f6d2ada8bb28f3a8697700a853ad5fa814996da7f8547ea79a13fba6edea1ca677c109a5ddcceca5bdaab6a59c0e95a4dd838aa4c4ae94a4abc8faa33b0612a296240fa1cf797da1c8da68a1c0cea7a16d06819ffc8b509fc4467d9f5eda149f059b0d9ed436e29e8d958f
  | 6, 7 => 0xcd450ccfcd198198ccd2a846cc8dbfe9cc64c6cacc375f2ccc25af0dcb9230e8ca8af9cdca69676fca66455bca549a3bc9d5e9b1c9439cb4c8ae9088c755bbecc7288e9bc6f5f276c6818d2ac61a989dc53009ffc50e84a0c42d7944c405e489c4009e3ec3d24c8dc3aad766c382af00c3379792c3036550c2479661c1f7b389c1817aedc12bf042c11ed75ac11645f0c104c0eac073407ac0577e98c001035dbf5f408abf446e33bf2435efbf191d62bf137fd4be9cef71bdde790dbd5faf15bcdb2a77bc784f37bc230078bbdce0babbdb146fbb665cb0bb39b52dbaec6a1fba8dcf82ba601beeba1a5619b9b841d6b9697b8fb96108cfb8b37db8b8a7fa51
  | 6, 8 => 0xe865a3aee83b0c22e7f8a6e5e7ac0757e731e634e7250b40e7202083e71e5f16e704dad0e6e12b12e6d859a8e508611de474aca5e42fc448e3f02807e3df481fe3bb6459e3ab3faae38e072ae34217c4e324fdebe26d567ce2535b03e193c9bee1875494e05094e7e04786bbdfcc1049dfb68bf1df4b214adf4548b4de888a16de1a2c0dddfec8d9ddee8390ddb95492dd952f3cdc8f9165dbcc363fdb21be2bda491593da10618ad99e4a44d9509958d8c9006ad8b84a4fd8746a21d833c5b1d61d19b2d5b711dcd4975b9cd2fb9decd2eb450bd2a00894d26ab654d1ef6ff1d19bf459d19457e5d12d4ba0cff83b19cf286e4bceaf118bcd96b46bcd86ed3b
  | 6, 9 => 0xff57df3bfed3f6a6feb45bfefe652de6fdb79a4bfcfe4c87fce0c280fcac2ac7fc8ff7dbfc30d252f953ec96f932f8c1f8931417f85909c7f7b77172f7568f7cf74b0d6af6a83453f5d78a13f59351edf568e4b5f490ecd5f419dd68f33aac9df3114266f2f7808cf29c8539f1f85974f11e59f7f0eb1e4af097502bf04d4850ef8be660ef4ad95aef1694dfee4321b4ede4d075edcc34e3edbb7ec8ecf4d4e2ec261583ec2076f8ebc22e38eb4276d4eb204e2beab93036ea8fd2f8e928e0f9e8dffbfa
  | 7, 0 => 0x6ea8bbd06e6a5af06e6829306d3d5a706cb4f90069311150684653406702c4b0653180c05f64e7405b0d54a059368410587632c0562d82e05566afd04fb8a0104fa76a304efe59204c274a2049854cd045ad5920414915903d7999b03d1490503ccfee40392df6f037143a7034829b803460249031333420307533203037fac02f6ee5302d6b59702c3ed5002c3a51a02b50720029d95b70298add002869e59027bfc24025be6850220a75201ed0a5801db182601d9bbc601c1d4af01c0a2e7016eee09016987a101314bf40104198300ef0bbb00e3454100c98b4100c27d4b00bd337000bc689c00a964a9009d9877009aa86a00774d64006590fa002734cd
  | 7, 1 => 0xcd661dd0cd582ae0cb169890cb1462a0ca660d80c764f2d0c530b5b0c51f0e90c451f2e0c3bfefa0c33e2950bda75390bc14fd20bb16cc90b802fe30b5e74380b5397580b4e86960b3fcdc60b37ca880b1c73410b0790860afae5690ab9361b0a9c659f0a91bd830a6e173a0a5779500a4866b60a3ba75e0a35e04f0a1983df0a15f3e709c3526309bd396809a901a90990f8f6098f4acd0975d7d209380fd408ff05a508b4d95c08b20ca80894db8b0891d3ec088a5947087b95a0086f3aa90854b334083f91a8080ed2800800c97f07f001d107dca6b807b3f6a5079ebdd607986884078b162f076ca8b507682a9a0752c675072f7f9a071bb60806f94162
  | 7, 2 => 0x15e1007b15de72ac158ea45c156458fb155cd01c1515822c14f1262514e9bf2214b6dbab14a27132146ac20b14550642144ed47e14351d66141e5dc114195dc013db80c413cca60e13a69426138e48961383946d137d159a1369fe29135c295e134778851339c75f130fd46b1302902812903fdc127e3685124a94ac12373fbc122f385d122b430412244500120e29b0120d0f3e113ef7131129b4bb10ffcc9c10e7060f10c2f5051090d4930fee7d350fde9e740faae4700f9e0ce50f9a2e550f2360c70f1bbb400f0a59680eb4685e0e977a600e6fa2b50e64937e0e150fb00d9699ce0d6cdfe80d69f8b30d37c6c30d1cb5990d05195e0cfefdb80cfb183d
  | 7, 3 => 0x1c8014c21c71e4881c402d061c1b4f211c06573e1c035abf1bf686361bf5e1041ba8c3501b7574581b71da4f1b5690ab1b56186d1b1bdf051b11a84e1ae00c811ade5c2a1ad303bf1ab409c31aa030a61a8af6b41a82b8fc1a609bfb1a48036e1a468bb51a1219a919f6988819a37236199b894619353f09193520121931313f1925f70c19011df918f7261518dd12e218d47d7e18a97400189b762a188644d0187aa23a185e48ea184c389d184b5e311815c0da17e67a6017c4581e17c43b90179f56e01776e90c175e0d31175808f0173f6a22173278ed1723dbcb17219a4d16db87d5166030cc165ad6cc164c7bca163044fe15f7d72015eb03f415e7beba
  | 7, 4 => 0x22ee679722ab937e22776461225358f32220601b21fdaa3a21f97daf21af3d442174f911216f5119215f72aa214ee9ae2119327220d44a1520c57e8d20c0808320ae554020a2b7402096ee9d2095c482208e2214208cfc252086e9f0207c9ad7206a9523205b4efb2014f6c6200d1e75200418631fd4b6831fb56d7a1faac7411fa05fb21f714bb31f5c86281f53c7001f43bf241f3b29621f259a1e1efb0e661ee4a5a61ebb6f221e99ebb21e8148d51e706c7e1e6e8a881e6bce7c1e3631671dff30a61df8bd821dc68fde1d524b421d30fdc01d2f111f1d1a6fe91d1043301cf51ab41cf3364a1ceaccc41cbc460c1cb72b1e1caf01861cadccc41c82a3bd
  | 7, 5 => 0x2a23f4e029ffda8d29ecf39b29e4108d29e3487529c0dace29adab602988a49429689b0729118cb729019fa529018c1128e7344628c82b4228c747de28a985ec2899f5ac2891e9e22831dca627eb5c75279dba68278bc274278b7ca52763609f274327e3273c54d627326cd6270a0803270442b326bde4b626b70f72268b5817267a268c265d765726360693261f0583260419142603011525a9658c259602d1258993a2257f0c5b2567dbba254d36b0252dcab12529338924b2ba8124a7126b2465667b245e3bae244f18fe243de98923f4142323daaaca23982ce22378220f2372d72e236fbfbe233bb58923283cb8231f235d231c17d7231a64bb231151c2
  | 7, 6 => 0x30bf7da730be633530b1484b3096061d30672346305d900f3052beca30522026303981b62ffe65202fcb2f6b2fa77c282f9c06592f9746aa2f8b44352f81dc8a2f704c042f4f3ae72f3605002f2ce4cc2f0fa6db2ea2529b2e54f4a02e50538c2e4f5a0a2e30869a2e17c79a2e1788322e018f942df7d7e62d94e5da2d8fa4172d46e0c92cf1b2a32cee312a2cee09c62cd3970b2cc663a72c9f656a2c8ff57a2c76e7bc2c6d3d172c6d3bcb2c46766c2bf82b272bef5f272bdbbca72bbf38c12b895bc02b67e2f42b6264c42b30777a2b2ee6b12b18875c2b03ffa72ae907422ad151a12abb391d2aafe87f2aacedf72a9d14172a71b0ff2a6230c02a600495
  | 7, 7 => 0x37235dc33718310b36fcb22836e058d836c2c6103675ac153667248b366468d13652973f364a8554363bab58362166ce3620580035d77e8e35d32f5835d2ac5935c3b4fc35a915c73582d567357581233547af68352a87163523d06335182b3f35001e8d34fd8f9434c0a98034a4212b349c32e3348bc674347febe23442dad03416267d34001f3133dee00a33b6e42433a2557d338d7ef43388ae8e336bcf10335b1ff9335a973e33476c913315346132bdc416328181fc327dfa05327d376f327a3587327371c832574ada322e896b321b92e731ee013d31e97d4f31db9e1631cb1f3231af5226311bb38730f8a76830ea050630e893b330d7436830c18748
  | 7, 8 => 0x3f4290713f3f760b3f2e5e1d3f0ca2f23f0028873efccb483ef440913edde1f43ed3e4373eb9fe2e3e9706b43e7c37d63e62c0213e5784fc3e2397c03df1af803de04a3d3dcf56f83dcb5fbb3dbcd7213db5a0413da1925e3d6d90453d6bf0513d6446dd3d57ec1e3d2edc593d21c0753d1524cf3c83f93a3c6e50853c1464d73c01a6cb3bf15eaf3b9b79313b9277a53b8dcaae3b772aa23b6cdcb23b5af21b3b56b80b3b4f2ebc3b2e2d9b3af7f12a3a49bb1f3a12801f399b3f9c395d73d239363d023918c5e2390a1faa390150a338e8bcf238e1176b38dddf433892a3183878e26b383a15fa381e1c903812777138095fd837a50d973734ec3337239494
  | 7, 9 => 0x47c2e0ae472c79c2470d60ae470492d1466de167466083eb465258e7464570ed46401453461ee8004611317c4605893145f90d0d45da77e145d8022045cebaee45c050ad45553f88454df6fc44e57ba744c5664a44b8bfaf446036eb4458916443c39038439b6892436c9d5f435ae090431f5d6042e5da0542d0432442cc3683428bfec1427afdc5425cbab8423080094223a5154211d02241d6f37d41b32551419026f04184ed81416478b341597799413538524131d7c84128b85840f293a040f0e39e40c821be40a27009409b4a5c4080d437406732c94062af3140547923403d35b23f9d43603f9b42603f73467a3f66c3a93f61959f3f565a033f4f3d3b
  | 7, 10 => 0x4f18773d4e8a9fb74e73316d4e6690584e5062214e04f6154e04851c4e0283ef4df61a614deb8f024dd2f6ac4daf51624d9dd3c94d9b1f0e4d5727714d23f2344ccb07d64cbfb1264cbe08404cafc42b4ca055284c83a5fa4c7b214e4c62234b4c3be6884c37c6724c30b8a94c1cf3cc4c1765844bf834c04be9b81f4bd606374ba1a81c4b9d19a84b7e2cae4b55cbb84af7ca634ae973934ac5b9a74a9105ab4a80849f4a716f154a49732f49f3b1cf49dd75b749c3ddf94982a83a49680422494dc8ea494534e1493c1125491384b748eba98648e36a4a48d1af4748ba189d48a0f85a485aadf048471d164846a500483e998a47f5327947f4248547deb861
  | 7, 11 => 0x564b795255eca32755e5f96d55cf1240556ef3b35565e3aa554d3e56551bf51d54c5c3a154ac18085497707f549072755476faa35471611c5462dc165455a115543192965410e65d540329cf53fe502253da855c53be1ef953b74a9a539ffbf05391adec535ab9755357a39c5342b96e533f520a532dee84532700b9531b775252f646eb52c2d72052b0354c528d876d5249aa2d5238f4125205269551c6ef4a51bceae651a930b2517d032a5143c95d512a4ed8510e3f3a50ffbcde505711a450145d9c4fe661fa4fe461ae4fdeef984fdc9dd44f9dc3754f9b58fd4f95f2914f9572af4f6ec1b74f56601e4f55e7254f52bb704f475a144f3dc68f4f3cc8c0
  | 7, 12 => 0x5ca815a85c9bbd775c8581a55c6f06355c62db525c09abb45bff5dc45be9bf4c5bd404c65bcf5d2d5bc1c96e5bc0aead5b9340275b5bdba75b2f385c5ae63bb05acaf7bb5ab49b4a5a9e3d925a9269665a659f515a5679105a3f1ea55a2c7f715a29214e5a25d2055a1e2c7e5a0cdb8059d8766e59d13eaa59b96e7759b2f5d359b0721d59ad5abb5982fb38593f69f95908c12d58fc3f3e58b6342058990b0c580f9c8b57fffcde57df5c5557c8cbfa57b1f5d2578f333a578360915780e503577cac465778c06b5777430657725e56575a4205572a3662571c0e9657105f8757070c4f56fee7b256d2f67356b5173b56b3e7e056935b695660e57656522feb
  | 7, 13 => 0x64e4a61b64bc79c5647e4f746431919863e1f515635751e3632d2c4362d1bbfe62afc3ac629bae856265fbe86261d50e624cbc89622700646214d495620cbce161e64d7161d13c4461c4ca0961c4648d61ba7c1961b8fef36181971b617bcd026134f11b610e0eaf610723526105ed176101f15c60ad96c660a5b503606b45c5602dc372601628c4601236de5fe8db155fbe7b1f5fb94ce95f8fb3395f57bf115f02e4255ef28c9d5ee1b02f5eae8d2b5ea905645e3f459e5e2af37d5e211ece5e0501665df556685dde03f45dd4e3c05dbf7c615db06e0b5da43b845d85382e5d81b6995d770ffa5d4a518f5d2df83f5d0687fb5cf758fe5cbea7345cbe1357
  | 7, 14 => 0x6b71051d6b34f9f16b03f0276af397156ac66a8b6ac05b686a7750716a60e7ed6a5d6d8d6a40c5b76a1f29966a129d1569fe468069f72db069d17f0b699a39c26998238369944ca76983ba136947c9956937a9b76931d896692ad355692016786900398868da98a768ba7f13686eb7e968493ead681958196810395f67daed8f67be2113679e92206790bbe6678286006769073667626fc1675cdf6967429e44673f4c28670364cb67019dd066f00f7066ebbff066deb58466c92d04667c5d7c664bf56966411bde662772626623482a65f834e665e8e1c765a3f96a65a1aa9e65a0e1d765a071736566451d6546fc196522b22b65148ae764fbc9a264e7d4c5
  | 7, 15 => 0x72f1848772962d19726504eb72395a88722e46e571f0a601719899b9718fe5f47188028c713c407e7131f8f0711e87ac711ceb2871147d8270ec57cc70dab2b370bf0e7c70abd6ca709007b3708c04e0705a60a2705096566febd4686fd68da76fab32a76f6c7b246f5bc5096f2616a76ed9ebf36e93a4626e6c0d696e295eb96e225e3e6e1219f96def1a866ddf322d6ddd75e16dc9ac696d9e7c8e6d9c3f856d97da976d83f4d96d79edae6d7311ac6d61a6ed6d3e43f46d0abf156cf2dada6cf2899a6cec92016cccbdaa6cc0946c6cb8e56b6cb60a406ca9e6966c8a5b1b6c1d2efc6bf5dc346bc734426ba53ddb6b9c4fa86b91a0936b9178b06b7f01cc
  | 7, 16 => 0x7ad33f027ad042277ac958e87ab94d377a4ecad67a43d35479fdfd5079fb0e4979a807f8799058d5795538f87953017b7918179b7915f6877911f3f078f976c478f6d5bd78dfec1578ddd36878bfb3597897571878869379786ac26e783dceec7819365977cd98d377c2d5b177a84a14776d562d775bb92977475998771b1afa7713c9a176f40fa176f2570576e0eed276abe47e76899a8a7671f94a7654765276497d33762dfb3475eb62dc75e38fa975e24ff775b65fd375ae762f75a999bc758df98c7567283f74ffc07c74d1d76374cc9db374c31e3374bdfad97480cfe8746f70fc743ee0ce73fad5ba737609257347d38f7337f78f7318b350730835df
  | 7, 17 => 0x81d4f8b681ab1ba0816ef664816145a2815e45788159c9f08142ead88138361580b0623380a4b7f08098529e80761e00806bd010805882e5802d20f9801ede1180174aec7fa338027f9565377f89ac197f7740317f53c1247f480f877f1aac2e7f091e687ec54ab97ebd748f7eaf71887e86ee8c7e738c597e5895597e3b5cd77e36f1407e1cc0b37e0913087de9c7417dd0fff87dc885fa7dbea5f77d87add67d6c15fc7d475ee27d3bc4377d2b15527d2177ed7cfd474b7cd4847c7c4bf31e7c45d2bd7c049b887bdf4c367bce67de7ba719f27b87862a7b7c66037b7453dc7b6994847b4e07a07b22aca07b2246947b205a2c7b18275f7b1716597ae5581c
  | 7, 18 => 0x88b0944588793d9e8850a225884a06e78805ca0187ef607b87e6404787c77d85876543ae875cc5a7875bae16872c744a86f3546a86cc72ee86a72d5f8698f625868e90528687d54986815118865fd6458653a9c88645f2558624ab3a8612a8a9860495ee85c8c0fd85af0b4385ad787d85a16367859960f1857a9b8085666c838550838c85325e868505c93884b54a5f849a35be848f91948479f775847892e484606b2484554d618442f5cf844183cf842e4f24840328a083fe0d7283e9d2f583d55b4e83b3d10983a310fb83969ad58395fa128327345182c4cca782af60f18269d1828266625e82649a2082483f67823c091d823aeeab82295fee81e2ca16
  | 7, 19 => 0x90e847ba90ddf04490bc018190ab792990a8ca0e9098da1c90892e68906cc8fd9063f77e90154be99014557e8ff38e718ff1716e8fdbb7558fcb74758f9568fc8f7062738f212ce38f1e1dd48f0e14ce8eea1bbb8edb91a18ed7b53c8eb24bdd8e51afca8e0bc07a8df3f5888deb1aab8da15e9c8d9a8b918d4c72af8d32f1478d31ab898d2739828cf3e6278cd964bb8cafb00e8c5688328c492e8e8c31d0388c0fcc978c0c10e38ba885288ba7fbe18b333b408b313f378ac96ee18ab1aaa88aa6c8a88a9a6df88a666e7d8a4cadd08a3541e58a09ebf989da4aa789a4f14a8973e9a4896d434e893ffff389260e28890870db88db1f0e88cdd0f988c9ffe5
  | 7, 20 => 0x9805368397e1972497b68f5e97ad9c0c979656a2977eb8ed9766a44b975d36c297386dd79737e7709736c0d697332a14971c1b9c96ec295d96952d76968d516b965ef87c962e593b9621f42295fee26795ee74c19575994b95757676952eabf594c45f1a94c06ab994a40e89949cb6d394880f3c94750ca2946084ed945846b49457f3ef943da3b19430861d93da54a193bc89db93ab894c938590d1937bc7e493646bf09334d6a192dde49892cbdb9a92c648b992a543ce929ff4d2928f3749926ace639267466c9248a4349236fb1a9213dceb91d10b0191c827d091a2186d919ee8729181ceca91699c68911658e29113a2ba9110daea90fd115890faa972
  | 7, 21 => 0x9dbfc3e49dbd96649dba3eba9d8adec59d74c0369d68ba619d56dcac9d3b65509d2587949d1992669cf785229ce7d7389cda10aa9cd739f19cc06a8a9cbc98229cb6e0b29c8253ef9c7455d99c5f68719c54ffba9c5450049c542b6c9c486fc09c1267809c0371299b7673659b69b2ca9b3bcf879b14c1819af7551b9af5a81a9ae247539adddd159ab5ef7f9a9a9c9d9a9081629a90102d9a80fad19a74c3bf9a552cae9a53094c9a4de6499a383f6a9a1ae87b99eba47299e19a3299d39a8b99c3a88c99a96ef6999572f6993a63059934579e9932bd7e991a769d98d7655998d1428798c4220c98b13daf98a8cb2598a645749886f9ef987681d79841accc
  | 7, 22 => 0xa5b70c88a5a4a861a59c0e95a541c22ea5131d6fa5112a3ca4e76e44a4d3afe8a4acc873a488fc3ea45b35b2a454e127a44f2b4aa4291be7a401d783a3f43a8ba378b4b9a355d875a3120dc9a2f449c6a2d4b0bba2d128c4a2afe7d0a2af6169a2a54840a27a91eba2754b28a23c6f93a22520e9a20951b7a1de5678a1d88848a1d567b1a1bba7cca1996e1ba16d9a7da13bc272a12ecd69a128f1b7a117e473a112ac66a0fb21b0a0a2db3ba00816c69ffc2c029f73db939f5eda149f3403d49f2dd7079f059b0d9ef5ef599ef5815a9eeddbd39ed032089ecddde99e7a98829e7462ac9e5a14da9e57715f9e5494c79e35eeb09e176ecb9e0b91d79dede79d
  | 7, 23 => 0xac523555ac2c6002ac2a7b54ac124d99ac004ad6abef5dd6abcdaeb1abbbaa1babb50135aba17a17ab8d39dcab7527d1ab5b74a9aafa63baaae116caaacc2962aaab4b85aa9420a4aa7ec95eaa5056b2aa4f18e6aa467097aa1d5a1ca9f31830a9e43a3ca9c19100a999d69aa98b533fa978411ba93de178a93a1933a92d13a9a8d2b317a8b2df49a8a6c1d8a8984b13a85aec82a8564541a830697da82e5aaba825fb50a81a9119a7ef1521a7ce4ed5a7af236ca7ad766ba7ac2d15a7a34756a7a2f1cea77c8747a71f7285a7158c16a7012062a6d67604a6c8dad4a6971700a66ecf14a659c14ca6572f44a6572dcea638dc61a616e4bfa610798ba5ecd2b1
  | 7, 24 => 0xb3269d65b2fe2291b2fa9ed4b2f71c90b2df2d80b2de4f3db2789a5bb2754e97b23e99c9b22352f7b2050e1db203ce36b1fa7147b1c24a7fb1b793b6b1b5e6b5b17be717b1575fe5b12b8a76b11cd10cb11c225ab0b93c27b091e1dab08b28f8b07fffe4b044a1abb03607c1afc067caafa095e0af95b2a8af7d8e39af7c2f46af6cdfe6af6a57a8af5c0aa0af586127af476e04af3c4b37af30a67baf1e1cf4af153b88af0b3023af01c3a4aec6dd05ae996afaae608c11ae536968ae46bcf3ae1cc239adfbc018adc0bf04adbfe1a6ad5da18fad41f4dcace75973acd84cc7acbd1471acabc3d2ac9d4b7eac910fbfac65e7a8ac5bd2c7ac564c50ac52b293
  | 7, 25 => 0xb94fde4eb94cd0e8b93df7dfb9375b9fb925796eb8e379ffb8d73c9cb8ced7c7b8c3dad5b89cf869b89a4bd5b888e3f1b87582eab874fc83b863a816b846c6edb845b87ab8160f6db8154242b808e0acb804af12b7f81430b7ae08a2b7abe818b7a1f54db78e6097b77a9b8db777c4cfb763fb3db75f0935b7331db0b720f2d4b71e3614b710088cb6c11026b6b87180b6a0808bb67b7475b678c9cab60e8ab9b6075c58b5f18713b5f12616b5e91c9cb5cf45d4b5a4d64fb5a174f8b57b861fb56e394bb55bb435b5582c3eb5422f97b50f4362b47d8e34b458f66fb426bb7db4098ec8b3dd09e5b3cdf45bb3c947ffb399afe0b38e477eb35d4953b34f9867
  | 7, 26 => 0xc1322c55c0f75b16c0c99b53c0b3ed53c07bc497c05b6139c057779fc047c27ec01867f9c000232dbffec577bff10ca5bfee87bcbfd151e2bf9f4a40bf9a88d3bf6ba5fcbf6b2baebf5f408abf4c849dbf2e94b3bf0bf672bebb03bdbea23d14be65bd6bbe642babbdcde662bdb613c2bda6d551bd9f2fcabd816734bd67066dbd57b953bd2f0dafbcf52ed7bced9093bce39d11bcdc24c8bc4b637fbc346a2ebc1a0e58bbe24509bbd9aa7dbbc864ccbba811cdbb89183abb888de8bb54d6dbbb427227bb1884c3baf9c3b7bace1b3bbaae640cba815dacba7fb0abba7e2584ba5d8531ba4e8a93ba286b0cba1a5619b9e1e8c2b9b809ecb966b376b951b987
  | 7, 27 => 0xc7bf2e41c7adb006c7a5d554c77d6521c77b0414c77abe22c73b98b8c73a1c61c72cc71fc6e1bd74c6db6c58c6b2796bc685c1e8c67ed741c66feddcc64231aac639b204c639282cc61e73d1c5fd5b5ec5f8d7a5c5c6048cc58e4a6ec58af705c56630fac55a2346c5464492c537b917c5321e52c522a6e1c506b13dc490a242c4843f77c45af3f8c4556c58c4552337c444f3fac3e25d53c3db220fc3d588cfc3ae290ac3a682a9c38904b7c37c0453c35bdff7c33a5035c304c84fc2e848e7c2dfd697c2c02331c29cc184c2931cfdc292d9e1c24e5a2fc2313a80c22a08b0c21e179cc1ef4465c1e6d52bc1afc908c18604b2c16ce0f6c1609695c155e733
  | 7, 28 => 0xcf1008b0cf007eb0cefcf6b9cec1974ace7c4248ce5dcd96ce143b7dcddc2cc9cdd866edcdd54932cdd53e1bcdd1fc9ccdcaa175cd9d804ecd88ff95cd88a925cd886acdcd7830fccd7581b5cd679067cd3d5fe9cd2dcdf1cd274301cd1e72efccb0237dcc9ce5a2cc9c318dcc88d239cc623daecc478247cbedf5bbcb82671bcb64243acb5a5184cb214f4fcb1e4658cb03894ccadd409ecac3a190ca9d12e7ca8941b5ca5a5edeca4f05fac9f97056c9e74de4c9af3318c97cfafcc952a32ec94813a0c945605bc91bed65c91b24fdc8fa107fc8ec387fc8e03e5ec8c84686c89e641ec8958e33c861f688c83e3575c8299403c802a480c7e261f9c7de8a2c
  | 7, 29 => 0xd600bbaed600ba5dd5fe0f03d5f4d95dd5e7c505d5e11923d5d1d8d7d5b7f70fd5998810d5810646d5669d3bd54e76d7d5028768d4d7b492d4c4beb8d4a27a0dd4a25d6ad46a1c4fd460756dd43ee6d4d42cda16d42b8116d4112813d40d082cd3ab40f6d39c51fed37baedcd2f72a3ed2f4a8c9d2d11adbd2b1965ad2a55aa0d275bea4d26c1e03d240b5b8d23315a7d2218c4dd21ab375d202a09cd1f2a976d1e85b86d1d9f268d1d9204fd1d4c5dad1b12bfdd1a9ac6fd1a91410d127e10ed12290dfd10f5981d0d19668d0a2f2ecd08de2d9d07d66ffd064dc19d02cc86ad02833bad008803ecffc8818cff89383cfcce651cfb91cbfcfa4cb5dcf407144
  | 7, 30 => 0xdc9f5b07dc7605b3dc4ff650dc420a23dc2a033fdc198727dc185a64dbef145fdbbe72bfdbbbd8b2db8b9fa6db8828b0db78bcafdb6cb036db57c61adb234179dae8fa02dabc860bdaa84752daa16c54da706628da566b4dda49790bda208f12da1b93c2da10618ad9ec8cf9d9c529f5d9baf25ad9b7814cd9a0bd29d969bdaed944bbf7d92f797bd8c71fcfd8c55910d8c49050d8c02ba6d8b3a6c1d88c3930d86c86d8d8540ed5d833a1aad80d1c9fd7bc4b67d7a57b10d74b9fccd739dc77d72631afd7244ef1d71deeddd71006a7d70b250fd6f70c71d6dac6d3d6cee20ad6aa6eaed682427ad6711ffdd654ba97d64c5e49d63ff00fd633f60ad616c134
  | 7, 31 => 0xe329c42fe30a9fcfe2ecde1be2e25028e29433f2e292e458e2646d41e2443485e243d4c0e241aed4e23a58aee2269ec9e20b14a5e1e899f6e1d906c6e13de105e13cfe9de123dac1e0f8803fe0f0d7fce0ecede9e0e9f8b1e0e3923fe08b4e88e0877466e07b9efee05786c3e0551c77e02ea024e0277a65e01c9ac7e01c1afee0166d60dfdf8bdfdfc005fcdf7e4a35df56673fdf358e02df293675defaa3cadeea97d0dedfcd84de6f68a2de50faa1de4894d4de1a2c0dde096a95ddf25f6fddef6cf8dde397fcddd6be4addc83af4dda7b50cdd8ea42add749ccbdd6ea5dadd455094dd4169eedd34b1b8dd1950dedd0b76a4dce44364dcc37ebcdca64ce1
  | 7, 32 => 0xea04f79ae9d2a346e9c6fc6ce9a35f3de9310227e9061e23e8bdf12de8b96856e87d227be87bdcd7e8773174e83af8b5e7fa42fde7f9ecdfe7f7dd42e7e1bd1ee7c77049e7bf7392e776c717e76e486de744fa7de7241447e6ce28c0e6c04563e6b2ecbee69c1567e694ae06e676e192e668c321e619fd63e603d098e6036a68e5eb0704e5d9d306e5d3c32de5abbc3ae592816be58aafcee575d4bfe5714e56e563cd62e53031e4e500e72fe4d3fea7e4d0d922e4cb9d88e4a0859ae485ba91e473c037e44dda14e441dd62e43e99c8e42ad036e403b329e4002b32e3f062c0e3e840e8e3d9d697e3cd5a8ae3c85480e3bb37c8e38693b2e37f4679e35b3fba
  | 7, 33 => 0xf0b3f493f0af8180f09dda25f08ed41ff0804fb8f0759afdf06c2724f05a6807f0231878efeb3a30efd9d97defc2b789ef59aedaef3c85c6ef23c38bef17a210eefdf988eeefc172eed2b9b3eeab0556ee9f484bee5c41c7ee587d50ee4b3756ee0f2c2aee0badebedee4617edb1d2a7eda63b9ded8889f2ed853575ed828e9eed7f06a7ed4a3ecaed328da2ecb0f16cec951fcaec8630b2ec5b0c38ec4ee1c8ec4ed445ec327af5ec296628ec1a5c24ec1a55b1ec0c0acfebe9a055ebcdba36ebc656c8ebc08a49eba62559eba172a9eb9773f1eb7388ebeb502601eb4c131aeb477ce2eaf91bcfeaf38a52eab89a10ea86bbddea5ac554ea55951eea2c7e8a
  | 7, 34 => 0xf76914c4f766e720f75b0221f73d8d27f72133d7f71cb87af6f0d14df6be1b59f68db5b2f678f018f66241cdf6472d32f6371d7cf5f49226f5ef30d3f5c805f0f5a8419df57e62f9f5603df3f55cc17ef55246cef5261e7ef523895df51d45bdf4ed647df4cad83af4a87c20f4a67251f494b28ef494a606f4920bdcf48dc47df486033af481db33f47d578cf4694b06f441931bf419dd68f40e2feef3e928d1f3d87f7ff3a93316f383f695f3730772f368d603f3667e36f35513bef33ec79ef2f19ae5f2f00546f2c98bc9f264f621f25c94edf255bc5af22a66b7f20a8c73f1ee5b8bf1cff767f19ff405f176b8b7f0f2234af0cbc6f1f0c94cbff0befecf
  | 7, 35 => 0xfd82303efd44abd8fd3f3366fd0886c5fcbf687cfca1b367fc79fb90fc798eebfc792c06fc6ebbb2fc6db308fc6ba056fc699d43fc67ec09fc5b0708fc5978d2fc29c4fafbcc198dfbc6e395fbb805a1fbaa49f4fb9fd784fb965278fb7b65c8fb6f089afb48fb2efb44f4a7fb3a3182fb33ed66fb0291e7fafb2525faa06856fa7ade33fa6d2ca9fa2780ecfa1d9856fa0434e2f9ff19d6f9d2d0b7f9c94e43f9bce6f2f98c2f64f968ac25f9573119f94afaa9f94511dbf905cab7f8cce7b9f8b68fc1f8b10098f8aa079bf88a6de2f86e9ce7f85763bff84907b6f82af933f8150662f7f60feef7f01294f7aedcd5f7ae3510f798daedf798801bf78a13ea
  | 7, 36 => 0xffe836c7ffdc1d5fffd52eb8ffc39132ffc34869ffb886e4ff873e38ff836b70ff797c13ff3a73d5ff3887e2ff0e5f39feff169ffed5b306fecbb93dfe399fe7fe0093cffde618fefdd85e3dfdcf3e09fdac0e7dfd9c6aa0fd8d0b63
  | 8, 0 => 0xd3268a60cf90b1c0c96cc030c773f860c61d3620c5d09e50c51f0e90c3965cf0bfe0a830b907baf0b179fc80b0609310ab35a530a944c7d0a7c280e0a7b81a90a79ceff0a6e173a0a39349c0a332f510a1fa6d60a1983df09de22d109d68ccf09c00ece09b19a3509362f25090539cd08f35af207db97c807d6e69c07c4f17b07b290a5078c2302074f5184072f7f9a069910f8068a02260674480d0632ec6406313f6305dedabf0542e9eb04c063540449746d03c5ab7203b7b653039fa6b50335e21d030b9f2e02c61e3b029f3d03021425eb0207384501dbcf08012c952501203cb5011ae94c00ddf2a300cfb35b009aa86a0028e6e600274461002734cd
  | 8, 1 => 0x1a468bb51a0a904719d9378519cec22119adf713194af0fa191da05119056fde18d249fc188644d0182316f117e236e617beeb92179e9253168f19c1165c071916410bfc15ecdf7b15c9f8f4155cd01c154785901527ed7e1526407d14e4c638143b447a13e213d413e03d4013d5d67113b9b2991398ef50137f559c13741cbf1344524f13172ba712afea6012859ef0127e0843120d0f3e1203cd3d12034bf411f2fca411aa665d11a74fbc1134d98b10fb98ac10cf47f710bf01891082a12f100ddd37100673930fd78a7a0fc3b1df0f5790440f3ad1d20f2555520f0eb80d0ebf39420ea43b7c0e0815b50dcb36fc0dc84fe20dadfa5a0d8df5e50d82bce4
  | 8, 2 => 0x28d3e30728d33cda28c93b4a27fbd72727b71d74278bc27427700177273c54d626e916e9263c19f42629e4ba2617efd52603f20d25ece7b7257f0c5b254a64ef25050bbd24adcced24582c842406283b23d66c0123d4433c23c8f7f1239cfdf3237cdf7522a83ace227957f7224ab5592240676921b1134021973671217a73ff211ed87820e76f1520d53b2f20d44a15209f67772073dbac20413c611f714bb31f6c42e51f598dcd1f233dd11f1de2f31e7a9e281dedaf2f1d6cc1251d29cf891cf51ab41cca14431cb620801c4f9d401c429a3b1bfa5e071b7a5e6c1b5837d81b5611741b458e0c1b23c1681afe2ed51ac0a6871ab26ac11a8a871e1a69146e
  | 8, 3 => 0x33fa8a6f33dee00a3380ffa732f7a62632624d2e326090e2321af598320ae77e3209bee431f62cad31e4c1ee31cf51d531caa44b31a90883316d48f4316461b03157935130f8a76830ef0df930dfb2f830be633530672346304d10ac2fa0f73f2f9c06592efa42272ee480802ecb0af82eaf12402e8161812e5ad0f42e4d59812e1d54c32de250752dc2dfc42d9c2f0a2d8fa4172d85324f2d5db3a82d194d4a2c54b4db2c07c3d52bef5f272b7606152b6edaf12b61d0852b1fd4852b18875c2af013f42adb030f2a92cbe42a709c152a6004952a4383fa2a23fcd82a134ad929cf964b29c1469029bd37e2299e18fb2946da27292cd5a028e43b1e28e371b9
  | 8, 4 => 0x403c12c6400668273ff68f7c3f6bf1183f565a033f4c73e93f3c68383eeef4383ed3e4373eb9d19d3ea9d6383e95daab3e8e344a3e70b6583dd5d1c13d79f0be3d5b38783d421e443d09ae7a3c82caf53c7335f03c5a87423c1a0eb13bef7fd43b860e3b3b7a38d33b772aa23b6409d33ac240543ab903833a93fdb63a5d6d8d39d3396239b588833958a0f3394fb8b4392c4c5d3918c5e238e1339038b598033878e26b38334b8d379bce5137839df33758d8c13740a3f836c21e2336b8da2f36703f8936650291362d840b360b263135d77e8e35d682b235a915c7351f28e73517af4534fd8f9434f2412834b61b21346eef69342fa7293415ef49340a2dc3
  | 8, 5 => 0x4d625a1e4d54562f4d4d1ae64d1f0d0a4d0926484c976bcf4c197ce34beff0934b9d19a84b8bd0864b7de2204ad6c4c94a80849f4a3e12424a225d604a0329c54982a83a48ecdfec48c49ed04881287348729a87485d335648262bfc47aa8650479eb2bf475dbbe84747e7a84729fcca4719203d46a00c7e467d24f3466ebc01465f8381462e36a1460f732745f211654553225e455186bb454ab35b451c491b44fac76444cc331244a1f9124464ac9d43cfec7243ce3f714328eb01431145a443007ac4429c681a4273a13c426ce2424210a9cf41bedf3841a7931141a5e610416b83fa4157e95441579f7d4129e34b40fbaa5140bb7374404f1c0b404bf199
  | 8, 6 => 0x5abc8ed05ab1743c5aa50f235a85d80d5a718fc25a659f515a3189ca5a2c7f715a126cd759d44cdb58d9d41758afec955843cc1457a264895759a0dd5709eed656f6dacc56e4d51856dea97556cab36256bc14ea55b5695755802c59555817c9551c322b551bf51d54faa4b654e7127f5497707f547a381d5471611c53af9a6d53ad0ab153a138d5536d36bc52f4ce4052d9dbb352d7e4e852c7434052c2d72052993f32529774c25288adbf5259d3f651e8ca4851b693ab5169f3c25146eedb50f2b44d5024b8534fd860234fb656414f47666b4f402cf04f3dc68f4f23b3f54f18fda44f18773d4ef8d9b44ee79c974ea4dd984e0283ef4d8b8bdc4d654bd9
  | 8, 7 => 0x657e3cb1653f8376650d0185648b31c7640b0b2163edca6b63e1f51563e0daa36388f31c632cf89862fdb38362e4a824629d57ab6256236e623d59bb61f8a7b861c4ca0961aab76f619d587e6182ff09615fcb7161437d3a611f4c9560de9ed75ffebdc45fe8db155faa0f485f8fb3395f42f66a5f0070025ee1b02f5ed814615ec4e5225e9179445e76f40d5e6fdd7c5e46c38d5e10b92b5dfdfb1f5df503545df314645d85382e5d7a95f95d2be6265d2960755d2251fb5d220a4f5cf92bd15cd9d4965ccd19515c99a7b05c6d87de5c4f4d0e5c2fe5c95c2d31435c09abb45be9bf4c5bc117205b9c324c5b94ae005b75e7395b642e405b104e755b03cc9f
  | 8, 8 => 0x7124643070c409cc709f29e0709007b3704437e3701382ee6ffb47d66ff842d26fefbffa6fe72bac6fe334a96efb5b9c6ecbe70b6e9f6f316def1a866def14606ddf9bf86ddf391b6dc9ac696db13d6a6d7021b16ce1db266ccba2d86c9dac1a6c7230226c6fb5386c3fb0cc6c2af9786c21c35c6be59fe46bdfc9916bc50eb06ba28d866b6945db6aad1ab56aa615616a9ca6ba6a98c82a6a1f29966a08f33d69a020e9699823836992b6f76990f250698745fb696c7d4d6905f1de68cac957686b79bd67fd978d67c38335670c27f966a83bea66a00faf668492776633c4bb661c891c65b7cff065ac0cb865a9e55465a3f96a65a07173658d4dec6589e6d0
  | 8, 9 => 0x7be06ce07ba151157b71e4607b6994847b560a617b4f81ea7b34b1e67b0689127b0410d47ae5581c7aa961167a915ed17a7d51517a73dcc57a72d5957a5260d57a4a86af7a0189a879eed83c79eac4a479925e63799058d5796de2c778ddd36878bbf1df789c2ad678684b4e781bbe887761408c775fe21d7719b25a7703944876f5200b76ce827376c6f0657656ba3b76552a807646b1b37610422375ae762f75a33844757c98e9757993917546e97a7506df3b74755ecb744b2fc67433b9e77432ac4a742490e173f2d57473effae773d6544573c806ee739aba4d738e4b247349f80672f0848b72b23c177261ed79723112c2722f1a60716e180b712eded3
  | 8, 10 => 0x8836d17687eccaff87d44ae6878f7c00873ff224873abcfc873a7812869920c38679d8ee863e8dca85f541f485e9baae85618e778533b15685096e7584a4eb09848e733984833e2e847427a684554d6183eba4b283a2a3aa838f11738379858d835820f58335bccb82bdd06b82912c538269d1828245fc6c823aeeab81a96b4a81825f168166b81280f8674380bf2f2980761e008065600a805cdfa18059a2527fe33ba27fd0a08c7fc58d287f4e6f717f3218677f1aac2e7f07cb617ee18e567ed6088b7eb1fcf27e66cd0b7e439ce07e29b6107e29734e7e1a41d17dbe67387cd1c3137cc8d37b7c5cd0ed7c5139427c35fc257bf5a68f7be7163e7be22436
  | 8, 11 => 0x9510fdda94a40e89943c37c094354ce09430861d93ef512a936e5d7d92e0a5cc92b76c1d925f47ca92586433924c0e4492271bc392251e7691d4f78c916cbbed913ca0a89132947790f3b9b090e558af90bdf75290bb5efa90a7af9c906cc8fd9052b663904481bd9016997d8fd5b8278f7e85b78f7d2c1b8e51afca8d8d8c8c8d7d2b808d7050208d6196138d217f1f8d1ef3018cf9d90f8cf5db518ca08ee28bfe1f158bf9ac1f8bf8ef468bd5dd3d8b485b348b44b64e8b313f378b1feaf78af104c38ac9c9408abc432d8ab1aaa88a80765f8a59084f8a4cadd08a31c07589b41fc0898adeb0891d8b7389162207890870db8900296988d988be887fc317
  | 8, 12 => 0xa0cdf1f5a08c4c90a0580e3aa02f27bea01ea3699fdffdca9fb759849f7083209f665d639e937c8b9e7fde839e6b37349e57715f9e3da5289e2ebeaa9ddc40279d99e6009d7dd3be9d74f3089d5b548d9d4346a79d31aa1e9cc887c49c8387569c702a6a9c5450049b3bcf879b2729919af4a6149ac5a49b9a74c3bf9a6fb1559a6434249a412a469a24df759a1ae87b99f3538199ef25fd99eba47299e605dd99d191d899a889eb9980045f99563c299953801d98cdf0cd98c4220c98a02c33988a940b9856c76d9838f144980b9786976cea5a973ed5bb971b78fa971576b396bfd52d969dce7696598bf095f6170295beaa3695aafc0f9575775e956f33f7
  | 8, 13 => 0xae42d19aae13f666adeac070adb40031ad59fbe6ad3efc7bad0ecbffacd12ef0ac905a35ac857047ac0707d9ac040c56ac03c689ac004ad6aba938e9aba72f48ab8d39dcab8343f3ab623f55ab5143c1aaf8f363aaab0016aa8f5ebaaa83b7faaa57ed2ba9dcb0daa9167427a8f285a3a8d2b317a8adeb37a87d0737a85be6eea854886da850758ba8249728a81cf1a1a7d6ccb2a7b45779a7a34756a787170ba7451c10a7325707a6c36e48a69ea38aa641cd3da61d6b52a6132c8fa5b90342a5979a20a54897d8a5131d6fa477a994a46ebd41a443ceb6a4219285a3bc95ada2dc573ea2856c09a22ad984a1f93924a1b7ccb9a1227608a11191f4a0d911b6
  | 8, 14 => 0xbaf6b536bac7e909ba84f501ba7e2584ba6412eaba5dd02cba193071b9c254c7b9a9397fb94a71c2b91fb8a3b917cd8fb91526ddb8c3dad5b8acea46b8a6039ab89cf869b873dd03b7f3667ab7bcad2cb777c4cfb763fb3db7304f88b6e81122b6d8d75bb6c6f64cb6b87180b6ad522db68da774b64c94f2b5fea94eb5f3d32ab5665fceb54ee1f2b5416367b521d7e2b4bc9425b3a73663b398956eb38e477eb36f1e86b359fd8cb34f9867b3294770b2eae545b2c58594b2b08fa7b2840b19b2716118b270e6dfb1c7f7b8b1b9b89cb1b2272ab1835a13b12b8a76b0ba412eb07cfb78b02a5e0aafe6373aafb0ccd5af1e1cf4af01c3a4aedf1bd4ae9e95c5
  | 8, 15 => 0xc7bf2e41c78ef939c77abe22c74fc98cc749d4ecc6ff1725c6d9260ec665ab70c5d12534c5bd75a7c5b466f5c5abd254c56e85b2c520b378c4fea445c4c3a943c438d050c4068671c401c7bcc3cac511c3c94e1ec3b48228c397ce49c35c2706c31a71ffc2f82f95c292d9e1c267a10bc25b793ec24a4dcbc2054b3fc1c961a3c1c7c6d9c1a17268c188a4c0c174ce48c1162fb5c0b1d38bc05ae385c01f313fbffa6377bf6ba5fcbf043721bee9bc69bea0b357be9151c1be46a967be3cff8dbe33af47be137c31bdadf2e6bda2c2a9bd29a123bd0b56b6bceb6dddbca76cc7bc61b383bc493651bc358b80bc1bf5eebbec2fc5bbe65413bba1d803bb73ec4e
  | 8, 16 => 0xd54d50f2d513ef94d4faffb6d4f48d21d4950c5cd46d5c29d4289873d4029aa7d3360f72d3261dd9d303e22ad2ef6187d2ef3c3dd2e7ae7fd292fa8ed220727dd1f2a976d1bae1c4d18f0176d170931fd14d2c02d134612bd0cad57cd0a58c92d0a04b2ccfe18f39cfa4cb5dcf7e006acf3c511ccf2bfc21cee4c0d7ce88a557ce092ae1cdfdc547cdd866edcd94c6eecd75390ecd3d5fe9ccf611f9ccaea0ebcbeb459bcbc2a3a1cb9ed109cb64243acb56f0a8cb4cccc0cb0bf4d2cb078035caea6e3dcacc134fcaada87dcaa8a944ca6f605dca5a5edeca247a61c95ae30ec93813c2c9317ce4c8ddcc02c89dcc01c88e04d1c871ab81c8056c20c7ca2bc0
  | 8, 17 => 0xe145aa89e0ad28e6e052c65fe02ff8c6dffc3c88dff6d8e6dfdf8bdfdfdc66f4dfdbee33df995cf2df7e4a35df752a01df632782df333469df3041e7deea97d0ded08536dec9a6b6de979f3fde2301cdddcd7784dd836026dd2676c2dcdb46dbdcae7700dc73032bdc6d9039db9cc1d4db8dcdb0db78bcafdb22e5a3db1f1e4fdb1011a3daaf06cdda67937eda4257a3da3e4308da3bba91d9d7a6ccd980a4dad95c10dbd9572f2ed92f797bd8c71fcfd8bf007fd8a058a1d863f1f0d833a1aad76b586dd7575791d74a8cf3d744e4e4d7244ef1d7202886d70629ebd6d9413cd6cc961cd64c5e49d616c134d5d1d8d7d5a17579d5785759d56e1b5dd56a2110
  | 8, 18 => 0xef56e089ef463ff4ef3c85c6eef680fbeeab0556ee9ef714ee43f5cfee40ed3bee1c3b25ed4cb68ced046030ec49cb77ec02065cebbf6fd7eb9a0147eb9773f1eb6e52dfeb693e5beb629153eb3a2a73eada512aea5ac554ea1cb7a9e9c11186e9b0e5b2e9ac4e8ae98d012ee98519f3e955a311e9310227e90c618ae905cf20e815afe5e7f270b6e7b46f4be7ab06f8e7a23e5ee7919837e7484ecae6c9add1e6b6c017e646e807e60659a2e5b9d19ce5b3348ae548998ee5439b84e4fa4eb6e4f1973be4ee52bee48b24f7e43e99c8e42de242e3e7eb29e3db6be9e3c899bae39c45fae2b31bb3e2699555e2409462e1daa23be1b418c1e1693461e152439d
  | 8, 19 => 0xfc481500fc278b8cfbd7cab9fbb805a1fbb7c077fba678c4fb8c9ad2fb7f6cb6fb443382fb12882dfaea3f8cfa46cffdfa3b72c5fa15893bfa0434e2f9f4cbb4f9305a69f889789af886cad6f8213c27f7e6f7f4f7705476f6ba45b7f6b1a46cf65cc7a3f65a6128f60a30a3f5fca222f5d284e5f589f083f54c801ef50052a3f4ea3e47f4e5aef1f4afca68f4a87c20f43ab31cf3f7ad9df3a764faf2d80fa1f2d2750bf2a3282df284aa95f2721ab8f23707acf2355aabf2301733f1b3c92ff1714c2bf1585dc2f1551f9cf0fd7c3cf0fa02bdf0ed0e96f0cb414af0ca0198f0c94cbff0c1a738f09436ceefced22eefbf048eef8f5aa1ef86a911ef602a22
  | 8, 20 => 0xff59cf87ff42f187ff26a433ff1600c5fea82cddfe2600bafe1aa226fe02d276fde618fefdcbb131fdae81a5fd23babefcfd74c7fc959272fc566e63
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f4ea3e47f1b3c92febbf6fd7e2409462dec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2c2f82f95be137c31b777c4cfb398956eb2f317faac905a35ac004ad6aa83b7faaa179779a31aba40a11191f49222e77090a7af9c904481bd85e9baae823aeeab7be7163e7b9511f56aa615616992b6f763e0daa35c4f4d0e586cdc5d4d8b8bdc475dbbe84328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf12402a92cbe4227957f719d9378515d5932113753dcd12859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0eaea0000eac00000eaea0000eac00000ffffffffffffffff0000000000000000ffffffff00000000ffffffff00000000f0f00000f0f00000f0f00000f0f00000eaea0000eaea0000eaea0000eaea0000ffc0ff00ffc0ff000000000000000000
  | 0, 1 => 0xffff0000ffff0000ffff0000ffff0000eaeaaaaaeaeaaaaaeaeaaaaaeaeaaaaacccc0000cccc0000cccc000000000000f0f00000f0f00000f0f0000000000000aaaa0000aaaa0000aaaa000000000000ffffffff000000000000000000000000ccccccccccccccccccccccccccccccccaaaa0000aaaa0000aaaa0000aaaa0000
  | 0, 2 => 0xf0f0f0f000000000f0f0f0f000000000ffccffccffccffcc0000000000000000ffc0ff00ffc0ff00ffc0ff00ffc0ff00ffc0ffc0ffc0ffc00000000000000000ff00ff00aa00aa00ff00ff00aa00aa00c0c00000c0c00000c0c00000c0c00000ff00ff00ff00ff000000000000000000e0e0e0e0c0c0c0c0e0e0e0e0c0c0c0c0
  | 0, 3 => 0xffff0000ffff0000ffff000000000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00000000ffffffff00000000fffffffff0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0cccccccccccccccccccccccc00000000f0f0f0f0f0f0f0f0f0f0f0f000000000cccc0000cccc0000cccc0000cccc0000ffffffffc0c0c0c0ffffffffc0c0c0c0
  | 0, 4 => 0xffffffffffffffffffffffff00000000ffffffffffff00000000000000000000ff00ff00ff00000000000000000000000000000000000000ffffffffffffffffff00ff00ff000000ff00ff00ff000000fff0ff0000000000fff0ff0000000000ff000000ff000000ff000000ff00000000000000ffffffffffffffffffffffff
  | 0, 5 => 0xfff0ff00fff0ff0000000000000000003333ffff3333ffff3333ffff3333fffff0f0f0f0f0f0f0f0f0f0f0f0f000f000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0aaa0aaa0aaa0aaa0a0a0a0a0a0a0a0a0ffff0000ffff0000ff000000ff000000ff00ff00ff00ff00ff00ff0000000000ffff000000000000ffff000000000000
  | 0, 6 => 0xff00ff00ff00ff00f000f000f000f000e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fff00ff00ff00ff00ff000000ff000000f0f0f0f0f0f0f0f0f0f00000f0f00000ffff0000ffff00000000000000000000cccccccccccccccccccccccccc00cc00cc33cc33cc33cc33cc33cc33cc33cc33
  | 0, 7 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a000000000ffffffff0000ffffffffffff33333333333333333333333333333333f0f00000ffff0000f0f00000ffff0000eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaffffffff00000000ffff000000000000aaaaaa00aaaa0000aaaaaa00aaaa00005555ffff5555ffff5555ffff5555ffff
  | 0, 8 => 0xeeee0000eeee0000eeee0000eeee0000cccccccc88888888cccccccc88888888ff00ff00aa000000ff00ff00aa000000aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0ffffffff00000000f0f0f0f000000000f0f0f0f0f0f0f0f0000000000000000000ff00ff00ff00ff00ff00ff00ff00ff0f0fffff0f0fffff0f0fffff0f0fffff
  | 0, 9 => 0xff00ff0000ff00ffff00ff0000ff00ff0f0f0f0f0f0f0f0f0f0f0f0fffffffffffffff00ffffff000000000000000000fff0fff0ff00ff00f0f0f0f000000000eeeeeeee00000000eeeeeeee000000000ff00ff00ff00ff00ff00ff00ff00ff0ccccccccccccccccc0c00000c0c00000cfcf0000cfcf0000cfcf0000cfcf0000
  | 0, 10 => 0xaaaaaaaaaaaaaaaaaaaaaaaa00000000cccccccccccc0000cccccccccccc0000cccccc00cccccc00cccccc00cccccc00cccc8888cccc8888cccc8888cccc8888ffffffffffffffffff00ff00ff00ff00ffffff00ffff00000000000000000000fff0fff000000000f0f0f0f0000000000000ffff0000ffff0000ffffffffffff
  | 0, 11 => 0xa5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5c0c0c0c0c0c0c0c0c0c0c0c000000000aaaaaaaaaaaaa0a0aaaaaaaaaaaaa0a0e0e00000e0e00000e0e00000e0e0000088888888888888888888888888888888c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8e0e0a0a0e0e0a0a0e0e0a0a0e0e0a0a0aaa00000aaa00000aaa00000aaa00000
  | 0, 12 => 0xaaaa0000aaaa0000a0a00000a0a00000cccc0000c0c00000cccc0000c0c00000aaaa0000aaaa0000aaaaaaaaaaaaaaaacccc0c0ccccc0c0ccccc0c0ccccc0c0cfff00000fff00000f0f00000f0f00000aa55aa55aa55aa55aa55aa55aa55aa55a0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaacccccccccccc0000cccccccc00000000
  | 0, 13 => 0xf0f0f0ff0f0f0f00f0f0f0ff0f0f0f0ff00ff00ff00ff00aa000000aa000000eeee0000aaaa0000eeee0000aaaa0000ffff0000ffff0000f0f00000f0f00000ffccffccffccffccffccffccffccffcccc00cc00cc00cc00cc00cc00cc00cc00aaaa8080aaaa8080aaaa8080aaaa8080ffff0000ffff00000000ffff0000ffff
  | 0, 14 => 0xaaaa8888aaaa8888aaaa8888aaaa8888aaaaa000aaaaa000aaaaa000aaaaa000fafa0000fafa0000fafa0000fafa0000555555555555ffff555555555555fffff0f0f000f0f0f000f0f0f000f0f0f000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f00000f0f000000000000000000000aaaa00aaaaaa00aaaaaa00aaaaaa00aa
  | 0, 15 => 0xff00ff00ff00fffffffffffffffffffffffffff0f0f0f0fffffffff0f0f0f0ffffff0000000000ffffff0000000000ff00ff00ff00ff00f0000000f0000000ffffffffccccccccffffffffcccccccccccccccc00000000cccccccc0000000033337777333377773333777733337777f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0
  | 1, 0 => 0xff00ff00ff000000ff000000ff00000055555555555555555555555555555555ffffff0000000000ffff000000000000ccccccccccccccccc0c0c0c0c0c0c0c0aaaaaaaaaaaa0000aaaaaaaaaaaa0000f0f0f0f0f0f00000f0f0f0f000000000cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf000000000000ffffffffffffffffffff
  | 1, 1 => 0xeeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaaaaaaaaa88888888aaaaaaaa88888888ffffffffff00ff00ffffffffff00ff00ff00ff0000000000ff00ff0000000000ccccffffccccffffccccffffccccfffffffffffffffffffff0f00000f0f0000000ff00ff00ff00ffff00ff00ff00ff00f0f0f0f00f0f0f0ff0f0f0f00f0f0f0f
  | 1, 2 => 0xaaaaaaaa55555555aaaaaaaa55555555c8c8c0c0c8c8c0c0c8c8c0c0c8c8c0c000000000ffffffffffffffff00000000f00ff00ff00ff00ff00ff00ff00ff00f30303030303030303030303030303030fffffffffffff0f000000000000000003f3fffff3f3fffff3f3fffff3f3fffffeaeac0c0eaeac0c0eaeac0c0eaeac0c0
  | 1, 3 => 0xeeeeeeeecccccccceeeeeeeeccccccccaaaaa0a0aaaaa0a0a0a0a0a0a0a0a0a000ff00ff00ffffff00ff00ff00ffffffffffffffffff0000ffffffff00000000f0f0f0f0f0f0f0f0f0f0000000000000ffccff00ffccff000000000000000000eaeaeaeaeac0eac0eaeaeaeaeac0eac0c0c08080c0c08080c0c08080c0c08080
  | 1, 4 => 0x30300000303000003030000030300000f0f0f0f0f0f00000f0f0f0f0f0f00000c8c88888c8c88888c8c88888c8c888880000ffffffff00000000ffffffff0000f0f0000000000000f0f0000000000000fff0fff000000000fff0fff000000000cccc0000cccc0000c0c00000c0c000000000ffff0000ffff0000ffff0000ffff
  | 1, 5 => 0xe0e00000c0c00000e0e00000c0c0000000ff00ff00ff00ff0000000000000000e0e0c0c0e0e0c0c0e0e0c0c0e0e0c0c01515ffff1515ffff1515ffff1515ffffcccc3333cccc3333cccc3333cccc3333ccccccccc0c00000ccccccccc0c00000ff00ff00ff00ff00aa00aa00aa00aa00aaa0a0a0aaa0a0a0aaa0a0a0aaa0a0a0
  | 1, 6 => 0xffff0000ffff0000f0f0000000000000ff00ff00ff00ff00ffffffffffffffffcfcfffffcfcfffffcfcfffffcfcffffffff0ff00fff0ff00fff0ff00fff0ff00f0000000f0000000f0000000f0000000fffffffffffffffff0f0f0f0f0f0f0f0ff00ff00ff00ff00cc000000cc000000cccccccccccccccccccc0000cccc0000
  | 1, 7 => 0xaaaaaaaaaaaaaaaa5555555555555555e0e0a0a0c0c00000e0e0a0a0c0c00000fffffffff0f00000fffffffff0f00000ff00ff00ff00f000ff00ff00ff00f000cccccccccccccccccccc000000000000fff0fff0fff0fff0fff0fff0fff0fff0f000f000f000f000f000f000f000f000cccccccccccccccc0000000000000000
  | 1, 8 => 0xc8c80000c8c80000c8c80000c8c80000ccc00000ccc00000ccc00000ccc00000fff00000fff00000fff00000fff00000aaaaaaaaaaaa0000aaaaaaaa00000000f0f0f000f0f0f000f0f00000f0f00000f0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffffcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0f
  | 1, 9 => 0x505ffff0505ffff0505ffff0505fffffff0fff0fff0fff0000000000000000055557777555577775555777755557777f0f0fffff0f0fffff0f0fffff0f0ffffffffffff00000000f0f000000000000033330000333300003333000033330000333333333333333333333333ffffffff0000ffff0000ffffffffffffffffffff
  | 1, 10 => 0xfcfc0000fcfc0000fcfc0000fcfc0000ffffffff88888888ffffffff88888888eecc0000eecc0000eecc0000eecc0000aaaaa0a0aaaaa0a0aaaa0000aaaa0000fffff0f0fffff0f00000000000000000ff00ff00ff00ff00cc00cc00cc00cc001111ffff1111ffff1111ffff1111fffff0f0f0f0c0c00000f0f0f0f0c0c00000
  | 1, 11 => 0xf0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0cccccccccccccccc3333333333333333ffffffffff000000ffffffffff000000faf00000faf00000f0f00000f0f00000aa88aa88aa88aa88aa88aa88aa88aa88ccccc0c0ccccc0c0ccccc0c0ccccc0c0c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3aaaa0000aa000000aaaa0000aa000000
  | 1, 12 => 0xccccccccc0c0c0c0ccccccccc0c0c0c0999999999999999999999999999999990000ffffffffffff0000fffffffffffff0f0f0f0c0c0c0c0f0f0f0f0000000003f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3fff00ff00ff00ff0000ff00ff00ff00ffccccccccc0c0c0c0cccccccc000000003f3f00003f3f00003f3f00003f3f0000
  | 1, 13 => 0x1f1f1f1f3f3f3f3f1f1f1f1f3f3f3f3fffff0000ff000000ffff0000ff000000ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0fffffffff0f0f0f0000000000000000000ffff0000ffff0000ffff0000ffff00fcfcccccfcfcccccfcfcccccfcfccccccccccccc33333333cccccccc33333333aaaaa0a0aaaa0000aaaaa0a0aaaa0000
  | 1, 14 => 0xf0f00000c0c00000f0f00000c0c00000ffffffff0000000000000000fffffffffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffffffffaaaaaaaaffffffffaaaaaaaaccc0cc00ccc0cc00ccc0cc00ccc0cc0055555f5f55555f5f55555f5f55555f5faaaaaaaaaa000000aaaaaaaaaa000000f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f
  | 1, 15 => 0xaaaaaaaaaaaaaaaaaaaa0000aaaa0000aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a000ff00ffff00ff0000ff00ffff00ff00ff0000ffff0000ffff0000ffff0000ffccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc00f0ff0f00f0ff0f00f0ff0f00f0ff0f03030f0f03030f0f03030f0f03030f0f0ff00ff00ff000000ff00ff0000000000
  | 2, 0 => 0xf0f00000f0f00000f0f00000f0f00000000ffff0000ffffffff0000ffff0000fffffffff0f0f0f0ffffffff00000000eeeeccccaaaa0000eeeeccccaaaa0000ffffffffffffffffccccccccccccccccffff0000ffff0000ffff0000ff000000ccccccccccccccccc0c0c0c000000000aaaa8888aaaa0000aaaa8888aaaa0000
  | 2, 1 => 0xeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaacfcfcfcfcccccccccfcfcfcfccccccccffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000aaaa5555aaaa5555aaaa5555aaaa55550f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5fc0c0ffffc0c0ffffc0c0ffffc0c0ffffaaaaaaaaaaaa0000aaaa0000aaaa0000
  | 2, 2 => 0xffffffffffff0000ffffffffffff0000ffffffff00000000ffffffff0000ffffaaaaaaaaaa00aa00aaaaaaaaaa00aa00ffffffaaffffffaa00000000000000000f0f0f0f0f0fffff0f0f0f0f0f0fffffeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeaaaaffffaaaaffffaaaaffffaaaaffffaaaaaaaa00000000aaaaaaaa00000000
  | 2, 3 => 0xffccffccffccffccff00ff00ff00ff0033333333333300003333333333330000f0f0f0f0f0f0f000f0f0f0f0f0f0f000ffffffffffffffffffff0000ffff0000ccccffccccccffccccccffccccccffccfcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0ffffff00ff00ff00ffffff00ff00ff00fffff0f0fffff0f0fffff0f0fffff0f0
  | 2, 4 => 0xffffff00ffffff00ffffff00ffffff00ffffffffffff0000ffff0000ffff0000eecceecceecceecceecceecceecceeccffaaffaaffaaffaaffaaffaaffaaffaaaa00aa00aa00aa00aa00aa00aa00aa0055505550555055505550555055505550ccccccccccccccccccccccccfffffffffff0fff0ff00ff00fff0fff0ff00ff00
  | 2, 5 => 0xffffffffffffffff000000000000ffff0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3ff0f0fff0f0f0fff0f0f0fff0f0f0fff0ffff0f0fffff0f0fffff0f0fffff0f0f0f0f0f0f0f0f0f0ffffffffffffffffff0f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5ff00ff00ff00ff00ffccffccffccffcc
  | 2, 6 => 0xf0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f0aa000000aa000000aa000000aa00000000ff00ff00ff00ff00aa00aa00aa00aaa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a80033003300330033fffffffffffffffff0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0f0f0fffff0f0fffff0f0f0f0f0f0f0f0
  | 2, 7 => 0xfff0fff0f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffffffff000000000000ffffffcc00000000ffffffcc00000000fafafafafafafafa00000000000000000000cccc0000cccc0000cccc0000cccc00ff00ff00ff00ff00ffffff00ffffff0f0f0f0f0f0f0f0f0f0f0f0f00000000aaaaffaaaaaaffaaaaaaffaaaaaaffaa
  | 2, 8 => 0xcccc00cccccc00cccccc00cccccc00ccaaaaaa00aaaaaa00aaaaaa00aaaaaa00ffff0505ffff0505ffff0505ffff050500ffffff00ffffff00ffffff00ffffff0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cffffaaaaffffaaaaffffaaaaffffaaaaf0f0f0f0f0f0f0f0f0f0f0f0f0f00000a0a00000a0a00000a0a00000a0a00000
  | 2, 9 => 0xc0c0c000c0c0c000c0c0c000c0c0c000ff00ff00ff00ff000000ff000000ff00ffff0f0fffff0000ffff0f0fffff000055550000555500005555000055550000eecceecceecceeccccccccccccccccccf0f0a0a0f0f00000f0f0a0a0f0f00000ffffffffffffffff00ff00ff00000000aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0
  | 2, 10 => 0xf0f00000f0f00000f0f00000f0f00000000000000000ffccffccffccffccff00ff00ff00ff00ff00cc00ff00cc00ffffffff00000000ffffff0000000000fafafafafafafafafafafafafafafafaffff0000fafa0000ffff0000fafa000000000000ffffffff0000000000000000aaaaaaaaaaaaaaaaa0a00000a0a00000
  | 2, 11 => 0xffcc0000ffcc0000ffcc0000ffcc000000ff00ff00ff00ff55ff55ff55ff55ffaaaaaaaaaa00aa00aaaaaaaa00000000f0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0c0c0c0c0c0c0c0c0cccccccccccccccc000f000fffffffff000f000ffffffffffffff0f0fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0
  | 2, 12 => 0xcfcfcfcfcfcfcfcfccccccccccccccccd5d5d5d5d5d5d5d5d5d5d5d5d5d5d5d555554444555544445555444455554444f0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0ffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa000000000000000005050505050505050505050505050505
  | 2, 13 => 0xf0f00000f0f00000f0f0f0f0f0f0f0f0ffff0000ffff0000fff00000fff00000ffffffffffffffffaaaaaaaa00000000ffffffffffffffffcc00cc00cc00cc00f0f000f0f0f000f0f0f000f0f0f000f0333330303333303033333030333330300000ffff0000ffff0000000000000000f0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0
  | 2, 14 => 0x33333333333333333030303030303030fffffffffffff0f0fffffffffffff0f011111111111111111111111111111111ffffffffffffffff0f0f0f0f0f0f0f0f000000ff000000ffffffffffffffffff0f0f0f0f0f0f0f0f0f0f00000f0f0000aaaaaaaaaaaaaaaaffffffffffffffff0000000000000000aaaaaaaaaaaaaaaa
  | 2, 15 => 0xff00ff00aa00aa00aa00aa00aa00aa0000005555000055550000555500005555f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0ffffffffffffffffaa00aa00aa00aa001f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1fffffff00ffff0000ffff0000ffff0000000000000000000000ff00ff00ff00fffffffffffafafafa0000000000000000
  | 3, 0 => 0xc0c0ccccc0c0ccccc0c0ccccc0c0ccccff00ff00ff00ff00fff0fff0fff0fff0ffffffffaaaa0000ffffffffaaaa0000fffff0f0fffff0f0ffff0000ffff0000eeee0000cccc0000eeee0000cccc0000ffffffff0000ffffffffffff0000ffff55555555550055005555555555005500ff00ff00ff00ff008800880088008800
  | 3, 1 => 0xf0f0f0f0f0f00000f0f0f0f0f0f0000f0f0c000f0f0c000f0f0c000f0f0c000fcfcfcfcccccccccfcfcfcfccccccccc0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0cfaf0faf0faf0faf0f0f0f0f0f0f0f0f00303030303030303030303030303030300ff00ff55ff55ff00ff00ff55ff55ffccccccccccccccccccccffffccccffff
  | 3, 2 => 0xff00ff00ff00ff0fff0fff0fff0fffc0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0ffccffccccccccccccccccccccccccccffffffffffffffff0033003300330033cccceeeecccceeeecccceeeecccceeeef1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f100000000ffffffff00000000ffff0000ff00ff00ff00ffffff00ff00ff00ffff
  | 3, 3 => 0xcccccfcfcccccfcfcccccfcfcccccfcff0f08080f0f08080f0f08080f0f08080ffffccccffffccccffffccccffffccccffff0000ffff0000cccc0000cccc0000aaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0affff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000ffffffffffffffffcccc0000cccc0000
  | 3, 4 => 0xffff1111ffff1111ffff1111ffff1111151515151515151515151515151515150000ffff000000000000ffff0000000000000000000000005555555555555555ffff0000ffff0000ffff0000aaaa0000ffff0000fff00000ffff0000fff00000ffaaffaaffaaffaaaaaaaaaaaaaaaaaafafaf0f0fafaf0f0fafaf0f0fafaf0f0
  | 3, 5 => 0xffffffffffffffff000f000f000f000f00003333000033330000333300003333f0f0c0c0c0c0c0c0f0f0c0c0c0c0c0c0ffffffffffffffff0000ffff0000ffffffffc0c0ffffc0c0ffffc0c0ffffc0c0ccccffffccccffffccccccccccccccccfffffff000000000fffffff000000000ffff0000ffff0000fcfc0000fcfc0000
  | 3, 6 => 0xff00ff00ff00ff00f000f00000000000ff00ff00ff00ff00ff55ff55ff55ff55c0c0c0c0c0c00000c0c0c0c0c0c000000000000000000000ffff0000ffff0000f0f0fafaf0f0fafaf0f0fafaf0f0fafafffffffffffffffff0f0f0f0000000000000fafa0000fafa0000fafa0000fafaffff0000ffff0000ffff0000f0f00000
  | 3, 7 => 0x33333300333333003333330033333300ff00ff00ff00ff00ffffff00ffffff00aaaaaaaaaaaaaaaaeeeeeeeeeeeeeeeeffee0000ffee0000ffee0000ffee0000ccccffffccccccccccccffffccccccccfff0fff0fff0fff0f0f0f0f0f0f0f0f0ffccffccffccffcccccccccccccccccccc00cc00cc00cc000000000000000000
  | 3, 8 => 0xcfcfcccccfcfcccccfcfcccccfcfccccaaa0aa00aaa0aa00aaa0aa00aaa0aa00eeeecccceeeecccceeeecccceeeeccccffff0000ffff0000ffff0000cccc0000ccccfcfcccccfcfcccccfcfcccccfcfcaaaaafafaaaaafafaaaaafafaaaaafaffffc0000fffc0000fffc0000fffc000000ff00ffffffffff00ff00ffffffffff
  | 3, 9 => 0xf0f0f0f0f0f00000f0f00000f0f00000ff00ff00ff00ff00ee00ee00ee00ee0000000000000000003333333333333333ffeeffee00000000ffeeffee00000000fcfcfcfcfcfcfcfc0000000000000000ff00ff00ff00ff00c000c000c000c000ffffffff000f000fffffffff000f000ff0f0a0a0f0f0a0a0f0f00000f0f00000
  | 3, 10 => 0xffaaffaaaaaaaaaaaaaaaaaaaaaaaaaaff00ff00ff00ff00ffaaffaaffaaffaafffff000fffff000fffff000fffff000f0f0f000f0f00000f0f0f000f0f00000ffffffffeeeeeeee0000000000000000cdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcd0fff0fff0fff0fff0fff0fff0fff0fffc0c0c0c0c0c0c0c00000000000000000
  | 3, 11 => 0xf000f000f000f0000000000000000000ff000000ff0000000000000000000000ffff0000ffff0000ffffffffffffffffffffff00ffffff00ffff0000ffff0000ffaaffaa00000000ffaaffaa00000000afafafafaaaaaaaaafafafafaaaaaaaaf0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0fffffffffffffffff000f000f000f000
  | 3, 12 => 0xaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00cccc0000cccccccccccc0000ccccccccf0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3ffffffffcccccccc0000000000000000ffff0000eeee0000ffff0000eeee0000f0f0f0f0f0f0f0f0f0f0f000f0f0f000
  | 3, 13 => 0xccccccffccccccffccccccffccccccfffffafffa00000000fffafffa00000000ffaa0000ffaa0000ffaa0000ffaa0000ff00ff00ff00ff00ff00aa00ff00aa00000000000000000000000000ffffffffff00ff00ff00ff000f000f000f000f0000000000fff0fff000000000fff0fff0fcfcfcfc00000000fcfcfcfc00000000
  | 3, 14 => 0x1133113311331133113311331133113300ff00ff00ff00ff00ff00ffffffffff0f0f0fff0f0f0fff0f0f0fff0f0f0fff00000f0f00000f0f00000f0f00000f0fffccff00ffccff00ffccff00ffccff00aaaaaaffaaaaaaffaaaaaaffaaaaaaff0f0f0f000f0f0f000f0f0f000f0f0f00aaaaaaaaaaaaaaaaaaaaffffaaaaffff
  | 3, 15 => 0x333322223333222233332222333322220000fff00000fff00000fff00000fff01111111155555555111111115555555533333333333333333333000033330000ffffff00ffff0000ffffff00ffff0000ffff0000f0f00000ffff0000f0f00000ffffffff00000000ffffaaaa0000000055555555555500005555555555550000
  | 4, 0 => 0xcccccccccccccccccc00cc00cc00cc00ffffffffffffffff000000ff000000ffffffffff000000ffffffffff000000ffff00ff00ff00ff00ff33ff33ff33ff33f0f0f0f0f000f000f0f0f0f0f000f000fffafffafffafffa0000000000000000ff00ff00ff00ff00ffffffffff00ff00ff00ff00ff00ff00fc00fc00fc00fc00
  | 4, 1 => 0xff00ff00ff55ff55ff00ff00ff55ff55ffffffccffffffcc0000000000000000afafafafafafafafafafafafafafafafccffccffccffccffccffccffccffccff00cc00cc00cc00cc00cc00cc00cc00cc000000000000ffff000000000000fffffff0f0f0fff0f0f0fff0f0f0fff0f0f011111111333333331111111133333333
  | 4, 2 => 0xf0f0f0fff0f0f0fff0f0f0fff0f0f0ffccc0ccc0ccc0ccc0c0c0c0c0c0c0c0c00f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0ccececececececececececececececece00000000ffffffff0f0f0f0fffffffffffffffffffffaaaa0000000000000000ff00ff00ff00ff00ff00000000000000f0f0f0f0fffffffff0f0f0f0ffffffff
  | 4, 3 => 0xff00ff00aa00aa00ff00ff00aa00aaf0f00000f0f0f0f0f0f00000f0f0f0f0ff00ff00ff00ff00a000a000a000a000ffff0000ffff0000ffff0f0fffff0f0fff00ff00ee00ee00ff00ff00ee00ee00aaafaaafaaafaaafaaafaaafaaafaaafcfcccfcccfcccfcccfcccfcccfcccfccff00ff00ff00ff00cc00cc0000000000
  | 4, 4 => 0xffff0000ffff0000ffff0000ffffffffff00ff00aa00aa000000000000000000000000000f0f0f0f000000000f0f0f0fc0c0c0c0c0c0c0c0c0c00000c0c00000f0f0c0c0f0f0c0c0f0f00000f0f00000f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0f0f0f0f0f0f000f000f000f000
  | 4, 5 => 0xf0f0f0fffffffff0f0f0f0fffffffffff00f000ff00f000ff00f000ff00f000fafaaaaafafaaaaafafaaaaafafaaaaaff00ff00ff00ff00aa00aa00000000000000000000000000ccccccccccccccccffff0000ffff0000eeee0000eeee0000ffffffffffffffffcccccccc00000000f0f0f0f0f0f0fffff0f0f0f0f0f0ffff
  | 4, 6 => 0xf0f0f0f0f0f0f0f0f0fffff0f0fffffffffffffaa00aa00ffffffffaa00aa00aaaaaaaaffffffffaaaaaaaaffffffff00000000aaaaaaaa00000000aaaaaaaafffffffffff0fff00000000000000000ffeeffeeffeeffee0000000000000000cccccccccccccccceeeeeeeeeeeeeeeefffa0000fffa0000fffa0000fffa0000
  | 4, 7 => 0xff00ff00ff00ff00ff00ff00cc00cc00f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0ffffffffff00ff00ffffffff00000000ff00ff00000000000000000000000000ff00ff00ff00ff0000000000ff00ff000000aaaa0000aaaa0000aaaa0000aaaaececececececececececececececececaaaaffffaaaaffffaaaaaaaaaaaaaaaa
  | 4, 8 => 0xffffffff00000000fffff0f000000000ee00ee00ee00ee00ee00ee00ee00ee0032323232323232323232323232323232fffff0f0ffff0000fffff0f0ffff000000000000ffffffff00000000f0f0f0f0ffaaff00ffaaff00ffaaff00ffaaff00000f000f000f000fffffffffffffffff00330033003300330033003300330033
  | 4, 9 => 0xffff000fffff000fffff000fffff000faa00aa00aa00aa000000000000000000fffcfffc00000000fffcfffc00000000cccccccccfcfcfcfcccccccccfcfcfcf0000eeee0000eeee0000eeee0000eeeef0f0a000f0f0a000f0f0a000f0f0a000aaaafafaaaaafafaaaaafafaaaaafafaff00ff00aa00aa00ff00ff0000000000
  | 4, 10 => 0xfff0fff0fff0fff0ffffffffcccc0000ffffffffcccc0000000000ff000000ff000000ff000000ffffffffffffffffff00000000ffffffff0000ffff0000ffff0000f0f00000f0f0aaaaffffaaaaaaaaaaaaffffaaaaaaaafaf00000faf00000faf00000faf00000f0f0fffff0f0f0f0f0f0fffff0f0f0f0
  | 4, 11 => 0xe0c0e0c0e0c0e0c0e0c0e0c0e0c0e0c0ffffffff00000000ffffffffffffffff00000000555555550000000055555555ffffffff00000000eeeeeeee00000000aaaaeeeeaaaaeeeeaaaaeeeeaaaaeeee00000000ffffff0000000000ffffff0055555555555555555050505050505050ccccddddccccddddccccddddccccdddd
  | 4, 12 => 0xff00ff00ff00ff00ff00ffffff00ffffff00ff00ff00ff00ff00f000ff00f000ff00ff00ffffffff0000000000000000fffffff0fffffff00000000000000000cccccccccccccccccfcfcfcfcfcfcfcfffffffffccccccccffffffff00000000ffffffffffffffff00ff00ff00ff00fffff0fff0f0f0f0f0fff0fff0f0f0f0f0
  | 4, 13 => 0xff00ff00ff00ff00ff00ff00ffffffffeaeaeaeac0c0c0c0eaeaeaeac0c0c0c0ffffccccffffcccc0000000000000000ffffffff00000000fafafafa00000000fefe0000fefe0000fefe0000fefe0000ffffffffffffffffaaaa0000aaaa0000ffffffff00000000ffffcccc000000000000000000000000ff00ff00ff00ff00
  | 4, 14 => 0xeeccaa00eeccaa00eeccaa00eeccaa00aaaaaa00aaaaaa00aaaa0000aaaa00000e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0effffffaa00000000ffffffaa00000000c0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cc000f000f000f000f000f000f000f000ff0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0fffffffff0f0f0f0f0f0f0f0f0f0f0f0
  | 4, 15 => 0xaaaa0000aaaaaaaaaaaa0000aaaaaaaaccccccccffffffffccccccccffffffff00000000cccccccc00000000ccccccccffffffff00000000fff0fff000000000aaaaaaaaaaaaffffaaaaaaaaaaaaffffffffffff00000000fcfcfcfc00000000000000ffffffffff000000fffffffffffff0fff0fff0fff0ff00ff00ff00ff00
  | 5, 0 => 0xf0f0f0f0f0f0f0f0f0f0f0f0ffffffffff00ff00ff00ff00ff0fff0fff0fff0f55555555555555555555555500000000ffffaaaaffffaaaa0000000000000000ffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f0f000000000f0f0f0f00000000ffffaaaaffff0000ffffaaaaffff0000ffff0000aaaa0000ffff0000aaaa0000
  | 5, 1 => 0xccccccccccccffffccccccccccccffffffff0000ffcc0000ffff0000ffcc0000ffffffff00000000ffffffff0f0f0f0ff0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0ff00ff00ff00aa00ff00ff00ff00aa00ff0fff0fff0fff0fff0fff0fff0fff0f0f000f000f000f000f000f000f000f00ffffffffffccffcc0000000000000000
  | 5, 2 => 0xcccccc00cccccc00cccc0000cccc000000ff00ff00ff00ff00cc00cc00cc00ccffffffffffffffffff00ff0000000000cccc0000cccc0000ccccccccccccccccfffcfffcfffcfffc0000000000000000ffffffffffffff000000000000000000ffffffffffffffffffffffffff00ff0000ff00ff00ff00ff00ff000000ff0000
  | 5, 3 => 0x333333333333333333333333000000000000000000000000ffffff00ffffff00ff00ff00ff00ff00ff00ff00ff000000eac0eac0eac0eac0eac0eac0eac0eac000ff00ff00ff000000ff00ff00ff0000ffffffffffffffffff000000ff00000000000000000000000f0f0f0f0f0f0f0fff00ff00ff00ff00ff00ff00aa00aa00
  | 5, 4 => 0xffaaffaaaaaaaaaaffaaffaaaaaaaaaa00000000333333330000000033333333ff00ff00ff00cc00ff00ff00ff00cc00ccccccccccccccccffffffffffffffff00000000f0f0f0f000000000f0f0f0f0aaaaaaaaaaaaaaaaaaaaaaaaffffffff55555050555550505555505055555050f0f0f0f0f0f0f0f0f0f0fffff0f0ffff
  | 5, 5 => 0xfffff000fffff000fffff000fffffff00ff00ff00ff00fa00fa00fa00fa000000000000ff00ff0000000000ff00ffffffff00ffffff00ff00ff00ff00ff00ffffa0a0ffffa0a0ffffa0a0ffffa0a0f0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c0f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a00f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3f
  | 5, 6 => 0xffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff00000000eeeeaaaacccc0000eeeeaaaacccc0000ffffccccffff0000ffffccccffff0000ff00ff00fa00fa00ff00ff00fa00fa000000ffff0000ffff0f0fffff0f0fffff00000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafaf
  | 5, 7 => 0xfafa0000fafa0000f0f00000f0f00000f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0ff00ff00ff00ff00ff00ff00f000f000ffffffff00ff00ffffffffff00ff00ff00ff00ff0000000000ff00ff0000000033303330333033303330333033303330ffffffffffffcccc0000000000000000ffff0000ffff0000fafa0000fafa0000
  | 5, 8 => 0xf0f0c0c0f0f00000f0f0c0c0f0f000000000000000000000ffffffffffff00000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0af0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfceeeeeeeeeeeeeeee0000000000000000cccfcccfcccfcccfcccfcccfcccfcccfffff0000ffff0000aaaa0000aaaa000000550055005500550055005500550055
  | 5, 9 => 0xaaaaaaaaaaffaaffaaaaaaaaaaffaaff0f0f0f0f0f0f0f0f000000000000000033333333303030303333333330303030ff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000ff00ff00c0c0c0c0ccccccccc0c0c0c0ccccccccaaffaaffaaffaaffaaffaaffaaffaaff00aa00aa00aa00aa00aa00aa00aa00aa
  | 5, 10 => 0xff00ff00ff00ff33ff33ff33ff33ff0000000000000000ffffffff00000000aaaabbbbaaaabbbbaaaabbbbaaaabbbbffff0000cccc0000ffff0000cccc000055555555555555555555000055550000f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a055555500555555005555550055555500f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0
  | 5, 11 => 0xfcccfcccfcccfcccfcccfcccfcccfcccffffffff00000000ff00ff0000000000ffffffffaaaaaaaa0000000000000000ffaaaaaaffaaaaaaffaaaaaaffaaaaaafafafafaaaaaaaaafafafafaaaaaaaaaffffaa00ffffaa00ffffaa00ffffaa00f0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f300ff00ff00ff00ff00f000f000f000f0
  | 5, 12 => 0xf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8ffccffccff00ff00ffccffccff00ff00ffaaffaaffaaffaa0000000000000000fafafafaf0f0f0f0fafafafaf0f0f0f0ffffffccffffffccffffffccffffffccfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ffffffffeeeeeeeeffffffffeeeeeeeefffcfffcfffcfffcfffcfffcfffcfffc
  | 5, 13 => 0xffffffffffffffffeeeeeeeeeeeeeeeeffffccccccccccccffffccccccccccccffffccccffffccccccccccccccccccccffffffffffffffffc0c0c0c0c0c0c0c033333333000000003333333300000000ffffffffcccccccccccccccccccccccc55555555555555550000000000000000faaafaaafaaafaaafaaafaaafaaafaaa
  | 5, 14 => 0xf000f00000000000f000f00000000000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0ffeeffeeffeeffeeffeeffeeffeeffeef0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c044444444444444444444444444444444ffccccccffccccccffccccccffccccccffffffaaffffffaaffffffaaffffffaaffffffffffffffffffffaaaaffffaaaa
  | 5, 15 => 0xfffffffffffffffffffffffff0f0f0f0ff00000000000000ff00000000000000fefefefefefefefefefefefefefefefeffffccccffffccccffff0000ffff0000eeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaafffffffffffffffffafafafafafafafaffffffffffccffccffffffffffccffccfffffffffff0fff0fffffffffff0fff0
  | 6, 0 => 0xfafafafa00000000fafafafa00000000fffffcfcfffffcfcfffffcfcfffffcfcffffaaaa00000000ffffaaaa00000000ff88ff88ff88ff88ff88ff88ff88ff88ffffffffffffccccffffffffffffccccffffffffffffaaaaffffffffffffaaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaaffffffffff00ff000000000000000000
  | 6, 1 => 0xffccffcc00000000ffccffcc00000000fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0ffffffffffaaffaaffffffffffaaffaaffffffff00000000cccccccc00000000fffffffffafafafafffffffffafafafaffffffffffffffffffaaffaaffaaffaa33333333333333330000000000000000ffffffffaaaaaaaaffffffff00000000
  | 6, 2 => 0xfffffafafffffafafffffafafffffafaffffffffcc00cc00ffffffffcc00cc00ffffffffffffffffffffffffaaaaaaaaffffffffff00ff00ff00ff00ff00ff00ffffffffffffffffffffccccffffccccff00aa00ff00aa00ff00aa00ff00aa00ffffcccc00000000ffffcccc00000000fffffffffffffffffcfcfcfcfcfcfcfc
  | 6, 3 => 0xffffffffffffffffffccffccffccffcc50505050505050505050505050505050ffffffffffffff00ffffffffffffff005500550055005500550055005500550022222222222222222222222222222222fffffffff000f000fffffffff000f000fffff0f000000000fffff0f000000000eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa
  | 6, 4 => 0xfafafafafafafafaaaaaaaaaaaaaaaaa33003300330033003300330033003300fffffff0fffffff0fffffff0fffffff0fa00fa00fa00fa00fa00fa00fa00fa00ffaaffaaffaaffaaff00ff00ff00ff00fcfcfcfcfcfcfcfcccccccccccccccccffffaaaaffffaaaaffff0000ffff0000ff00ff00cc00cc00ff00ff00cc00cc00
  | 6, 5 => 0xf0f0f0f0000000000000000000000000fffffffffffffffffffff0f0fffff0f055555555000000005555555500000000ffaaffaaff00ff00ffaaffaaff00ff00ffff8888ffff8888ffff8888ffff8888ff00ff00f000f000ff00ff00f000f000ffffffffffffffff8888888888888888ffff0000000000000000000000000000
  | 6, 6 => 0xfcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0faf0faf0faf0faf0faf0faf0faf0faf0ffffffffaaaaaaaaaaaaaaaaaaaaaaaafffffffffffffffffff0fff0fff0fff0ffffffffffffffffffffffffffff0000ffffeeeeffffeeeeffffeeeeffffeeeefafafafafafafafaf0f0f0f0f0f0f0f0ffffcc00ffffcc00ffffcc00ffffcc00
  | 6, 7 => 0xfffafffafffafffafffafffafffafffaffffffffa0a0a0a0ffffffffa0a0a0a0fffff0f0f0f0f0f0fffff0f0f0f0f0f0fc00fc00fc00fc00fc00fc00fc00fc00ffffffffffffffffa0a0a0a0a0a0a0a0ffccffccccccccccffccffccccccccccffffffff00000000aaaaaaaa00000000fffffffffcfcfcfcfffffffffcfcfcfc
  | 6, 8 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffffffffffffffffffffffccccccccff00cc00ff00cc00ff00cc00ff00cc00ffffffffffffffffffffff00ffffff00eeeeeeeeeeeeeeeeccccccccccccccccffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc02004004
  | 5, 0, 0 => 0x600705c0101140301c0600416500c060340b0454030300902c11500c150080101140301c0600414500c0f04c100114030081202000500c06034080454030300902011500c070041001140303c0203800501c060340b0294070300902c0a500c020240800140301c06014045
  | 5, 0, 1 => 0x301c1c00404500c0206c0804540306819020115
  | 6, 0, 0 => 0x2400c07018080b980000c0f0401e0101160000303c2d0241e04580001c06064080740460000303c2c0ac0404580007c060241e028116000030a8020241e04580007c29018090780a60002808c060241e09980009c03018190201160000300809078260958000900308c020241e60000301c060040901180008821008090780460002007c070180907980003c0606c1e074116
  | 6, 0, 1 => 0x7018090783e0c980007c070181e0f40a60002801c060241e09980001c3c0b01e0740460000303c070183b0518000e8060241e0c81160000301c020243901180000c07008190e004600003018370640801180000c07004360240460000301c120203501180007c070181b0780a6000030d0330241e0c980000c0f018310781160000303c060c01e01180000c07008090202f6
  | 6, 0, 2 => 0xf068090780a04580003c29068090780a600003054020480801180000c070184711804600003114020240801180000c020241e01025600007008091101d01180000c07018120e00460003a01c060783d0c98000900301c020b00860000303c100784101180000c070082c0782660000f10c370241e10980007c060241e1040a600007024081001d01180000c070042c0fc046
  | 6, 0, 3 => 0x2801c060241e14980003c510b01e01011600003018090785004580003c4f018090780460000301c020240809980000c0f0241e13811600003084020241e13580303c4c0b01e0101170000f04c0612c0901180000c07008090201660000308c020b01e01180000c1f018090781160000303c090784a0118000e8060241e1043260000301c021240801180000c0701848020046
  | 6, 0, 4 => 0x301c060340b01180000c07008091600460000303c1a0241e04580007c070180915c0a600003008090e0040458000a00701856078266000030d0020241e0c980001c02064080740460000301c021540801180000c23008090200460000301c020040901180000c45018190200460000301c021500801180000c5300809020116000030082c0783204580000c070300902c046
  | 6, 0, 5 => 0x7018120201d0118000a023018560780460002801c020241e09980000c070042c0d40460000303c061781e04580000c02024080c81160000301c020240801180000c07008091740460000301c060640809980000c1902035010116000030184716c0404580000c0711c5c16c0460000301c0611c5a01180000c07164190200460002400c0f01c1007980000c0701819020166
  | 6, 0, 6 => 0x301c061900801180000c1f0080907811600003064080d44101180000c0611c5b1040460000318c2c0780404580000c0f0180918804600003018190e0040458000a023008090780460000f01c2c1841d01180000c0f018600781160000301c020483801180000c230181902004600003008090e04101180000c53018190201160000303c070245f01180000c07008380f4046
  | 6, 0, 7 => 0x710c6c0241e10980000c6b0086a0200460000301c330640801180000c070082c1a40460000301c060241e1a180000c070080919c0460002801c060641e09980000c06064080c81160000301c060640801180000c07018470781660000301c06198080118000900301c020246560000304c0611c0901180000c0f0181b0781160000f01c1a0245702980000c0701819160046
  | 6, 0, 8 => 0x301c020647701180000c07008091d8046000071d4090fc1d011800008090201d01011600003018190e04101180000c07008091d00460000301c360640801180000c070f02c07804600003084730241e13580001c72024080740460000300809020111c580000c07008091c00460001f01c060b01e02980003c070241e1bc04600003008090206e01180000c070086d024046
  | 6, 0, 9 => 0x8000c070080907980007c07018090200a60000301c090204001180000c1f018190781160007f00c1f018090798001f80705c190200460000301c02158080118001f421018550780460000303c070d81e05980000c021f0090200460007b01c021e8080118000a023018190780460003a01c060b01e0c980000c07018081e40460000303c130d80901180000c071e0191dc046
  | 6, 0, 10 => 0x3a01c06024080c98000900301c0611c5b60000321c020241e0118000a0070180921826600003018190206e01180021407018090783260000301c022100801180001c02024830740460000301c060646701180000c0f04c2c0fc0460000303c820241e04580001c020203d0740460002400c07008090e180003c070181b15c0a60000301c080b83501180000c0700881020046
  | 6, 0, 11 => 0x301c060e02e01180000c07228090207160000301c1c0640801180001c060042c07404600006064080740404580000c0f224060241e60000f01c880241e01180000c6c0241e0444260000301801024040458001ec0301c060040460000301c011700901180001c02048080740460000303c070183b05980000809020410740460000301854020040458000900301c19020356
  | 6, 0, 12 => 0x301c020640801180000c06150081040460000301c02020910118000900301c0606438600028018090782604580000c0f0081b0781160000301c022402c01180000c07170090200460000307c060248604580000c0f01c1c23c0460000303c1a0641e04580000c07018472380460007f00c0f068090798002348c008090200460000307c1a0241e04580000c070088b020046
  | 6, 0, 13 => 0x2401c02024080758000a0060241e1042660000301c1c11c1e0118002348c0181902004600007008090781d09980000c07008960200460000301c09110400118000a0070181e0f42660009503c070180907980000c0f250090780460000301c020b03801180000c070080824c04600006064081041d01180000c070080907892600003018010244101180000c071e019020046
  | 6, 0, 14 => 0x301c060640826980000c071c8540200460000307c060783d04580000c0f01c062640460001f01c090783502980000c0f01c2c1840460000303c1a1781e0458000600f01c170ec0460000303c1a0248604580000c071c8980200460007f00c0f0181b07980008807008090200460000301c020240b01180003c070180925c0460000710c020240801180000c1f0181b078116
  | 6, 0, 15 => 0x2401c060640807580000c07018a10200460002400c070180102580000c070080920c2660000301c10078a001180000c0f04c0627c0460000301c020249e0118000900301c0615008600003008090789d0118000e8070241e0d432600007018080b81d01180000c06064770101160007d084020241e011800270280180907811600023008090781d01180000c0f26c09078116
  | 6, 1, 0 => 0x308c020248301180000c0f0181b2181160000301c1a0640801180001c060241e2900460000303c070703b01180000c070081911004600003008090200404580000c0728c12020046000030a4020240801180000c021f0090783260000303c1a06c1e04580000c070181902c0460000301c190204001180001c0610c19020046000020241e074320458002880700809020046
  | 6, 1, 1 => 0x301c022a80801180000c07008080f40460000300809020a901180000c071cc190200460000301c020240813580000c07008092a00460000301c02020a70118000a007298090782660000303c1a0783d04580000c07018a50200460007d084060641e0118000600301c060040460000301c020041201180000c0606477104046000070082c0201d01180000c070081b020046
  | 6, 1, 2 => 0x3018190200404580000c0717019020046000030a406064080118000a023298090780460000307c060245704580000c0202408010ae60000301c020480801180000c02024081040460000301c06284670118000a0060241e098256000a201c060640801180000c072b4190200460001f01c060240b02980000c07018092b00460000301c020248301180000c07018ab078046
  | 6, 1, 3 => 0x7d084730241e01180001c062dc090780a60000301c4716c350118002d803008090200460000301c022d40801180000c0f008090780060000301819020a901180000c07018190204d60000f10c090781110980000c07004360b0046000032d0b30240801180000c072c819020426000030cc090783204580000c06064b10200460003a01c062c01e0c980000c0f01caf078046
  | 6, 1, 4 => 0x303c072f81e01180000c0202444010116000bd01ca30240801180000c0606408010ae6000032f0020241e01180000c06064081040460003a0d0060241e0c980000c0f018bb07811600003114020241e01180000cba2e4190200460000302408100040458000900301c060647760000f01c100781d01180000c23008090782660002801c060b01e09980000c0202408044b86
  | 6, 1, 5 => 0x301c022940801180000c070085620c0460000301c190e0350118000900301c020240860000301c020241e09980000c070203d1000460000301c02024c401180000cc30241e0c81160000301c010243f011800214060241e0c81160000301cc20241e011800304070180907804600003008091c04101180000c0f0680915c1160000301cc00203501180000c0f01c06024bf6
  | 6, 1, 6 => 0x300809110410118001f421018090784d60000301c063180801180007c07030090780a6000b600c060640801180000c070480810004600003024081004101180032003008090781160000301c0631c0801180000c07008440f40460000301c063185801180000c07024831000460000307c060b01e0458000a007018090202660009c01c020241e029800288c52e409078046
  | 6, 1, 7 => 0x301c06064cd01180000c07008010b00460001f01c060341e02980000c073301902004600007008cb0240801180000c0f0181b15c1160000301c750643f01180000c02064080101160007f00c020240801180000c1f018090201160000301c02020ca01180009c07008090200a60000301c720640801180000c23008090780460000303c06078c904580000c0700812110046
  | 6, 1, 8 => 0x301c020b00801180000c06048080101160000301c021680801180000c21008090782f600003008093480801180000c070185b3440460000303c1a0b01e04580000c07008090785260000301cd00640801180000c07298190200460000301c170480801180000c070243f33c0460000300809078320458000900301c060640860000301c020240833980000c072d408100046
  | 6, 1, 9 => 0x7f00c06064080118003580301c0611c0460002400c070240810180000c07004090d40460000301c090784009980000c07008480780460000301c023541e01180000c07008560782660000301c02024d401180009c07018190200a60000301c540203501180000c020640810404600007008090e01d01180000c0611c1e044b860000300809078d304580000c070081920c046
  | 6, 1, 10 => 0x3370090780404580000c230241e10004600003018120204101180000c23008560780460000301c0611cdb01180000c07008da02004600007018cb0241e0c980000c0f01cd90780460003a01c020240801180000c0701819020ce60000301c02024d80118000900301c020244460000301cd70b00801180000c0f0680902011600007064080d41d01180001c0611c5b074046
  | 6, 1, 11 => 0x30241e1003204580000c750243f0101160000303c063841e04580001c0606438074046000031c8090200404580000c070081e380046000c80e8070180907980000c0f01cdf0241e60000304c02024080118000a0070241e0d426600003008090201110980000c0f01c06078de600003018193480801180000c07008c7020046000dd230020241e01180000c0f0d81e044b86
  | 6, 1, 12 => 0x301c020641e09980000c071c8080f40460003a01c06064080118002002801c060241e60000307c090783504580000c07018193600460000303c0606c0804580000c07120080d40460000303ce40241e04580000c0f01c2c0ac0460001f01c060241e02980000c070080838c0460000303c070d8db01180000c0f01809078e260000301c020246901180000c07008080b8046
  | 6, 1, 13 => 0x301c0239c0801180000c070082c1100460003a01c330241e0c980000c02024830101160000304c060640801180000c0606408044426000031c8090204101180000c0f01c063980460003a01c060241e0c980001c060241e1400a60000301c750fc3d01180001c060241e39426600003008080f40404580000c070b0081000460000305402024080118000900301c02064086
  | 6, 1, 14 => 0x3018010b00404580000c070045c0b0046000031ac07018010118000900301c060480860000f288b90241e33980000c073a8120200460000308c020641e01180003c07018e907804600003314b90241e33980000c0f030090781160000301c02024e80118001f4070080902004600003008120200404580000c750243f1040460000301c170042c01180000c071201e100046
  | 6, 1, 15 => 0x301c020248609980001c0232c090783260000301c020488301180000c020248310404600007018540201d01180000c0f0180d0781160000300819078320458001fc030080907832600003008080f44101180000c07008091940460000f05c09078ec04580000c07008da1100460000303c070ec1001180000c060241e3ac0460000301c0220c3d01180000c07064770d4046
  | 6, 2, 0 => 0x2400c071c80902180000c07008093c40460000308c020248601180000c07008900240460000307c060240b04580000c060042c104046000031b0370241e1098001f407018190200460000306809078a004580003c071442c0780460000303c070241e3c180000c0f01c1e3bc046000ee230020241e01180000c0204808104046000033b4070180101180001c0600409074046
  | 6, 2, 1 => 0x301c190203501180003c510241e044426000f400c0f01c100118000e80700809078326000ee230060641e01180000c02024860c81160000303c1b0783504580000c07008f30200460000301c640203501180000c07008090e00460000301c02024f201180000c0f008120780060002400c071d4090fd80009003008090201160001f01c020241e02980000c020241e098116
  | 6, 2, 2 => 0x301c0c0240801180000c020241e1042660000301c470d85b0118000a0070180920c2660000301c063000801180000c060202e0101160002400c070080920d80000cf800809078046000030181b078a00458000900301c020203d60001f018090781d04580000c070081e0f426600003018b70241e04580000c073dc090200460000f01c060241e3d980000c073d412020046
  | 6, 2, 3 => 0x2400c07018010b180003c0710c093f84260000303c150080e01180003c060241e3f40460000301c022c00801180009003018190201160000301c750d80901180000c230081e0f4046000033f0060241e01180007c07018190780a60000301c023ec0801180000c070241e3e80460002400c070081202180009003008090204160000301c020481e09980000c07018083e4046
  | 6, 2, 4 => 0xb6090030080902180000c020783d0c81160000307c0c0241e04580000c060202e1040460000301c750b03f01180000c020b0080101160000301c751683f0118000e807018190783260000301c060340801180001c06064770740460000308c020481e01180000c071c82c0200460009c00c020241e04580000c07008094000460000301c630b01e0118000e807018093fc326
  | 6, 2, 5 => 0x307c060341e04580000d0601c060241e60000318c09078111098004140f05c090781160001f01c1a0241e02980001c020240807404600003008120783204580000c07024381000460002700c020240804580009003018190204160000301c024100901180000c0700903020b86000030d0020240801180000d02018090781160000f068090781d04580000c0f01901078116
  | 6, 2, 6 => 0x301c060250b01180000c07024084280460000301c024241e0118002d82400c060640860000301c020250801180000c070640841c0460000301c06260080118000e807018092183260000301c0211c5b01180000c071d4c70fc046000030082c0204101180000c071640902004600003008370240801180000c070182c2b00460000301c020b08301180007c07018092180a6
  | 6, 2, 7 => 0xc3401819020046
  | 7, 0, 0 => 0x301ccc024082800470000303c0602486044b87000f400c07008090200470000301c0623c092800470000301c060241e2801670000303c072c81e0f44270000303c071e02c0780470000301c0640c190200470002707c07018090780a70000f018090201d0101170000000c07018010240460000301c02024081040470000303c070082c0780470000301c062e4190200470000303c070ec090fc0470007d03c0701809078047
  | 7, 0, 1 => 0x303c071501e0d40470000303c530241e0d41170000303c07070090200470000301c060241e2802670000f0182c07841074047000030241e0d4a00101170000303c020641e1040470000001c06064080740460000301c0202408010b870007b03c070187a0200470002400c071d4060241e70000301c06024190e00470000f018370241e0740470000303c0606c1e1040470000303c07018191dc04700003434060241e430047
  | 7, 0, 2 => 0x7f00c0f018190780470000303c071c8092180470000303cb20241e1044270002400c0f01c090784070000303c230241e0d40470000303c07018560200470000303c07330094440470002403c07018430241e7000f403c07018194400470000301c06064080101170000301c0643c190200470002400c0701809020a070000303c06078a90f40470002703c07018190780a70000303c070181e0f44d70000303c074381e0d4047
  | 7, 0, 3 => 0x303c0735c2c0780470011603c07018090780470000303c060241e1044d70000301c020241e41c0470008000c0f01c060241e70000f01c0602515074047000031ac07008090200470000303cba2e41e0f40470000303c0727c100780470000f01c19078350740470002400c0f01c060251170000303c071541e0d40470000303c07018090791470000303c070241e44c047000070188b078a00740470000303c064481e044b87
  | 7, 0, 4 => 0xf01c060203d0740470000303c0701819078ce70007e03c0705ce70780470000301c470241e0d40470002400c0f01c060243870000301c0646c1e2800470002400c0f01c1a0241e70000301d1a018190200470011903c8c018090780470000303c02024860101170000303c070680915c04700003460070082c0780470000301c6c0241e0d40470000303c060783d1040470011700c070081e0f40470000303c0701881020047
  | 7, 0, 5 => 0x308c060241e2800470000303c07008da0780470000303d1f01809078117000000a007018090782660008d03c8c0182c0780470000303c070181e4780470000303c07474090780470000f01c064485b0740470000347007018093fc3270000f0e807008090780470000301c061501e2800470000303c07330092180470000314c060241e2801170008d00c07018190200470000303c060783d010ae7000d600c0f01c06448047
  | 7, 0, 6 => 0x303c060481e1040470000301c061541e2800470011700c07008120780470000303c07019210780470000f4808c018090780470000301c0618c090780470011700c020241e1040470000301c17008090200470000303c0701884020047001170a0070180920c0470002400c0f01c060248670000f01c06024830740470000303c071e0090200470000301c061b0093f80470000301c1e0f4352800470000303c0700809020047
  | 7, 0, 7 => 0x1271f421018090780470000303c07298092180470000307c070182c0780470000349807008090780470000303c06064d20780470000303c07009250780470000303c09078350c81170000303c070241e0d40470000347007018190783270000303d240181948c0470000f01809020410740470000303c07018094880470000303c070182c3fc0470000701819078a00740470000303c87018090780470000301c020641e020047
  | 7, 0, 8 => 0x303c07008860f40470000303c070083b0b00470000301c06064081040470000303c070241e4b40470000301d2c0241e2800470002400c0f01c730241e7000c800c0700809078047000030241e0d4412800470000303c1300809078047000034ac07024080d40470012a00c0f01cb20241e70000301c020241e0283270000303c074a4090780470000303c020241e0444270000301c061c8090200470002400c0f4a0060241e7
  | 7, 0, 9 => 0x2403ca201c060241e70000303c070188b0200470000303c074c4090780470000301809078a00c81170000301c060241e2800470000303c074c0090780470000303c07018090792f70002400cc501c060241e70000346007008090200470002703c07068090780a70000346007008da0780470000303c070b01e4b80470000303c720241e0101170000301c75018090fc047000f400c0701819020047000030180202408010117
  | 7, 0, 10 => 0xf0e807018093fc0470000301c330241e2800470000303c070081e0b80470000303c060241e4d00470000303ccc0241e0101170002703c07018092180a70000000c1f018090781160000303c070b01e4cc0470000303c07008122180470013200c0f01c060241e70008d03c8c018090200470000303c02024861040470000303c070b0080d40470000303c0701809078147000b600c0f0181e0f40470000301cf50b01e280047
  | 7, 0, 11 => 0x303c070241e4e40470000303c07018900b00470000301c06025382800470007f00c0f018092180470002400c0f018090781170000303c0602457010117000031ac07018190200470002400c0f0a4060241e70000303c070081e38c0470000303c290180915c0470000303d370241e4d80470000303c07018863280470000f01c170b01e0100a70000301c0611c190200470000301c020241e4d40470000301c060481e020047
  | 7, 0, 12 => 0x2400c0f01c0606c1e70000303c071c81e0f40470000701809444a00740470000303c070181b15c0470000303c060241e0453c70000301c06008080f40470000301c750182c0780470000f0e80701819078047000bd03c0705c090780470000f01c09218350740470000301c0622c1e4ec0470000301c750185a0780470000307c07018090200470000303c06064860101170000303c071201e0d40470000303c060241e4e8047
  | 7, 0, 13 => 0x301c0605c190200470000349c210241e0d40470000301c06024540200470000303c15008090780470000f01c0610c2c0780470000303c0701809218ce70000303c070481e5000470000303c07018190200470002403c070182c0781d70002400c0f01c020641e70000303d3f0241e0101170000301c060b008280047000034f807018090783270013d03c07018090780470000301c360241e2800470000303ca60241e010117
  | 7, 0, 14 => 0x7f00c0f018090784270000303c070ec090d40470000303c070182c4440470000303c07025480d40470000303c07018090789270000303c0651c1e1040470007d03c07018095180470000351407018090780470000301c020241e0103270000303c020783d0101170000349c060241e5100470000303c072041e50c0470000303c070b01e1000470000301c060080920c0470000350807024080d40470000303c0750409078047
  | 7, 0, 15 => 0x303c07008e70780470002009c0f01c060241e70000303c07008095300470000701809218a00740470000303c0652c1e0101170000303c13018190780470000701809064080740470007e01c170241e2800470000303c07528090780470000303c060241e1054970000303c060641e0444270000301c06008120200470000303c720241e1040470000303c073301e0f404700003018020240810404700007084020241e074047
  | 7, 1, 0 => 0x303c07008095400470002703c29018090780a70000303c071cd4f0780470000301809078a05380470000301c230080907804700003534070241e0d40470000303c06024770101170000303c06024d22180470002400c0f01c060783d70000303c070182c0e00470002400c0f01809078a970000303c6b1a81e0d40470000303c070682c0780470000347007018092183270000303c07018570f40470000303c070180824c047
  | 7, 1, 1 => 0xf01c060241e0741670000303c070182c2180470000303c072981e0f40470000346007018190200470000303c06078ca010117000033140701809078ce7000f403c06025100101170000303ccc0241e1040470000000c07018191dc0460000354807018090780470000303c070185a2180470007d03c07008090780470000301c2c0783f2800470000303c060241e0455170002703c060241e0281170000303c020481e010117
  | 7, 1, 2 => 0x2703c070181b0780a70000301c75018090200470000303c07018960200470000303c07228090784270000301c060ec092800470000303c06024571040470000303d55018090780470000303c062e409078ce70000f2880701809078ce70000301c06025482800470002400c0f2e8b90241e70000303c073a8120780470015403c07018090780470000301c090784041c0470000f01c0623c090740470000301d5300809020047
  | 7, 1, 3 => 0x7b03c071e81e0d40470000301c75018c7078047000031ac061a81e2800470000f01c0610c090200470002400c0f01809078ae70000303d5601c060241e70002403c07018090201d7001170a007018090782670000f01c060241e0742670000303c06064861040470000301c0611c1e010b870000f0241e0d41d0101170002400c0f01c060481e70002400c0f018090784170000301c020241e010d370002445c0301c020241e7
  | 7, 1, 4 => 0x303c060241e5780470000303c060242b0101170000301c060241e3440470000303c060255d0101170000303c07570090780470002400c070241e0d4a070000303c060241e3381170002400c0f01c0656c1e70000303c071cc2c0780470000000c0f068090781160000303ca60241e1040470000f01c060241e5680470000301d59008090780470000303c070b01e5600470000303c07024081000470000301ccc0241e55c047
  | 7, 1, 5 => 0x303c07018095940470016400c0f01d630241e70000303c07068090200470000303c07008095896170002703c070181e0f40a700003314070182c0780470000303c07008091100470000303c070ccb00780470000303c020783d1040470000303c0705c2c078047000031ac07018470780470000303c070243f5800470000357c07008090780470000301c020241e0c81170000303c07018770f40470000303c071581e0d4047
  | 7, 1, 6 => 0x303c07018da2180470000303c06024771040470000303c07019670780470007f00c0f0181e0f404700003470060241e0c81170000303c072041e0d40470000f0e807018092180470000f01c061501e0740470000f14c060241e0741170000000c07008090200460000f288070182c078047000060241e2801d0101170000303c07019660b0047000f403c07019100f40470000300809078080101170000303c07025460d4047
  | 7, 1, 7 => 0x303c070181e5a80470000f01c061541e0740470000303c290182c078047000070183c0241e0740470002703c060241e1040a70000301c020241e0116970000303c020481e1040470000303c061681e0101170000303c075a0090780470000301c1c0241e2800470007d03c2101809078047001170a023018090780470000f01c1e0f4350740470002400c0f01c020248670000f08c060241e0740470007b01c061e81e280047
  | 7, 1, 8 => 0x303c070241e5c80470000303c070d81e010b870017100c0f01c060257070000303c070181e0f4ce70000303c072101e0d40470000303c070241e41c0470000303c075bc09078047000035b807018090780470000303c060241e5b41170000303c06078ca1040470000303c060256c0781170000303c0701819530047000f403c06025101040470000303d6b0241e1040470000301c061581e2800470000303c060b01e010117
  | 7, 1, 9 => 0x301c062041e2800470000303c071cc090200470000301c02024080104270007d03c07018190780470000303c060241e2740470000f0241e0d4410740470000303c09079740d41170017300c0f01c060241e70000346007008091100470000303c130180921804700007018470241e0740470000301c0602546280047000033140701809160047000b60900303c060241e70000303c0602486044427000070186c0241e074047
  | 7, 1, 10 => 0x303c6b01c360780470000303c340cc0907804700003470070181e0f43270000303d24019230f40470000303c060241e104ce7000070181e0f4a00740470017600c07008090780470000303cba2e409078ce70000301c02078080f40470000303c070180920c2670000303c07018843f80470000301d53018190200470000349007008090200470000303c070185b5d40470000303c07008093f80470000303c3401809078047
  | 7, 1, 11 => 0xf018090781d0c81170000f01c060241e0740470000f28807018090200470000301c780241e2800470000301c020241e2800470000303c07018090797870000301c06008090782670000301c020241e20c0470000303c072b409020047000030186c0dc090780470000301cea008090200470000303c070181e5dc0470002700c0f018090781170000303c063481e0f40470000303c072c82c078427000033140701809020047
  | 7, 1, 12 => 0xf0e8060241e0101170000301c020481e0200470000303c060241e5f01170000300809078081040470000303c070241e5ec0470000303c060b01e2a40470000303c170241e044427000035e807018090780470000303c07018fb5200470000303c070182c0784d70002400c0f01c720241e7001170a007018090780470000301c062101e2800470000f01cf50b01e0740470002400c07018020240870000303c060241e5e4117
  | 7, 1, 13 => 0x303c07018191100470000303c0705c3b0b00470000303c06024080101170002400c0f008090781170008d03c8c0241e0d40470000303c070188638c0470000303c063681e0101170000303c29018090200470000000c0f0181b0781160000303c075f4090780470000301c090784001032700003470060241e1043270000303c0722c1e0d4047000060241e104a00740470000f01c330241e0740470000303c07018860b8047
  | 7, 1, 14 => 0x11700c070082c0780470000000c07018190200460000303c230180920c0470000303c07390090780470000303c071901e0d40470000f01c060241e0f80470000301819078080101170000303cba2e42c0780470000303c061681e1040470000303c060dc090780470002400c0f01ccc0241e70000303c060241e5fc047000032d021018090780470000303c07018195896170000301c06024085f80470000331407018c6078047
  | 7, 1, 15 => 0x361007008090780470000303c07019830780470000f01c060b0080740470000303c07008190200470000307c070241e0d40470000f01c360241e0740470018200c07008090780470000301c060042c0780470002400c0f01c060245770000303c07018096040470000303c064941e0101170000303c070181b0200470000303c07008f30780470000303c060b01e1040470000303c060241e6000470000303c07024ff0d4047
  | 7, 2, 0 => 0xc0f0184c0241e0101180000303c070641e0d40470000303c072c8090204270002400c0f01ca60241e70000303c062183d0101170000303c060ec2c0101170000301c2c078352800470000301ccc61c1e2800470000301c0622c1e2800470000303c6b01c060ec0470002400c0f618060241e70018500c07008090780470000301c064484716c0470000308c06008090780470002400c0f01c060648670000303c060b01e010ae7
  | 7, 2, 1 => 0x303c07018193f80470000303c060241e6240470000301c75019120240470000f018510241e0101170000301c06024ff2800470000303c07018080f40470000303c06024082a40470000301c06064080104270000303c07018e72180470002400c0f01c020783d70000303c07018090204d70000303c07019880780470000303c073dc090780470000f0e8070181e0f40470000303c0705c1e38c0470008d230060241e280047
  | 7, 2, 2 => 0x303c0727c1e0d40470000301c022cc090200470000303c070082c2180470000303c070241e63c0470000303c07638090780470014201c060240807404700127084060241e0740470000303c060782e0101170000303c076342c0780470007d03c07018092180470000303c070241e6300470000f01c2c0783f0740470000303c07078930d40470000303d8b0241e0101170000349007018190200470000303c070b01e628047
  | 7, 2, 3 => 0x11700c07008090200470000f01c060ec090740470002400c0f008090784170000f01c06025480740470000303c063681e1040470000301c75008090200470000303c130181e0f40470000303c070181e3e40470000301c060641e2800470000303c07030090780470000303cba2e4090200470000303c06078e30101170000303c060783d0444270002400c0f01c060247770000303c07018c00780470000f0e8060241e104047
  | 7, 2, 4 => 0x301c0664c1e2800470000303c07648090780470000303c0602408010ae70000301819078081040470002400c0f01c06078ca70000f01c060241e644047000243d00f01c060251070000303c07018090782f70000000c070240810004600003018020241e0c81170000303c07018120200470002400c0f01c020481e70000303d90018090780470002703c070180915c0a70000303c06024081040470000303ced01c060ec047
  | 7, 2, 5 => 0x2403c070241e0d41d70000303c07019950780470000301c09020352800470000303c07008b00780470002400c0f018190781170000303c074483616c0470000303c07008fb0780470000303c064941e1040470007f0900303c060241e70000301c8a008090200470000303c0705ce70780470007d03c071cc090780470000301c750241e0d40470000303c07018090799470000f1ac061a81e074047000b600c0f0182c078047
  | 7, 2, 6 => 0x303c070481e0fc0470019a01c060241e6640470000f01c170241e010ec70000301c060ec010b00470000303c07025110d40470000301c06660190200470000303c062183d1040470000303c060ec2c1040470000303c060241e65c0470000301c0627c1e2800470000301c060240855c0470000301c066581e2800470000303c070b01e5000470000f01c430241e0d40470000301c06078932800470000000c0700809110046
  | 7, 2, 7 => 0xf01c1c0241e0740470000303c070199f0780470000301c020641e0103270000303c07024380d40470000733009078a00740470000303c07678090780470000303c072041e41c0470000303c0639c1e01011700003674071e0190780470000303c071c82c0780470000367407008190780470000303c060254c0101170000301c020259c0780470000301c060082c0200470000303c070259b0d40470000f01c0610c093f8047
  | 7, 2, 8 => 0x1170a007018560780470000301cf5008090200470002400c0f018093481e70000f01c061581e0740470000303c07018096916170000303c060782e1040470002400c0f490060252370000303c020b01e01011700007018430241e2800470000368c07018090780470002401c060241e2801d70007d03c060241e0101170000368807018090780470000303c06025a148c0470002400c07008090780870000301da000809020047
  | 7, 2, 9 => 0x369c07018090780470002400c0f01c060b01e70000303c070182c6980470000303c070182c15c0470000f01c06025460740470012a00c0f018090781170002400c0f01c061681e70000303c073a82c0780470000301c0602511280047000b600c0f01809020047000b60900303c020241e70000303c06078e31040470018201c060241e6940470000303c073302c0780470000303c07024860d40470000301c0907840280047
  | 7, 2, 10 => 0x303c060241b0781170000301c06024382800470000303c0701809079af70000301c060641e6b80470000303c23018090782670000301c1a0241e2800470000303c076b4090780470000301809079ac280117000036ac070082c0780470000301c066a81e280047001a903c07018090780470000303c0700903078b870000303c0602408044b870000f01c062041e0740470000303c34008090780470000301da801809078047
  | 7, 2, 11 => 0xf01c020241e0740470000301db30241e2800470000303c066c8090781170000301c060241e6c40470000303c060241e3b0117000036c007018090780470000303c072982c0780470000301c21008090780470002700c0f008090781170000303cbc018090780470000307c070180902c0470011700c07018190200470000303c070194c0f40470002400c0f018190784170000303c07018b03fc0470000303c4501809078047
  | 7, 2, 12 => 0x3314070241e0d40470000303c066e41e011b870000303c06025620456170007d03c070181e0f40470000303c066dc090780470000303c071c8090200470000f01c062101e0740470007d03c07018090784d70000303c13018094400470000303c06024440101170000303db6018090780470000303c07299b5078047001170a007008090780470000f01c780241e0740470000301c06024862800470000303db401809078117
  | 7, 2, 13 => 0x32d021008090780470000303c07018090781670000303dba2e4090780470002400c0f018092181170000303c071d4090fc0470000303c0202408010117000036f007018090780470000303c0658c090781170000303c0639c1e1040470000301c06078080b80470000303c060254c1040470000f288070241e0d40470000303c06024701040470000303c07019bb0780470000f01c06024610740470000303c076e809078427
  | 7, 2, 14 => 0x303c020b01e1040470002400c0f01c066f40970000000c07008190200460000303c290241e0d40470000303c060dc840780470007d03c060241e1040470002403c3a01c060241e70002400c07008090200470000303c07164090780470000303c070182c1dc0470000303c020dc090780470000303c07330090200470000301c730241e2800470000301c062280907832700003018630241e0101170000301c020241e010267
  | 7, 2, 15 => 0x301da0018190200470009c03c07018090780a70011801c020241e0740470000303c070185620c0470000303c0701809708047000f403c070182c4400470000303c8c018094540470002400c0f01c060240870002400c0f01c063681e70002703c070182c0780a70000303c07018090782670000370407018090780470008d03c060241e7000470000303c09078350101170000303c070181e6fc0470002400dbe03c060241e7
  | 7, 3, 0 => 0x303c07019620f56170002400c0f01c064941e70000301c02024860103270000303c06025622a56170000303c06024fe0101170000f01c0622c1e0740470000301c06714190780470000303c34018093fc0470000303c07018440f4047000a201c060241e2800470000301c0222c1e2800470000371007018090780470000303c0706c1e0d40470007f00c0f0182c0780470002400c07018190780870000301c0670c1e280047
  | 7, 3, 1 => 0x303c070191b0780470000303c060241e045cb70000303c060b1ca078047001c903c07018090780470000303c07720090780470000303c0771c1e0d4047000b60900303c060641e70002400c0f04c060241e70000303c0700809454047000c800c0f018090781170000303c070641e41c0470000301c0611c090116170000301cf5018190200470000f01c2c078350740470000303c07298090200470000303c0700809718047
  | 7, 3, 2 => 0xf73007018090780470000303c070091216c0470000301c062dc090780470000303c070190e0780470000303c53018090781170000303c34018190780470000f01c06024ff0740470000301809078a00101170000301c0611c0948c0470002400c0f01c062183d70002400c0f01c060ec2c70002700c1f018090781170000303c070182c078ce70000303c07008080f4047000030a4060241e2800470000303c070241e428047
  | 7, 3, 3 => 0x303c0673809078047000dd00c07008090780470000303c072c8093f84270000301c0606c1e2800470002700c0f018190781170000303c070783d0d40470000303c09078a90d40470000303c23018090780470000303c070080920c0470007f09c0303c060241e70000303c070181e734b870000303c070241e0d44d70000303c07018100780470000303c06025621056170001f01c060241e0740470000303c0602444104047
  | 7, 3, 4 => 0x2400c0f018092184170000303c070081202004700003470070182c0783270000303d240182c48c047001170a007018190780470000303c02024081040470000303c07019d20780470000f01c060641e0740470000303cba0241e7440470000303c060241e045d07000070182c078a00740470000301c020641e2800470000301c060f0090780470000301c020b01e0200470000303c0773c090780470000000c0701812020046
  | 7, 3, 5 => 0x303c070481e0d40470000303c0701809079d370007f00c0f018090200470000303c09078351040470000303c0754c190fc0470002400c0f01c06078e370000301c0611c090780470000301cb20241e2804270000303c07018083280470000303c07018fe0f40470000301c061b0090780470000303c07008090782f70002400c0f01c060782e70000303c063482c0780470002703c07018090200a7000bd00c0700809020047
  | 7, 3, 6 => 0x303c07018010b00470000303c070d8090116170000301c060783d2800470000303c060dc190780470000301809078a92800470000375407008090780470000f01c06078930740470000301c060241e2804d70000303c0907835010ae70000f01c09020350740470000303c07018b02180470008d03c8c018094540470000303c07750090780470000303c07018fb2180470000303c06064080101170000303c074b009078047
  | 7, 3, 7 => 0x32e8b90241e2800470000303c07204860d40470000303c07764090780470000303c070d80948c0470000303c060241e0c81170000303c0701809020ce70000303c6b0186a0781670000303c06024fe1040470000303c0705c2c2180470000303c06760090781170000300809078040c8117000f403c13018094400470000f01c0627c1e0740470000303c070180975c0470002400c0f758060241e70002400c0701819020047
  | 7, 3, 8 => 0x303c07018090785270000377007018090783270000303ddb0180948c0470000303c13018090fc0470011c0e807018090783270000301c060481e280047000030180907841280047000071d4060241e0740470009c00c07008090780470000303c070cc090780470000303c07025da0d40470000301c470d809078047000f403c070184b0240470002400c0f0181e0f4117000034ac0701809020047000036740701819218047
  | 7, 3, 9 => 0x303c06024d20200470000303c07780090780470000303c060b0860101170002400c0f01c0639c1e70000350807018540200470000303c07018094e00470000347007018090203270002400c0f01c060254c70000331407018fb0780470000301c210241e1000470000303dba0241e011df70000301809078a0010ae70000301c020241e011de7001dd0900301c020241e70000701809020a00740470000303c0701819454047
  | 7, 3, 10 => 0x303c070d8090780470000f01c067901e074047000241f40f01c060241e70000303c070185a0200470000303c0778c090780470000f01c06025110740470000307c0703009078047000b60900303c060248670000303c060241e7881170000301c02025112800470000f0e8070182c0780470000f28807018fb0780470000303c070248641c0470000f01c09078400740470000378407018090780470000301d531d4090fc047
  | 7, 3, 11 => 0xf01c06024380740470000f01c1a0241e074047000b600c0f0241e0d40470000303c0701903218b870000303c070080e0240470000303c34018092180470000303c06025e71040470000303c060241e34c11700003798060241e7940470000303c070181920c0470000303c070182c0200470002700c0f068090781170000301c020783d0103270002400c0f01c020b01e70000349c2101855078047000032302100809078047
  | 7, 3, 12 => 0xf01c060241e7ac0a70000303c07018560782670002700c0f018092181170000000c071c8090200460000303c15008120780470000303c09078357a80470000303c0907835044b870000f01c060241e7a40470000303c06064081040470000303c062c01e0101170000303c076c8090784270001803c0705c090780470000303c063ec1e0101170000303c077a02c0780470000f018430dc09078047000034080701809078047
  | 7, 3, 13 => 0x301c020481e0103270000f7b807018090780470000f01c06024860740470002700c07008090200470000300809078410103270007e03c0705c090780470000303c170b01e0101170000303c130182c0780470000301c02024862800470000303c07008490780470000303c07018480780470000301c0202419020047000037b407008090780470000303c07018d50780470000303c060b01e0444270000303dec01809078047
  | 7, 3, 14 => 0xb600c060241e2800470002400c0f01c060244470000349c21018090780470002400c0f0181e0f44170000303c070241e7c40470010503c0705c090780470000301c02024080d404700003674060641e0101170000303c81078350101170000000c071d4090fc0460000000c02024080101160000303c060241e5380470000f4f807018090780a70000303c07018097c00470000303c07019ef078047001170a00701809218047
  | 7, 3, 15 => 0x303c0700809078267000037cc07018190200470000301809078a0044b870000f0e807018090200470000303c060dc092180470000f01c730241e0740470000303c0730c090780470000307c070180d0780470000301c8a008090783270000303c07018097c80470000303c070088f0240470000f21407018090780470000303c07008090781670000301c064241e2800470000301c0622d112800470000301c211cc09078047
  | 7, 4, 0 => 0xdd03c8c018090780470000303c07024570d40470000303c07018097e00470000303c070181e7dc04700007008090781d6640470000303c060241e1b8047000035340701809078047000c501c060241e0740470000303c060241e7d80470000303c23018560780470000303c070241e7d40470002400c0f01c020240870000303c07018da0200470000303c09079070101170000301c020241e7d00470000303c060b086104047
  | 7, 4, 1 => 0x303c063ec1e1040470000000c07008080f40460000303c070181e7f0047000037ec07008090780470000303c072042c0780470000303c0602408044427000037e807018090200470000303cba2e4fb0780470000303c07064860d40470000301c06024120200470000301c720241e2800470000303c060241e0447170000303c0640c1e044b87001f903c07018090780470002400c0f01c090783570000301c0622c86280047
  | 7, 4, 2 => 0xc070080920c0460000303c07008540780470000f018090781d0101170000303c53008090781170002400c0f01c06024fe70000300809078a00101170000f0a4060241e0740470000303c07018097f40470000303c070ec360240470000301c06024084ec0470000303c0771c1e41c0470000303c060dc090784270000303c062c01e1040470000303c07018555180470000301c06065112800470000303c1301809020047
  | 7, 4, 3 => 0xc02024081040460000303c070783d41c0470000301c2100819078047000033b807008090780470000301c06008090e00470000303c23008090780470002700c0f0181b078117000035e8060241e0101170000303e00018090780470000301ccc0241e2800470000303c070181e7fc0470010500c0f01809078117001170a0060241e0101170000303c170b01e1040470000301c060241e7f80470000303c070181e380047
  | 7, 4, 4 => 0x303c070182c5300470000301c06064862800470000f01c020641e074047000037b40701819078047000b60900303c060783d70000303c061f0090780470000303c07008550780470020100c0f018090780470002400c0701809078a0700003674060641e1040470000303c81078351040470000301c06024572800470000f01c0606c1e0740470000000c07008120200460000303d530243f0101170000303c0707009078047
  | 7, 4, 5 => 0x303c070b4090780470000303e04018090780470000f01cb20241e0744270000301c0211c090780470000301ca60241e2800470000000c06064080101160000301c061b0840780470000303c0780c2c0780470000303c07024770d40470000303c340181e0f40470000301c6c008090780470000303c07018080b80470001f01c060241e0100a70000303c070180907a0270000301c2a008090780470002700c0701819020047
  | 7, 4, 6 => 0x303c070181e8200470000303c06026070781170000303c07078ca0d40470000303c0701819078167000f403c07025100d40470002700c0f0181e0f41170000303c070180907a0670000303c07018810780470000000c07018010b00460000303c070ec2c0fc0470002703c070241e0d40a70000303c09079071040470007d03c070182c0780470020503c07018090780470000301c06064080d40470000303c070180838c047
  | 7, 4, 7 => 0x303c06025150101170000382407008090780470000301c0244809020047000037ec21018090780470000303c07018190782670000303c0640c1e104b870000307c07018090780a70000303c1907835010117001170a0070181e0f40470007f00c0f0241e0d4047000030188b078a00101170000f01c060783d0740470000f01809078a90740470000303c07164190780470000f01c060241e0744d70000301c020783d280047
  | 7, 4, 8 => 0x303c070260d4b80470000303c068301e82c0470002400c07008090783270000303c060203d0101170000f2e8b90241e0740470000301c06024772800470000301c020241e8280470000303c0754c3f0f40470000303c071e0090780470003a01c060241e010327001dd00db401c060241e70000303cb20dc090784270000303c020241e0c81170000303c0700809078047000f400c07018470240470002400c0f01c06064087
  | 7, 4, 9 => 0x301c06078ca280047000f401c06025102800470000303e0f018090780470000303c060dc1e0f40470000f01c060481e074047001170a0060241e1040470000303c064485b0101170002701c060241e2800a70000303c070783f38c0470000f01809078410740470000301c020481e2800470011701c020241e0740470000303c060241e5d01170000303c070180907a0e70000300809078412800470000303c070241e0d4ce7
  | 7, 4, 10 => 0x303d530243f104047000030e807018090783270000303c070241e8540470007f00c060241e280047000030a00700809020047001260a007018090780470000303c070182c5896170000303c078501e0d40470000303c07018e70200470000f01c060241e84c0470000303c070182c1100470000303c070180907a1270000f018090781d010ae70000303c06024830101170000303e11018090780470000f01e100b01e074047
  | 7, 4, 11 => 0x303c23018190780470000303c070082c0200470000303c093481e0d40470000303c07018098680470007d03c070180902004700003470070241e0d43270000303d24025230d40470000303c078641e0d40470000303c06026180780470000303c0785c09078047000070241e0d4a00740470000303c53018190781170000301819078a00101170002801c060241e0283270000303c068581e0101170007f00c0f14c060241e7
  | 7, 4, 12 => 0x7b03c070184b0780470000303c066541e0101170000303c07331870780470000303c070188b0780470000f01e1e0241e0740470000303c060241e8740470000303c071681e0d40470000301c060241e280ce70000387007018090780470000303c07019150f40470000000c0606408104046000033b807018190780470000346007008090780470000303e1b018090780470002400c0f01c060b08670007b00c0700809020047
  | 7, 4, 13 => 0x303c07018830f40470000f01c1a0241e0100a70000303c06880090781170002400c0f01c063ec1e70000303c19078351040470000301c0611c190780470000f01c0202486074047000f400c0f01c36024047000030188b078412800470000303c076e82c0780470000301c061b0190780470000303c060241e87c0470000301c21008092180470008d03c8c018090780470000349c21018095180470000303c070b01e0d4047
  | 7, 4, 14 => 0xb603c060241e0740470000303c070cc093fc0470000350807008090200470000303c060203d1040470000349c21008090780470002400c0f01c170b01e70000303c07018da1100470000357c07018090200470000307c070180907804700003018093481e2800470000303c07888090780470000303c07884090780470000349006025232800470000303c070182c3f80470000303c06025151040470002400c0f01c062c01e7
  | 7, 4, 15 => 0x2400c0f01c810783570000303c070182c0781470000303c070083b0240470000303c070ce240780470000303c060641e0c8117000000900301c020240860000303c07008095200470000301c060b01e2800470000301c02024080f40470007f00c0f018090783270000000c07008090782660000303c07018092181670000303c064485b1040470000301c06448190200470000303c0788c090780470000301c061681e280047
  | 7, 5, 0 => 0x301819078412800470000303c070cc190780470000303c078a0090780470000303c07019b9078b870000303c13019120240470000389c07018090780470000303c07018092182670000303c09218350101170000303c07018090789a70007b03c070707a0780470000303c060241e0122670000f018090781d044b870002400d9d01c060641e70000303c06024831040470011700c070080920c0470000f01c170241e894047
  | 7, 5, 1 => 0x303c060262b0781170000303c020241e0447170000303c07024080d40470000303c073681e0d40470002400c0f0182c0781170000f3b88c018090780470000303c07019120781670000301c060241e1400470000303cb42e4090780470000301c068a809078047000f400c0f01c2c0fc0470000f0e8070241e0d40470000303c06026290781170000303c6b0086a0780470000301809444a00101170000303c070241e138047
  | 7, 5, 2 => 0x303c070d8190780470000301e2e0080907804700003084020241e0101170000301e2d018090200470000301c020256202004700007018431b0090780470000301c19078080d40470000303c07019960780470000303c060241e8b0047000030a007018190200470000303c070181e24c0470000f01c720241e0740470000301c02024120200470002400c0f01c090790770002400c0f01d6f0241e7000070180202408074047
  | 7, 5, 3 => 0x303c070180907a3270002400c0f01c068c41e70000303c07018542180470000303c130241e0d40470000303c53018092181170000303c07018900240470000000c23008090780460000301809218a00101170000301809064080101170000f008090781d0101170007b00c0701819020047000038c007018090780470000303c09078350444270002400c0f0d0060241e70000303c070b01e8bc0470000303c074941e0d4047
  | 7, 5, 4 => 0x2400c0700809078a070000303c070180907a3370000301c063681e2800470000303c072183d0d40470000307c07018090781170000303c070ec2c0d40470000303c23018092180470007b03c070087a0780470000367407018191dc0470000301c75018090780470002700c0f0180915c1170000314c07008090200470000301c020b01e0103270003a01c060241e2800470000303dba0241e0444270000f01ccc0241e074047
  | 7, 5, 5 => 0x303c060241e0581170023603c8c018090780470000f01c06064860740470000f01c06026358d00470007e03c0705c190780470000303c07008560780470000303c078b4095000470000f01c0610c090780470002445c2801c060241e70000303c07018552180470000000c07018080b80460000301c064443d2800470002403c07018090781d70000301c06024082800470000303c021f0090780470000f01c0602457074047
  | 7, 5, 6 => 0x303c060241e0981170000f01ca60241e0740470000303c07008095180470000301c020241e8e80470000303c078e42c0780470000303c07018094440470002400c0f01d530243f70000301c064941e2800470000301c061b0092180470000f08807018090780470000301c06026382800470000303c070241e8dc0470000303c070241e1000470000303c07018fb078ce70000303c0623c090101170007b00c0f01c0623c047
  | 7, 5, 7 => 0x303e3f018090780470000303c070782e0d40470000301c210081e0f40470000350807018190200470000303c07008810780470000304c060241e2800470000349c21018190780470002400c0f018090201170000303c078f82c0780470000303c09218351040470000f07c07018090780a70023d03c060241e0123c70000f018090781d8ec0470000301809078a00444270000301c0611c09218047001170a00729809078047
  | 7, 5, 8 => 0xf01c060241e90c047000000900301c060640860000303c07018195200470000301c062183d2800470000301c060ec2c2800470000f01c020783d0740470000303c07078e30d40470000390807008090200470024100c0f01c060241e70002400c0f018370241e70000303c07068090780470000303c071cc550780470000303c060241e6b01170000301809444412800470000303c07019aa0780470000303c061a81e900047
  | 7, 5, 9 => 0x2400c070188b078a070024703c070180907804700003084020241e1040470000303c6b01a460780470000303c073d42c2180470000303c070181e9140470000367407008090200470000303c07008840780470000303c06024860c81170000343407008090780470000301d53018470240470000391007008090780470000301ccc22c1e2800470000347007018b00783270000000c020241e0c81160002400c0f0182c078417
  | 7, 5, 10 => 0x301c060782e2800470000303e48018090780470002400c0f01c060251570000f01c020481e0740470000301809218412800470000303c070cc092180470000301809064081040470000f00809078410740470000303c061501e0101170000303c070181e0f41670002400c0f01c190783570000f0e807018090783270000301c020240801032700003460070241e1000470000301c21008120780470000f01c0602477074047
  | 7, 5, 11 => 0x2400c0f01c064485b70000f018190781d0101170000000c070082c0200460000303c061541e0101170000303c071cc090780470007f03c060241e0740470000301c060241e92c0470002400c0f01c060203d70000303c07928090780470000301c06078e32800470000301c0606562020047000034ac070241e41c0470000303c070181e0f42670000303c1e0f4350101170000f01c06078ca0740470000301c0602649280047
  | 7, 5, 12 => 0x303c06025a10124e70000301c47170090780470000301ccc008090780470000314c0701819020047000030186c0241e0101170002400c0f01c060248370000303c070d8092180470000303c0739c1e0d40470000303c0623c091040470000303c060241e1041670000303c070254c0d40470000301ccc0641e2800470000349807018090783270000303cf8018090780470000f93407018090780470000303c0701a4c078047
  | 7, 5, 13 => 0xf28807018090780470002400c0f018090204170000303c070088b0780470007d03c070241e0d40470000303c072b4090780470000f01c060241e074ce70002400c0701819078a070000303c060241e1042670000303c07019c30780470011700c07008090782670000301c020241e6640470000303c072280907871700003018470241e0101170007b00c07018470780470000303c0707019078047000033140701809078047
  | 7, 5, 14 => 0x303c0754c360240470000301c06026522800470000301e51018090780470000f0e807018b0078047000b60900303c060b01e70000303c06025d70101170000303c530181e0f41170000301e500241e280047000030181e0f4a00101170000303c0640cd2078b870000393c07018090780470008d03c8c008090780470000303c070b01e41c0470000303c072980920c0470000303c0706809078117000034703401809078327
  | 7, 5, 15 => 0x301c0639c1e2800470000301cb21b0090784270000303cf50b01e0101170000301c060254c2800470000303c060241e0101170000303c340182c0780470000303c07170090780470000303c07008093fc0470000303c07018b00200470000303c230181e0f40470000303c29018090780470000700809078080740470000303c07018fb0200470007e03c0705c092180470000303c07018195180470000301c060641e8e8047
  | 7, 6, 0 => 0x303c061501e1040470002700c0f0182c0781170000349c21018092180470000303c330241e0101170000303c0705c2c0200470000303c070081e2440470000390807018190200470025600c07018190200470000f018093481e0740470000307c070080907804700003084060241e9540470000303c07018550784d70000f01c060241e9515170011c01c060241e0743270000301c060241e94c0470000f4900602523074047
  | 7, 6, 1 => 0x11700c23008090780470000303c07204080d40470000303c0701a58078047001170a0070182c0780470000301c0611c1e0f40470009c00c0f018090781170000303c071e0190780470000f01c060b01e0740470000303e5701c060241e7000030080907804045de70000303c07008190780470000301c020b01e2800470000301c061b01e0f404700003770060241e0c81170007d01c060241e2800470000f01c061681e074047
  | 7, 6, 2 => 0x303c6b0186a2180470000303c0754c2c0fc0470000303c072c8090784270000f01c060241e9680470000f01819078410740470000303c061541e1040470000301c06064080103270000303c07019c70780470000303c0754c5a0fc0470000303c06024b10780470000303c07025620d56170000303c07024440d40470000303c1e0f4351040470000367407018190200470000301c060259c0200470000303c0701809964047
  | 7, 6, 3 => 0x3018470241e1040470000303c070081e24c0470025e00c0f018090781170000303c070240841c0470002400c0f01c092183570000f01c0602510974047000030186c0241e1040470000f01c06970090780470000303c060b0080101170000303c070181e29c0470000301c060265b2800470000301ccc02511280047000032d007008090200470000349c211cc090780470000303c360241e0101170007b00c0f01c36078047
  | 7, 6, 4 => 0x303c3401809020047000030181e0f4412800470000303c070cc1e0f40470000f9800705c090780470007e00c07008090200470000303c0701a5f0780470000301e2d008090200470000301c02024080107170000f0e834018090780470002400c0701809444a07000b60900303c060240870000303c070089f0780470000303c060783d0c81170000303c060241e2a40470000303c060dc2c0780470000303c07018090784d7
  | 7, 6, 5 => 0x301c75008090780470000303c070180907a6470000301ccc024862800470000303cba2e4090780470000303c0701a630780470000303c07019040240470000301c06025118e80470000f018092181d0101170026200c0f018090781170000331407018095200470000301c06025622816170007e03c170241e0101170000346007008190780470000303c060241e984ae70000303c0701903020b870000301c0602444280047
  | 7, 6, 6 => 0x301c02024082800470000303c07070092180470000303c070182c454047000f400c0f01c0627c0470000301c06004090780470008d03c8c018190780470007b03c070187a2180470000303c07024fe0d40470000303cf50b01e1040470000303e66018090780470002700c0f018090201170000303c060241e1040470011700c07008090780470002400c07084020241e70000f01c060241e0766570000f2880701809520047
  | 7, 6, 7 => 0x303c070d81e0f40470000303e67018090780470000f214060241e0101170000303c330241e1040470000303c070181b078117000035080602408010117001170a007018090200470000f01c43008090780470000303c060241e010ae70000f01c06024080740470002400c0701809218a070000303c078402c0780470002400c07018090640870002403c07008090781d70000303c2c0783f0101170000f01c063681e074047
  | 7, 6, 8 => 0x301c02024080740470000307c07018190780470000f01c064941e074047000b600c0f9a0060241e70000303c07008094440470000303c060ec090101170007b00c0f01c060ec0470000301c09078352800470000f08807008090780470000303c06025480101170000303c07018193fc0470000007c07018090780a60000701819078080740470000303cc30241e0101170000303c07018562180470000f01c0610c84078047
  | 7, 6, 9 => 0x303c07878090780470000303c360241e1040470000303c07018097680470000303c07008090e00470000301c020247a0200470000303c060dc090200470000303c07018812180470002400c0f01c0623c0970000f04c060241e0740470000301c020266a0200470000303c070182c20c0470026903c07018090780470000303c07071120780470000303c071c8980780470000f018090781d0444270000000c0f01c10078046
  | 7, 6, 10 => 0x303c07008092180470000301d300241e280047000000e807018090783260000303c071cc095180470000301e6b018090780470000301c020242c0200470000303c07208090780470000303c070080e0480470000303c07018190789a70000303c071c8540780470002400c0f0241e0d41170000303c060b0081040470000f01c062183d0740470000f01c060ec2c0740470007e03c0705c1e0f40470000301c06024fe280047
  | 7, 6, 11 => 0xf01e7005c090780470000303c07064080d40470000303e6f018090780470000303c070184716c0470000350807018080f40470000303c07298090782670000301c0622c082800470000349c210181e0f40470000303c0701a6e0780470000301da0008090780470000349c21018090784d70018500c07008090200470000303c07018842180470000303c060241e9b41170000f01e6c018090780470000303c071e009218047
  | 7, 6, 12 => 0x303c070241e9d40470000303c070188b4440470007b03c061e81e0101170027403c0701809078047000b600c0f018090780470023d03c8c018090780470000303c07018b50780470000f01c060782e0740470000303c069cc1e1040470000303cb90241e9c80470000303c07019480f40470000333009078a00101170000f01809218410740470000303c079c4090780470007e03c170241e1040470000301c061b0a1078047
  | 7, 6, 13 => 0x303e78018090781170000350806024081040470000303c061581e0101170000301c6c0241e0104270000303c060241e7a80470002400c0f01c061501e70000303c2c0783f1040470000303c0701a770780470000303c06068090781170000303c060241e044ae70002400c060241e2801170007e00c07018190200470000303c06026760101170000f01c06078e30740470000303c1c0241e0101170000303c0701909078047
  | 7, 6, 14 => 0x303c06025460101170000346007008092180470000f01c069f81e9f40470000331407008090780470000303c060ec091040470000303c06025481040470000303c060241e0982570000301c75018190780470002400c0f01c1e0f43570000f9f007018090780470002400c0f08c060241e70000303c07018099ec0470000f01e7a018090780470000f01c060241e9e40470000303cba2e4095200470000303c066e46a078047
  | 7, 6, 15 => 0x303c071c8090780470000303c23298090780470000303c078b4090fc0470000303c070188b21804700003a0007008090780470000301c06008090200470000f01c0610c190780470000303c062041e0101170000f28807008090780470002403c07018190781d70000f01c060267f0740470000301c06064082800470000301c060ec010240470002400c0f01c061541e70000303c2a018090781170000303c060241e7ac117
  | 7, 7, 0 => 0x301ccc0783d2800470002400c0f0241e0d44170000301c060241e33c0470000303c070181944404700003a0407008090780470002400c07018470241e70000301c060b1112800470000307c07068090780470000301c8c008090200470000f0181e0f41d0101170008d03c8c018092180470002400c070186c0241e70000303d3e018090781170000303c070641e1000470000303c070b0860d40470000303c0701809079497
  | 7, 7, 1 => 0x303c07330090780470000303c07018190e00470002400c070181e0f4a070000303c07068190780470000f01c0639c1e0740470000303c062101e0101170000f01c060254c0740470000303c070701e0f40470000303c780241e0101170000303c020241e0101170000301c060666a0200470000303c0728c120780470000303c29008090780470000301c06064080740470000303c060241ea101170028303c070241ea08047
  | 7, 7, 2 => 0x303c070180907a8870000f01c020b01e074047000b600c0f018090781170002400c0f01cf50b01e70002400c0f01c060241e70000303c07a1c090780470000333009078412800470000303c07018096980470002801c060241e0102670000303c070081b0780470000303e86018090780470000303c0701809a140470000301c210082c0780470000303c072c01e0d40470000303c073ec1e0d40470000307c0701809218047
  | 7, 7, 3 => 0x303c07a30090780470002400c060241e104a070002400c0f01c330241e70000303d86018090780470000303c1c0241e1040470018500c07018190200470007b03c061e81e104047000036ac07008090780470000303c07018192180470000347007008090200470000303e8b018090780470000303c07019460f40470000301cd7018090200470000301c060b0862800470000303c07018095184d70000303e8a0241ea24047
  | 7, 7, 4 => 0x303c070182c0781670000301c0661c1e280047000030a007018090782670000303c0759c1e0d40470000301c02714090200470000303c070081e29c0470011700c070241e1000470000303c074fc0907804700003674070641e0d40470000303c072c8840784270000303c060241e8ec0470000303c07340090780470000303c061581e1040470011700c07008560780470000303c07298090780470028d03c0701809078047
  | 7, 7, 5 => 0x303c060241ea400470000303c0622c1e0101170000303c0701a8f07804700003314072e4090780470000303c071e01e0f40470000301cb2008090200470000301c062c01e2800470000303c070081e0f40470000303c020241e2a40470000303c071cc1907804700003a3807018090780470000303c070188624c0470000303c06025461040470000303c07008090784d70000301c063ec1e28004700003460020241e010117
  | 7, 7, 6 => 0x3508071c809020047000033140701819078047000b60900303c090783570000303c070180907a9270000f01c06024440740470000303dba0b01e0101170029100c0f018090781170000f0181e0f4410740470000301c170b01e280047000c800d1c01c060241e70002400c0f01c060b00870000303c070182c0782670002400c0f01c360241e70000303c2c078350101170000303c062041e1040470000303c07008aa078047
  | 7, 7, 7 => 0x303c780241e1040470000303c340241e0d40470000307c29018090780470000301c750180921804700003a0007018190780470000301c21008090200470000303c020241e1040470000301c81078352800470000f28807018190780470000303c06024ff0101170000303c070180907a937000032e807008090200470000303c45018090200470000303c060241e0102570000303c07040090780470000f01c0602562075617
  | 7, 7, 8 => 0x241f80f01c170241e70000303c070181e3280470000303c020241e010ae70000303c060241ea580470000301c8c018190200470000f01c02024080740470000303c075ac090780470000303e95018090781170000301c0643c090200470002400c0f01c06a501e70000307c060241e0101170000303c062101e1040470002703c07018090780a70000301c060641e1dc0470000303c0740c1e0d4b870000303c0700812078047
  | 7, 7, 9 => 0x301c09079072800470000f01c09078350740470000303c060641e0101170000303c530182c0781170000303e980180907804700003460070081e0f40470000307c070181b078047000030182c078a00101170000303c07024861000470000303c29018190780470007f00c0f018090780470002700c0f0241e0d41170000303c06a5c1e0101170000f01c0610c092180470002403c07018092181d7000037702101809078047
  | 7, 7, 10 => 0x8d03c8c0181e0f40470000303c0701a9c0780470000303c060241ea6c0470000303c07018090201670000303e9a018090781170000303c066e41e044b870000303c230182c0780470002400d4201c06024087000b60900301809078a070000000c07008090e00460002400d27084060241e70000303c070241ea644270000f01c0632c090780470000301c0228c090200470002400c0f01c2c0783f7001170a0070241e0d4047
  | 7, 7, 11 => 0x3460020241e1040470000303c07018090202670000303c09020350101170000347007018190200470000303c21018090784d70000303c070181ea7c0470000f01c06024fe0740470000301c0640c1e280b870002400c0f01c060ec097000030d0060241e2800470002400c0f01c060254870000303c07068092180470000303c0701809078ce700003a780f01c060241e70000303e9d018090780470000303c06025ca078047
  | 7, 7, 12 => 0x301c0611c2c0780470000303c0622c1e1040470000000c070184716c0460002700c060241e2801170002400c0f1ac061a81e70000303c0627c1e0101170000303c0701809a840470000303c370241e0d40470000303c07a80090780470000301c061b02c0780470000301c02024080100a70000303c07018ff0f40470000303c06064b10780470000346007008120780470000303c06078930101170000303c070685e078047
  | 7, 7, 13 => 0x303c07018190784d70000303c06024d20780470000f01e100241ea8c0470000347007018090783270000303c0701a190780470009c0a007018090780470000303cb42cc090780470000301c06714190200470000701809078a00740470007e03c070241e8bc0470000303c0726c090780470000303c0701809a880470000303c2c078351040470000000c07064080d40460000307c070181e0f40470000303c072c819078427
  | 7, 7, 14 => 0x303c070241eaa00470000301d530243f2800470000303c06024ff1040470000303ea70180948c047000b600c0f008090780470000301c8b07835280047000031d4060241e0101170000303c07008b50780470000301cb2018190200470000301c06024081000470000303c060dc093f80470000303c060641e2a40470000f01c061e81ea980470000303ea501809078047002a400c0f01c068ac1e7000030a0060241e0c8117
  | 7, 7, 15 => 0x3018370241e2800470000301c06008091100470002400c0733009078a070000303c07aa8090780470000f018430241e0101170000303c020241e044b870000303c07018540200470000303c53018090201170000303c071cc092180470000303c060b01e0c81170002403c060241e0741170000303c07025150d40470000301809020a00101170000307c060241e1040470000303c07aa42c07804700003470070cc09078327
  | 7, 8, 0 => 0x303c06025110101170000301c21018190200470002400c0f01c1c0241e70000303c060641e1040470011700c0700819078047000030182c078412800470000303c070cc2c0780470000303eac018090781170000303c070203d0d4047000241ec0f01c061e81e700003aac07008090780470000303c2301809020047000032e807018190200470000303c07018010240470000303cba2e4190780470000303c0907840010117
  | 7, 8, 1 => 0x303c07024830d4047000bd03c0728c090780470000301c060241eac43270000303c0701809ac00470002400c0f01c061581e70000303c060641e010ae70000301c060241eabc0470000303c34018090783270000f01c06064080740470000303eae018090780470000303c0701855020047000033140701809218047000248040303c060241e70000303c074485b0d40470001800c0f01c060ec0470000f230060241eab4047
  | 7, 8, 2 => 0x303c09020351040470000f01cb210c090784270002400c0f01c060254670000301c0611c090200470000301c190783528004700007008090781d01032700003ad007008090780470000301c061b0090200470000303c06024380101170000303eb3018090780470000303c073001e0d40470000303c1a0241e0101170011701c060241e3940470000301c060241eac80470000303c29068090780470000f2880701809218047
  | 7, 8, 3 => 0x1803c0705c2c0780470002403c070181e0f41d70000303c0701809520ce70000301c060203d2800470000303c06024860101170000303c0627c1e1040470000303c29018092180470000303c070681b0780470000000c07018190e00460000301c750181e0f40470002400c0f01c062041e70000303c06078931040470000303c0701ab50780470000303c07298560780470000303c070d82c0780470000301c0602515280047
  | 7, 8, 4 => 0x2400c0f01c780241e70000303c06024080c81170000301c06024832800470000301c06064080100a70002400c0f01c020241e70000303c070181b2180470000303c070080915c0470000f018090781d0455170000301c060241eadc047000036f80f018090780470000303c070783d1000470000303c060241ead80470000301c064485b2800470000f0e807018090780470000303c070180907a6570000f01c0610c1e0f4047
  | 7, 8, 5 => 0x303c070cc090200470000303c07018098e00470000303c730241e0101170000303c070180907ab97000a231407018090780470000f0a00701809078267000031d4060241e1040470000303c07008a50780470000f01c060b0860740470000303c07008192180470007e03c0705c2c0780470000f0e8070cc090780470002400c0f01c062101e70000303c07019110f40470000303c073d42c0200470000301eb801809078047
  | 7, 8, 6 => 0x303c07af8090780470000349c210182c0780470000303c09078401040470000303c060241e0444270000303ebd018090780470000303c072c809218427002bc03c060241eaec0470000303c07018380f40470000303c070681e0f40470000f018430241e1040470000349c07008090200470002403c060241e1041d70000301c0622c190780470000303c070181eae80470000303c34018b0078047000030180902041280047
  | 7, 8, 7 => 0xf01c062c01e0740470000303c0602523b000470000301c06afc090780470000303c070182c5200470000303c07018092184d7001fb0a007018090780470007f00c0f01809078b870000f01c063ec1e07404700003770060241e011de70000303c06025111040470007f00c0f01809078ae700003314060241e010117000b600c0f018190780470000303c130180907804700003508070182c0200470000303c070481e100047
  | 7, 8, 8 => 0x301c09444352800470000301ec40241e2800470000303c060241e046c370002400d1801c020241e70000f01c170b01e0740470000301c0240c090200470000303c06024381040470000301c022e4090200470000303c1a0241e1040470000303c073308b0780470000303c0701ac20780470000303c070d8090200470000f288060241e0101170000301c020241eb040470000303c07018860f40470000303c06024a9218047
  | 7, 8, 9 => 0x303c071c8190780470000303c071cc090784d70000303c0728c2c0780470000f01c81078350740470000301c06008190200470000001c02024080740460002400c0f01c2c0783570000303cba2e4092180470000f0a023018090780470002400c0f01c0622c1e70000303c071e0091dc0470000f01c061440907804700c0f01c170b01e010118002c600c0f01c060241e70000303c07008091dc0470000303c070241eb14047
  | 7, 8, 10 => 0x7e03c0705c090200470000303c070081e328047000f403c07008094400470000f01c06b281e0740470000303c06026c9b200470000301c02024080101170000f01c066c8090780a70000303c07b1c090780470000303c07018122180470000303c071cc1e0f40470000303c06024861040470002703c07008090780a70011700c07008092180470019d01c060641e07404700003434020241e104047000242340f230060241e7
  | 7, 8, 11 => 0x301c020241e5100470000307c070180915c04700003314070181e0f40470000f0182c0781d0101170000303c020641e0101170000303c070707a0780470000301c020241e7940470002400c0f01c06024ff70007f00c0f008090780470000303c070ec360b00470000303c0606c1e0101170000303c1f018090781170000301c061b00919c0470000303c0602486010ae70000303c290181b0780470000303c0701809924047
  | 7, 8, 12 => 0x303c070181eb340470000301c06025110200470000303c730241e1040470000f288070181e0f40470000349c21018090200470000fb30060241eb2c0470002400c0f01c060246570000303c07330190780470000f01c0232c090780470000f01c09079070740470000301ccc0b01e2800470000301c09218352800470002400c1f01c060241e70000301c020246a0200470000301c09078081000470000301c09064080d4047
  | 7, 8, 13 => 0x32e8c52e4090780470000f0d0060241e0740470000301c020241e1100470008d00c07008090200470002400c0f01c060641e70000303c07b40090780470000303c0700809078ce70002400c070182c078a070000303c070181915c0470000303c072d41e1000470007d03c07018550780470000303c0701809b3c0470000303cb20241e0444270000303c070702c0780470000303c070241e5d2ce7000b60900f018090781d7
  | 7, 8, 14 => 0x303c6b0186a02004700003b5007018090200470000303c07940090780470000303c060783d0101170000f2e8a22e4090780470000303c0701809b4c0470000303c070182c1a40470000303c07b48090780470000303c060241e1341170000303c0723c090d40470000303c290181e0f404700003314060241e1040470000303c070241e0d41670000303c0701809b440470000303c0705c120780470000f01c0640c1e074b87
  | 7, 8, 15 => 0x1dd00c07008090780470000700809078a00740470000303c070b01ea080470000303c070241e0d42670000303c07340190780470000303c06024081b80470000303c070182c5180470002703c060241e0741170025eb580f01c060241e70000303c070186d0240470000303c0701809b540470000303c07298190780470000f288060241e1040470000303c07018099480470000349c07018190200470002801c060241e828047
  | 7, 9, 0 => 0x11700c020241e0101170000303c07b64090780470000301c066ec1e2800470000301c060641eb040470000303c060241eb600470000303c060241eb5c0470000301c02024081000470002400c0f01c0627c1e70000303c02024d20780470002400c0f01c060789370000303c07018095300470000347007008090783270000303d240080948c0470000301c330241e0103270000301c060241e6b16970002400c0f01c09020357
  | 7, 9, 1 => 0xf01c430241e0104270000303c060481e0101170000f01d530243f074047000b600c0f018092180470000303c070085a0780470000f01c8c05c2c0780470000000c0701854020046
  | 8, 0, 0 => 0x303c070180907804b7600000c0fb7007018090780480000303c0701809079ae0120001ec0303c07018092180480000303c5301c060641e01200000c0f01c069f8090780480000301c0602511078a001200000c0f01edb018090780480000303c070180907a5401200003c07018091a81e0740480000303c070241e2183501200000eda03c07018090780480000000c0f01c020b01e011c0000c0f0a007018092180480000303c060241e0d4410120000007d03c0701809078047
  | 8, 0, 1 => 0x303c060241e010116e200000c0f01c06494090780480000000c0f01c0602444011c000000303c060783d1040470000301c060241e218a001200000c0f018090785b1040480000301c06024190780801200000c0f019120241e0101180007b00c0f01c064481e01200000c0f01c060cc090780480000303c07230060241e01200000c0f01d530241e0d40480000303c073d4060b01e01200045c0303c07018090200480000303c0701aa90241e0120002340f01c060241e074048
  | 8, 0, 2 => 0x34700f01c060241e0120000002400c0f01c060248670000303c07018092183d01200000c0f01c0623c090780480000f01c060241e1041d0120000000303c07008090200470000303c07b7c060241e01200000c0f01c060d8090780480000301cb20186c0241e01200000c0f01c0612c090780480000303c070180907abb01200000c0f01ede01809078048000035080f01c060248601200000c0f01c06880090780480025600c0f01c060641e0120000000303c0701809589617
  | 8, 0, 3 => 0x303c07019c50241e01200000c0f2d007008090780480008d00c0f01c06025150120000900303c07018090780880000303c07680060240801200000c0fb8007018090780480000000c0f01c0907835011c0000d1c03c070cc090780480000f01c060241e074042e200000c0f01c060641e0103280000303c28018090780404600000c0701809078a0694048000f403c07018090781d01200000d9d03c07018190780480000303c07018096701e01200000c0754c060241e280048
  | 8, 0, 4 => 0x7e00c0f01c020241e01200003c6b01c060241e074048002e100c0f01c060241e01200000c0f01c06025622180480000303c078b4020241e0120000000303c07018093f80470000303c0700809078041c600000c0701809078a08e80480000303c072c8060241e0120000900303c070182c0780480007e03c07018170241e01200000c0f01c064481e0f40480000303c073d4060240801200000c0f01c06026290780480007b00c0f018090780404600000c0f01c060260d078048
  | 8, 0, 5 => 0x303c0700809078a001200000c0f490070241e0d40480000303c2801c060783d01200000c0f01c21018090780480000303c5301c06024860120000000301c060241e2800470000303c070241e0d40410a00000ee303c07018090780480000303cba01c060241e01200000c0f019120241e1040480000303c07b88060241e012000a900303c07018090780480008d03c07230060241e01200000c0f01c060241eac4048000036ac0f01c060b01e01200000c0f01c060b01e0fc048
  | 8, 0, 6 => 0x303c07008090781d0120000900303c07018090783580000303c07018090780405a0000002400c0f0180907811700c0f01c0605c090780404640000c0f018090783d0101180007b00c0f01c060783d01200000c0f01c060241e8940480000f01c0605c090781d01200000d4203c060241e0101180002409c0303c070180907a00045c0f0a007018090780480000303c0701809079a401200009c0303c070180915c0480000303c07b90060241e0120000900303c07018090641e8
  | 8, 0, 7 => 0xc0700809078040c9c0000c0f01c020242c0780480000303c07018090780402a00000c07330060241e2800480000303c070180907a5d01200000c0f01d37018090780480000303c0701809079ac0120001ec0303c060241e104048000034900701809078a00120000000303c07018190200470002400c0f01c060240801200000c0f01c020247a0780480000301c060241e2800410a00000c0f01c060241e0102680000303c28018090784101200000c0f01c0628c09078048
  | 8, 0, 8 => 0x900303c070181e0f5c0000c0f01c0602486012e980000303c07ba0060241e0120000900303c07018090785b80000303c07b9c060241e01200000c0f01c0602486010328000035080f01c060783d01200000c0fa2807018090780480000303c070188b078a001200000c0f018096841e0101180000303c070181c0241e01200000d9d03c07018092180480000303ee601c060241e01200000c0f018095881e0101180000303c070180907804b960004600f01c060241e074048
  | 8, 0, 9 => 0xdd00c0f01c060241e01200000c0f01c060241ebac0480016400c0f01c060241e0120000002400c0f018090784170000303c060241e0f44101200000c0f01c06ba8090780480000303cba01c06025480120000000303c070182c2180470000303c07018098d41e01200000d4203c060241e1040480000303c079a0060241e01200000c0f01c060241ea080480007e00c0f01c060641e012000a0c0303c070241e0d40480000303c53018090780404600000c0f01c060241e9c8048
  | 8, 0, 10 => 0x303c5301c060783d01200000c0f01c060641e0740480011700c0f01c090783501200000c0f01c09079100d40480000000c0f01c062c01e011c0000d2703c07018550780480000303c070180907a6101200000c0f01c8c008090780480000000c0f01c063ec1e011c0000c0f01c061e0090780480000303c07018020241e01200000c0f01c065881e0f40480000303c0602562078a901200000c0f01c060641e2800480000f01c8c018170241e01200000c0f01c060b01e020048
  | 8, 0, 11 => 0x34700f01c020241e01200000c0f01c06bb4090780480000303c0735c060241e01200000c0f01809078040463c80000000d9d01c060641e011c000000303c072041e0d40470002400c0f01c064480907a0000000000c07008090200460000303c060241e0103204600000dd503c07018090780480000303c06025620784101200000c0f01c06026ec0780480002400ed603c070180907a00000d9d03c060241e0101180000000c0f01c170b01e011c0003c070180907886074048
  | 8, 0, 12 => 0x303c070182c0783501200000ef003c07018090780480000349c0f01c060241e01200003c07018090781d8d00480000000c0f0182c07804045c0000c0f01c06bbc090780480009c00c0f01c060241e01200045c0301c060241e28004800003bb80f01c060241e01200000c0701809079102800480000303c070183b0241e01200000de601c060241e2800480000346007018020241e01200003c0754c060241e0740480000303c53018090784101200009c0303c070182c078048
  | 8, 0, 13 => 0x303c8c084060241e0120009780303c07018090780480000000c0f01c0640c1e2e1c0000c0f01cb2018840780480000000c0f0d0060241e011c0000d9d03c070181e0f40480000303c0701809444a001200000c0f01cb2008090780480002400c0f0a0070180907a00000c0fbc80701809078048000002d82400c0f01809079c0000ef103c07018090780480000303c07018090780477a0007742400c0f01c060241e80000303c070180907aa60120000000303c070241e41c047
  | 8, 0, 14 => 0x303c070a4060241e012000001170a007018090780470026200c0f01c060241e01200000c0f01c21008090780480000003c07018090781d011c000000301c020241e2800470000303cba01c020241e01200000d4203c071c8090780480000009c0303c060241e045c0000c0f01c0640c090780480007e00c0f01c06024860120000907b00c0f01c060241e80000303c07018b90241e01200000c0f01c060783d0103280000303c073d4090783501200000c0f01c0602486bcc048
  | 8, 0, 15 => 0x34700f01c06024ff0120000000303c06024080101170002400c0f6d0070180907a0000000303c0754c090fc0470002700c0f01c060240801200000c0f01809078410103280000303c0701809218a001200000c0f1ac07018090781680000303c07230060641e01200000c0f01c06024190200480000303ded01c060241e01200000c0f01c020241e0116180000303c07018090780404600000c0f01c0643c090780480000303c8c018090792301200000d9d03c060241e104048
  | 8, 1, 0 => 0xf01c060241e0740410a0000900303c07018090783d80000f01c0605c090780402a0000900303c07019630241e80000000c0f0182c07841011c0000c0f01d1a01809078048000000000301c0606408011800090035080f01c060241e80000303c07018092181d0120000000303c060dc090780470007e00c0f01c170241e01200000c0f01c0228c090780480000303c07018090203501200000c0f01c020241e48c0480000301cf501809078a00120005c42400c0f01c060241e8
  | 8, 1, 1 => 0x7e00c0f01809078040460000000303c07018094540470000303c0701809078a901200003c07018090781d6640480000303e6001c060241e0120000000303c070641e0d40470000303c07018090b0860120000900303c070241e0d40480000000c070188b078a0011c0000c0f01c020241e0100a80000303c0701809079f401200003d2401c060241e0740480000303c070180907a9901200000d1c03c07018190780480008d00c0f01c060241e01200000c0f01c060247a218048
  | 8, 1, 2 => 0x303c0701af60241e01200000c0f01c060241e1040480000303c060241e2800404600000c0f2e8072e4090780480000303c07019120b01e0120000000303c070191216c0470000303c070180907a890120000900303c07018095881e80000303c072c8060641e01200000c0f01c060241e1000480000000c0f01c060203d011c0000dfb03c07018090780480000303ef501c060241e01200000c0f01c060241e0126d80000303c070241e0fc3501200000c0f01c06026f4078048
  | 8, 1, 3 => 0x303c07018190780458600000c0f018090781d0101180000303c0701af70241e01200000c0f9e007018090780480000000c0f0180902041011c0000c0f01c21018190780480000303cee01c060241e01200000c0f01c170242c0780480000000c0701819078a0011c0000c0f2e807018190780480002400c0f14c070180907a00000c0f01c06068090780480000303c0701809078042ba0000900301c060241e280048000f400c0f01c060241e0120000000303c070180920c047
  | 8, 1, 4 => 0x303c07018090780477e00000c0f01c060641e48c0480000303c07230060248601200000c0f01c0611c09078048002f900c0f01c060241e01200000c0f01c061b0090780480000303c060247a078040460001ec0303c070187a0780480007e00c0f01c060783d01200000c0f0a0070182c0780480000303c070a8060241e01200000c0f01c060241e7ac0480000303c072040907835012000be00303c07018090780480000301c060241e0fca001200000c0f01c060783d328048
  | 8, 1, 5 => 0x303c0701809bec1e01200000c0f82407018090780480000303c07be8060241e01200000c0f01c06448090200480000f01cb2018430241e01200000c0f01c061cc090780480007e00c0f018090784101200000c0f01e70018090780480000303c07018090795801200000d2703c07018095180480000303c070181e0f4a001200000c0f01c060241e0128480000303c060242c078040460001ec0303c070182c0780480000303c6b01c060241e01200000c0f4f80701809078048
  | 8, 1, 6 => 0xc0f01c0921835011c0000d2703c07008090780480011703c07018090781d01200000c0f01809078412800480000f01c060241e4401d0120002d80303c07018090780480002400c0f01c060241e0ca00000d1c03c07018092180480000303c070181e0f41d01200000c0f01c0605c090780480000303c070180907a0a012000090036740f01c060241e80000303c070241e0d54301200000c0f01c060641e0100a800003bf00f01c060241e0120008d80303c0701809078048
  | 8, 1, 7 => 0x303c8c018090780404600000c0f01c0240c090780480007b00c0f01c060240801200000c0f018091e81e1040480000303c07008b90241e01200000c0701809078a055c0480000303c07bf4060241e01200000c0f01cb201809218048000000900303c070182c079c0000c0f01c09078080d40480000303c060241e1041d01200000c0f0a007018090200480000000c0701809444a0011c0000c0f3b40701809078048000035080f01c060b01e01200000c0f01c060241e044b88
  | 8, 1, 8 => 0x303c070182c5881e01200000c0f01c020241e010118002ff00c0f01c060241e01200000c0f01c21018092180480000303c060242c0784101200000c0f01c06008190780480000000c0701809218a0011c0000c0f2e807018092180480000000c070180906408011c000000f01c020241e0740470029100c0f01c060241e01200000d9d03c07018091dc0480000303c0701809079600120000000301c2100809078047000034600f01c060241e01200000c0f01efe01809078048
  | 8, 1, 9 => 0x303c5301c060b01e01200000d4203c07018090200480000349c0f084060241e01200009c0303c070241e0d40480000303c0683009078410120000000303c070188f0240470000f01cf5018090781d0120000000303c0701809078167000034700f018090780404600000c0f01c020246a0780480000303c0702419078350120002340303c8c018090780480000301c0622c09078a001200000c0f01e95018090780480000303c072c8060241e10a00000c070180907808280048
  | 8, 1, 10 => 0x303cba018b90241e01200003cba28807018090780480000303cb2018090780404600000c0fb5007018090780480000303c070180907804c0200000cba31407018090780480011700c0f01c060248301200000c0f01e9a018090780480008d00c0f01c020241e0120000002400c0f01c060240870000303c07230060783d01200000c0f01c06024080f40480000000c0f01c060241e099c0000c0f0180907841b200480000000c0f0241e0d404045c0000c0f01c0602511078048
  | 8, 1, 11 => 0x301c060241e0d4a001200000c0f01e2e018090780480000303c2101809078040460000000303c07018540780470000303c0701809588080120000000303c5301809078117000034700f01c060783d0120000000301809078a00101170000303cba018090780404600000c0f01c020241e1000480000303c8c018090784101200009c0301c060241e2800480000301c0602419078a001200045c0301c06008090780480000349c0f01c060641e01200000c0f01c06024860100a8
  | 8, 1, 12 => 0x303c0701809079a501200000c0f0180907841aec04800003c040f01c060241e01200000c0f01ccc0241e2800480000303c0754c060241e0120003d00303c0700809078048000036740f01c060b01e0120000000303c070783d0d40470000000c0f08c060241e011c0000c0f01c0640c190780480000303c07008090784101200000c0f01809078040456180000303c07018b90641e01200000c0f01c090785b0d4048000241f80303c070180907a00000c2801c060241e010328
  | 8, 1, 13 => 0x30200c0f01c060241e01200000c0f01c060641e0101180000303c072c8060783d01200000c0f01c0643c190780480002400c0f01c060241e28200000d1c03c060241e1040480007f00c0f01c060241e01200000c0f01809079230101180000303c07018090798a0120000000f01c060641e0740470000303c0700809078042e200000c0f14c07018090200480000303c070182c078040ca0000000303c07018550780470002403c07018090781d01200000c0f01c060241e734048
  | 8, 1, 14 => 0xc070181e0f4a0011c0000c0f2e8070181e0f40480000303c07018430241e01200000c0f1ac07008090780480000303c0701a460241e0120000900303c07018090781d80000301c060241e16ca0012000c0c0303c07018090780480002000c0f01c060241e0120000000303c09078351040470000303c0701802024860120000000301c0611c090780470000303c07634060241e01200003c07018090783f0740480000000c070186c0241e011c0000c0fab00701809078048
  | 8, 1, 15 => 0x34340f01c060241e01200000c0f490070180948c0480002400c0f01c060242c07a00000e4403c07018090780480000000c0f01cf50b01e011c0000c0fc1007018090780480000000c0f0180907832045c000000303c07018090780470008d00c0f01c060641e01200000c0f01c060783d0116180000303e4201c06024080120000900303c07018091e81e80000303c07468060641e01200000c0f2c8060241e1040480000303c07084060783d01200000c0f0180907804028118
  | 8, 2, 0 => 0x34ac0f01c090783501200000c0f01c061c8090780480000349c0f01c060248601200000c0f01809078410116180000303c0701809020040ca00000c0f01c060241e9540480000303c07448090783501200003c07018090781d0115180000303c21018090784101200000c0f01c1700809078048000036740f01c060240801200000c0f01c06024d20780480000000c060241e104a0011c000000303c070cc090780470000303c070181e48c3d01200000c0f2e8060241e104048
  | 8, 2, 1 => 0x303c07330060241e01200000c0f0a0070241e0d404800003c180f01c060241e01200000c0f4900701809078048000f400c0f01c060641e01200000c0f018020241e0101180000000c0f01c060b008011c0000c0f01c060641e1040480000301c060241e281e50120000000303c070d8090780470000303c07018090780410a00000c0f01c060783d0100a80000303c070241e0d404b3a00000c0f018090792310404800003c140f01c060241e01200000c0f01c060241e430048
  | 8, 2, 2 => 0x7b00c0f01c09078350120008f40303c0701809078048000001f80f01c170241e011c0000c0f01c060241e012c380000303c060241e1040402a00000c0f4dc060241e1040480000303c070180907a4001200045c0303c07018090782680000303c07018090799901200000c0f01cea018090780480000301c0644809078a001200000c0f01c0640c092180480000303ea701c060241e01200000d1803c07008090780480000303c07018b90248601200000d2703c071cc09078048
  | 8, 2, 3 => 0x30a00701809078a00120000000350807018090200470000303c070181e0f6eb0120000000349c21018090780470000000c0f01c2c0783f011c001f80303c070182c0780480000303ca201c060241e01200003c0701809078080740480000303c6b01c060641e012000c200303c07018090780480000303c07018a60241e01200000c0f01c06024860101180000303c07c1c060241e0120000900303c07230060241e80000003c07018092181d011c000600303c070182c078048
  | 8, 2, 4 => 0x303c072c8090780410a00000c0f01c0605c190780480008d00c0f01c060248601200045c0303c23018090780480002400d1c03c070180907a00000c0f01c090783541c0480007b00c0701809078a001200000c0f0180907804045de80000303c070182c078a001200000c0f01c06025980780480000349c0f01809078040460000000303c070183b0240470000303c07018020783d0120000000303c07018095200470000303c07018091a88601200000c0f07c0701809078048
  | 8, 2, 5 => 0xf01c06024190781d01200000c0f018b90241e0101180000303c07008090788601200000c0f01c060241e0104d80000303c07018020481e01200000c0f01c060b01e0740480000303c0600809078410120000002400c0f01c090783570000303f0a01c060241e012000a0c0303c07018090780480000303c070241e0f43501200000c0f01c060241e0130980000303c0704c060241e01200000c0f01c060241e0444280000000c0f1ac061a81e011c0000d4203c070241e0d4048
  | 8, 2, 6 => 0x349c0f01c060783d01200000d2703c07018090784d8000035080701809078a0012000c340303c07018090780480007e00c0f01c06024080120000000301ccc0241e2800470000f01c060241e0d41d0120000000f018090781d0101170000303c0701809c301e0120000900303c07018098ac1e80000303c0701809078e50120000900303c072c8060241e80002703c07018090781d01200000c0f0180907a611040480000303c0640c0907804046000c2c0303c0701809078048
  | 8, 2, 7 => 0x303c070180907ac001200000c0f01c75018090780480000303de601c060241e0120000002400c0701809078a070000303c07c38060241e0120000900303cba01c060241e80000301c060241e0f4a00120003d00303c07018092180480000303c0702562078350120000000303c07070090780470000303c0754c020241e012000a902400c0f01c060241e8000001ec0f01c061e81e011c0000c0f01c062cc090780480000303c07018092184101200000d1803c0701819078048
  | 8, 2, 8 => 0x301c06008090780801200000c0f01c0640c1e0f40480000303c07018b90783d01200000c0f01f10018090780480000349c0f018090784101200000c0f01c06228090780480000000c0f01c0602546011c0000c0f14c070241e0d40480002400c0f01c060241e58600000c0f01c06024082800480000303c060246a0780404600000c0f01c0602486010b880000000c0f01c061581e011c0000c0fc3c07018090780480011700c0f01c060241e0120000900303c07084060241e8
  | 8, 2, 9 => 0x303c070181e0f40404600000c0f01c060247a0200480000301c060241e2813b01200000c07018095881e2800480000003c070181e0f41d011c0000c0f01c060266a02004800003c440f01c060241e01200000c0f1ac07018092180480000303c0701912078042e200003c07018090785b0740480000303c07018090201d01200003ecc01c060241e0740480002400c0f01c060241e48e0000000303c0701881078047000d600c0f01c060241e0120002340303c060241e010118
  | 8, 2, 10 => 0x303c07018170248601200000c0f01da0018090780480018500c0f01c06024080120000000f01809078410740470000303c6b01c064481e01200000c0f01c8c0182c0780480000303c07018090b00801200000c5301c060241e2800480000303c0700809079400120000900303c07018090780a80000000c0f01c062101e011c0000c0f019030241e1040480000000c0f01c780241e011c0000c0f018b90241e1040480000000c0f01c020241e011c0000c0f01f1201809078048
  | 8, 2, 11 => 0x31600c0f01c060241e01200000c0f01c020241e0104280000303c060246a07841012000c540303c07018090780480000303c060241e010112e200000c0f01c09078350103280000303f1401c060241e01200000f1303c07018090780480008d00c0f01c060783d01200000d9d03c070241e0d4048000f400c0f018090780404600000c0f01cf5018090780480000303c060241e1040404600000c0f01c060641e2180480000303c07018090793601200000c0f47c0701809078048
  | 8, 2, 12 => 0xf01c06448090781d01200000c0f01cea00809078048000034600f01c06024860120000000303c070b01e0d40470000303cc501c060241e0120002340303c060241e1040480000000c0f01c0622c1e011c005902400c0f01c060241e80000303c070242c0783f01200000c0f2e80701809078ce800003c5c0f01c060241e01200000c0f01d53018190780480000000d1801c020241e011c0000c0f4900700809078048000034700f01c060b01e0120000900303c079a0060241e8
  | 8, 2, 13 => 0x3a040f01c060241e01200000c0f01de8018090780480000000c0f01c06024ff011c0000c0f01c8c018090200480000303c072c8060b01e01200000c0f01c060783d1040480000301c060241e280040ca00000f1903c07018090780480000303e8001c060241e01200000d9d01c060241e2800480007e00c0f01c0639c1e0120000900303c07018020241e80000303c6b018090780404600000c0f01c06c6009078048000002340f230060241e011c0000c0f0180907804045df8
  | 8, 2, 14 => 0x37700f01c060241e01200000c0754c75018090780480011c03c3a01c060241e01200000c0f01c210182c0780480000303c070181e0f71b012000c680303c07018090780480000000c0f01c060641e011c000000301c060b01e2800470000303cba01c060b01e0120000900303c07018090780480000303c070180907aad01200003c2801c060241e0740480000303c07018090797e01200000c0f018170241e0101180000000c1f01c060241e011c003d00303c070181e0f4048
  | 8, 2, 15 => 0x303c07019c5024080120000000303c070181e24c0470011700c0f01c061581e01200000c0f01c060b01e48c0480000000c0f01c0902035011c000900349c0f01c060241e80000303c07019b90241e01200000c0f1ac070181e0f40480000303c060241e104042e200000dab03c0701809078048000034700f01c06024080120001ec0f01c060241e0740480000303c0701809078044f200000c0f0180907841010ae80000303c070182c078045860003d00303c060241e104048
  | 8, 3, 0 => 0x303c07018810241e0120000900303c07019030241e80000303c070182c0780402a0000900303c07018b90241e80000303d2401c060641e0120009782400c0f01c060241e80031d00c0f01c060241e01200000c0f01c0605c1e0f40480000303c6b018090784101200000c0f01cb2018090200480000303c07018190780410a000af00303c07018090780480000303c070180907b1c01200000d1803c060241e0101180000303c0701809b241e0120000000303c070189f078047
  | 8, 3, 1 => 0x303c07084060240801200045c0303c07008090780480007e00c0f01c09078350120000002403c07018090781d70000303f1f01c060241e01200000c0f01c020241e4400480000000c0701809020a0011c0003c07018090783d0740480000303cba01c060240801200000c0f01c060241ec780480000303c0754c060248601200000c0f01c060241e0115180002703c07018090780402a00000c0f01c022cc090780480000000c071d4060241e011c005080f01c060241e074048
  | 8, 3, 2 => 0x2400c0f01c060246a07a00003c07018090781da8c0480002700c0f01c060241e02a00000c0f01c0907835280048000034600f01c060783d01200003c2801c8c0180907804800003c840f01c060241e01200000c0f01c8a008090780480000301c060241e280045a60000000303c07018094440470000000c0f01c0907840011c000900303c07018090781180000303c0605c09078410120002f40303c07018090780480000003c07018430241e011c0000c0f01f2001809078048
  | 8, 3, 3 => 0x303df301c060241e01200000c0f01809078860101180000303c070241e0d41d01200000c0f01f2401809078048000242340303c070180907a0001f80301c060241e2800480000303c07019980641e01200003c07018095881e0740480000303c0701a030241e0120000000303c07018090e00470000303c07018090780433a00000c0f01c060241e55c0480000000c0f01c1a0241e011c0000c0fc8c0701809078048000f400c0f01c060251001200000c0f01c06c8809078048
  | 8, 3, 4 => 0x303c07018095b01e01200000c0f01c060241ec980480000000c0f01c730241e011c0000c0f01c06bb02c0780480000303d53018090780404600000c0f01cf5008090780480000303c070242c0783501200000c0f01c0622c0907804800003c940f01c060241e01200000d1c01c060241e0103280000f14c07018090781d01200000c0f01c091e81e0d40480000303c07018090200402a00000d1803c060241e1040480000000c0f01c0602486011c0000c0f01c060082c078048
  | 8, 3, 5 => 0x2400c0f01c060241e5c200000eab03c07018090780480000303c070181e2183d01200000c0f01c060ec2c0780480000303d2401c060248601200000c07018091e81e2800480000000cc501c060241e011c0000c0f01c09079740d40480000f01e10018090781d012000090f400c0f01c060241e80000303c07018092180410a0000900303c07018090784180000303c0701809c9c1e0120001fc0303c060241e0101180000301c060241e2801d01200000c0f01c060241e5b4048
  | 8, 3, 6 => 0xc0f0a4060241e011c0000c0f01f2a018090780480000303c070180907b2901200000eb403c07018090780480000303c0640c093481e0120006740f01c060241e0740480000303c070180907804ca200009c0303c07018090780480000303c07018020240801200000c07018090b01e2800480018200c0701809078a001200000d2703c070182c0780480000003ca201c060241e011c0045c0303c07018190780480002400c0f01c060241e2e200000c0f01c060641e440048
  | 8, 3, 7 => 0xc0f01c0606c1e011c0000c0f01c060241e24c0480000303c076e8060241e01200000c0f01c8c0241e0d40480000303c07019030b01e01200000c0f01c060241e5f00480000303c07018b90b01e01200000c0f01c170241e0104280000303c0701809078350120000900303c6b01c060241e80000303c0754c060783d01200000f2b03c07018090780480000303c060241e218410120000000303c060241e0101170000303c07018090797901200003c07018090781d010328
  | 8, 3, 8 => 0x349c0f01c060240801200000c0fb3007018090780480000f0a007018090780402a0002d82400c0f01c060241e80000303c060241e0101110a00000c0f0e807018090780480000000c0f01cb20241e109c000900303c07018170241e80000303c07008090783f01200000c0f01c060b01e0101180000303d53018090784101200000c0f01c060241e5d40480000003c070182c0781d011c000000303c07008190780470000303c070189f0241e0120000900303c0700809078048
  | 8, 3, 9 => 0x2700c0f01c060241e04600000c0f01c060241eb040480000303c07018090794c0120002340303c070182c078048000f400c0f01c060243f0120006680f01c060241e0740480000000c0f01c060783d011c000000303c060241e2a40470000301c8c01809078a001200000c0f01c34018090780480000000c0f01c060241e135c0000d1903c0701809078048000034700f01c090783501200000c0f490060241e0101180000303c073d4060641e01200000c0fcb00701809078048
  | 8, 3, 10 => 0x3c07018090201d011c0000c0f01c060241e8bc04800003cb80f01c060241e0120000000303c07018120780470000000c0f0180907841011c000011700c07008090780470000303c072c80907835012000090034600f01c060241e80000303c07019030240801200000c0f01c060241ecb40480000000c0f2e8b90241e011c0000c0f48007018090780480000303c07018b90240801200000c0f01c06448090116180023d00c0f018090780404600000c0f01c098341e0d4048
  | 8, 3, 11 => 0x303c07084090783501200000c0f01c060dc090780480000301c0600809078040ca0000000301c09078352800470000303cba01c090783501200000c0f490070181e0f40480000303c072c806024fe01200000c070191211c090780480000303c07018090200404600000c0f01c060783d010428000bd00c0f01c020241e01200045c0303c0701809218048000034340f01809078410120000000303c060241e010ae70000303c07019120252301200000d1c01c060241e280048
  | 8, 3, 12 => 0x303c0701a390241e01200000c0f01c064480907804800003cc00f01c060241e01200000c0f01809078040464e80000303c060241e1040410a0000900303c07018190780480000301cb201809078a001200000ed603c07018090780480000303c060241e1050c01200000c0f01c060241e0132f8000f400c0f01c060b01e01200000c0f01c060246a0200480000303c07018090794401200000c0f01c09078350116180000303c070182c0784101200000c0f01c060241e794048
  | 8, 3, 13 => 0xf01c060241e2801d01200000c0701809078a00116180000303c6b01c060b01e01200000c0f01c020241e0200480000303c070180907804b3a00000c07084060241e2800480000303c07cc4060241e01200000cba01c060241e280048000034ac0f01c060241e0120000000303c07008092180470000303c0701a3e0241e01200000c0f01c060641e0fc0480008d00c0f01c06024080120001f80f01c060241e0740480000303c070241e48c3501200000c0f490060241e104048
  | 8, 3, 14 => 0xc0f01809078112e1c0045c0303c060241e0101180000301c060241e48ca001200000c0f01d120d8090780480000303e8a01c090783501200000c0f01809079100101180000f01c060241e076cb01200000f3203c07018090780480000303c073d4060248601200000c0f0a00701809078048000002d80303c060241e011c0000d4203c0701854078048000034700f01c060241e0ca00000c0f01c09078350100a8001dd00c0f01c060241e0120000900303c0701809078868
  | 8, 3, 15 => 0xc0f01c720241e011c0000c0f01c0907835a080480000000c070180202408011c0000c7d03c07018090780480000301c060241e6b0a001200000c0f01c0602408010b88001271f40f01c060241e01200003c07018091e81e0740480012a00c0f01c060241e01200000c0f01c0605c2c078048000f400c0f01c06024080120000900303c0754c060241e80007b00c0f01c060241e01200000c0f01c06024081040480000303c070181e0f404c26000ccc0303c0701809078048
  | 8, 4, 0 => 0x303c07008090783501200000c0f01c06025620116180017100c0f01c060241e01200000c0fcd00701809078048000034700f01c062c01e0120000000303c020241e0101170000303db401c060241e01200000c0f01c066c8090780480000303c0701809078043b20003d00303c13018090780480002700c0f01c020241e01200000c0f3b4070182c0780480000f01c060242c0781d01200000c0f01c02024190780480000301c060241e2800402a00000c0f01c062041e0d4048
  | 8, 4, 1 => 0x303cf5018090780404600003c070180907a540740480000000c0f01c0606486011c0000c0f7cc07018190780480002400c0f01c06024860120000002400c0f01c060241e70000000c0f01c0602457011c0000c0f01c0658c09078048000034600f01c060b01e01200000d4203c07018090780480011700c0f01c060783d0120000000303c07330090780470000303c07018090790701200000c0f01c06079100f40480000303c0701809cd41e01200000c0f1ac0701809020048
  | 8, 4, 2 => 0xc0f01c020783d011c0000c0f01c060241e0283280000303cba01c063ec1e01200000c0f7e807018090780480000303c07008090785b01200000d2603c07018090780480000303c07cd8060241e01200000c07018020241e2800480000303c070180907aa301200000c0f01c060641e0200480000000c0f01ca60241e011c0045c0303c060241e1040480000303c07018170240801200000c0f01809079101040480000f01c069f8090781d01200000c0f01c060241e700048
  | 8, 4, 3 => 0x303c5301c060241e01200000d1803c07018da0780480000000c0f01c0602477011c0009c0307c07018090780480000303c07018090780472e00000c0f01f3701809078048000034700f0d0060241e0120000900303d2401c060241e80000303c0754c060243f01200000c0f01c06025a10780480000349c0f01c090783501200000c0f01c0602486c700480002400c0f01c060241e10a0003200303c07018090780480000303c07018095881e01200003c07230060241e074048
  | 8, 4, 4 => 0x303c0740c09078350120004700f01c060241e0740480002700c0f01c060641e012000ce00303c07018090780480000000c0f01c06078ca011c0000c0f01cb90241e0d4048000003d00f01c0602510011c0000c0f01c0602486c780480000303c070182c078860120000002703c07018090780a70000000c0f01c020481e011c000000303c020241e1040470000303c073d4060783d01200000c0f01c060241e7440480000f01c060241e0767d01200000d1803c0701809020048
  | 8, 4, 5 => 0x25600c0f01c060241e01200000c0f01d530182c0780480000303c07840060241e01200000c0f018090783f0101180000303c070241e0d52e01200000c0f01c09078350101180000303c0754c061681e01200000c0f3d4060241e104048000037700f018090780404600000c0f01c060641e0d40480000003c070241e0d41d011c000000303c060641e0101170000349c0701809078a001200000c0f01809078414d80480002400c0f01809078040460000007f00c0f01809078047
  | 8, 4, 6 => 0xf2e807018090781d01200000c0f01c060241e0103280000000c070080907808011c0000c0f01c060241ece4048000036740f01c060241e01200000c0f01c06760090780480000301c0640c09078a001200000c07018b90241e2800480000303c070246a078350120001ec0303c07070090780480000303c07009120241e01200003c072c8060241e0740480000303c066e409078040460000000303c0701809078ce70000303c060241e1060b01200000c0f9080701809078048
  | 8, 4, 7 => 0x303c070180907b3b0120003d00303c07019120240480000f01c060241e0740458600000c0f14c07018090781180002400c0f01c060783d01200000c0701809078a00101180000000c0f018093481e011c0000c0f01c060241e0123c80000303cb2018370241e01200000c0f01c060241e012e980000000d1c01c060241e0c9c000000303d240180948c0470000f01c21018090781d0120002340303c070241e0d40480000303f3a01c060241e0120000000701809078a0074047
  | 8, 4, 8 => 0x2400c0f01c060241e4420002340301c060241e2800480000303c070241e0d6890120000000303c060641e1040470000303c0754c060240801200000c0f01c060241e011e280002400c0f01809078410120001ec0303c07008090780480000303c07cf0060241e01200003c0701809079230740480000301c060246a078a00120000000303c070182c0780470000303c070181e0fc3d01200000c0f01c23018090780480000000c0f01c061681e011c0000c0f0a00700809078048
  | 8, 4, 9 => 0x33e00c0f01c060241e01200000c0f01c060b01e0104280002700c0f01c060248601200045c0303c07298090780480000303c07564060241e01200000c0f01c0907835010b880000303c07018090648601200000d9a03c07018090780480000f01c060241e0740402a0003d00303c070241e0d404800003cf40f01c060241e01200000c0f018090783f1040480000303c070241e0d44101200000c0f01c060241e010d380002445c0303c070180907a00009c0303c0706809078048
  | 8, 4, 10 => 0x301c060241e104a00120000000303c07018da0780470000303c07008090783d01200000c0f01809078080101180000303c07019120641e0120000000f0e80701809078047000035080f01c020241e01200000c0f01c06024860d40480000303d5f01c060241e01200000c0f01c060241e0c8118002bc00c0f018090784101200000c0fd0007018090780480000303f3f01c060241e0120000000303c06024860101170000303c06026c90784101200000c0f490070182c078048
  | 8, 4, 11 => 0xf01c06008090781d0120000900303c073d4060241e80000000c0f04c060241e011c002d82400c0f018090780480000000c0f0180907811109c0000c0f2d007018090780480000303c0701809078045a600000c0708406008090780480000000c0f01c064941e011c0000c0701809078a0010b880000000c070181907808011c0003c07018098d41e074048000f400c0701809078a00120000000303c07018090200470000303c6b01c09078350120000002400c0f01c020241e7
  | 8, 4, 12 => 0x303c07018090200410a00000c0f76c0701809078048000031ac0701809078a001200000c0f01e2d01809078048000034600f01c060244401200000c0f01c02025620780480000303c0701809078041c600000c0f01c0640c1e010b880000000c0f01c062183d011c000000303c070183b0b00470000303c0701809078ca01200000c0f01c170241e0d40480000303c2801c060641e0120000600303c07018090780480000303c07008090481e01200000c0f01c06d0409078048
  | 8, 4, 13 => 0x303c0701809078a001200009c0303c070181b0780480000303c060241e0d4040460000000303c06024861040470010500c0f01c060241e01200000c0f01c0602486cb40480000303c5301c020241e0120005d80303c07018090780480000303c070181e0203d01200009c0303c060241e0101180000303d2401c060240801200000c0f01c06024865300480000303c0602419078040460001ec0303c07018190780480002700c0f0a4060241e0120001f80303c0701809078048
  | 8, 4, 14 => 0x303c07d0c060241e01200000d4203c07018190780480000303c070180907a6a01200045c030a007018090780480000303c07018090781d01200049c0f01c060241e0740480000303c070180907acb01200000c0f01809078081040480000000c0f01c06078e3011c0000d2701c21018090780480000303dba018090780404600000d1803c070241e0d404800003d080f01c060241e01200000c07018170241e2800480000000c0f01c060782e011c0000c0f01c060783dc98048
  | 8, 4, 15 => 0x303c070181e0f43501200000d9d03c07008090780480000f01c0640c090781d0120000000303c060783d010117000034600701809078a001200000d8403c07018090780480000f01c062e4090781d0120000900303c07018090783f80000303c07019120248601200000c0f018090785b0101180018200c0f01c060241e01200045c0303c070182c0780480002700c0f01c060783d01200000c0f1ac070186a078048000000900303c0701819079c0000c0f01c060b01e440048
  | 8, 5, 0 => 0xc0f01c06065620780480000303c0701a0c0241e01200000c0f01d53019120240480000303c07018090797401200003c07018090781d0101180000000c0f01c0639c1e011c0009c0303c060241e1040480000303c0701809d141e0120000000303c07018095300470000303c070181e0f49301200000c0f018090641e1040480000303c0700809078040ca000d100303c07018090780480018500c0f01c060241e01200000d9d03c071e009078048
  | 9, 0, 0 => 0xc0f01c060241e0101180000f01c060241e07404700c0f01c0640c0907804800c0f01c062e40907804800d2703c070180907804800c0f01c060080907804800c0f01c060241e0100a800c0f01c060241e48c04800c0f01c060241e01161800c0f01c21018090780480000301c060241e28004700c0f2e8070180907804800c0f01cb2018090780480000303c070241e0d404700d1c03c070180907804800c0f01c8c01809078048
  | 9, 0, 1 => 0x303c070080907804745c0303c070180907804800c0f01c060241e44004800c0f490070180907804800c0f01c060241e0104280000303c070180907804700c0f01d530180907804800c0f01c060241e21804800d1803c070180907804800c0f01c0605c0907804800c0f1ac070180907804800c0f01c060241e010b883d00303c070180907804800c0f01c060241e1040482340303c070180907804800c0f01c060246a078048
  | 9, 0, 2 => 0x1ec0303c070180907804800c0f0a0070180907804800c0f01c06448090780480000303c060241e1040470000303c070181e0f404700c0f01c060241e16c04800c0f01c060241e0d40480000303c060241e01011709c0303c070180907804800c0f01c060241907804800c0f01c060241e0200480000303c070180921804700c0f01c060241e0fc0480000303c07018190780470900303c070180907804800c0f01cf501809078048
  | 9, 0, 3 => 0xc0f01c060242c07804800c0f01c060247a07804800c0f01c060241e07404800c0f01c060241e2800481f80303c07018090780480000303c07018090200470000303c070182c07804700c0f01c060241e01032800d9d03c070180907804800c0f14c070180907804800c0f01c06025620780480002400c0f01c060241e700c0f01c060241e0f404800d4203c0701809078048
  | 10, 0, 0 => 0x303c0701809078047
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 44
  | 5 => 54
  | 6 => 74
  | 7 => 84
  | 8 => 94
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
  | 0, 0 => 0x7f807ffcffc1ffc7f8380fe1c1e1fc0f80c7f0ff9f1980000000000198a0007ffbffffffffffffc0000000000fffff80000000fffffff800380001c1e0000380c0001f9f1980000768000198a0007ffc00001fe01fff00000000000
  | 0, 1 => 0xffc007fff8000fffe0007ffc66cd401db9b68662e6abfff1e0000e0700001e0c000000380001c1e0000380c00000001980000768000198a0000003ffffe0000000000000000001e3c60e0778e31e0de3379786600001da000066280019f9
  | 0, 2 => 0xe03f800000000e031fc3800078f19fe1dfffc0000000000000007f807ffcffc1ffc7ff800f01fe01fffc000000000000000000066d8ffc1ffc678000000000000000000001e1e000007f807ffc0000000000000fc00001e00c0007e0fe1e
  | 0, 3 => 0xffc007fff8000fffe000000066cd401db9b68662e6ab9f9000007fffffff00000007fff80fe00001e00f80c7f0fe1e1e3c60e0778e31e0de33000380fe1c1e1fc0f80c7f0e0001e0000e0700001e0c000797bffffe0001e00ffffffffe1e
  | 0, 4 => 0xffffffffffffffffffff8003ffffffffe00000000000000000007f800000000000000000000000000003ffffffffff000007f800000ffc1ffc7f838000000000003ffc7ff0000000007f800000ffc00007f8000001ffffffffffffffffff
  | 0, 5 => 0xe00007ff87ffc0000000000387fffc7e3ffff87cfffe1a1e03f870787f03e031fc3fe0000f000001e00c000780de1e00330007066da0001982e667ff001fffe0003ff00001fe0000007f807ffcffc1ffc0003ff00000000003fff8000000
  | 0, 6 => 0x7f807ffce001fc07e0000fc001c1f80c0007e0ff9f1fc078f8780fc1fce03c018000001fe01fff3ff00001fe0e03f870787f03e0300007e7fff001fffe000000000000001e3c60e0778e31e0de337903870e639e3e38078cf8c3e41
  | 0, 7 => 0x330007066020001982e66400001fffffffc0007ffffffe1c39f1f8871ce1f21cc868780001fffe000380c0001fff19bf50076fedb198bfabffffffffe00000003fff80000001980000768000198b9a867e799ffffe25ffff99d7ffe606
  | 0, 8 => 0x1f8000e7780001f8e0007ffc78f180019830878378cd8580000000000000ffc1ffc678066cc001db9808662e60b9f9fffff80000000e031fc3800380fe1c1e1fc0c0000000000fffff807f8003003e003807c7fffe3e1ffffc7f3fffe060
  | 0, 9 => 0x7f8003ffc1ffc007c7f01e3e1e03f07f380f1fffffc007ffffffc0000000000380fe1fe01fff380c7f0e0001fbf7000000001f8ffbb800380fe03fe003fc7fc00fe07f1e3c60e0778e3000000078787f0003e1e00007f38001e7e
  | 0, 10 => 0x19b350076e6da198b9aa800078f18381c000078378cde5e1e0000e0778e01e0de30797878c10381d83087836089e5efffffffffffffffc1ffc7f83ff001fffe00000000000000e03f800000000e031fc3800000ffe0001fffc0007ffffff
  | 0, 11 => 0x67328ff166260645996e66400f000001e00c000780c00019b350076e602198b9aae7e40000001c000000000001f9f18304000660c21809822616060f100019e30c602788de5e00330007066020001982fe7c0000001c0000066000019f9
  | 0, 12 => 0x19800007680000000000666478000000000007830001e1e1980000768000198b9aae7e478018381c038078300c1e5ee00007ff80000e0300007e7f9932a00259b6466d66a59e6003300076e6da0001982e7e478f18381c000078378cc000
  | 0, 13 => 0x1fc07f0787f031fce03c7e7c00001fe01fff066000019e01f800007680001f8e00067e7ff001fffe000380c0001f9f1e3c67f877fffffcdfff7ff8000003801e38078078c1e4019b000076e002198b80267e7ff001fffe00000007ffe000
  | 0, 14 => 0x19b040076e0c2198b82267e46600001db9800662e6019f9f9800707e8000f9ba0007fff9932bfe25ffff99d1954606e000070787f00e031fc07e7f80cc1c1e1980b80c660bf9fe0000707800000000000000066cd401da0008662800b9f9
  | 0, 15 => 0xfffff807f8003ffffffffffffffffc1e1fc0fffffffff9fffc0000000000ffffffc000000001fe01fff38000001f80fffff8e0778e3ffffffff97878f180000000078378cc000e1cfbf1f89f3de1f27dd868780f01c1e1e00f80c780df9f
  | 1, 0 => 0x7f800000ffc00007f839932bfe24649799d1954606ffc0000000000fffe000000078f18381de38c000780de1e19b3500768000198b9aae7e780fe1c1e0000380c7f0e0001ffc78f87f8ff1fcfe3f79f8000000001ffffffffffffff
  | 1, 1 => 0x1fbf70076e6da1f8ffbbe7e466cd400198308662e6ab858fffffff807ffcfffffffff800000000000003ff07ff00001e3ff8e077fff1e0dffff97bfffffffffffff80c0001f9ffffff807f8003ffc1ffc7f8380fe03e1e03f380c7f0e060
  | 1, 2 => 0x19b357f891925198b9aa981860f000019e00c602780de5e000007ffffffffffffff80007f01fc01ffc03803ff01f80e003870780700e0301c08607ffffffffffc0c0000000000ffffffffffffffffffff878466f0001dbe00c662f80dfff
  | 1, 3 => 0x1fbf70e0778e31f8ffbbf97866cc001db9808000660b999fffff807fffff003e003807fffffffffe0003ffffffe000e03f870787f03e030000000078001fe1dfff0000000000019bf500007edb198bfabfff800c00000180080006009e1e
  | 1, 4 => 0xe000070780000e030000060780fe1c1e0000380c7f0ff9f18304000660c21809822797800ffffffe00000007ffffffe000000000000e030000000380fe000000003ffc7ffe0001e0000e0700000000000787800ffe0001fffc0007ffe000
  | 1, 5 => 0x787bffffe01fe000c0000000000003c0007078030001e037e7f99ffffe25ffff99d7ffe0001e0398e07071c1e0c1ccf97878f180000000078378cde1e000007f807ffc19819a8678000cc001c19808660660b9f9
  | 1, 6 => 0xffc007fff8000e030000000000001fe01fff3ffffffffff1ffff8f87ffff1fcfffff9fb80001ffe1fff3ffc7ff1fff0000070000000e0000007e03fffffffffffff80c7f0ff9f000007f807ffc1e00000790078f18381de38c7830001e5e
  | 1, 7 => 0x19b350076e6dae674655181800cc000000000000660be1effffff0780000ffffffffe7c00001fe01fc03ff07ff1fe01e3c60e0778e31e0c000000380fe1ffe1ffffffc7ffffff0000070007f00e001fc07e0078f18381de38c0000000000
  | 1, 8 => 0x18000000600001808000797800000380000007800001e5ee00007ff80000fff00007ffc66cd401da0000662e6aa000e000070787f00e0300007e7f8001fc1e003f380c00f1f9fffc0000007ffffffe00000007f01e3e1e03f07f380f1e7e
  | 1, 9 => 0x67ff8f817fff0645fff800380fe1ffe1fffc0000000000e64fbff891f3de6747dd981b80fffc1e1ffff80c7ffff9ffffff80000000e030000000387001c7e2000387c80001a1e1c39f1f8871ce1f21ccfffc00ffe0001ffffffffffffff
  | 1, 10 => 0xfe0007e7f0000fe3c0007f7fffffe0019830bfffffff8581e0000e0700001f8c0007ff866cc001db980866280019f9ffff87fffff030000000000000001fe01fff078078c1e40e07fff1887fffe071fff800380fe00000000380c7f0fe1e
  | 1, 11 => 0x1fc078f8780fce031fc3fe7c78f18381de38f87c87321a1fffffff800000fffffffff8380001c1e0000380c0001f9f18304000666da19899aa67e078f00381de00c783780de5e01fc18180f81f01c3e0f78f8660000000000066280019e0
  | 1, 12 => 0x1e3c6000078031e0de33787be1c33c639871be1e6199858003ffffffffff0001fffffff80fe00001e00f80c7f0e000ffc3fffff87fcfffe1fc878400001fe01fff000f800e01f1e3c6000078031e0de330003ff001fffe0003fff80001e1
  | 1, 13 => 0xffc0fffff87fcfffe07c0787ff001fe000003fff8001fe0003c07f807fffffc1fff7ffbfffffc1e1fc0c0000000000ffc00007ffffc003fffc007ff8f19f9fde38ff8f78cdfdf1e3c671f8871c1e0de33068466cc001da0000662e60b9f9
  | 1, 14 => 0xe000000000000e030000787bffffe000000000000001ffffe3fe7e7f7fe3fe3dff3ff7fffffe01db9b6bfffffff9f9000000e0078e01e01e30797b9933ffe2467f799d19f460619b3500000000198b9aae78380fe1c1e1fc0c7f380f0060
  | 1, 15 => 0x19b350076e6da198a00067e466cd401db9b68000660b999fffffff807ffc003e003ff8000ffffe00000fff0000ffe0003c00e0078e31e01e3379787ffe03e1ffc0c7f3ff0e060e03f870787f03e031fc3860400001fe000003ff07ff0000
  | 2, 0 => 0x1fc000f8780001fce000018000ffe0001fffffff8001fffffffff0787f03fffffff80007ef1801da00007e3f8cd9f9fffffffffffff1e0de33797bff001fffe0003fff8001fe01e3c60e0778e30001e03000066c1001da0000662e0899f9
  | 2, 1 => 0x1fb350e77e6da1f8f9aafffc7ff1e381de38c7f3f8fde5efffffffff8003fffe003ffffff00001fe000000f800001f198ca80769925198a65567e47f33e3e1e67f47f399f4060003ff80007fff0001ffff87866cd401da000066280019f9
  | 2, 2 => 0xfffffffff8000fffffffffffffffe00000003ffffffe00019b35000066d8198b9aae783ffcd5fffffff800000000001fc078f87ffff1fce03c01807efdc39dffbec7e3feeffff19bff8076ffff198bfffe7e466cd400000000662e6aa000
  | 2, 3 => 0x1e3c67f877fffffc1ffc7f83870e7c7e2000387c87321a1e03f870787f00e031fc3fe7fffffffffffffffff8001fff1e3c60e077fff1e0dfff797bf8fe1f9fdfc0ff8f7f0ffdfffc007f807ffcffffffc7f83fffe1fffffc0ffffff0ffff
  | 2, 4 => 0xffc007ffffffcffffffc7fffffffffffe0003fff8001fff1e3c60e077efb1f8dfbb7ff866cd5ffdbfffbff2fffbff900000000066d819819a8678380321fe20649799c19546061e3c60e0778e31e0de337fff80fe1fe01fff3ffc7ffffe0
  | 2, 5 => 0xfffffffffffff0000000000066014001a036066280a00601fc07ffff87fc1fce03c078780fe1c1e1ffff80c7ffff9fffc07ffff80fcfffe03c7ffc7f01e3e1e03f3ffffffffffe03faf0787f27e031fd7fe7c00001fe01fff3ff37ffdffe
  | 2, 6 => 0xffffff07fff03e03ffc3fe7f80fe001e0000c00c000e01f000000000000019800006783ffffe01fe000c002800a01918334007666c218099a2e767870e601e20003ffffffffffe03f870787f03e031982fe7f80fffc1e1ffff80c7f0ff9f
  | 2, 7 => 0xe03f870787f03e031fc3fe7fffffffffffffffff8000000fffc600000000fffffff0003e6ff5c1fbff6c0000000000003c6000078e30001e330003ffffe01fe000c00ffffe01f1fc078f8780fc1fce03c000066cd401dbfff8662fffb9f9
  | 2, 8 => 0x1e3c60e0700031e0c00379786600001db9b60662e6a19f9ffc02ffff8024fffe0147fffffffe01fffffc00ffffe01f1e0060e0700e01e0c0300103ffcd5ffff9b6bfffe6abfffe03f870787f03e031fc3fe7c0000001c000000000001999
  | 2, 9 => 0x78000001e00787800001fe01fff00007ff0000ffc07ffff8000fffe03c7fff99001fe24000399d00006061e3c60e077efb1e0de33797b80cc1c1e0000380c660bf9ffffffffffffff003e003800000cc001c19b6866066ab9f9
  | 2, 10 => 0x3f800007f030001fc380000000000000003ff37ffdffe000007f807ffcffc1e307f83ffffe00000003ffffff0000f9bfd707effdbf9bbfebffffff001c1fa0003fff8001fff000007fffffff0000000000066cd401db9b680000001999
  | 2, 11 => 0x1e0007f870000ffcc0007ffbffffe01fe000f99f995e61f19b35000066d8198b9aa800380fe1c1e1e00f80c7f0ff9f003c0000078031e0de3379787f01ffffffffc0038001fffffff87fffff03e031fc3fe7f80fe1c1e1fc0c000660b999
  | 2, 12 => 0x1ffc78f87f8ff1e0de33797b99f2bfe25e49f99d795de1ee64c27f891821e674611181b80fe1c1e1fc0fffffffffff0000000000000e031fc3fe7fffffffffffffc662e6ab9f919b350076e6da000000000001900a3e0400901910050000
  | 2, 13 => 0xe000070780000e031fc3fe7fff001fffe0003ffc0001ffffffffffffffff198b9aa8003ffffffffffffc78078c1e40e03f870780003e030003fe7f870e1c7e21c0387c87021a1003ff80007fff0000000000380fe001c1f80f80c7f0ff9f
  | 2, 14 => 0xe1c39f1f8871ce0301c08607ffffffffffc0fffffffffffe0408f1880104e0700440003ffffffffffffc7f380f0060003ff80000003ffffffffffc7f01e3e1e03f07f3800006019b350076e6daffffffffffc0000000000000662e6ab9f9
  | 2, 15 => 0x66d819819a867800032a000064940001954000e033070787f02e031fc2fe7fffffffffffffc66066a19e0ffc0fff8f81fcfffe07c0183ff001fffe0003fff8001fff0000000000000003e003807ffffffc1fbff6c0000000000
  | 3, 0 => 0x3c6000078e30001e33787800001fe01fff3ffc7fffffffffff80768000fffffffe7e7fffe1fffffc0ffff8001fff1f8000e0700001f8e000797bffffe0001ffffffffffe000e64caff801924e674655180000001fe01fff06006081840
  | 3, 1 => 0x1fc078f8780001fce03c018380001c1e1e00380c7801f9ffe3fe0e0778e3fe3dff3f9787f0183e1e03807f380c0060e03f870787fdbe031fc3fe7c07006060200700708030020fffffffff9927003e003987c78f18381de38c7837fffe5e
  | 3, 2 => 0xfffff807f80031ffe03f81fc00fe00001fc0c0007f0fe1e1e3c60e0778e31e0de33797bffffffffffffc00c80020011e3f70e077efb1e0dfbbf97b81fe3c7e1fc1f81c7f1ff9f000007fffffff00000007ffc00001fe01ffffff07ff1fe0
  | 3, 3 => 0x1e3c78e0778ff1e0de3f797b80c01c1e1800b80c6009f9ffffc67ffff8e3ffffe337fffff001fffe00007830001e5e19805007680d8198a02867e7ff001fffffffffff8001fff000007fff800000000007fffffffffffffffc7830001e5e
  | 3, 4 => 0xffc08ffff8104fffe0447fff9902bfe24049399d0150000003ff800000000001fff8000000000000000399d1954606ffc007fff8000fffe00067e7ff001ffe00003fff8001fff19b357ff6fffe198b9aae7e7e6fe1c1fbfc0fe6eff0ffff
  | 3, 5 => 0xfffffffffffff000e0000000000e600001c700000732000e03c000007803e031e03787bffffffffffffc0007ffe000fffc07ffff803ffffe037ffc78ffe381dfffc78378cde5effff800000000fffffff8003ff001fffe0003f8f0001fdf
  | 3, 6 => 0x7f807ffce001fc0000000001fe01fff3ffd7ff5fe6003c0000000000001e0378780000000000003fff8001fffe03fd70787fdbe031febfe7ffffffffffffff80c7f0e000003fd00007fdb0001feb8003ff001fffe0003fff8001f9f
  | 3, 7 => 0xe1c0071f8871ce1f21cc068400001fe01fff3ffffff1fff19b350076e6da1f8ffbbfffc7e001ffde0003ff38001fff1e3ff8e0778e31e0dffff97b80fe1ffe1ffff80c7f0ff9f1e3c67f877fff1e0de337978000003801e3800000000000
  | 3, 8 => 0x1ffc60f87f8e31fcfe3379f80000001c19b6066066a19f91fbc60e77f8e31f8fe337fffff001fffe0003fff8001e5e1e3fe0e077fe31e0dff3f97866cde01db9bf8662e6fb9f9fe0007fff0000fffc0007fffffffffffffffc00f800ffff
  | 3, 9 => 0xe03f870780000e0300007e7c00001fe01fff07e07ee1fe00000000000000e1f21cc86847efdc00000003ff3fffe000fe3fe7e7f7fe30000000000000001fe01fff00007801e00fffff80078000fffffff800380cc1c1e1980b80c0001f9f
  | 3, 10 => 0x19b350076e6da198b9aae7e400001fe01fff3ff2fffbff9ffc007fffff00fffffc07fff80001c1e0000380c7f01f9ffffff8e77fefb0000000000079f1a3e1de39c79378dde5efffff8fff80ff1ffe03f81fc00f000001e00c0000000000
  | 3, 11 => 0x70007f000000000000000001fe0000000000000000ffc007fff8000fffffffffffff001fffffff3fff8001fff19b3500000000ffcbffe80007fcde01db9b687f3e6fb9f9003f070707f03e001fc3fe7ffffffffffffff8007f01f80
  | 3, 12 => 0x1fbf70077e6db198f9abe7fc00ffffe01ffffff07ffffe00000000007ffc0001ffc000078000381de38c7830001e5ee03f871f8ff1fe031fc3feffffffe381de38c0000000000ffc000e778000fffe0007fff80fe1c1e1fc0f80c7f01f9f
  | 3, 13 => 0x1e3ff8e0778e31e0de33f97be6ff400000003ffefffe000198007ff68000ffca0007fe400001fe01fff3ff066a1fe0000000000000000000007ffc00001fe01fff07f000f0060000007ff87fff00000007ffff8ff800000003f8f7fce000
  | 3, 14 => 0xe1c39f1f88104e0720448007ffffe01fe000c00f800ffff1ffff8f8780ff1fce03f81800001e000003f000000f00001e0007f877ffcffcdffc7ff866ffe01db9b6c662e6af9f91fc000f8780fc1fce03c018066cd401db9b68662ffff9f9
  | 3, 15 => 0xe1c3171f88618e1f2188868400fe00001fffc0007ffe000e0408ff891925e070044181b870e7c7e21c7387c80001a1ffc007fff8000ffffffc7fffff001c1e00003fff8001f9ffffff80000000ffff9aa80039932bfe24000399d1954606
  | 4, 0 => 0x1e3c60e0778e31e01e307903ffffffffffffc000000e000fffff80000003fffffff800000001fe01fff3ffcfff3fe1e03f870007f00e031fc3fe03e6ff5fffbfffc0000000000000007f807ffcfffffffff8000001fe01fff3f807fc1fc0
  | 4, 1 => 0x7f897ffdffc1ffc7f9bfff19fffffffc00000000001ff378ff7e6fe1fcf9bee7e7ffffe39ffe38c78ff8cfe5f1e3c600070003000c0030078000000001fffc0000000000e03f87ff87f03fff1fc3ffff81023c7e21c7381c01101a1
  | 4, 2 => 0xe03fff0787f03e031fc3fe7c00f003801e38c000780de1e1fc078e0700e01fce03c01007ef1c381fe3ec7e3f8ede7e000007fffffff1fce03c7ffffffffffff9b680000000000000007f807ffcffc0000000380fe1ffffffff80c7f0ffff
  | 4, 3 => 0xfffff80768002003e003806780001c1e1fc0f80c0001f9f000007f807ffc00019806603ff001fffe0003fff80f1fff000000e007ef8ffc1ffc7f807fcde01df9b68663e6ab9f91e3c60f8778ff1fcde3f79f800001fe01fff078078c0000
  | 4, 4 => 0xffc007fff8000fffe0007ffc0000000019b600000000000000000f8780fc0000000018000f000001e00c0000001e1ee03c070787803e0300007e7f80fc1c1e1f80f80c7e0ff9fe03c070787f03e031fc37e7f80fe1c1e1fc0f8007f01f80
  | 4, 5 => 0x1fc07ffffffff1fce03c7ffc00001fe01fc03ff07f01fe0f9b35707ee6daf9bb9aafffc00001fe01fff066066a000000000000000001e0de33797bff001fffe00007e38001ffffffffffffffff1e0de33000380fe1c1e1ffff80c7f0ff9f
  | 4, 6 => 0x1fc078f8780fc1fcffff8183ffffe00019b63fffffff9e019b357fffffff198b9aafffc0000001db9b6800000019f9ffffffff87fff000000000007efddffdffffc00000000001e3c60e0778e31f8ffbbffffe6001fffa0003ffe8001fff
  | 4, 7 => 0x7f807ffcffc1ffc790000cc1c1c1fc0b8007f0bf99fffffff807ffcfffffff800000000000000000000000000000007f807ffc00000007f8000cd400019b6800066aa0001e3f60e777ee31e0dfb3ff7c66ffe01dbfffc662e6ab9f9
  | 4, 8 => 0xfffff80000000fffffc38000000003801fbe07e07ee1fe0e183970788718e1b21c88687fffe1fffe0003fffff0ffff000007fffffff00000007e7c66001ffdbfff3ff2fff1ff91fc0780078000fffffffffff870e601e2000000c8002001
  | 4, 9 => 0xffc07ffff8000fffe0007ffc0000000019b600000000000fe3fe00000000fffdfff800078f183e1fe3fc78378cde7e003f700007efb0001fbb800380001c1e1980380c6601f9f19bfd0076ffdb198bfebe7e40000000019b63ff07ff0000
  | 4, 10 => 0xfff1fffffffffffe381c0003fffffffe5e003ff8000000300000038003ffffffffffffc0000001fff003ff80007fff0001fc3800066ffe01db9b68662ffff9f9e000070780000f9b00007fff80fffc1e1fc0f80c7ffff9f
  | 4, 11 => 0x3c000007e030001f837e7bffffe00000003ffffffffff000007f8919250000000181bffffe000000007e3feee00019bf70076fefb198bfbbe7e400001fffffff00000001fffe64caff891925e030641181878f3a381de79c78379dde5e
  | 4, 12 => 0x7f807ffcffc1fffff8000001fe01fff3ff07f01fe0000007fffffff00000000003fffe1fffffffc00000000001e3c60e0778e31fcfe3f79fbffffe381de38fffffffe000fffffffffffff003e003807f80fe1c1e1fc0fffc7ffff9f
  | 4, 13 => 0x7f807ffcffc1ffc7ffc66fd40001e00c662feafe1efffc67ffff8e300000000003ffffe00000003e6effae000ff8007e7f8000ffbe0007fffffffffffffffc66280019f9fffff80000000ffffe3300000000000000003ff07ff1fe0
  | 4, 14 => 0x1e0000e0766d81f8d9a87ff86600001db9b6066280019f91f8070e0780f81f8e0380183ffcd400000003ffffffa0001e3c600077803000de0378787f01e001e00000038000000e03f870787f030001f83fe7ffffffc1e1fc0f80c7f0ff9f
  | 4, 15 => 0x198000076e6da198a00067e478f19fffffffc78378cdfff000000e0778e30000000797bffffe00000003ffc7ffe00019b350076ffff198b9aae7e7ffffe00000003f8f7fce000003ffffffffff0000003ffff80fe1ffe1ffffff07ff1fe0
  | 5, 0 => 0xe03f870787f03e031fc3fffc00001fe01fff3ff3fff1fe0e64caff891925e6746550003ffcd5ffff9b680000000000fffff8f8780fcfffffff81807f01e000000007f380f0000fff357fff8000ffff9aaffffff00001da0003fff80019f9
  | 5, 1 => 0x1e3c60e077fff1e0de33797bff001fe1c0003fff8001ffefffff80000000fffffff818380fe1c1e1fc0f80c780df9f000007f8066d8ffc1ffc7f807f01ffe1ffff3ff3fff1fe0000000f8000fc1fc003c0183ffffffe1dfffc0000000000
  | 5, 2 => 0x1e0000e0778e01e0c000797bffffe01fe000c003000c01efffffffffffffffc1ffc000078000381c000078378cde5efe3fe7fff7fff00000000003ffffffffffff00000000000ffffffffffffffffffffff83ffffe01fe000c00f800001f
  | 5, 3 => 0xe1c39f1f8871ce1f21cc80000000000000003ffffff1fff000007f807ffcffc1ffc7f8000f000001fb6c6607eadffefffff807f8000003e003807ffffffffffffffff00001fe000000000000001fce03c018000001fe01fff3ff07ff19e0
  | 5, 4 => 0x19b350076e6daffcbffee7e400001c7e21c7000000001a1000007f8078e0ffc1ffc7f8078f18381de38fffffffffff0000070787f0300000007e7c66cd401db9b68662e6abfffe64c87f891901e674641181b80fe1c1e1fc0f80c7ffff9f
  | 5, 5 => 0x1ffff8007ffff000ffff800000001fe01fff3e607fa1fe000000007f80030000000007fff001fffffff3ff07ff1fe0fff307fffe602ffff982ffff80fe1c001fc0f80c7f0ff9ee03f800706602e031fc3e6647f0fe3e1e1ff07f387f2060
  | 5, 6 => 0x3ff80007fff0001fff8003ffffe01fe000c00f800e0001fb350e0700001f8f9aaf97bfff19fffe0003ffff8cdfff0000070007fd8ffc1ffc7f8000ffe0001fffc7f3fffe06000000000000000001fff800066cd401db9b687f3e6fb9f9
  | 5, 7 => 0xf9800707e8000e0300007e7f80fe1c1e1fc0f80c7f0fe1e000007f807ffcffc1ffc7e03ffffe01fe000fffffffe01ffffff80000000003e0038003800e1c7e01c7387c07321a1ffffffffff8e300000000003ff001fffe0003e6e8001fff
  | 5, 8 => 0xe03c070780000e031e037e7c0000000000003ffffffffff1fc050f8780d81fce028018380ff9c1e1ff8f80c7fcff9f1fbf70e77fefb000000000007ff1e381fe38c783f8cde5effc007fff8000198a00067e79932a0024000400d0004006
  | 5, 9 => 0x19b35007fe6db198b9aae7fc7f01e3e1e03f00000000000e1c39f0780700e1f21cc860400001ffffffffff07ff1fff000007f807ffc00000007f8000f00381de38c000780de5efffff807fe6db19bf9abe7fc66cd401da0008002800a019
  | 5, 10 => 0xfffff807f8003e1fe1cf86fc0000000000003ffffffe00019b3d8076e7de198b9eee7e7ff000381c0003fff8001e5ee64caff891925e674000181b80fe1c1e1fc0f80c7f0f999e64007f891924e674654181b80fe1c1e1980b80c7f0ff9f
  | 5, 11 => 0x1e3c67e077fe3fe0dff37f7bffffe00000003ff07ff0000fffff8076e6da0000000000066cd5ffdb9b6bff2e6abff9f9bfd0076e6daf9bbfebe7e7ff001ffff9b63fffe6a1fffe03f9f0787f1fe031fcffe7fffffe01fe000c00c000e01f
  | 5, 12 => 0xf83fc707e7fc3f839fe3ff7c78f19fe01fff3ff37ffdfe019b357ff6fffe00000000003e6ff5c1e1fc0fe6effaff9ffffc67ffffffffffffff7ffff8ff9f9fdff8f80c7f0ff9ffffff8e77fefbffffffffffff8ff9fffdfffffff7ffffff
  | 5, 13 => 0xfffffffffffff1f8ffbbfffffff18381de38fffff8cde5efffc67ffff8e31e0de33797bffffffffffffc000780de1ee1c3980000000e1f21cc8003ffffe381de38c78378cde5ee64caff8919250000000000066cd5c1dbff6be62ffabff9
  | 5, 14 => 0xe001fc0000000f01c001fc0f8007f0df9e1fbf77ff7ffffffcffffffff80fe1c1e1fc0c000780de1e060c20e0118210604611181878f19fe1de38fff378cdffefff357ffffffeffffffeffffffffffffffffffffe6abfff
  | 5, 15 => 0xfffffffffffffffffffffe7c0000000000003ff00000000ffbff7e7ffffbffbfffbfffffff19ffffe38ffff8001fff1fbf70e77fefb198b9aae7e7fffffffffffffe6effafffffffffff877fffffffffffffbfffffffe1ffffffffffffff
  | 6, 0 => 0xf9bfd00000000f9bbfeb8003ffff9ffffff8ffffffcfffffff3500000000ffff9aa800060c11fe19fffbff27ff9ff8ffffffffff8e3ffffffffffffffffffff9b6bfffffffffffff350076e6daffff9aae7e7ffffffe01fff00000000000
  | 6, 1 => 0x1e3c600000000ffcdfff000380fe1f9e1ff8ff8c7fcffdfffffffff6fffefffffffffe7ffffe0000000078378cc000ffffff07effdbffffffffffffffffffffffffff2fffbff9e1c39f1f8871c00000000003ffffe01db9b6bffffffe000
  | 6, 2 => 0xffffd7fffffdbfffffebffffffffe3801e383fffffffe40ffffffffffffffffffffe7e7ffffffe01fff3ff07ff1fe0fffffffffffffffffe337ffc00001fe019b63ff066a1fe0fffc600000000ffffe330003ffffffffffffff8f7fcffdf
  | 6, 3 => 0xfffffffffffffffcdfff7ffb80321c020640780c1904606ffffffffffffcffffffffffc00001fe0064939901950600018310070861801821888687fffffc001fc03ffffffff80ffff800000000fffffc3800066cd439dbfbe87e2feebff9
  | 6, 4 => 0xf9bfd707effdb198b9aae7e400001c6001c7387007301a0ffff87fffffffffffffffffc00001c001ff63e607fa1fe019b357ff6fffeffc1ffc7f83f8ff9f9fdff8c78378cde5efff357fffe6dafffe0007ffc000003801e383ff07ff1e40
  | 6, 5 => 0xe03f80000000000000000003ffffffffffffffffff0ffffe64ca80000000e674655000066cd5fe01fff3ff2fffbfe0fff047fffe0c2ffff8227ffc00001c001fc03ff07ff1f80fffffffffffff18098226163ff000000000000000000000
  | 6, 6 => 0xfe3fe70787f03fe3dff3fe7f80fe1c1e1ff6fe6c7fafffffffff8076e6da198b9aae7e7fffffffffffffffc7fffffffffffffffffffffffffffffffffddfffffbefffffeefffff9bfd707effdbe031fc3fe7fff001ffffe383ffff8c1fff
  | 6, 7 => 0xf9bfd7ffefffffffbfffffffffffe01c1980bfffffff999ffff870787f03fffffc3fe7c00001f801ff83f807fc1fc0fffffffffffff0001982e66478f18381de38fff37ffde5efffff80000000198b9aa8003ffffff9fdff8fffffffffdf
  | 6, 8 => 0xfff357fffe6da198b9aae7e7ffffffffffffffffffffe5e000007f8078e0ffc1e307f83fffffffffffffffffff1fff1fbf70e77fefb1e0de33797800cc1ffc1fffbff07ffbff9
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x9555fffa4fffcffc1ffc7f83aafe1d1edfc0faafff0ff9f7baa036ffaa4b7bbea83ffffffffffffffffe55055f1574fffffc94055b4fffffffaa2faaa81d1eca80faafaa0ff9f7baa036ffaa4b7bbea83ffff7df7ffefffffe55055f1574
  | 0, 1 => 0xffea07fffaa4bfffea83fffdeeed4dbffbb6deefeeaffff5e2802e1f28435e2ca03797baaa81d1eca80faafaa0ff9f39a2012f6a24a399a882e7e7fffff250156d255055f00005e3c62e1f78e35e2de337978e68804bda8928e66a20b9f9
  | 0, 2 => 0xeabf840405500eabffc3aa2f7df7ffefffffe55055f1574df7dfffbfffffffedfff7ffb7df7ffefffffe55055f15749555fdba4f7fcffc1ffc6f8128a00906ca00d28b280de1e9555fffa4fffc954157c5581aafc0916df00daaffe0fe9f
  | 0, 3 => 0xffea07fffaa4bfffea83fffce6cd44bdb9b68e66e6ab9f90000036bfaa4b000000055d3aafe1916df40faafff0fe9f5e3c62e1f78e35e2de33797baafe1d1edfc0faafff0ff9f5e2802e1f28435e2ca03797bfffffb56df6dffffffffe9f
  | 0, 4 => 0xffffffffffffffffffffffffffffffffffffe55055f15749555fffa4fffc954157c55800000000000001aafaa0ea8b9555fffa4fffcffc1ffc7f83fffff250156d3ffffffea8b954007fa4aa48ffc0a807f8000000dafea92daafaa0ffff
  | 0, 5 => 0xfffffffffffff954157c55d2875ff47835ef2874d7f21a1eabf8747b7f03eabffc3fe7d28f00906de00d28b780de1e39b3512f6e6da399b9aae7e7ffa81fffea92fff02a01ff49555fffa4fffcffc1ffc7f83ffa8125000003fffaa0ea8b
  | 0, 6 => 0x9555fffa4fffcffc1ffc7f81aafc0d1edf80daaffe0ff9f154078b8480fc154003c01825557ffe93fff3ff07ff1fe0eabf8747b7f03eabffc3fe7fffa81fffea92e55000015745e3c62e1f78e35e2de337978d2598b911e381784f8c3e41
  | 0, 7 => 0x28b3010726602289b982e66400000dafea92c0000001574a1c39d1e0871ca1d21cc8687aaa81dbfea92faafaa0ffff7bbf536fffedb7bbffabfffffffff250156d3ffffffea8b39b3512f6e6da399b9aae7e71977fb42576d71995df4606
  | 0, 8 => 0x7faa03effaa4b7fbea83fffd78f182859c38978b78cda5a9555fdba4f7fcffc1ffc6f80e6cc04bdb9928e66e60b9f9fffffc94055b4fffffffaa2faafe1d1edfc0e00055015146aaa0005b0003003e003807c5557e2e1357f055055f0060
  | 0, 9 => 0x9555fc91b55b7ffc1ffc2a505501e2e1203f055000f0060fffffffffffff954157c55d3fffffff93fff3ffffffffeb7fbf7084054b07fbffbbaa2dffa9e2f7e03fc55f80fe07f5e3c62e1f78e35e2de3379797da00be7ea12d7db280de7e
  | 0, 10 => 0x39b3512f6e6da399b9aae7e578f18b87de38d78b78cde5e5e3c62e1f78e35e2de33797978e10b87da30d78b688de5efffffffffffffffc1ffc7fd3ffffffffffffe55055f1574fffffc94055b4fffffffaa2c0057e000156d000055f0000
  | 0, 11 => 0x2cf32997266262cdb996e66528f00906de00d28b780de1e39b3512f6e6da399b9aae7e5aaa80d1eca80daafaa0ff9f18304021660c21809822616168f10987de30d68b788de5e6abb0347b6e036abfb83fe7ce68804bda8928e66a20b9f9
  | 0, 12 => 0x39a2012f6a24a399a882e7e578a00b06ca00d78b280de1e39a2012f6a24a399a882e7e578a18b87ca38d78b28cde5effea07fffaa4bfffea83fffd4c6544ab79b64e6966a59e628b3012f6e64a289b982e7e578f18b87de38d78b78cde5e
  | 0, 13 => 0x15407bd3b2ab7154003c54525557ffe93fff2f7077f1de07faa01af6a24a7fbea83efefffa81fffea92ffffaa0ffffdf7dfffbfffffffedfff7ff850518b811e38178078c1e4039b2012f6e24a399b882e7e7ffa81fffea92e5500001574
  | 0, 14 => 0x39b2412f6e2ca399b8a2e7e4e6cc04bdb9928e66e60b9f9fbaa076ffaa4bfbbea83ffff1932bb42464971991954606eabf8747b7f03eabffc3fe7faaec1d1edb80faafee0ff9feaaa0747b2a0380000005450e68804bda8928e66a20b9f9
  | 0, 15 => 0x6aaa0005b00036abea83aa7fffffff5edfedfffffffff9ffffffc94055b4fffffffaa2e5557ffe93fff3ff07ff1fe0fffffef5f7df7ffffffffb7d78f182001428178b78cca0aa1c7bd1e0973ca1d25dc8687aaf81d1ede80faaffa0ff9f
  | 1, 0 => 0x9555fffa4fffcffc1ffc7f831932bb42464971991954606fffffc94055b4fffffffaa2d78f18b87de38d78b78cde5e39b3512f6e6da399b9aae7e7aafe1d1edfc0faafff0ff9f5f7c7af9ff8ff5f6de3f79f80000000000001aafaa0ea8b
  | 1, 1 => 0x7fbf71af6f6fa7fbffbbefece6cd409599348e66e6ab8d9fffffffe4fffcfffffffffae5557f240156d3ff07ff0a805e3dfae1f7df75e2df7f797bfffffffffffffffffffffff6aaa0005b00036a80a802a53aafe10b135523aafff0eaeb
  | 1, 2 => 0x39b3524494c91399b9aab23568f00987de10d68b780de5e0000036bfaa4b6abea83fffe00561d081fc03aa07f01f80a083850600700a0921c08607ffffffffffffe55055f1574b5d7fdbe4d7fcb5d35fc8785eef80dbffe92deeffa0ffff
  | 1, 3 => 0x7fbf72e5f7cf37fbffbbfb7ce6cc04bdb9928e66e60b9f96aaa0005b0003003e003807ffffffffffffffffffffffffeabf8747b7f03eabffc3fe7f7df7ffefffffe55055f15747bbf536fffedb7bbffabfffd28e00906da00d28b680de1e
  | 1, 4 => 0xa082050600200a0920808607aafe1d1edfc0faafff0ff9f5a384261f68c35a2da2379780057edafffffc00055f1574eaaa040400000eabea83aa2ffffff250156d3ffffffea8b5e2802e1f28435e2ca0379780057e000156d000055f0000
  | 1, 5 => 0x6aaa0245b28036abea83fa7daaa80016c000c00000000146abe0347b7a036abfe83fe7e1157f240156d211055f00005e299ae1f2d575e2cb4f797978f18b06de28d78b78cde1e9555fffa4fffcbdc1dfc7780e6cc04bdb9928e66e60b9f9
  | 1, 6 => 0xffea07fffaa4bfffea83fffe5557ffe93fff3ffffffffeb5f7dfaf9ffdff5f6df7f79fbfffffffffffffffffffffff8000074202a00ea80a807e03fffffffffffffffffffffff9555fffa4fffcdf41f7c7d8178f18b87de38d78b78cde5e
  | 1, 7 => 0x39b3512f6e6da53253294dc9aaec0916db00daafee0fe9fffffffd7b7fb7ffffffffe7e5557ffe93fff3ff07ff1fe05e3c62e1f78e35e2de33797bfffffffffffffffffffffff8015874207f00ea81fc07e0178f18b87de38c50050c1454
  | 1, 8 => 0x5a280261f28435a2ca03797978a00b87ca10d78b280de5effea07fffaa4bfffea83fffce6cd44bdb9b68e66e6ab9f9eabf8747b7f03eabffc3fe7faaa9fd1ecaadfaafaafff9fffea049400000fffea83aa2d7da1ebe7ea3fd7db28fde7e
  | 1, 9 => 0x455f890055b4044157c0003ffffffffffffe55055f1574c64dbed091d35c66475d181baafffd1edfedfaaffffff9ffffffc94055b4fffffffaa2e870814782082287482021a1a1c39d1e0871ca1d21cc86840057e000156d1aaffffea8b
  | 1, 10 => 0xfeaa07e7f2a43febea83ff7ffffff2d59d7dbfffffffadb5f2803ebfaa4b7faca837ff8e6cc04bdb9928e66e60b9f9ffff87fffff4b954154055d25557ffe93fff37d07df1f608055fc10055b4804157c0003aafe1916df40faafff0fe9f
  | 1, 11 => 0x154078b8480fc7ffeabfabad78f18b87de38cd24d2c34d5fffffffe4fffcfffffffffafeea81dbfea92feefaa0ffff1931512b6e6da39899aa67e178f00b87de10d78b780de5e4b7c1a59bf81f4b6de0f78f8e68804b928920e66a20b9e9
  | 1, 12 => 0x5e3c62c1b78a35e2de33787a61c330c59871a61261998580015fb6bfffff000157c55d3aafe1916df40faafff0fe9fb5c3fdbe487fcb5d21fc87865557ffe93fff255fd5ff56b5e3c62c1b78a35e2de33787ad70816f920922d7482021e1
  | 1, 13 => 0x9540fdba483fc954007c0583ffa81ff92a923fffaa0ffebdf7dfffbfffffffedfff7ffbffffff5edfede55055f15146abff805b55b7003f57f807ffaf99f9fdeb8ffaffacffdf5e3c618a0d2a85e2de332ca8e6cc04bdb9928e66e60b9f9
  | 1, 14 => 0xeaaa0645b2803eabea83fa7ffffff250156d255055f0000febfe7e7f7fe3febfff3ff7ffffff6fdbdffbfffffffbfb5e3c62e1f78e35e2de33797b1933fb42466d719919f460639b3512e4e6d8399b9aae7a7aafe1d1edfc0e0005501514
  | 1, 15 => 0x39b3512f6e6da399b9aae7e4e6cd44bdb9b68e66e6ab9f96aaa036e4aa48003e003d5ae55001fe92a923ff02a01fe05e3c62e1f78e35e2de337978555602e1355205505500060a097850605700a0935c086065557ffe93fff3ff07ff1fe0
  | 2, 0 => 0x154000b848048154000001800057e000156d1aaffffea8bffffffd7b7fb7ffffffffe7dfef986bdbcba9feffacfbfbfffffffffffffdf6df7f7dfbffa81fffea92ffffaa0ffff5e3c62e1f78e35e2de337978e6c904bdb8b28e66e28b9f9
  | 2, 1 => 0x7fbb53effeedb7fbfbabfffd7df1ebc7de3dd7db78fde5effea07fffaa4bfffea83fffdaaa80016c000c00f800e01f39a6a92f6b36e399acd6e7e45513e2e1247f055011f00604a3dfa41b7db74a2df7f7878e6cd44bdb9b68e66e6ab9f9
  | 2, 2 => 0xfffffffffffffffffffffffffffff250156d3ffffffea8b39b3512e4e6d8399b9aae7a7ffffffffffffe55055f1574154078b8480fc154003c0181fefdcfbfffbedfeffeeffff39b7f92f6f7fe399bdfee7e4e6cd401011240e66e6aa889
  | 2, 3 => 0xdf7dfffbfffffffc1ffc7fd2870e747821c7287487321a1eabf8747b7f03eabffc3fe7ffffffffffffffffffffffff5e3dfae1f7df75e2df7f797bfafe1f9fdfd0ffafff0ffdffffffffe4fffcfffffffffaffffe1fffffd2ffffff0ffff
  | 2, 4 => 0xfffffffffffffffffffffffffffffffffffffffffffffff5f3d73ebffefb7fadfbb7ffaf7dffffdbfffbff6fffbff91111512a4e6d839819a867831932bb424649719919546065e3c62e1f78e35e2de33797bfffffff93fff3ffffffffeb
  | 2, 5 => 0xfffffffffffff954157c55d0440140a12036044000a0060154079ba482fc154003c0583aafffd1edfedfaaffffff9fffea7ffffaafffffeabffffc5501e2e1203f1fffaafeaebeabfaf47b7f27eabffd7fe7e5557ffe93fff3ffb7ffdfea
  | 2, 6 => 0xeabf8747b7f03eabffc3fe7daaa80016c000c00f800e01f1100012a4a24839808806781aaa80016c000c006800a01d38b34127666c2389b9a2e7648208001000001aafaa0ea8beabf8747b7f03eabffc3fe7faafffd1edfedfaaffffff9f
  | 2, 7 => 0xffffffd7b7fb7ffffffffe7fffffffffffffffffffffffffffffc94055b4fffffffaa2feeff5dbffff6e44055a157400146000050a000014300001aaa80016c000c00f800e01f154078b8480fc154003c0180e6dfe4bdbdff8e66f7fb9f9
  | 2, 8 => 0x5e2802e1f28435e2ca037978e6cd44bdb9b68e66e6ab9f9ffea2ffffaa6ffffea97fffdaaffe016d56dc00fd5fe01f140060a0400e014000300103ffed5ffffbb6ffffeeaffffeabf8747b7f03eabffc3fe7ca288041c88808a26a20b999
  | 2, 9 => 0x4a3c0241b78034a2de03787a5557ffe93fff255055f1560ffea7ffffaafffffeabfffff19201b424200719908046065f3d73ebffefb5f2df3b7dfbaaec1d1edb80faafee0ff9ffffffffffffff957f57fd5fce6cd44bdb9b68e66e6ab9f9
  | 2, 10 => 0x15800005500000154000000000000000001aab2a0ca8a9555fffa4fffcffc1ffc7f83fffff250156d3ffffffea8bfbbfd76ffffdbfbbffebffffffa81fffea92ffffaa0ffff0000036bfaa4b000000055d0e6cd44bdb9b68e66e6ab9f9
  | 2, 11 => 0xdf6807fbfaa4bffeca837ff9aaa80016c000d08f880e21f39b3512e4e6d8399b9aae7a7aafe1d1edfc0faafff0ff9f4a3c0241b78034a2de03787800000dafea92c0000001574ffff87fffff4bfffffc3ffffaafe1d1edfc0ea26f70bd9d
  | 2, 12 => 0x5f7c7af9ff8ff5f6de3f79fb39f2bb46de49f39b795de1ec64c26d091821c664611181baafe1d1edfc0faafff0ff9f00000000000006abea83aa2fffffffffffffef76f7fbdfd39b3512f6e6da110112845c01100a240000901100050000
  | 2, 13 => 0xeaaa0747b2a03eabea83fe7fffa81fffea92ffffaa0fffffffffffffffffbddbdfef7f7fffffffffffff7d07df1f74eaaa0747b2a03eabea83fe7e870e147821c2287487021a10015f800055b4000157c0003aafe1d1edfc0faafff0ff9f
  | 2, 14 => 0xa1c39d1e0871ca1d21cc8687fffffffffffffffffffffff80408c100010480400440003ffffffffffffe55055f157400000000000006abea83aa2c5501e2e1203f055000f006039b3512f6e6da7bbfbabefec0000000000000a26a20a889
  | 2, 15 => 0x9555fdba4f7fcbdc1dfc67800012a000044900001150000eabf8747b7f03eabffc3fe7fffffffffffffef7077f1df49540fcb8481fc954007c0183fffffffffffffffffffffff0000000000000003e003802fffffffffffffe55055f1574
  | 3, 0 => 0x4a3c6241b78a34a2de33787a5557ffe93fff3ffffffffebfffffdbf6f7fefffffffefeffffe1fffffd2ffffff0ffff7faa02e5f28437fbea83fb7ffffff250156d3ffffffea8bc64caed001924c664655180a5557ffe93fff275075f1d60
  | 3, 1 => 0x154078b8480fc154003c0183aaf81d1ede80faaffa0ff9ffebfe6e5f7de3febfff3fb7c550182e1203a055000c0060fbbfd76ffffdbfbbffebfffc050060602007005000300206aaa0245b0803003e003907d78f18b87de38d78b78cde5e
  | 3, 2 => 0x6aaa0005b0003003e003807d28f60906df40d28b7d0de1edf7dfef1f7df7df6df7f797bffffffffffffe554d5f35755e3d72e1f7cf35e2df3b797babfe3d5edfc1fabfff1ff9f0000036bfaa4b000000055d25557ffe93fff3ff07ff1fe0
  | 3, 3 => 0x5e3c7ae1f78f75e2de3f797baae81d1eda80faafea0ff9ffffe67ffffaebffffeb3ffffffa81fffea92f7db280df7e39a2512f6a2da399a8aae7e7ffa81fffea92ffffaa0ffff0000036bfaa4b000000055d3fffffffffffff7db7dfdf7e
  | 3, 4 => 0xffea8ffffab4ffffeac7fffe1102b2400049211001500000015f800055b4000157c000000000000000010890804202ffea07fffaa4bfffea83ffffffa81fffea92ffffaa0ffffbdf7ffff6fffebddbdfef7e7eefe1dbfffd2feefff0ffff
  | 3, 5 => 0xfffffffffffff954157c55d000066000014500000530000eabe0645b7803eabfe83fa7fffffffffffffe55055f1574fffe07ffffa4bffffe83fffd78f7eb87df7dd78b7dfde5efffffc94055b4fffffffaa2fffa81fffea92ffffaa0ffff
  | 3, 6 => 0x9555fffa4fffcffc1ffc7f825557ffe93fff3ff97ff5fe24a3c0241b78034a2de0378780000000000001aafaa0ea8beabfd747b7f93eabffebfe7ffffffffffffffffffffffff0015d0000559000015680003ffa81fffea92ffffaa0ffff
  | 3, 7 => 0xa1c39d1e0871ca1d21cc86865557ffe93fff3ffffffffeb39b3512f6e6da7bbfbabefefffa81fffea92ffffaa0ffff5e3dfae1f7df75e2df7f797bfffffffffffffffffffffffdf7dfffbfffffdf6df7f7df850518b811e38050050c1440
  | 3, 8 => 0x5f7c62f9ff8eb5f6de3379f8e6cd44bdb9b68e66e6ab9f97fbe63efffaeb7fbfeb3ffffffa81fffea92ffffaa0ffff5e3de2e1f7de35e2df737978e6cde4bdb9bf8e66e6fb9f9ffea07fffaa4bfffea83fffdaaa80dbfea92c00f800f57f
  | 3, 9 => 0xeabf8747b7f03eabffc3fe7e5557ffe93fff3ff07ff1fe0000000000000020920808207fffff250156d3ffffffea8bfebfe7e7f7fe3940157055525557ffe93fff37d07df1f60fffffc94055b4fffffffaa2faaec1d1edb80faafee0ff9f
  | 3, 10 => 0xbdf7fdbf6f7febddbdfee7e65557ffe93fff3ff6fffbfe9ffff87fffff4bfffffc3ffffaafe1d1edfc0faafff0ff9ffffffffffffff954157c55d179f1abc7de39d79b78dde5e7fea78bdf80ff157e03f81fd28f00906de00c0005001414
  | 3, 11 => 0x8015874207f008001540540255001fe92a9225500001560ffea07fffaa4bfffea83fffffffffffffffffffffffffffbdf7fc94055b4ffdbffeaa24f7cde6fdb9bf8f76e6fb9f9eabf8747b7f03eabffc3fe7ffffffffffffffff07ff1ff4
  | 3, 12 => 0x7bbb512ffe6db39bf9abe7fe5557ffe93fff3ff07ff1fe00015f800055b4000157c000178a00b87ca10d78b280de5eeabf874fbff0beabffc3fefffffffbd7df7de55055f1454ffea07fffaa4bfffea83ffffaafe1d1edfc0faafff0ff9f
  | 3, 13 => 0x5e3c62e1f78e35e2de33797bfffff250156d3ffffffea8bbde207ff6aa4affdaa82ffe65557ffe93fff3ff07ff1fe00000000000000000000000025557ffe93fff255055f15600000036bfaa4b000000055d3faff921015683fafffcea8b
  | 3, 14 => 0xa0c28c140010480520448005aaa80016c000c00f800e01f154078b8480fc154003c01800001e000002d000000f0000df7dfffbfffffffedfff7ff8e6cd44bdb9b68e66e6ab9f9154078b8480fc154003c0180e6cd44bdb9b68e66e6ab9f9
  | 3, 15 => 0xa1c3151e08618a1d218886840057e000156d000055f000080408e509090580400441012870e747821c7287487321a1ffffffffffffffffffffffffffa81f5eca80ffffaa0ff9ffffffc94055b4fffffffaa2f1932bb42464971991954606
  | 4, 0 => 0x5e3c62e1f78e35e01e307953ffffffffffffe55055f1574fffffc94055b4fffffffaa2e5557ffe93fff3ff4fff3fe1eabf874607f00eabffc3fe2fffffffffffffe55055f15749555fffa4fffcfffffffffae5557ffe93fff3ff07ff1fe0
  | 4, 1 => 0x9555fffadfffdffc1ffc7f93ffffffffffffe55055f15743df379bf6e6fe3ddb9bee7e5faf98b97de38d78ff8cfe5f4a280001b0003002c003007800000000000000000000000ffff87fffff4bfffffc3fffe0102346820c320100110120
  | 4, 2 => 0xeabf8747b7f03eabffc3fe7d78f18b87de38d78b78cde5e154078b0400f4154003c01017cf1cba7fe3ed7cb78ede7e0000036bfaa4b000000055d3ffffffffffffe55055f15749555fffa4fffcffc1ffc7f83aafe1dbfffd2faafff0ffff
  | 4, 3 => 0x6aaa000520002003e003806faaa81d1eca80faafaa0ff9f9555fffa4fffcbdc1dfc7783ffa81fffea92ffffaa0ffff9555fffa4fffcffc1ffc7f80e6cd44bdb9b68e66e6ab9f95f7c7af9ff8ff5f6de3f79fa5557ffe93fff37d07df1f60
  | 4, 4 => 0xffea07fffaa4bfffea83fffe5557f6e93dff255055f116000000028480480000000018128f00906de00d28b780de1eeabe0747b7a03eabfe83fe7faafc1d1edf80faaffe0ff9feabf8747b7f03eabffc3fe7faafe1d1edfc0faa07f01f94
  | 4, 5 => 0x15407bfbfaaff154003c55d255561fe93fd23ff07f01fe0fbbb576ffeedbfbbfbabfffe5557ffe93fff2f7077f1de000000000000004a2ca03282bffa81fffea92ffffaa0fffffffffffffffffdf6df7f7dfbaafe1d1edfc0faafff0ff9f
  | 4, 6 => 0x154078b8480fc154003c0183fffff6f93dff3fffffffbeb39b3536ffeedb399b9aaf7f4000004ada89280000001170fffffffffffff954157c55d3ffffffffffffe55055f15745e3c62e1f78e37ebfeb3fb7fffa81fffea92ffffaa0ffff
  | 4, 7 => 0x9555fffa4fffcffc1ffc7f82a2de1d1c9fc0baa6ff0bf99fffffffe4fffcfffffffffae5557f240156d255055f00009555fffa4fffc954157c5580004540001124000044a00007ebf63e7f7ee37ebffb3ff7ce6dfe4bdbdff8e66f7fb9f9
  | 4, 8 => 0xfffffc94055b4fffffffaa2c5455cfa93fbe1fe07ee1fe0a183950e08718a1921c88687fffe1fffffd2ffffff0ffff0000036bfaa4b000000055d2f7dffffdbfffbff6fffbff900000000000006abea83aa2c82080010000000048002001
  | 4, 9 => 0xffea07fffaa4bfffea83fffc444544a939b6044044a1160fffffc94055b4fffffffaa2d78f18ba7fe3ad78b78cde7e00157000054b000015380003aaec1d1edb80faafee0ff9f39b7d12f6f7da399bdeae7e65557f6e93dff3ff07ff1be0
  | 4, 10 => 0x6abea83aa2ffffffbd7df7dffffffffedf000000000000000000000003ffffffffffffe55055f15740015f800055b4000157c0000e6dfe4bdbdff8e66f7fb9f9fbaa076ffaa4bfbbea83ffffaafffd1edfedfaaffffff9f
  | 4, 11 => 0x4a3d0343b7e036aadf837e7bfffff250156d3ffffffea8b000002409080100000001013fffff250156d3ffffffea8b39b7712f6f6fa399bdbae7e400000dafea92c0000001574c64caed091925c664655181978f3ab87de79d78b79dde5e
  | 4, 12 => 0x9555fffa4fffcffc1ffc7f825557ffe93fff3ff07ff1fe09555fffbfffff954157c55d3ffffffffffffe55055f15745e3c62e1f78e35e2de33797bfffffbd7df7dffffffffedffffffffffffff957f57fd5ffffffff5edfedfffffffff9f
  | 4, 13 => 0x9555fffa4fffcffc1ffc7f81eefd4916df24deeffeafe9ffffe67ffffaeb954143055d3fffff250156d3ffffffea8bffaa07effaa4bffbea83ffffffffffffffffef76f7fbdfdfffffc94055b4fffffffaa2c0000000000001aa02a00a80
  | 4, 14 => 0x5f3953ebfeedb7fadbab7ff8e6cd44bdb9b68e66e6ab9f9150070a8480f815000380183fffff250156d3ffffffea8b4a3c0241b78034a2de03787800000000000000000000000eabf8747b7f03eabffc3fe7fffffff5edfedfffffffff9f
  | 4, 15 => 0x39a2012f6a24a399a882e7e578f18faffebad78b78cdf7e00000261f284300000005153fffff250156d3ffffffea8b39b3512f6e6da399b9aae7e7fffff250156d3ffffffea8b0000036bfaa4b000000055d3fffffffffffffff07ff1ff4
  | 5, 0 => 0xeabf8747b7f03eabffc3fe7e5557ffe93fff3ff07ff1fe0c64caed091925c664655181bffed5ffffbb6e55044a1574fffffcbc4d5fcfffffffabac5501e240002d055000f0000fffb57fffeedbffffbabffffffa816fda892bfffaa0fbfb
  | 5, 1 => 0x5e3c62e1f78e35e2de33797bffa81fffea92ffffaa0fffffffffc94055b4fffffffaa2faafe1d1edfc0faafff0ff9f9555fffa4fffcffc1ffc7f825557ffe93fff3ff07ff1fe0154078b8480fc154003c0183ffffffffffffe55055f1574
  | 5, 2 => 0x5e3c62e1f78e35e2de337979aaa80016c000c00b000c01efffffffffffffffc1ffc7fd178a00b87ca10d78b280de5efffffffffffff954157c55d3ffffffffffffe55055f1574fffffffffffffffffffffffdaaa80016c000c00f800e01f
  | 5, 3 => 0xa1c39d1e0871ca1d21cc86840000000000001aafaa0ea8b9555fffa4fffcffc1ffc7f816cf54dafffb6deeb7eadffe6aaa0005b0003003e003807ffffffffffffffff07ff1ff40000000000000000000000025557ffe93fff3ff07ff1fe0
  | 5, 4 => 0xbdf7fdbf6f7feffdbffeefe4000004282082000000001209555fffa4fffcffc1ffc7f8178f18b87de38dfaffacfedf00000343b2a0300000005450e6cd44bdb9b68e66e6ab9f9c64c86d091901c664641181baafe1d1edfc0faafff0ff9f
  | 5, 5 => 0x15f800055b4000157c00025557ffe93fff3ff07ff1fe000000001b000300000000053fffffffffffffff07ff1ff4fffb07fffee4bffffb83ffffaafe1d1edfc0faafff0ff9feabf850727702eabffc3ee6c5507e2e1217f055005f0060
  | 5, 6 => 0x15f800055b4000157c0001aaa80016c000c00f800e01f7fbb52e5f6cd37fbfbabfb7ffff99ffffebafffffacffff9555fffa4fffcffc1ffc7f800057e000156d000055f0000000000000000000000000000e6cd44bdb9b68e66e6ab9f9
  | 5, 7 => 0xfbaa076ffaa4bfbbea83ffffaafe1d1edfc0faafff0ff9f9555fffa4fffcffc1ffc7f83fffff256d56dfffffffea9f6aaa000400000003e003802e870e747821c7287487321a1fffffffffffff954157c55d3ffa81fffea92ffffaa0ffff
  | 5, 8 => 0xeabe0747b7a03eabfe83fe7c0000000000001aafaa0ea8b154050b8480d815400280183aaff9d1edfe8faafffcff9f7fbf73efffefb150153855d178f18b87de38d78b78cde5effea07fffaa4bbdda882f7f508200002400040090004006
  | 5, 9 => 0x39b3512ffe6db399b9aae7f45501e2e1203f055000f0060a1c39d1600714a1d21cc86065557ffeffffffff07ff1ff40000036a4aa480000000558128f00987de10d28b780de5e7bbb512ffe6db39bf9abe7fca288001480008006800a019
  | 5, 10 => 0x6aaa0005b000320be083827c0000000000001aafaa0ea8b39b3d92f6e7de399b9eee7e7ffa81bd7ca10ffffaa0fedfc64caed091925c664655181baafe1d1edfc0faafff0ff9fc64caed091925c664655181baafe1d1edfc0faafff0ff9f
  | 5, 11 => 0xde3de7e3f7fe3feadff37f7bfffff250156d3ff07ff0a80fffffdbf6f7fe954157c45c2f7cd5ffdbbb6bff6eeabff9fbbfd52f6f7dafbbffebefefffed5ffffbb6ffffeeaffffeabf9f47b7f17eabffcffe7daaa80016c000c00f800e01f
  | 5, 12 => 0xfabfc767f7fc3fabffe3ff7f7df7ffe93fff3ffb7ffdfeabdf7ffff6fffe954157c55c3eeff5d1edfe4feefffaff9ffffffffffffffffffffffffffaff9f9fdff8ffafffcffdffffffffffffffffffffffffffffffffffffffffffffffff
  | 5, 13 => 0xfffffffffffffffffffffffffff99bd7de38fffffacfedffffe67ffffaebdf6de337dfbfffffffffffff7db7dfdf7ea1c39c1400514a1d21cc8207fffffbd7df7df7db7dfde5ec64caed09192584404541012e6df5dbdbff6bee6ffabff9
  | 5, 14 => 0x8015840005500ea81fc02a0328f61d0edfc0faab7f0df9effffffffffffffffffffffffaafe1d1edfc0f28b7d0df1e460c22c0918214624611181b7df19feffebafffb7acdffefffffffffffffffffffffffffffffffffffffffffffffff
  | 5, 15 => 0xfffffffffffffffffffffffe5500124000003ff02a00a80ffbff7efffffbffbfffbfffffff99ffffebafffffacffff7fbf73efffefb3d9bdbaf7f7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 6, 0 => 0xfbbfd40405590fbbffebaa2fffff9ffffffaffffffcfffffffb549404490ffffbabaa2e75d7ffedbfffbff27ff9ff8ffffffffffffffffffffffffffffffffffffffffffffffffffb55bf6e6daffffbabefeffffffff93fff255055f1560
  | 6, 1 => 0xdf7dfc90055b4ffedfff2a2bfaff9f9fdff8ffafffcffdfffffffff6fffefffffffffeffffff250156d37db7dfca0afffffffffffffffffffffffffffffffffffffff6fffbffda1c39d1e0871c814014c0483fffff6fdbdffbfffffffbfb
  | 6, 2 => 0xffffd7fffffdbfffffebfffffffffbd11f7d3fffffffecbfffffffffffffffffffffffffffffff93fff3ff07ff1fe0fffffffffffffffffffffffe55455fe93bb63ff06ea1fe0fffe6494050a0ffffeb3aa2ffffffffffffffffffffffff
  | 6, 3 => 0xfffffffffffffffedfff7ffb08321902464070891904606fffffffffffffffffffffffe1112bb400649319019506002183110e0861821921888687ffffff581fed3ffffffff8bffff849405500fffffc3aa2cf6ddcfbdbfbe9fe6feebff9
  | 6, 4 => 0xfbbfd76ffffdbb99bdeaf7f60506746821c7287007301a0fffffffffffffffffffffffe44575da93ff63ee07fa1fe0bdf7ffff6fffeffc1ffc7fc3faff9f9fdff8f78b7dcdf5efffb57fffeedbffffbabfffe5557fbc11f7d3ff07ff1ec0
  | 6, 5 => 0xeabf84040550080015400003fffffffffffffffffffffffc64cac9001124c664655080af7dffff93fff3ff6fffbfe9fffa47fffeacbffffaa3fffe5557ff481fed3ff07ff1f80fffffffffffff9d49d7e75f3ffa81250000025500000000
  | 6, 6 => 0xfebfe7c7b7fa3febfff3fe7feeff5dbffff6feefffafffffffffdbf6f7febddbdfee7e7ffffffffffffffffffffffffffffffffffffffffffffffffffddfffffbefffffeefffffbbfd76ffffdbfbbffebfffffff99ffffebafffffacffff
  | 6, 7 => 0xfffffffffffffffffffffffffffff65c9dedbfffffffb9bffff87d7b7f03fffffc3fe7e50579f891ff83fa07fc1fc0fffffffffffffbddbdfef7f77df7fbc7df7dfffb7ffdedefffffc94055b4bddbdfea227ffffffdfdffdfffffffffdf
  | 6, 8 => 0xfffb57fffeedbbddb9aaf7f7fffffffffffffffffffffff955467fa4fae8ffc1eb07f83fffffffffffffffffffffff7fbf73efffefb5f2df3b7dfaf7dffffdbfffbff6fffbff9
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 94 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 94 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 838 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 838 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 838 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 838 then wireAt i else 0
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
  | 5 => 4
  | 6 => 74
  | 7 => 377
  | 8 => 180
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xe0cfb223479172793002be212438e7c1
  | 6, 0 => 0xddd6be4adc199736d6e8eeb3d142cf9bc746333dc279241ac0aa297bbd9cdc55bb54d6dbb949fb49b5ee44f0b38def9cb25b4aecb177b558b164df239a4de64999bff2b896010b74932551a98e75521a8cfba9288a90d61b83897628812722767f091e687e31be677a42825a77f062b36ffc36976f6c7b246cc0946c6b1627f768d6eefa5cbe13575ca3be805bb763c4591bd10358caae2a562f71d45485373252883af350611f744e36fd8f49ae2e9e465861a243336c0f42cc36834247a0a13dfb43f23dce6b9b38b8d5c6364bba2333e946ff2f8e83012d7039a21f94a1201ee9cfb81ee4a5a61641dd4712e08d1f123faa1f087d5c6d0473cc2e00651a65
  | 6, 1 => 0xff873e38fe0a2758f8858e2cf3afcb6ff360378eee353c39eb61ea16eac1b6d8e87d227be1685edd
  | 7, 0 => 0x2ba14e5f2b4cf2762a35178129d8b8d1287f38ec2859872027b71d7427b7021827531fb926c7c58d24e08d72241bded523d66c0123981680237cdf752362218522e324e620e552501d9eec041d4dc92b1c9b82401bc85690194a412717c643f816e0cb6b16d9da461677a176154aff0b14ea121414a7a45913f7d32513f08b1b13a9910b12ba189012344f2211ed677b10e8bd150f3ad1d20de4d43d0d16d6460c7697f70bddc30e09568153091783d60894833f08740a7a07c4f17b079798d6074f5184060a6a3f06059bde05d2cba305adbcb604f27c6e04ddda7904bc78390469870f039d8bc8035deb4a02dd72760285c8da00fe0bba00ddacaa002bd691
  | 7, 1 => 0x5d2251fb5b2b97465aa9b1995a85d80d5a42c99259b50b9859775ad457b394f057aac49c557e61a3548979ee53f4d42852d7e4e851b27c0b51057281508cb8124fee32ef4f29e0d14f18fda44e5ed1634e003b964dcababa4d5d4d194d51dbb64756016c471f10cd449cab7f43c02be142988a0f421dfd1942158be141c9edef407030ae3ef08c283e87bd2c3e06d4c33d79f0be3c5a87423ac8ab9f3a7ddcbe3a13611739b58883398723eb393eacb73926d0fb38548d8336fff84636e9b4de36c648113431acea341521d832f7a626327e91ab32607e9c31e7888830fdb59830166e862e06bcc32dc2dfc42dc2b55f2db8c1c32d3c4e342d1f897c2bb7946e
  | 7, 2 => 0x89a81592882df26787fa661785f34bf984bb531e848e986f846736b0846045eb84408b868422344c83b5fb2482bdd06b808e49ac7f9eb9e17f34ac6f7f16c98d7f0181c57e1a41d17d6d98b07d3698b97c35fc257b6057077b3c6fc47a7d515179f6d08478819ebb78273e62764e922d75fad059744b2fc6728c1df77261ed79722f1a60722188bb71b92228717cb6c070c409cc704437e36fea429c6f6cd7e26e872d706d9e99316d25bd346cd6c8606bfb4b7e6adda5f86a73980169b08a8369745b966889e073687d50a46770f19466dbb40164b2fce3640b0b2163eb229463e67dd563e0daa362feb19d62ccf2c460fd27c85e542e935d8b50955d2738d7
  | 7, 3 => 0xaa69b3e6a9430d46a8a488f4a890d603a84c7657a80442f3a7732e94a728727da5d11986a49e2640a2f4d02da28f9fb3a22fb625a11191f4a0d8e4b1a0517a1aa048290c9fd86ce49f3a78fd9f28c2729f22ad409ee8402f9ed0b86f9ec525f09e937c8b9e2165459d693aad9d66ebda9d5503c29d29943f9cb6c4159bfcf2f59a8f70539a3a2cdd98cd057098b8596998b731ef97acbdb1973c9ebe970dbc3797033c9d95c5ea9c956f33f7953208b3916babf390a7af9c9066cae3901edd429008a20c8f9cdb348f7a01798eec82708eebe2598ee7e0d48eac1c1c8da84cb88d6196138cd699228c5bedf68c3546d98b7973b78a6c67b38a6a919c89e1cbbf
  | 7, 4 => 0xdc1e7956dbd6c9b9db126aabdaeafa2fd9c403e7d93d9d3bd9310d54d7eff94dd7b78622d70629ebd6d0b800d5411c2fd53a5323d4faffb6d3fe8630d29feb48d1f036bad1379ea7d1172375ceb9b6ddcead0bbdce7fff8fcdf4cdc0cdb5eb8acd78b763cd6fec94ccf611f9cbc0b069cb505e02cafdf294c8f6e72fc8395986c6ebced0c65511a7c63dc002c438d050c219a844c19c7855c1816788c11c134cc03691f8be792b0cbe31eb63be1ecd1cba1b9cc9b7bcad2cb73af671b6e288a1b6223002b44b4698b3bdce26b398956eb28eac9cb1bad7c1b12e0ba9b01f7f16b00c6a1baff01394af12edf9ae532b4aae42d19aad74ef34ac013418ab965530
  | 7, 5 => 0xfffc5d93ffa51c9efe2600bafd9364acfcef2995fba9e25dfb48ea22fb3647f0fa63eaaef9fde3c6f822cd17f8181159f746a627f72cb833f65cc7a3f5edb246f5aa601df54c801ef53ae9b1f48db4f3f487882ef4119e02f0ffa549f0c1a738f0806e1defea4737efc8a02fee232b98ee1c3b25edc84c15ed3d216ced046030ebbf6fd7eb693e5beb5b6847eb1bcae4eab87239e973ebefe835be74e79dce45e772088ce702a89ee5fdd998e53d78f1e391f66be2989782e2409462e1693461e084a31fdf9f142bdf752a01df5e8ecfdebad3e1de979f3fdc944d12dc48edbadc3ecb7b
  | 8, 0 => 0x53064a7250a5f51e4f8c4ec84b68370a4999d4f8493fdda94732c7a146710d204518904744bce07c4127055141063c8740e84f8e40c7e7073f2081f13ef803273d4653de3cecc7523b833cf43ad1ad2e378e462f375cae673739210536a4a3bc3674907335758c3a353ad8eb343d60ba31cd2cc23152d1b92efd20052dbc729b2c15bd4a298a64c928775138281f5435264ef7d724ebbc022337f35b1aea0a4d1a017ca41795e897166637bb15d5932113753dcd11f56dd81148f4dd113370610fccaf800f3fa5900ebc67fb0dd52f760c0d30c80a318f15089092cb0833f081074f616d053879fc04d926380373a72902aad2c502364b0c00e490f200e34df1
  | 8, 1 => 0xb29d1a79b1c03c6daec60e88ad2b887fad236b49aa179779a390573ea31aba40a010f3a39ea809f79db428559d88b8ae9c2db8489b53d30196d0746a95cf9faa95a5e40293ed392e92e93b1e9222e7708ed83cbc8e6174548e2c693f8dbb17a38cbc55858c564a1f8a5c0031878bfb7786ca8c498552cf17847d64f584515c6283f51b857df89e587d7af2fe7b9511f577e7dc9d769239d8762e800a7583527674b531aa748f851c73f5bfea73ce2ab671df65406ffad12e6fdeeb236be756ea687be4eb6673a3f364fe0ced64551b2862c0d36d61ea5a3f61acaf40610435b360e2837260800df65d931383586cdc5d57071c3856be7b5a55eec6f455ca6f1f
  | 8, 2 => 0xff4ee851fdf36a02fbb07c3ffad91c3efa8ae9a3f9cf5244f98822def4d53b27f4062968f3b5d1abf3481209f11ca230f110d2ecf08bbb4af023cf4bed407379ecdca221eb937f53ea6b2033ea52f08fe87f2d23e682d354e04b7191dfb9ecf3def13f23ddcd5c28dd4e61d9d9ce1a0cd8a178c2d85ec19bd3803890d2cc32a8d12c9509cf539ec1cd087d4bccf7257bcbf8a2e1cad798a1c7b2b977c6961c3bc28895cfc2838668c23db30dbf932072bf203be4beaa9bedbd803bb0bb57e24fb8d96746b8c5c946b87c35b6b2f317fa
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x6012840094300800b060100960c0201
  | 6, 0 => 0x180202003004000060080800c010000188202003104052860100000c010000128200003004000062080800c410100180200001004040062080800c410100180202003004000060080800c010000180200003104040060080000c410100180202003004040060080000c010100180202003004000062080800c0100
  | 6, 1 => 0x180202003004040060080000c410100188202003004000062080e00c4201000802020025040000200808004010100180202003104040020080800c010000128200c02508000060080000c010000180202003004000060080000c410100180200003004000060080000c01010018020200310404006208080094100
  | 6, 2 => 0x60080800c410100080202003104040060080000c010000188203803108040060080800c0100
  | 7, 0 => 0x40000000800000000018020000000004000000080000001000000000010040400600800000000100000002003104040000000800000000000000200000004006008000000001000000000000000400000000000000100000002000000000000000000000000000000000000004000000080000001
  | 7, 1 => 0x400600808000000000000000003104040000000000c010100000002003104040000000000c410100000000000000040000000000000010000000000000004000000080000001000000000031040400620808000000000180202000000000000000800c41010000000000000000000000000094100
  | 7, 2 => 0x128200003104040000000000000000000000200000004000000000000000000000020000000400000000000000000000002003004000000000800000010018020200000000000000000000001000000020000000000000000000000000000000000000040000000000000010000000200000000000000000000001
  | 7, 3 => 0x40000000000000000000000200000004000000000000000000000000031040400000008000000100000000000000000000000800000000000000200000000006008000000000000802020000000400600808000000100128200000000000000000800000000012820000000004000000000000001
  | 7, 4 => 0x200310404000000000000001000000020010040400000000004010100000000000000000000000000000010000000000100404000000000000001000000000000000400200808000000000000000000000040000000000c010100000000000000040000000000000010000000200000004000000000000001
  | 7, 5 => 0x2000000040000000000000000018020200000000004a08000000001000000000000000400000000000000000180202000000000000000000000000000000000000004000000080000001000000000000000000000008000000000000000003004000000000000c41010000000200000000000000000000000
  | 7, 6 => 0x200000004000000000000000000000000000000400000008009410000000002000000040000000800c010100188202000000000000000000000000000000200000000000000000000001000000000000000000000008000000100000002000000000000000000000000000000200000004000000000000000
  | 7, 7 => 0x1802020000000000000008000000100000000000000000000000800000010000000200000000006008000000000000000000000000400000000000000000000000003004040020080800000000000000000000004006008000000001000000020000000400000008000000100128200003104040000000000c4101
  | 7, 8 => 0x941000000000000000004000000080000000000000020030040400000008000000000000000000000000000000800c010100000000000000000060080000000000000000000000004004a08000000000001882020000000000000008000000100000000001004040000000000c0101
  | 7, 9 => 0x20025040000000008000000100000000000000000062080800000000000000000000004006208080000000000000000000000400600800000000100000000000000000060080000000010008020200000004000000000000000001802000000000000000008000000100180200001004040000000800c0100
  | 7, 10 => 0x1000000000031040400600808000000100000000000000040000000000000000000000000000004006008080000000001282000000000000600808000000000000002000000000000000000c010000000002000000040000000000000010018820200000000000000000000001
  | 7, 11 => 0x20000000000000008000000100180202000000040000000800000000000000200100404004a080000c0100000000000000000000000000000000000000000000000000060080000401010000000200250400000000000000000
  | 8, 0 => 0x40000000000000010000000000000004000000000000001000000020000000000000008000000100000002000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000040000000000000010000000000000000000000080000001
  | 8, 1 => 0x2000000040000000000000000000000200000000000000000000000000000020000000400000000000000100000000000000040000000000000010000000000000000000000000000001000000000000000400000000000000100000002000000040000000800000000000000200000000000000000000001
  | 8, 2 => 0x40000000000000010000000000000000000000080000001000000000000000400000000000000100000000000000040000000800000000000000200000004000000080000000000000020000000000000008000000000000002000000040000000800000010000000000000000000000080000000
  | 8, 3 => 0x40000000800000010000000200000000000000000000001000000020000000000000008000000000000000000000040000000800000010000000000000000000000080000001000000000000000400000000000000000000002000000040000000800000000000000200000004000000080000001
  | 8, 4 => 0x800000000000000200000004000000000000001000000020000000000000000000000000000000000000040000000000000010000000000000004000000000000001000000000000000400000000000000000000002000000040000000000000000000000000000004000000000000001
  | 8, 5 => 0x1000000020000000400000000000000000000002000000040000000800000000000000200000000000000080000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_125 roots_125 7 s ws hint
  | 1 => checkCutEntry dom_126 roots_126 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 31 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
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
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 19 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 19 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_624 : ∀ i, 624 ≤ i → i < 625 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 624 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 625 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144)))) (range_split (range_split (range_split z6_160 z6_176) (range_split z6_192 (range_split z6_208 z6_224))) (range_split (range_split z6_240 z6_256) (range_split z6_272 (range_split z6_288 z6_304))))) (range_split (range_split (range_split (range_split z6_320 z6_336) (range_split z6_352 (range_split z6_368 z6_384))) (range_split (range_split z6_400 z6_416) (range_split z6_432 (range_split z6_448 z6_464)))) (range_split (range_split (range_split z6_480 z6_496) (range_split z6_512 (range_split z6_528 z6_544))) (range_split (range_split z6_560 z6_576) (range_split z6_592 (range_split z6_608 z6_624))))))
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
private theorem z7_2320 : ∀ i, 2320 ≤ i → i < 2327 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 2320 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 2327 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)) (range_split (range_split z7_208 z7_224) (range_split z7_240 (range_split z7_256 z7_272))))) (range_split (range_split (range_split (range_split z7_288 z7_304) (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 (range_split z7_400 z7_416)))) (range_split (range_split (range_split z7_432 z7_448) (range_split z7_464 z7_480)) (range_split (range_split z7_496 z7_512) (range_split z7_528 (range_split z7_544 z7_560)))))) (range_split (range_split (range_split (range_split (range_split z7_576 z7_592) (range_split z7_608 z7_624)) (range_split (range_split z7_640 z7_656) (range_split z7_672 (range_split z7_688 z7_704)))) (range_split (range_split (range_split z7_720 z7_736) (range_split z7_752 z7_768)) (range_split (range_split z7_784 z7_800) (range_split z7_816 (range_split z7_832 z7_848))))) (range_split (range_split (range_split (range_split z7_864 z7_880) (range_split z7_896 z7_912)) (range_split (range_split z7_928 z7_944) (range_split z7_960 (range_split z7_976 z7_992)))) (range_split (range_split (range_split z7_1008 z7_1024) (range_split z7_1040 (range_split z7_1056 z7_1072))) (range_split (range_split z7_1088 z7_1104) (range_split z7_1120 (range_split z7_1136 z7_1152))))))) (range_split (range_split (range_split (range_split (range_split (range_split z7_1168 z7_1184) (range_split z7_1200 z7_1216)) (range_split (range_split z7_1232 z7_1248) (range_split z7_1264 (range_split z7_1280 z7_1296)))) (range_split (range_split (range_split z7_1312 z7_1328) (range_split z7_1344 z7_1360)) (range_split (range_split z7_1376 z7_1392) (range_split z7_1408 (range_split z7_1424 z7_1440))))) (range_split (range_split (range_split (range_split z7_1456 z7_1472) (range_split z7_1488 z7_1504)) (range_split (range_split z7_1520 z7_1536) (range_split z7_1552 (range_split z7_1568 z7_1584)))) (range_split (range_split (range_split z7_1600 z7_1616) (range_split z7_1632 z7_1648)) (range_split (range_split z7_1664 z7_1680) (range_split z7_1696 (range_split z7_1712 z7_1728)))))) (range_split (range_split (range_split (range_split (range_split z7_1744 z7_1760) (range_split z7_1776 z7_1792)) (range_split (range_split z7_1808 z7_1824) (range_split z7_1840 (range_split z7_1856 z7_1872)))) (range_split (range_split (range_split z7_1888 z7_1904) (range_split z7_1920 z7_1936)) (range_split (range_split z7_1952 z7_1968) (range_split z7_1984 (range_split z7_2000 z7_2016))))) (range_split (range_split (range_split (range_split z7_2032 z7_2048) (range_split z7_2064 z7_2080)) (range_split (range_split z7_2096 z7_2112) (range_split z7_2128 (range_split z7_2144 z7_2160)))) (range_split (range_split (range_split z7_2176 z7_2192) (range_split z7_2208 (range_split z7_2224 z7_2240))) (range_split (range_split z7_2256 z7_2272) (range_split z7_2288 (range_split z7_2304 z7_2320))))))))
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
private theorem z8_1280 : ∀ i, 1280 ≤ i → i < 1295 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 15 1280 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 1295 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 z8_96) (range_split z8_112 (range_split z8_128 z8_144)))) (range_split (range_split (range_split z8_160 z8_176) (range_split z8_192 (range_split z8_208 z8_224))) (range_split (range_split z8_240 z8_256) (range_split z8_272 (range_split z8_288 z8_304))))) (range_split (range_split (range_split (range_split z8_320 z8_336) (range_split z8_352 (range_split z8_368 z8_384))) (range_split (range_split z8_400 z8_416) (range_split z8_432 (range_split z8_448 z8_464)))) (range_split (range_split (range_split z8_480 z8_496) (range_split z8_512 (range_split z8_528 z8_544))) (range_split (range_split z8_560 z8_576) (range_split z8_592 (range_split z8_608 z8_624)))))) (range_split (range_split (range_split (range_split (range_split z8_640 z8_656) (range_split z8_672 (range_split z8_688 z8_704))) (range_split (range_split z8_720 z8_736) (range_split z8_752 (range_split z8_768 z8_784)))) (range_split (range_split (range_split z8_800 z8_816) (range_split z8_832 (range_split z8_848 z8_864))) (range_split (range_split z8_880 z8_896) (range_split z8_912 (range_split z8_928 z8_944))))) (range_split (range_split (range_split (range_split z8_960 z8_976) (range_split z8_992 (range_split z8_1008 z8_1024))) (range_split (range_split z8_1040 z8_1056) (range_split z8_1072 (range_split z8_1088 z8_1104)))) (range_split (range_split (range_split z8_1120 z8_1136) (range_split z8_1152 (range_split z8_1168 z8_1184))) (range_split (range_split z8_1200 (range_split z8_1216 z8_1232)) (range_split z8_1248 (range_split z8_1264 z8_1280)))))))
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
private theorem z9_48 : ∀ i, 48 ≤ i → i < 62 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 14 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 62 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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

def target (x : Fin 7 → Bool) : Bool := (340121385508565886226984444440732499968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [3, 9]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [1, 11]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [4, 14]⟩, ⟨.and, [2, 15]⟩, ⟨.or, [10, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_100731__k11_aux

theorem PEqualNP.Outside.V_meta_100731__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340121385508565886226984444440732499968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340121385508565886226984444440732499968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_100731__k11_aux.upper, PEqualNP.Outside.V_meta_100731__k11_aux.lower⟩
