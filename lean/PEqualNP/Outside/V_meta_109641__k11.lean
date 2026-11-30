import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_109641__k11_aux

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

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xffff8888808000008080000000000000ffff8888808000008080000000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffff88f08000008080000000000000ffffff88f08000008080000000000000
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

namespace S_119
def pairsG : List (Nat × Nat) := [(23, 55), (23, 87), (35, 99), (39, 55), (39, 103), (48, 112), (49, 113), (50, 114), (51, 55), (51, 115), (52, 116), (53, 55), (53, 117), (54, 55), (54, 118), (67, 99), (71, 87), (71, 103), (80, 112), (81, 113), (82, 114), (83, 87), (83, 115), (84, 116), (85, 87), (85, 117), (86, 87), (86, 118), (96, 112), (97, 99), (97, 113), (98, 99), (98, 114), (100, 116), (101, 103), (101, 117), (102, 103), (102, 118)]
def r1sG : List Nat := [23, 23, 35, 39, 39, 48, 49, 50, 51, 51, 52, 53, 53, 54, 54, 67, 71, 71, 80, 81, 82, 83, 83, 84, 85, 85, 86, 86, 96, 97, 97, 98, 98, 100, 101, 101, 102, 102]
def r2sG : List Nat := [55, 87, 99, 55, 103, 112, 113, 114, 55, 115, 116, 55, 117, 55, 118, 99, 87, 103, 112, 113, 114, 87, 115, 116, 87, 117, 87, 118, 112, 99, 113, 99, 114, 116, 103, 117, 103, 118]
def mpG : Nat := 0x3fffffffff
def pool6G : List Nat := [91478900029296]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf0b9dfc4
  | 6, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc00cc00cc00cc00cc00cc00ccaa00aa00aa00aa00aa00aa00aa00aaff00ff0000000000ff00ff00000000ff000000ff000000ff000000ff0000f000f000f000f000f000f000f000f0880088008800880088008800880088ff00ff00ff00ff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x235a86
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
  | 0, 0 => 0x318c73e39f318dae6d7fff0007ffc003ff1ff8fe0f837c1b00018e0c7ffffff8000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x35ad73eb9f739daeed7fffadefffdad7ff5ffafe0fa37d1b52958eac7ffffffd6f6
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 38 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 38 (i % 8)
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

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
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

namespace S_127
def pairsG : List (Nat × Nat) := [(23, 55), (23, 87), (28, 92), (29, 93), (30, 94), (31, 63), (31, 95), (35, 99), (39, 55), (39, 103), (40, 104), (41, 105), (42, 106), (43, 107), (44, 108), (45, 109), (46, 110), (47, 63), (47, 111), (48, 112), (49, 113), (50, 114), (51, 55), (51, 115), (52, 116), (53, 55), (53, 117), (54, 55), (54, 118), (56, 120), (57, 121), (58, 122), (59, 63), (59, 123), (60, 124), (61, 63), (61, 125), (62, 63), (62, 126), (67, 99), (71, 87), (71, 103), (72, 104), (73, 105), (74, 106), (75, 107), (76, 92), (76, 108), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (80, 112), (81, 113), (82, 114), (83, 87), (83, 115), (84, 92), (84, 116), (85, 87), (85, 93), (85, 117), (86, 87), (86, 94), (86, 118), (88, 92), (88, 120), (89, 93), (89, 121), (90, 94), (90, 122), (91, 95), (91, 123), (96, 104), (96, 112), (97, 99), (97, 105), (97, 113), (98, 99), (98, 106), (98, 114), (100, 108), (100, 116), (101, 103), (101, 109), (101, 117), (102, 103), (102, 110), (102, 118)]
def r1sG : List Nat := [23, 23, 28, 29, 30, 31, 31, 35, 39, 39, 40, 41, 42, 43, 44, 45, 46, 47, 47, 48, 49, 50, 51, 51, 52, 53, 53, 54, 54, 56, 57, 58, 59, 59, 60, 61, 61, 62, 62, 67, 71, 71, 72, 73, 74, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 81, 82, 83, 83, 84, 84, 85, 85, 85, 86, 86, 86, 88, 88, 89, 89, 90, 90, 91, 91, 96, 96, 97, 97, 97, 98, 98, 98, 100, 100, 101, 101, 101, 102, 102, 102]
def r2sG : List Nat := [55, 87, 92, 93, 94, 63, 95, 99, 55, 103, 104, 105, 106, 107, 108, 109, 110, 63, 111, 112, 113, 114, 55, 115, 116, 55, 117, 55, 118, 120, 121, 122, 63, 123, 124, 63, 125, 63, 126, 99, 87, 103, 104, 105, 106, 107, 92, 108, 93, 109, 94, 110, 95, 111, 112, 113, 114, 87, 115, 92, 116, 87, 93, 117, 87, 94, 118, 92, 120, 93, 121, 94, 122, 95, 123, 104, 112, 99, 105, 113, 99, 106, 114, 108, 116, 103, 109, 117, 103, 110, 118]
def mpG : Nat := 0x7ffffffffffffffffffffff
def pool6G : List Nat := [111382819008616, 100189695599447, 94692187790423, 112417266164592, 65005862809655, 91478900029296, 93799492906076, 106907058007139, 111442847885424, 67204785074231, 100189561385052, 67273773772855, 93721005087860, 111253430693987, 112486625669480, 67205054296119, 87063807866723, 93593333362775, 111391006290028, 86996264446044, 51811892357175, 93592659385431, 93798821554268, 112353093314659, 67333231762536]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 3 => 2
  | 4 => 62
  | 5 => 407
  | 6 => 1657
  | 7 => 2126
  | 8 => 854
  | 9 => 49
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x507156fb1279228b
  | 4, 0 => 0xf91d09f7f6ccab8bf3c112dfed96d5e6ebd90db1e560fbb4e2a1a90add774ab0dd4c3a00d5a394d4d31de025cec0f269cccd2dc2ccb49352ca5df448ca3b54a3c80318c0c5a7ee66c3cf0953c25e1c81be3536beb6c6822da74dda5ea553dc159c8116fb9bb29988935a1414901703218a0f81b788653d4e84d5946e814a14c07ce35fb565e3957463450f8b616b48975d8610ce557a0ef95564c5605561dfa4519d81244fbef0a44d5394504c174d4749b99b3548da21f74515a1e33b4373dc38d43a6236dd95fb341e348031eaf1c223731427235ea965175ffa4f15c42078121497290b36481a0753c0050619da42020ed59400d4dca3
  | 5, 0 => 0x2835ef792772c9b026df174b26d4bf52268ebd8d25d0bc4325678e49223e35972210495c2123f8f620cb0768207ec3181f9362321e40ddc41e0c00961df0f4e61cba7de81c6bffa21b3e07a11b32d5181acd7ccf1a7d37df1a66326419e4faa519af613f17994ad817668e4116ad4cf815d1104015c420781531df6414ae05221495027c136f4f261358a3b5133a84b51292c1ca124f29be1129c32d0fb3adbc0ebf0a300b40840b0b22a92a09e5dbb807e3516d0755150f07020ee805f7018d05c168270546d99a04adeef203e4218f03c10e43038308cb03479037032feef70272a4ff0232a30d0219b371015f2eb200a15822008de039003f094a0023bee7
  | 5, 1 => 0x5798092656bb7532560c007b54605a57544670645424ca6553ed7ed652f1154f522027ab51db1410516e2012507f63514f7456b14f42e3ac4e2571694d32ee324b608ca94b268f1b48ad506c486722bf4864cfcf46cf86d54669940f44e7b28842edb43f41a0f1a7410e1b98401ac5763f65e26b3e724d2a3da64b9b3d8b79443d6028733c9ee8a93b6515bb3ab33c783a7c80b33a23ebcb3a1aef253861612a385e1cf4382112ca37a813e036c0b89f3687e39135e6f99635c801d1356ab657338bf36c32d79214324f44cf31c4536431b3d3d8313138fc30e8cfa4306123002f7570d02f3408552d1833d32d0678a12c9107f429c33331287112042865b986
  | 5, 2 => 0x800dc0637ff8f1637f5614527eb95d097ead6de77e86e7697c3f46347ad0768c7ab088417a90591679747298795e665678ed26e378b2e2b0785ba2c1767ff644757a07ce753654ef74777ded741e9524733d6cfe730d06d772d7f7e671a401547082408c6fe9f3396eb8d20c6e766f1d6d66513b6d40a6d56a86fffd6a6705ec6a54fc326954549f694b187a68d548d068cab51d68280581681e094f681dadaf67aab9a166ba4d50656bffd3654be5e164d65dcf63f00b946360b3cc634f6c2e6341c690623b0b3061abc1895fb0e17e5eeeec895ea924c75d8c53c55d45852a5c005fa35bcf0ee85a018eb959fce86359b134fb5844dbbe57e49de757dd2f15
  | 5, 3 => 0xa74dda5ea6d62faaa67c1d42a64a20c2a47d3432a3f3f310a2fda270a2f84c1aa1d0a52ea1cf5501a1132c8ea0ce42f8a08ee02c9fb19a529f6b6e1e9ed6336c9e6eb4cd9cd2bfc49c8beffa9c401ea09c34175a9c3236ec9bfe0ceb9b8e79ed9ac446699a65e22d981c45f1970cf6b896b6e221963dca6b95c00b81950b037a932314c7913d35c79137ae53908692f2907cf3b090451e17901381f88e8ca8fe8e78a79b8e5503668c9895708c44d4f58bf84b568bb46b3a8b4069ac897a342d887f1a0288760d5d8852245487f00cba85d08ecd85c5bbce841d53ca8384a3e981e5954081a6d8f2812af92380c56fd880a10dab8080d15d803b81348027cb08
  | 5, 4 => 0xccc925a9cc1cb8a1cb9c528fca2f6e26ca24a03dc99f0ed8c96a3c3cc9031e28c868aa11c6fb012fc6eb6ce5c620341cc557f7a4c440ce9ec35e13ffc30dba41c2f34127c2a9b912c2a76622c265f014c184d850bfa6612abf458d31bef1f360be71a9acbda2f5aabd78a402bd4a041cbc2520f8bc1cf97dbba34a91bb282004bb1287ebb98d1934b7e8e1eeb7bde9c8b74a8919b73fcb38b6b567f7b628f590b5be2be4b5706368b548ce82b400669db35df8a2b2a3f77db2871265b210562ab1838b45b05c28b2aeba14d4ae9c8676ae4437ceae04305ead94f0eead481f27ac5537d5abfc4647abfa5f19abd55a1eab528c72aa08269ba8747fa4a75aca26
  | 5, 5 => 0xf2fe9d8af2a20e5df1faea03f158f9c4eecf3f10eeca0cc2ee506e6bed58c8ceed2eac76ed170409ed079ceaecd25f4aeb975400eb43e2a6eaed6c7aea23362de901b934e8c9af8ee74da9e4e722de0be6da98eae64bf0dae61761e1e5ce7e1be364cdf6e3304f02e269433ae21383bce20f67f6e10ab9eee1078e08e103c6afe0fd37eee0f30563e0d27770df3a693fde580fdcde074bbfddb93a60dcbf1e9cdc61a418db86f6e6daddad12da4fe522d9a4d06dd8dd4c06d8cb424cd8ad6840d78a1ce5d7597bdbd711a298d6f4d91cd6462f45d599df40d4776e25d3f3cb4ed3580e1dd1b80caad154ad82d0fcf056d0c1aa21d04e96ced00f7cedcf84c9ec
  | 5, 6 => 0xffb51aa6fc3b3172fc2322dbfc014c46fbfc473dfa6e4e9ff9bc7733f9b1bf67f991e0eef94f0955f942ab8af92009f1f8e6e6a9f8a14f81f7ed21b4f6a2b169f693575af66017b5f56284f4f3f3ea21f3b3fd74f38ee7b9f313e723
  | 6, 0 => 0x78d254f077eb0bd0750ceff074f7bec06da12bb0697ad3606953b8d06695e2c0652088f0650541006366b8c0607fbac0600e00005baa06a05ac4ebf05a3d0b805a2b92705137dff04db924d04cee05a04aa244404a6e156048cfd66047c4d10040fcc0e03f4838e03eb20ac03e86e7803e4218f03deb84b03d2506503c1a69103920848035fcde103500332033a12450305d7fd02d69ca502bf9df5029c5872027035f9024a33b102451883024113da0239c64c02330f9901f906ce01ea1c0c01dd052301c6b55201b316ea01b1e6520164b52c0100b66600b0dc9300ad6d6f00aba5310092c5e8008f4a78008de0390081f9bc006662d6003fdc580005204b
  | 6, 1 => 0x108faf45108ea3721069c4431066f9201046c47a10459ded1032627110319c8a101816120fa9aa1c0fa991dd0f8fb77e0f840e720f7a6dde0f42895c0f41b4830f37a03f0f2a86720f2139620f16fb550eea96290eb8f3270eb3da640e7293bc0e5ede980e127f860dfdc9e40dcea0550db76d840db140450d63052d0d5c7ad50d3126cc0cf95e9b0cea085c0ce7ead00cc6ff2f0c98badb0c9199e00c52cb8b0c3b00990c3225bc0c248c490c1047470ba1bacd0b8b219e0b6e44930b48c93f0aecaf100ae83bc90a96b0a20a380ef10a2f024c09d210e409baf7d209a901a909a3b041093e27bd087c4cf60850f70a0812a18407baf4b507a7391807988283
  | 6, 2 => 0x1941ab7d18bbced0189c37bf189c0471189ae13b18660f521861f38c183e7928182a31401828a543180ab39d17f6bf5a17f07a0717aa65581753c44f174f6f3916ce0500169dc4a61688b7dd1681c59215ddc29c157ef281157a9a3e1575f00a155da211154b856d1533346e1531df64151b2a3a15027e5214fcfcc614820ea51419ce6e13fd3dfe13f18cfe13cb7d9b13bca45c13b7231c1351cfc01341f42e12f62ab612e3c1e412d02d1912bc17b312a78ffe127ba08012660b96123f87e1120c4a2411fe130611e63a3b11cc76e711c2d2f511ab77011182fb25117be1b21167814e115cd922114c7fd11112e6ab110c7f6410ff61e710e856de10d6425a
  | 6, 3 => 0x21d7487e21b7d72221b72bf421b4caf121b3774121b2d0de2191c7fd216a47e3213fcb4d20f66c7a209eaf1420837aa420646ae12063ffbf20505cc820289a69201b9f632002b2dd1fe3d5ec1fdd607a1f42f7941f04679b1ec71d3a1e4f21d71e3bccae1e0f05271df9138f1deb2bdb1db701da1d96468c1d76bfaf1d74e2181d54096c1d41d06d1d0ee2a41cc012f41ca11feb1c9e7c701c8bfb3f1c2190891c1ed71c1c06cef51bd6a9a81ba9dc6a1b8ddc0c1b63da3d1b43dbcb1b3e90331b211bbb1b1a9d541b0b39f11b07dba51b03a3331afdebc31ac95f001a877a0919fdc81619f4143319bfbbd019b7598c19b0bddb19900e9619869bf01982da98
  | 6, 4 => 0x2d0d49122ce913452c762c272c5aabf92c14dabd2c0753bf2c06ecb72b24b2f02b041f822af95bd02af2cee32af218a52ae4568f2aacf2b92aa2ddd82a9d57612a736b132a64b9bc2a48dbf72a4755e729f5246b298248cc295a9a1c295071f8294804992930015b28f0c4aa287a2264283a234128351231280315b127eb586127d25e5027741eba271df39526be2631267565bc26264fc7261559e62569cd6225667d9625482b7324fe15e924fa8df2247fe772245defd023a228c02397180723899a1d23614000235a28802358354d2324eae022f884d122f3d384229bec38228eb967227b31492260cf5722411a9822303a0c222ae81c21fe232b21e4b552
  | 6, 5 => 0x38116d9437ff14fd37eda62037e1ea7f3793dbf9377e66b0375cdd6b375b7e3f3715e2d8370ae5e63701c37136bc079436234e193603aac235e31b3a35d56ba835becfe035b95b8c3535d470350892ae343027ad33fcd54f32d7921432c9ecbe32a584f832a4319a325c0a10325099d9322c3b5e32132bd232039910319fb393316f7784316da5ff31362f9430bfa56c30bcecf130bc59a8309eb5ec307309c330637ca4303d1a2c301aaa4b301707ee300e2d19300955903003fa4c2fea24322fda68312fb0e3eb2f8d343d2f7295872f0114162eb27f022ea1c7412e8bacbc2e16cbda2e0414422dd849502db354082dadf7e72d8665462d2a4ad72d23c8e8
  | 6, 6 => 0x415b07814155a4da412c8540410f649741052d7540fa576a40da280e40d9e4f240431bf440364f763ff6d4193fdb776f3fb3ec073fa7a1a63f7937663f4b57233f36acf03f33a3423f3198f13f10a6643ef4197c3eea254f3ea26c4a3e9529e33e8a16ef3e53ca763e185cf33de655513dde15e73dde03ae3db28e653db236bf3da64b9b3d52c6b03d0a24ad3d020ece3ce114f33cdebdc23c8e64043c7a60a53c14f1733bfaa8e33bc0369b3b9ec4643b5446423b34a5df3aeca3733ac4d92d3ac3b1033ab10e5a3a0f6fdd39d9a50139b96ff039b7f7b939a848aa392852173915264c38ea755438c5309538bfb298389932fd386e5ce63861612a3837efe7
  | 6, 7 => 0x49c33b3449ab2f4b4999a8374955d55f494c2cad494724f148d04cc648ba4a8648a461d448a169ef486722bf48628d5a482e58f5482c0745481d8b40480d140247a218a14799ae3f478c6b6c477a5a024710c32f470f519746d9b8fa46a1b64f469cac584685408646647ef246500cda463a32fd460e47dd45f4bb1745ef54bb45eea3bb45be1f8a4596a21b44e7b28844c6af3044bc78d844b99a3d444c7a18443d782b441ee50343dde26d43d5557f43af69e043a4fbba43a12e57439de46a438d4fa3436dacba434b0b30433088e843202c56430754b242efe5f142d6994c429c2e48428bff0b42843d2e41d00fc841c3ee01419daaec41950b2a417ca259
  | 6, 8 => 0x51d1490751c871dc51afcd6f519830b1515585915110b346510eed3850bcc9b550b8bdfa50a2337c5080a7875037863b502f669750202b604ff9c79b4fc8b4a24fc6a94b4fc31a094fac95824f77209e4f6eec1f4f18a1794eb54e434e85f3a84e73d37b4e571a5c4e4393294e3788744e347c394debd66e4dd5ad904db3413a4dabcc494d877c554d5713c14d4789c14d4401ca4d2113f34d2111e34d08a25b4cffaede4c710bd54c6604114c5cd4a44c4779f14c2337da4c1c492c4c0e23384bd2511d4bcfb4364bcf75de4bbc8cc64ba9c2104b8fc6f84b846afa4b7a47e24b74d9024b6e4e124b390d814b0090b84af72e8e4ae33c9e4a8b5bb64a219f00
  | 6, 9 => 0x5a84da6e5a4a49935a1ff45b5a02e3c35a018eb959e77c1f59d22da759cee03e59b8d3fc59b6d1a759b134fb599ed12b597920c0597504fa59731a1f594311d4591270ca58ef526358629ed35833980a5825053f580c35065801fd6b57ec799a57b0c8bf578bc7085776848c576b5193575116b15716337856f2029d56e0e05056b3b8bd567aacbb56694c515667787655c9aef1556d3cc05564f9ee555711b85556bcea550b283854d9a36254beb7fb54b82b0e549429015493695a548f2b3e5447c6bf5447c56e5446706454451a145418e3e854170f5253ed7ed6538d6e035341ad4c531ebfa352f65ee652a7807e5285f1e5526e4e7a522c2a2a51e35d0f
  | 6, 10 => 0x62a98c9b628b6c5f6289509462466f0462355b8561d70a9c61d6c9bf61cde8d561cdb70061a24acb6170cf40616e53ae6133e92c61295b396122399660f35e2e60db3f03608d195160857f85608163bf603631f4602fa5075fc0b88e5fb4b9e25fb3b4465f84ec165f8409ae5f6ee6ff5f33f8fa5ea5c1675e9952475e7eb95f5e73ca4c5e579a655e2a12d75e0cd01e5e07110d5dc555465db18dde5da117bf5d7c99135d7ae3fc5d7041865d3febd55d31a2e15d26d8955cb673b35ca0474e5c9f60f25c8b50af5c76ebab5c4c6f2d5bbe0abb5bb5b0eb5b8c5ba55b69bd485b6689505b3e23445ae666185aca6afa5abc9e6f5abab3335aa411995a95ec06
  | 6, 11 => 0x6b0be2706ae7565b6acd3bc36ab9430b6a82a47d6a6dd7726a6167356a5b16076a14c5476a0d61d969f5565469ea617869de7f02698e87f3694026e068ffa52168dbd2fa68a1d065687162ba681c6bd267feb5aa67f5e2da67d056d067a3aa026789fa006757b69666f5fce366f36dfb66f06d7c66db2f5f6686123566534dcd661891cf66067ea365cfa56065c7fc6665c21726656b1f58653f6c1a6530cf976514ecda64e3207864bdeca364b44d6164afce32646d39ee646ba7776461087464534eca644adba964441cbb6437fc4e643719b66420de17641ace3e63d2ca8263d20e9663834a7063773cf56330a4876317e43362f1cfce62d32d4c62ccc5a2
  | 6, 12 => 0x741a191f73f335e8736a946e736450ce733e5bd17333b76a73238db172ed7d6272e863fd72d4cf8e72d3c39772b0d60472874b5f72836a6d7219fa3971e0f65771d6a3af71b7a15171ad89477185d2af713710577128c1057103be5e70ed799f70dd7e2170ac01327085a6f570840884707d7a1a7035669c7033695b7009635a6fb074a96f2dff6c6f12d2026efac4696e9d3bde6e9b15a16e52e7e86e3817936d6b26736d4e43b86d4504996d31f0926d19c4c46cfcd7956ced37806ce6535c6cda6f276c99b38f6c5f97066c52b8fc6c052a136bfcf97e6bfc0ad76bf8ddb86bccb5466bbf4e9a6b8be7c86b8689256b7998b36b5a67556b445b136b0e289b
  | 6, 13 => 0x7c27438e7c1f694e7c1758707bf3198e7be375b17bd73e7a7bc93b4f7b8bb6e97b4f91d67b4ad5dd7af372e67ac4900f7ac037177aa083e37a9fdb987a58f6c67a46ed0c7a11cc447a0deea679d8420379bd3c9879a616a378fb9d8a78e687cf78bdc5d178b437ba78b2e2b078b06925789afcba788880177883819e7882ab7e784c4c49784624e7782e72fc781df75477f9d864779205ba777a647a7771e2f677705111774cd5c87713f2ca76f112ac76d1e14e76c340ed76bbd50c769e6ed0765c1173763f26d9763d1aff7625a39376128dff75fbcd0e75f5402175c74b61756cf263751f64a174d5f08774d4c0c374c900bf74c8a7b67499710874594393
  | 6, 14 => 0x86db512e86d8defd869b915e8666e3e185fb01b685c74a6b8599d186857a0332854ca8a8852db0c085296847851ae0b885125aa18500852684e8e3e68477fcff84061aa583c4aaea83a9e33f8371525d8313ded2830f81a083097fb382fd254582df5fde82a1e0a382a08a1d825f4ea98250b4c38246d528822cde8a8222760582185416820476f181ecf66081e9cf6b81dcb3d681d7c5b181c294988192123f818ab88f811dc0a88113b99c810ab02b80f7c2fb80e4a0c880222337800031977f54d1e87f043e817ec8dd427eb9efd47eb69d9e7e5a20d77e2f41d87e1faff17dc087247dba41357d556a4a7d48b6a07d4621b07d0baad57cbc1fa57c6757b0
  | 6, 15 => 0x92a8a5a592a489df9213b11f91cbcf6891ca9f7e91bfa76a9194416f9185178e9077ff1f90541a4f90313f188f8602248f70bfcc8f523b638f17f2528f0a00168efee7dc8ec126828e61c8a08e60cec58e4e71448d4f57248d3cc2118d0d0fc28d07e7708cf978fa8cde85718cdb9e198cb6adc68cab9e8f8c977c688c8170268c69173a8c5f4e9a8c5c1ac18bb103c48b7ed1d48b72df238b6141138b42234e8b34832f8b1d6a7c8abe40b98a98fbfa8a400a6c89c73af489b47b5d89ae7b04890e09fe88bb03d788820f848871a77b886d93bf885cfef8883cb75a882d9fa687f00cba87c4dc2b87bce2e387624bec87614757872a812386fbe46d86ec59e7
  | 6, 16 => 0x9b77f41d9b3359b79b31d7d59afc38d99aefdb209ab8ef999a51702d9a3cec159a3152829a266c3f99ff69dd99d7381b9936ed77992fa72f991f8330990f396d98d82e2d98d201c598d1fdc5988d96c6988995fa98215d08981937ce978dbe2997783c50975bf75c9748290a97419e7a973d1f44970d921897010a9a9700c6aa96e112c396cbaced965ccbeb963b27ab960b46a195bd008195a67ac895906e8695800b57954a71f89534e1bf952bf556952292e6951ed69594f379a494f07ad0947c44d7944e9deb944bd42e944bb6b9942ec9cb94280b8c93f9efdf93c570eb93a3db2d937694c39330ca33932e7883932000eb9319327992fe652392a910b6
  | 6, 17 => 0xa5bd2471a58a32f4a5511314a4e7df9ba4aae4d2a4a48168a45470f0a44fa826a443cc89a4315785a3e08898a3837c4fa358adbba2ffbc2da2d21107a2cd605aa26e2cc5a2586a2ea2549777a25472eca237b807a221b5dba1f29486a1d41233a182c09aa17e522ca1662e6ea1585cd3a0e4bf19a0d3c9fca0cc4985a08d9de1a0676b2ca031d9b99ff89d659ff648559fca49b29fbc04229f95f4bf9f820e749f4d78439f1b55269f0c899e9edccf939ed866b49ecdf5019e5c01d79e4b23749e4a647c9e44b44f9e1bc1949dd668899d9cbed39d6781339d4219779cbc28ef9cb2d98d9cac30cc9c8671be9c3fc8939bbc77e59ba652829b9956539b83381f
  | 6, 18 => 0xb1344486b0c88d0db0c8059fb0c50516b0c14098b086eea1b03d5205b0262ed9b022a927b018e720aff5bf77afbb93ceaf3fb279af0fa23aaf089259af056e46aedd112eaebfae0baebf6d90aeae2e57aea6512eae457031aded8095ade8c755ade76c99addc2a1eadacf30aad9645f8ad0585eaabe249e6abd9196dabd6af28abd55a1eabc48020aba5f90cab1aa21cab0d6eb8aaf19070aa51991caa50e175aa366a38aa0643d2a9d066d1a9b52bdaa9b4e1d3a95f926da94b0ab8a9301253a913cc10a8a388fda847b27ca82a5386a807e5dfa7489722a71ee7b6a71dcc7ba70e52efa6f215d0a6db0dd4a687b3aea670e93da60c8a4ba5e4c579a5db1dec
  | 6, 19 => 0xbc38ba91bc1309f3bc03e232bbdce0babbd7a17dbbb49b56bb850395bb6d7ce6bb282004bb11f29bbacb7c63ba81d442ba1a5619b9d71184b96108cfb95ee692b8d7ee2bb8d7c036b8ccad42b8a1eb89b7c4fa25b7a47ee3b74cbb00b7485bb4b73fcb38b73ea29cb6f39941b6f051cab6815e4fb66527a1b61f935cb5f8705ab5d6ea2cb5d3b896b5d36db3b5bb1875b5a7777eb5960ed5b56a68d4b5105e0eb509d121b4f9df5ab4f3a4adb37d4853b373d6ebb3719227b36cc8c7b35df8a2b32d98ceb307c6e8b307b491b2dbc950b2cab2bfb2a1c493b29f391db21a17efb1fdef35b1e9608eb1969782b18e77a2b1873672b17c37cdb15c3f72b13d4404
  | 6, 20 => 0xc6fc7d8ec6fc4adcc6e8036bc6a1b901c69243edc68e2827c685a49bc60e40bcc5c7014dc58b0e6dc575022bc55e0db7c54e8b7dc4dbdb6bc4db8fd8c4b4ec78c4a78efcc404e23cc3edc59ec3db95b9c39c4a99c399b3c6c395020dc39019fac318c87fc313c7cac3016673c2ead71fc2652a79c25a0997c2286fd2c20a9b49c1fe537ac1d3ba65c173dfa9c12ce516c11ed75ac0d309d2c0cce4e1c0942962c07bef13c0715953bfd73201bfbd137ebf778c79bf5f408abf4ad309bf446e33bf191d62bec39332beae3ddabe57dd98be3628a8be14fbefbdcf3113bdadcebabd80187abd75692ebd1790f2bd018b64bd01093fbce36795bcd486d0bc8ab411
  | 6, 21 => 0xd1865d1bd174f995d1672bbdd1631118d1511f7bd14f9390d12d4ba0d0fbd89bd0f2c9dfd0d970c8d05309d1d04d0fd9cf2481acceebe321ced6bf54ced5ffadcea5de9ece23a8e5ce1e40d6ce12528ecd9d6b2fcd99c681cd5f824ecd198198ccd9993accc4d28fcc976d32cc666c6ecc4c0126cc329a13cbf05ac8cbac0d68cb8529e9cae76039cacab10bcabd4080cab20bfdca96f9c0ca7a1c8eca782900ca66455bca5676e3ca448328ca30c330ca2f6e26ca25fc57ca2017aeca000d14c9c9f49bc940b114c8907e40c87d9b2dc8442944c83d67b9c82e6cc1c82a4d64c82480c8c81a9fd3c7e38e27c7ce448ec7c52007c7b674f8c7af0f33c72efdfe
  | 6, 22 => 0xdd28bb40dcc218a8dc4c9799dc316c71dbc489d2dbb0ea01db6a29eadb6566c1db142697db05b245daef20b9daddba99da530fdada10c9d9d9b7d84bd9aef4efd9a0a834d9998dcdd97cd05ad976436dd9312023d91e4d40d8e548a3d87ab61ed8746a21d8738a82d83f334fd8390138d80ee72bd807eb99d8007988d7fe27d8d7debe5bd7af6d2ed790669bd7743934d69f3f2cd64e113cd636f46dd5ddbf54d5ba2b2cd4d7a05ad4b6ec9bd4a9c451d484c1aad45a90c9d433ae38d42d047ed4237c93d3632eebd3271501d315fb60d2de7b90d2b86c2dd29cac26d2744e71d25f7a9fd2455b33d2430983d2385840d1fe55abd1cdeb37d1b91adfd19eaead
  | 6, 23 => 0xe9c60cdde97c0502e94afb38e9484db7e9452bb0e8fd5df0e8a58c0be8a4789ee7e083cfe7ceaa46e7b819fde771de66e74edee0e722de0be720a5c2e71d057ae709c016e704dad0e7039372e66d0646e660632ae618a4ebe5e59d31e5d11708e56e64b3e54397e4e5371a81e525c095e51306fde508611de4d1b571e4bc3ec0e4695effe456bbf4e43f3ff7e4211555e41e8176e3eb047be3e77c84e32bb12ce31ba90ce30fb722e2e466b8e2c55a85e2ad8f31e103fec7e0ef1aa3e0ad06f9e08c6b4ae05ab231e02e6694e00a92b9e0000a04dfde5416dfcbe82edf7bfc2cdf48fc6ddf4548b4deb250d6de2fe626ddc41f25ddb95492ddab81f4dd9eca22
  | 6, 24 => 0xf527f9e3f4d9645df490ecd5f484d9b0f457ac13f42be822f3f88bd1f3f58140f35cf643f3593c3df356bed0f2b67c0df2783775f2505572f241e0cbf18a24ecf17f02a0f15fbe61f1388f98f11422f5f0a2fa8bf052c3e7f037b112f0187fb4f009e1b4f0027372efdfa4caefcf0d9defc13fc5ef864d15ef4cdee3ef06198deea16bb3ee97a167ee86cd76ee64fd18ed733852ed6d21b8ed20f704ed1497e7ecf42d05ece9c096ecb90a7aec7b78c0ec7854deec3936afec2480f2ec1b808aec10b77aebfa37a4eba9ae41eb497ba6eb3994abeb344af7eb0f39bbeb0d498eeb088ca2eafd1551ea8cd3c6ea83aa0cea72a3dbea4111fbea0e3f53e9d883c1
  | 6, 25 => 0xff89f5e9ff4599b3feebc301feba9352fea6db5afe99c6d1fe826421fe7d3c25fe149cd2fdb6ef26fd579cd0fd4ab9a8fd40b908fd3fbb98fd047fa0fcf67c99fc7dfc51fc697d30fc501e19fc3fb542fc180b09fbf7f895fba46656fb86ff38fb82cf48fb6d0e51fb6882fefb5fdf27fb1b8f8dfb175b45fae79775fadf5d54fa935a34f9ef9e47f9ce913bf9bb5eedf9b09f95f9439f9cf913b3e6f9005848f88ade65f7ed74b3f7d763e6f7cfa137f75f22acf74ef427f724de79f706be6af6feb5f8f6cd9e8af6b1cd7ff6af7bcff5df3febf5d78a13f5b453fdf544259ef52d4bd7
  | 7, 0 => 0x5d687110587632c0586fd350581c80d0581832305809f57057d9fd9056a1f810562d82e054720d7052a474c04efe59204e02bd404db924d04c274a2049854cd048598db046c56c7045ad59204597f0c043c4d050430c5bf0409a9b203f3980a03e62a9203e5d37903d149050390baa0037b898703652a7203507986034602490303706302f6ee5302ebf61a02e672de02dfb56302d6e57702d6b59702ccae8b02cc835602ca493f02c3a51a02af43b6029d95b7029c587202830780023627df01f2ab5901db182601d9bbc601c4277f01c0909e019f2c06017cc7dc014b17eb010daddf010679b400e3454100d8376400bd337000b0dc93008ee9840081f9bc
  | 7, 1 => 0xa3b04730a35e04f0a1ce84e0a15f3e709e8b8d709e6949509a901a9098f6645098f4acd09886791097dd11a09784a480975d7d209380fd4091a3c460910d4510908571508ff05a508c7817008b4d95c08b20ca808a54ed608a01360089a90f10894db8b0891d3ec087b95a00878cb860846faa108140863080ed28007dca6b807cc3bbf07b3f6a507a7391807a21f26078b162f076ca8b5076496840752c675074f7bec0748daa60747347a074491e0072f7f9a072b8fbc07059d9706e6a5af06e25d3606d3d5a706cb4f9006c6ce2806b7d867069ee059067ddc870679547206779f6f06702c4b065e0f150633d6100630f1ee061fa530060665b205d95f52
  | 7, 2 => 0x10a652db1094c656109319551075d190106e26d4106c29871019c3b40fde9e740fd04d310fb3c6fe0fa26a3a0f83abb90f53e3df0f3ac4c10f3385cf0f2360c70f026a0b0ed1cef50e977a600e8b8cce0e6fa2b50e64937e0e5da48e0e3a65150e1cc3380e150fb00dd5f7240dc590c80dc4372c0d69f8b30d65691d0d37c6c30d1cb5990cfb183d0ced781e0ce5a85b0cd582ae0ccac0af0c9f47c80c98badb0c5b59e90c51f0e90c34edcb0beeb3c30bc436910bb75b310b7f0b8b0b742e510b3ce6620b37ca880b26de100b0f40540ae799f30abd4dfe0a96b0a20a91bd830a7c9e080a6e173a0a61ec200a5779500a452a260a413a8b0a40b7300a3ba75e
  | 7, 3 => 0x1714fbde16fa6d0e16f6858416e7374416db87d516d19f1c169dd27e166030cc165ad6cc1652a297161db57d160187df15fc2c4415e1007b15dd931615cbbab215cb22d61585e0cc1581e159156458fb1562840b155cd01c15418abf15325baa15209faf1515822c1506e03e14e9bf2214d8f5da14cc3b9f14a27132148ced4a14577f521405b54713f2072013db80c413cca60e138e48961383946d137d159a134d365e1320877213090ea91302902812cb213812b58a611262d8e9124aeb8b124a94ac12373fbc12365c3b122445001216783e120d0f3e11f60a9d11b5688e119b4df511474bc3113ef713112ebfc41129b4bb10fe772e10d0e74110c2f505
  | 7, 4 => 0x1bf5e1041bea47711be5404a1be0f1111bc4decf1bbca6341bbbfe191ba9698d1ba8ea7a1ba8c3501ba25f9e1b86d9071b63da3d1b56186d1b0f92d51b02f95b1aefe2661ae187861aca92671abe4abf1abab8251ab7357b1a91231c1a8af6b41a468bb51a35a33b1a20c47019fd9fed19f1e19919da51f719b7598c19a372361982da98196e34a219542f8a193bb125193520121931313f190cafac1902c96319011df918fa936918bbced018b6bc6618ad8971188835571874ded0186bea8618660f521861f38c183a5e921836310e182d10ee1815c0da17ef94fc17e67a6017c43b9017aac0af179f56e0179d473a179a8b2e1776e90c1775f57017496375
  | 7, 5 => 0x2203a0be21dba33e21af3d4421833ea12174f911214ee9ae2139c96b2126975e2123624f211720f520d44a1520cc771a20c57e8d20bf63c920b904b820ae554020a9d5a32095c482207969142071e495204044352014f6c6200d1e75200418632003596b1ffd1ace1fd4b6831fa8382e1f6981191f259a1e1f14fd061efb0e661ed357a11ec5cdd51ebb6f221e9f194b1e7632cf1e6bce7c1e65ae7a1e4b7a2a1e2708db1dff30a61df8bd821db78e311dad68741d524b421d4a22ce1d3c2d0e1d2346cf1d1a6fe91cfa88f11ceaccc41cd19f961cc6e9941cbc460c1cb242451caf01861c9e7c701c8014c21c71e4881c6ac5251c234b381c1b4f211c0c404f
  | 7, 6 => 0x282aaa3b2823bbeb279ef905279dba68278b7ca52783e38b2763609f275d7f38274327e32738b3a4270a080326c4124826b77d20269b937e267f7473267a268c265d76572650a4c8263df872261f05832608a2b826089d1525fb628a25ce221c259602d1258c272125796218256d331d254d36b0253c713e24e5ae9b24a7126b248b05f6245a37a02457c9732435b99024115f1d2406987f24000e5323f4142323dea53123daaaca235a28802347e6ea233bb589233af7222324eae0231f235d231c6d48231151c222f6e54d22ee679722e8322522b5c85222b5b1be228ad9c722853e7422776461226f8be622689d96224692d022296db42220601b221f1fc4
  | 7, 7 => 0x2f4bbf872f014c3f2ec406892e8678ab2e30869a2e2d424b2e2d2bb72e2afef12dcef4e22d94e5da2d920e5c2d5eedfb2ce5a0d62cc663a72cbc209e2c31cb812c25723e2c0bc31d2bfb0b422bef5f272bc41b672bbf38c12b895bc02b7a6b192b6264c42b2ee6b12b18875c2b183a012b03ffa72aff086d2af218a52ae907422ad765462acc7b582a9d14172a994cca2a6230c02a5445af2a4b17672a4ad19a2a4755e729f043fa29ee3a5929ecfe6d29e3487529d444ed29d1f33d29ca4f0429c0dace29a94a662988a49429624d3a29480499293ffe742912ebba29018c1128ecd37628d669cb28cac30b28c82b4228c747de28ab0abf28a985ec2891e9e2
  | 7, 8 => 0x350e015d35001e8d34ff7c9134f45d3e34d3c21a34c0a980348d50cd347febe23445b45f343ade3b34176a0e33b6e42433a2557d3395ed0333886e783375686b335a973e33476c91332741693315346132f2c27532ed3975328181fc327dfa05327a35873270bec3322bb6ad321fda7831ee417431d5f72f31d5528f31d2e41b31d1dc0f31d1db6931b6299731a1089d319fb393317052813131f056311bb387311a6e2f30f8a76830ea050630e893b330cb162a30c7cc3530c1874830be633530b7f1f03096061d30672346305d900f300f02c93000c3ad2ffe65202ff9323b2fda68312fca65242fa77c282fa1bc442f9746aa2f8a5a372f7295872f4f3ae7
  | 7, 9 => 0x3bd347683bce382f3bc014803bb28c653ba5cbe53b8dcaae3b8b09733b70ac343b4132bd3b3278ee3b30234f3b1f020e3af9c0d23af7f12a3aee77d83aa8be943a9dbba63a9041623a6dfa2b3a6769953a486f223a382cfe3a2d5f243a24e77839e493de39db5d6439cae2fd39baf75f3976a0a9395d73d2393dc0473933101a3925b91e390ef41a390150a338e8bcf238cc001238c5309538ab1dfb3892a318381e1c9037c176d23766c3b437235dc3370ae5e636ed0eab36c2c61036bae81436b2d449367e9fd2366f70bd365f732536572386363a718b360e644d35d2ac5935cbbfa835becfe03582d56735775a99355cc05535548116352f1c33352a8716
  | 7, 10 => 0x42b7ec7642b550e6428bfec14286ca78426ad75b424d9182424d1e514248d2cd4234e40242308009422a4e424210592f41fb8d3941f4466341ded95a41a3321741950b2a419026f0413f3aa64128b85840d9e4f240a2844f409c5c4a409158dc406ff8b6406732c94062af31404c565040106cb4400ed1ea3fe87d793fe75d4c3fcdf0de3fbbd9593f88ea0f3f66c3a93f5d3ac63f4703b73f2e5e1d3f2abd0b3ef8de9c3eb9fe2e3ea1ee963e663c503e61e7e03e5784fc3e416e883df1af803dbcd7213db5a0413da1925e3d6d90453d4b42323d2edc593ce114f33cd85cd23cca105d3c94d2bd3c8db4783c7351063c609f2b3c4c985a3c40ff8f3bf4fdf7
  | 7, 11 => 0x494a500e4931794e48f4b38e48efb45548eba98648e27d6448d1af4748b5d9e748a6f85548a52b6f48a169ef48a0f85a48a074f0486b8572485aadf0484b38dc48471d16483e998a48035e6e47f4ffc147af64b847a1ee1f477ff63c477f1ed3472df71a4724d71346dbfe3246d50fe2469484c7466de167466083eb464c7731464570ed4640145346152d404611317c45f90d0d45f068b245d6044a45cebaee45bdd72b4596d49d4590dffd456e46a545553f88454df6fc44acb68144834c9844620082446036eb441e1f68441830454412fe8643f2dd6543f2c6d143b73dc443b590c3438c9bc74361a93f43442cca431e5fe6430ab45442fabb9242e5da05
  | 7, 12 => 0x50677d8e5001ecd54fe8e12f4fe461ae4fd735c54fb79e304f9e9e3c4f9b58fd4f7c41694f7b6c3c4f56601e4f52bb704f475a144f3dc68f4f2eb7bd4f289dca4f18773d4f11e08d4eec97a34ee7563d4e8a9fb74e8401234e6f646e4e5062214e04f6154debd66e4dc50b7b4d7307324d3e1ed84d2bcbe84ca055284c83a5fa4c76356f4c4ac2b94c44d0584c0f6bd24be9b81f4be566ed4bdef1464bd606374bb902034b915ac24b846afa4b5b394b4b4903c74b0f9b704aff25964af5abfc4ac5b9a74abd17144a9105ab4a62d42b4a49732f4a09aeb249fd1e3349dd75b749d394c249ab2f4b499dfbb94991c11b4982a83a496f69e7496804224952ffe3
  | 7, 13 => 0x594fb6625908c12d58f9c31958ae9e8f588962b458854e195882c5a257efe95c57d5f08357a31bec57896fd0577743065776848c57725e56575a42055744d1d657105f8757060b9056e763b256b3e7e056aafd01567aacbb56769f8f55eca32755e5f96d55b2637e559e62a2558beff55567339754d9a36254d8ee7254984cb35497707f5493695a5471611c5455a1155418e3e853fe502253da855c53b74a9a53b5266e53945c035386e24f5357a39c533f520a533b9832532dee84530a146a52b4673a529265b7528d876d527c85de526fa3845235187252185da4520bfec0516870d5514aed3b5136474e512eb99050e5c09e50da059f50b8bdfa507acdc3
  | 7, 14 => 0x5ffb23d25ff72cc25fe8db155fc647715fbf91bb5fbe19a35f994eae5f8cb59a5f76212f5f57bf115f19dd415ee1b02f5e99d1705e3de3f75e2372055e22f9445e0501665de068035dc555465daa32935da43b845d92546e5d7a3f7a5d774cf85d448e255d414e7f5d31a2e15d1790475d10b1c75cbea7345c8581a55c6f06355c6a7c075c6a0cde5c361aee5bff5dc45bf685265beec3b25bd404c65bca6b375b6d81d35b6b38625b5bdba75b5b3ff85b2f385c5b2251ec5b04f3075af9d14a5ab49b4a5a9e3d925a49cccf5a3f1ea55a2c7f715a25d2055a04736659e3cce559d4d8c159c7dc1a59c09adf59b96e7759b7fcc059b2f5d35969f0b459571cb4
  | 7, 15 => 0x66f00f7066e53e0866deb58466b227d966ab5bb8669ef612669afce266645d636660b8af665cbaf6660fb0e3660978c065f834e665f2120965e9496f65c7fc6665a3f96a65a24d6f65a071736510b8e264fdcb2864e5f84864e4a61b64c7305b648df318647e4f74644d64b3643c4cfc6400dcad63fa3f9b63d7187c638fa49f638aa69563795f616351ed80634159c76338a24c63355dcf6331f9916330a4876301437562e9a1cf62d2300862d1bbfe6265fbe8622ef63a622276fa621d1020621c585b6213a720621151cc620fa4cb61c6985461ba7c1961b8fef36191b4a16147bfd96138be3e6134f11b6101f15c60fa26c460badcd660b4ef9f604d690f
  | 7, 16 => 0x6dc9ac696db32c936d9deb9a6d97da976d3d8c0c6cf2899a6ce602256cda6f276cb60a406c8b00e06c37439b6c30ddd46c15e9156bf5dc346bea76b46bdbbe3f6bd0b19e6bc734426b9178b06b8d1dea6b828e3b6b7f01cc6b7584d26b5e28d56b5a67556b34f9f16b0aceaf6b03f0276ac05b686abc5bd46a9fe50e6a9942516a8fa54c6a5e80fa6a5d6d8d6a49116d69fa57be69e10c5869de7f0269ddd47969b55df069a99c6469813584692ad355692016786900398868dbd2fa68d99ab168cf74db68afb55268a1d0656863c2ba68493ead6819581967f7f0c367d199da67cc250467ad94e7679e9220679cae22678c0c906778b7ba67672dde66fc8cd3
  | 7, 17 => 0x750150c874f8af7d74ae44da748879d97470b7a2745a4dc974513bb4744efcae7443ad3374198ff673fad5ba73d0fb9473659362733aa8857337f78f733149587318b35072f6d57972f1848772f150dd72bce2ca72b73d127281be2d726a879a725cb801722e46e571f0a60171ee700b71c8ba9971c4911971bb686171b7a151719899b9718bcff37188028c711f1ab270ff6b9a70f0696570ea333e70bf0e7c70772244705a60a2705255ab7050965670479b216ffad4406fd68da76fb5c4dd6f9f68d36f9c2aad6f4ed3d16f44874d6f3419a76f124c5b6ee2ae096ed9ebf36e7d88a06e3149cd6e295eb96e15dd3f6df22b9e6def1a866ddd75e16dd47579
  | 7, 18 => 0x7c61ad377c49dd877c02d9657bfd909a7bf5e21c7be6b32d7ba893367b7562417b7453dc7b6ac5cf7b6994847b4e4f277b4e07a07b2d3ed67b205a2c7b1716597ae2c92f7ac4900f7ab94d377a9d79747a9ac9937a8ccb757a7fc8707a43d35479fecb8879ed83d579e66fc379d3a5e379c677c779bf23c6799058d579314a9d7918179b7907e91678dfec1578ddd36878bfb35978b02f9c7897571878869379786ac26e78495d4e77f6f1ec77967ecd77916cc57777657a776d562d76f2570576e0eed276d1e14e76cdd5e776a3b937766847387655c9c176382ba3762e0305761b003275dd658975b75f8775b65fd375ae762f759330d275517b8275488a59
  | 7, 19 => 0x8496e31e84952540848f9194848b61e284890f1c8479f775847892e48477fcff84554d618425e5d0841b593183fe0d7283c0d74783b1fbbd83a310fb8395fa1283076e65830757d18286d9c88269d1828266625e82649a2082524c1482483f678246d528824457ab823aeeab81fec16481e6b1c681e4b57981d7c5b18152aa3f8142ead880b1f0ea80a4b7f0806bd01080637ef58052bbc0804e43568022da197f73a0367f6747c67f24fdb47f1091bf7ecb9a337ebd748f7eaf71887e6e4f727e36f1407e0913087de201937dd0fff87d7330017d5d0bd67d5410fd7d4034927d3bc4377d224bb67d2177ed7cef37ee7cd4847c7cbc1fa57ca08c647c970797
  | 7, 20 => 0x8d9695348d6c60638d55c31e8d44168d8d32f1478d2739828d0644538c977c688c4fa5918c4f20c68c492e8e8c38a0f08bea85a18bb4b8748b40162d8b1cc0208abe4a978aa5ebc28a98fbfa8a915bbd8a8070e08a666e7d8a39c5f98a3541e58a13b6968973e9a489602e07895eaad98956a05b89517772894d1442890870db88ce232188c28cba88c2762688c0da108866b1e7882d9fa688252de2881334fb880948ff880719df87ef607b87c77d85877d3a36875cc5a7875bae16874c44de86cc72ee8694873c868e90528687d549865fd6458645f2558622a2d985c8c0fd85ad787d85a16367859960f1852758b684e01c0984c8a23184baccb784a2a973
  | 7, 21 => 0x94a76d7194a3122a9488170d948405a994750ca2946084ed9434956f9433ea8c9411040593c53f1393a79cad93a3db2d937bc7e493646bf09334d6a1932bd1499305cfac92e32ffc92cbdb9a92b856d692a543ce928f374992824f8b9248a4349247986192291ee592274851921ce1829200bdaa91ed170d91d10b0191c827d091b5891491a2186d918c14c6918b5d60916286cc9148ac6d9113a2ba9110daea90faa97290f2d9f090e37b6190a7488190610a1790541a4f904ad84e904a5705903d23ea903a07b59007f4cb8ff1716e8fced4eb8fccf09d8f7062738f1653088f156fc48eea1bbb8e54e8488e51afca8e4d7ea48e4a8ecf8e1e958b8df3f588
  | 7, 22 => 0x9cbc98229cb6e0b29c8253ef9c542b6c9c39a28a9c34ba409c1267809bf0e3339bb3cc369bb2065d9b70da9a9b704e7b9b69b2ca9b464ee49b42c6ed9b3bcf879a9a9c9d9a89a54c9a74c3bf9a5a1d339a552cae9a54f9609a1f04419a1ae87b99ffa31e99e19a3299c3a88c99a96ef6999f42e999867261993a6305991a769d98f975d298f6b6c898e48e9498d7655998b01f7f988d96c69886f9ef9856b9959841accc982d325e982042969815cd3297f5022497d10d77979656a29764ab62975d36c29737e77097047a5c96ec295d96bb734196333b3d962479fa9605f6a39602715495fc9fc695e59d64958b308f9575994b951e3d5494d624d294c42b24
  | 7, 23 => 0xa7ce4ed5a78de538a773e0b1a72b462fa71f7285a71aee18a710465ba7012062a6d67604a638dc61a5bfecb8a5b70c88a53021faa519fb99a5131d6fa5112a3ca4dddfcfa48dadbaa4832505a454e127a44afd1ea447ae56a3fff58fa3ebe0b9a3d213a4a3406834a3233cd2a30d595ea2d4b0bba2d128c4a2af6169a29f3795a23c6f93a2351e9aa21cf4aea20951b7a1e40904a1bba7cca12ecd69a0ef45dfa0c06308a0801229a00816c69f65e3899f4f3b7b9f2dd7079f1c46409f1b55269ef5815a9e5a14da9e57715f9e30a0099e23c3359dede79d9da098de9d7d8d759d6a48e29d64ee049d46d0fb9d1992669d1299bd9d0d0ebd9cf785229cda10aa
  | 7, 24 => 0xb1c24a7fb12b8a76b1276b6cb10de5aeb0bc721ab0a79bf3b06b73f1b03607c1b0165ce6af9e9e62af9c4cb2af5c0aa0af3fb279af36190aaf26be09af125e0eaf056e46aecf139eaeb15ffcaeae2e57aea20834ae941bbdae2f2116adc0bf04adbfe1a6acabc3d2acab0d94ac9d4b7eac65e7a8ac639ed0ac5bd2c7ac564c50ac2c6002ac295b86ac1e14f8abd6af28abd55a1eaba5f90cab7b0b0dab60585bab138f0bab00f988aafa63baaa9bbfecaa764e8faa366a38aa331753a9f31830a9b5e602a9a8db96a9a7475ea98b533fa95f926da93de178a92d13a9a92a37cda8d9d6f5a88a8f0ba86b07e9a85a55eaa82e5aaba816a15ca7e5a264a7e5240c
  | 7, 25 => 0xb9c143e4b9b809ecb9ab14e4b9a69b0fb9a15c75b98be5c4b96d625bb95c7f5eb94cd0e8b9375b9fb9094b65b9000e94b8e3b954b8ced7c7b8c3dad5b8a4789eb89a4bd5b874fc83b8428aa3b81a4473b79fac04b796c3c5b7913a1fb773576eb7411473b6fca314b6eec95fb6c11026b6a0808bb67cc0c3b67a569eb60e8ab9b5f12616b5e91c9cb5e2d962b59fe3d2b57a149fb5092934b4b74a9ab4748f1cb45d2689b4523142b4445ac6b41a3a69b4098ec8b3e5304db3a1fe6eb36633f8b3449aa5b3394c39b3383c24b3269aeeb3121ee2b2fd2632b2df2d80b2de4f3db27b28f8b2789a5bb276b23ab2754e97b25f9167b25138d4b1d39f3ab1c80ab8
  | 7, 26 => 0xc4567e38c4552337c44c4505c39a2d6fc39891ccc391be6cc38904b7c363542cc3569fdbc292d9e1c242df56c22af8a0c1ef4465c1c3d409c1afc908c18604b2c184400ec16ff612c16ce0f6c1609695c15850b5c1322c55c0f18e98c0ec9831c0c99b53c0ad0e6bc05b6139c057b4e0c035f744c005ea49bfd151e2bf9f4a40bf9eaa8ebf70ee5cbf6ba5fcbf6b2baebf5f408abf5c7acabf027e85bebb03bdbe642babbe4d7338be4758f3bdcde662bdb2fc29bda6d551bd837349bd57b953bcf0e149bcdce5bcbcd53f5bbcb7c169bca59862bc87c101bc708fb4bb81d0f9bb70eca8bb50b98bbace1b3bba7e2584ba6ca4acba6119c2ba1a5619ba0870b9
  | 7, 27 => 0xcd3fe4c5cd3d5fe9cd333cd1cd2dcdf1cd274301ccebe8a9ccbf1c31ccb985a7ccb0237dcc9ce5a2cc9c318dcc88d239cbd296edcbac56eacbac0d68cb82671bcb64243acb529d26cb503159cade76e0caaacbaaca83fb01ca6087f4ca5a5edeca2c5f04ca2017aeca13cca2ca10d4cac9e74de4c9d3eb7ec9d2db97c9c4ed31c952a32ec945605bc8d1611dc8c84686c861f688c83e3575c81d73e1c812f23ec80901c9c7f327ecc7adb006c733eafdc70ba9e1c6c83384c6a43e67c66d370dc66641c7c639282cc5e41ea5c5c7014dc5a4c6f9c58ef2b9c58e4a6ec55a2346c5464492c537b917c53154c8c5115d2cc4e97dd7c4a78efcc49d066ac47541b2
  | 7, 28 => 0xd71deeddd6f6f7a6d6711ffdd64c5e49d60d5617d600ba5dd5fe0f03d5d1d8d7d5d00441d5c28945d53de5ddd525b486d5031ffbd4d4c74fd4a27a0dd4786ba5d460756dd43ee6d4d43baabad3f6416ad3e51f19d39f22dad39c51fed3633d3cd30e7a80d2de7b90d2c617f7d2bc2dadd2b86c2dd275bea4d21a60acd1e85b86d1dfbb6fd1b441cdd1672bbdd14d1923d13bd951d127e10ed0e04a43d0d19668d0a0df07d0563805d03ee897d02f862bd0076af0cffd9ebccfb0fed3cfaf0458cfa4cb5dcf8df9eccf6c3629cf407144cf007eb0cefcf6b9cec1974ace6bc364ce2a00c4ce1f6b34ce1955c1cddc2cc9cdd6f256cd88a925cd7581b5cd5f824e
  | 7, 29 => 0xde6f68a2de593c3dde5621b6de45c8d5de2fe626de0dcec1ddb0eb6bdd6ea5dadd455094dd28bb40dd1f7e3fdd1f1f72dd0bf033dc9f5b07dc8dce9edc57c43cdc2d8059dbbbd8b2dba9b9bfdb9cb6badb8b2296db8828b0db71c8ebdb6a29eadb691560db20dfa7db142462dacafd16dab492efdaa84752daa3fcd7da415f24da30ca5dda1b93c2d9ec8cf9d9e33d5dd9c529f5d9baf25ad99360abd969bdaed9575986d94ad7b0d944bbf7d9335404d92f797bd91d47c2d90399e1d8f87f4dd8b3a6c1d8acaa62d89b0361d899d53fd8774c02d8738a82d86c86d8d85977e8d81b57ecd7d57f01d7d4eac1d7a57b10d753481ad74fbb92d74b9fccd72631af
  | 7, 30 => 0xe8dfd33be8bdf12de83f0724e7ff7344e7e72bfae7d9c208e7ce510ce7bf7392e7889a4fe780f155e74cfcefe7241447e711d468e6b284cee676e192e668c321e619fd63e60c43b9e603d098e5d9d306e5d3c32de4e71ac0e4d0d922e4cb9d88e485ba91e47acfcce456bbf4e3fedb01e3eb047be3e77c84e3d0f1e1e35b3fbae329c42fe2ecde1be2d23cd8e2a9157fe29433f2e243d4c0e23e7474e23a58aee234d57ce227e5b4e20e9720e1ed1569e1e899f6e1d37476e1b9af60e13de105e0f4334de0ecede9e0dfee4be09d2e7fe03fb2c9e02b5e22e00c8ad9dfe4638fdfc005fcdfb324b3df8a884bdf7e4a35df358e02df293675deea97d0dedfcd84
  | 7, 31 => 0xf264f621f23705f8f2366f09f21d5f56f20f11fff1ee5b8bf18fb9f8f124c0caf1069a7ff0f94728f0e6f45bf0709958f05630cdf0187fb4ef75e9e4ef6b6f41ef241b62eefdf988eed712c4eed2b9b3eea62c6fee936416ee8ff454ee4252e7ee3f4de3ee2a3fbaee208f78ee0badebee092ebfedf7eeb4edddb51dedb5ee6dedb1d2a7ed7d3ed8ed73dfabed44dcb7ed328da2ecfd5002ecf9d844ece67a42ec8630b2ec7bd2e2ec26442cec1a5c24ec10b77aebfa37a4ebb72cc2eb9773f1eb477ce2eb12ade9eaf91bcfeae4b72beab93b33eab89a10ea86bbddea5ac554ea3d6a93ea2caaf5ea2a57a9ea0c19c1e9ece863e9e99897e9b050ece9310227
  | 7, 32 => 0xfd44abd8fd289967fd0886c5fc9c3ac3fc7d84fefc792c06fc70c121fc707e5ffc5978d2fc057249fbc6e395fb9b9f1bfae79775faad5db3fa76bac0fa6d2ca9fa3c768dfa3ba06dfa2e214ffa292f47f9e767ebf9b8ef71f9b09f95f9968cfbf94afaa9f9335969f905cab7f8cce7b9f8aa079bf87c35dcf874c9fbf85763bff8150662f7f60feef7eb3a93f7de9882f7d763e6f7b4edd8f7ae3510f74ad84df7289ff9f724de79f6d85990f6af565ff68db5b2f686d2f8f6819ca5f662c999f61c3aa2f5f0c100f5a84b9df578bfcdf523895df4dc82a0f4a67251f49dc54cf48dc47df4574d34f3f58140f3c3a3faf3709640f3667e36f2967310f279b75b
  | 7, 33 => 0xffe836c7ffa3d970ff0e5f39fecba56ffec4cb6ffe751494fdd85e3dfdcc8b4ffdac0e7dfd9c6aa0fd957a82fd903369fd82303efd4ed672
  | 8, 0 => 0xf5790440f3ad1d20f2555520f0eb80d0ebf39420e8b8cce0e0815b50dadfa5a0d8df5e50d82bce40cf90b1c0c773f860c5d09e50c51f0e90c3965cf0bfe0a830b179fc80b0609310aefa66c0ab35a530a944c7d0a7c280e0a7b81a90a79ceff0a6e173a0a1fa6d609de22d109c00ece09362f25090539cd08f35af20835500807db97c807c4f17b072f7f9a069910f8068a0226064e1a2f0632ec640630f1ee05dedabf04c063540449746d0430c5bf03b7b653039fa6b50335e21d030b9f2e02dfb56302c61e3b029f3d03025d084f0207384501dbcf080164f91b0149a9e5012c952501203cb5011ae94c00ddf2a300cfb35b0081f9bc0028e6e600274461
  | 8, 1 => 0x1c4f9d401c429a3b1bfa5e071bcad3701b5837d81b458e0c1afe2ed51ac0a6871ab26ac11a69146e1a468bb51a0a904719f1e19919d9378519cec22119adf713191da05119056fde18f6971718d249fc17e236e617beeb92179e925316fa6d0e16bebe4f168f19c1165c071916410bfc15ecdf7b15c9f8f4155cd01c1527ed7e1526407d14e4c638146bfc30143b447a1416aabb13e213d413e03d4013d5d67113c5c67013b9b299139e092c1398ef50137f559c136fccfe136e7e031344524f13172ba7127e0843120d0f3e1203cd3d12034bf411f2fca411aa665d11a74fbc1134d98b1130462f10cf47f71069f281100ddd37100673930fd78a7a0fc3b1df
  | 8, 2 => 0x2bef5f272b61d0852b18875c2adb030f2ad765462a92cbe42a8c93c12a709c152a4b17672a4755e72a4383fa2a23fcd82a134ad929cf964b29c1469029a94a66299e18fb2946da27292cd5a028e43b1e28d3e30728d33cda28cac30b28c93b4a27fb74ab27b71d74279ef905279654aa2770017727561ea926e916e926404a90263c19f42629e4ba2617efd52603f20d25b8ea7e258b0893254a64ef24582c842406283b23d66c01239cfdf3233af72222a83ace227957f7224ab5592240676921fceae32161c551211ed87820e76f1520d53b2f20d44a15209f67772073dbac1f598dcd1f1de2f31ec5cdd51dedaf2f1da0ad9c1d6cc1251d29cf891cca1443
  | 8, 3 => 0x3dd5d1c13d79f0be3d5b38783d09ae7a3ceb48163caadeff3c5a87423bef7fd43b7a38d33b6409d33b26574a3ae53f653ac240543ab903833a93fdb63a5d6d8d39d33962394fb8b4392c4c5d38b5980338334b8d379bce513758d8c136c21e2336703f8936650291362d840b360b263135d682b235becfe0351f28e73517af4534fd8f9434f2412834b61b21342fa729340a2dc333fa8a6f33c660013380ffa732f7a626326090e2321af59831e4c1ee31cf51d530f8a76830ef0df930dfb2f830be633530672346304d10ac3029ed1b2fa0f73f2efa42272ee480802ecb0af82de250752d9c2f0a2d8fa4172d894d6e2d5eedfb2d194d4a2d0125432c54b4db
  | 8, 4 => 0x4c197ce34beff0934b8bd0864b846afa4b7de2204b4f885c4a3e12424a09aeb24982a83a491ea3b248ecdfec48c49ed04881287348729a87485d33564827f46a48262bfc47af64b847aa86504795521e475dbbe84747e7a84719203d467d24f3466ebc01462e36a1460f73274553225e455186bb454ab35b451c491b44618ebc44474d2343cfec7243baff4443b73dc443b590c34328eb0143193243431145a442a966054273a13c423aaae84210a9cf41f4466341bedf3841a7931141a5e61041579f7d413f3aa64129e34b4123d2d440fbaa5140bb7374404f1c0b404bf199401c2479400668273f6bf1183f3c68383ea9d6383e95daab3e8e344a3e70b658
  | 8, 5 => 0x5d10b1c75cd9d4965ccd19515c83f2055c6d87de5c6a7c075c4f4d0e5c2fe5c95be9bf4c5b9c324c5b94ae005b642e405b104e755b03cc9f5ad63cb15abc8ed05aaf22835a85d80d5a659f515a2c7f715a126cd759d44cdb58afec95581bad715709eed656f6dacc56dea97556cab36256bc14ea55802c59555817c9551c322b5497707f547a381d5471611c53af9a6d53945c03536d36bc52f4ce4052993f325259d3f651e4efb551b693ab5169f3c25146eedb50da059f5024b8534fd860234fb656414f7b8cff4f47666b4f3dc68f4f2eb7bd4f23b3f54f18773d4ef8d9b44ee79c974ea4dd984ddd2f934d8b8bdc4d54562f4d1f0d0a4d0926484c976bcf
  | 8, 6 => 0x6dc9ac696d9071996d7021b16d5aa46c6ccba2d86c9dac1a6c7230226c6fb5386c64739d6c3fb0cc6c21c35c6be59fe46bdfc9916bc50eb06ba28d866b6945db6aad1ab56a98c82a6a64da1869a020e96992b6f7698745fb6905f1de68cac957686b79bd67c38335676cf9c5670c27f966a00faf668492776660b8af6633c4bb660fb0e365b7cff065a3f96a65a071736589e6d0650d0185649c97a1648b31c7645167ba63edca6b63ea43a363e0daa362e4a8246256236e61f8a7b8619d587e6182ff0961437d3a6123ef47611f4c956035215e5ffebdc45fe8db155faa0f485f0070025ee1b02f5ed814615ec4e5225e46c38d5e10b92b5d2578a05d220a4f
  | 8, 7 => 0x7d0011627cd1c3137cacc4a47c6652a27bf5a68f7be7163e7be224367b71e4607b6994847b560a617b4f81ea7b0410d47aa961167a7d51517a72d59579eed83c799058d5796de2c778ddd36878bbf1df789c2ad678684b4e781bbe8877cf2def77a9b5ef7761408c7703944876c6f0657656ba3b762e03057610422375ae762f75a33844757c98e97546e97a744b2fc67433b9e77432ac4a73f2d57473effae773d6544573c806ee739aba4d7331495872f0848b72e473be72b23c17724d3479712eded371246430709f29e0709007b36ffb47d66ffad4406ff842d26fefbffa6fe334a96f96aa0c6efb5b9c6ecbe70b6e9f6f316def1a866ddf9bf86ddf391b
  | 8, 8 => 0x9403e07a93ef512a936e5d7d92e0a5cc925f47ca92271bc392251e7691bc48de913ca0a890f3b9b090ccaa0190bb5efa90541a4f904481bd903a07b59016997d8fd5b8278f7d2c1b8e51afca8d7d2b808d0644538cf5db518ca08ee28c7642ed8c1c3a878bd5dd3d8b485b348b313f378af104c38abc432d8a98fbfa8a80765f8a59084f8a31c075890870db88c0da10887fc31787eccaff878f7c00873abcfc873a781285096e7584a4eb09848e733984554d618389f4fc8379858d835820f58335bccb832de1568269d182823aeeab80bf2f298059a2527fd0a08c7fb76cb07f4e6f717f3218677f07cb617ee18e567e29b6107e29734e7ddf8e827dbe6738
  | 8, 9 => 0xaa8f5ebaaa83b7faa9167427a8d9d6f5a787170ba7451c10a707e295a6c36e48a69ea38aa6132c8fa5979a20a5131d6fa4dddfcfa46ebd41a2dc573ea2856c09a22ad984a1227608a11191f4a0cdf1f5a0c06308a0580e3aa0486adba01ea3699fe86e8d9fdffdca9f7083209f665d639eb37de09e7fde839e6b37349e57715f9ddc40279d7dd3be9d74f3089d5b548d9c8387569c702a6a9b3bcf879b2729919af4a6149ac5a49b9a89a54c9a74c3bf9a412a469a24df759a1f04419a1ae87b99a889eb99901fe59983301d9980045f99563c299953801d98cdf0cd98a02c3398204296980b9786973ed5bb971b78fa96bfd52d95aafc0f94c20398941c9e32
  | 8, 10 => 0xc01f313fbffa6377bf6ba5fcbf604b5fbe9151c1be46a967bd29a123bceb6dddbca76cc7bc61b383bc493651bbe65413bb8c1028bb892955baf6b536ba84f501ba7e2584ba6412eab91fb8a3b917cd8fb8c3dad5b8a6039ab873dd03b7f3667ab777c4cfb7304f88b6e81122b6b87180b6ad522db5fea94eb5416367b5092934b3a73663b38e477eb38bd90ab36f1e86b3294770b2eae545b270e6dfb1c7f7b8b1b9b89cb1b2272ab1835a13b12b8a76b0ba412eb011af5cafe6373aaf18598aaf056e46ae9e95c5ae42d19aadeac070adb40031acf61d51acd12ef0ac905a35ac857047ac0707d9ac040c56ac004ad6aba938e9aba72f48ab8d39dcab623f55
  | 8, 11 => 0xd6d9413cd64c5e49d5d1d8d7d58cc4afd54d50f2d4f48d21d4289873d303e22ad2ef6187d2ef3c3dd2e7ae7fd220727dd1bae1c4d170931fd14d2c02d134612bd0a58c92d0a04b2ccfa4cb5dcf7e006acee4c0d7cdfdc547cd75390ecd3d5fe9ccaea0ebcbd296edcbc2a3a1cb64243acb56f0a8caea6e3dcacc134fcaa8a944ca5a5edeca247a61c95ae30ec93813c2c8ddcc02c8056c20c78ef939c74fc98cc749d4ecc5d12534c5abd254c5a4c6f9c4c3a943c423cc4ac4068671c401c7bcc3c94e1ec397ce49c35f9b58c35c2706c2f82f95c292d9e1c25b793ec24a4dcbc2054b3fc1c7c6d9c1a17268c188a4c0c174ce48c16ff612c1162fb5c0b1d38b
  | 8, 12 => 0xf4afca68f43ab31cf3a764faf2d80fa1f2a3282df2301733f1b3c92ff0cb414af0c94cbfefced22eef56e089eef680fbee9ef714ee936416ee43f5cfeb9773f1eb6e52dfeb3a2a73ea5ac554ea1cb7a9e9c11186e9310227e815afe5e7d9c208e7b46f4be7ab06f8e7a23e5ee6c9add1e6b6c017e60659a2e5b3348ae548998ee5439b84e4fa4eb6e4ee52bee48b24f7e3db6be9e234d57ce227e5b4e152439ddff6d8e6dfdbee33df7e4a35df632782df333469deea97d0ded08536dec9a6b6de2370f6dd836026dcdb46dbdc6d9039db9cc1d4db1011a3da67937eda3bba91d95c10dbd92f797bd8bf007fd8a058a1d863f1f0d833a1aad7575791d7202886
  | 8, 13 => 0xff1600c5fea82cddfe751494fe1aa226fd4ed672fd23babefc53be82fbb7c077fba678c4fb8c9ad2fb12882dfaea3f8cfa2e214ff8213c27f7e6f7f4f7705476f6b1a46cf60a30a3f5fca222f5d284e5f589f083f4ea3e47
  | 9, 0 => 0xf7e6f7f4f4ea3e47f1b3c92fe227e5b4dec9a6b6d54d50f2cd3d5fe9cbc2a3a1c2f82f95be137c31b777c4cfb2f317faac905a35ac004ad6aa83b7faa31aba40a11191f49983301d9222e770904481bd823aeeab7be7163e7b9511f56992b6f763e0daa35c4f4d0e586cdc5d4d8b8bdc475dbbe84328eb013dd5d1c13d421e4436c21e2331caa44b30be63352efa42272eaf12402a92cbe4227957f719d9378515d5932113753dcd12859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f00000f0f00000f0f00000f0f00000ffff8888ffff88888888888888888888ff88ff88ff88ff880000000000000000ffffff8800000000ffff888800000000ffffffffffffffff0000000000000000ffffffff00000000ffffffff00000000f0800000f08000008080000080800000ffffff88ffffff880000000000000000
  | 0, 1 => 0xffff0000ffff00000000000000000000ffff0000ffff0000ffff0000ffff0000ff88ff88000000008888888800000000ffffffffff88ff880000000000000000ffff0000ffff0000ffff000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ff88ff88ff88ff888888888888888888ffffffff000000000000000000000000
  | 0, 2 => 0xffffffff77777777fffffffff080f080f080f0808080808080808080ffff0000f0f00000f0f00000f0f00000ff88ff88ff88ff888888888800000000ffff0000ffff00008888000088880000f0f0f0f0f0f0f0f0f0f0f0f000000000f0f70000f0f70000f7f70000f7f70000ffffffff00000000ffff000000000000
  | 0, 3 => 0xff88ff88f080f0808080808080808080ffffff8800000000ffffff8800000000f0800000f0800000f0800000f080000088888888888888888888888888888888f0f0f0f0f0f0f0f080808080808080800077007700770077fffffffffffffffff080f080f080f080f080f080f080f080ffffffff000000008888888800000000
  | 0, 4 => 0x770077007700777777777777777777ff88ff88ff88888888888888888888880000ffff0000ffff0000ffff0000ffffffffffff000000008888000000000000ffff000000000000ffff000000000000ffffffffffff000000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fff880000ff8800008888000088880000
  | 0, 5 => 0xf0f0f0f0f0f0f0f08080808000000000ff88ff88ff88ff888888000088880000ffffffff00000000f0f0f0f000000000f0f0f0f0f0f0f0f00000000000000000f080ff88f080ff888080888880808888f0f00000f0f000008080000080800000ff88ff88ff88ff88ff88ff88ff88ff88ffff0000ffff00008888000000000000
  | 0, 6 => 0xffffff88ff88ff88ffff0000000000000000ffff0000ffff7777ffff7777ffffffff8888ffff88880000000000000000f0f0f0f000000000f0f0f0f000000000fffffffff0f0f0f00000000000000000ffffff88ff88ff880000000000000000ffffff88ffffff88ffff8888ffff8888ffffffff000000008080808000000000
  | 0, 7 => 0xffff0000ffff00008080000080800000ff00ff00ff00ff00ff00ff00ff00ff00ffff0000f0f00000f0f0000000000000ffff0000ff880000ffff000088880000ffffff88ff88ff888888888888888888ff88ff88f888f888888888888888888800000000ffffffff00000000ffffffffff88ff88ff8800008888888888880000
  | 0, 8 => 0xff00ff00ff00ff000000000000000000ffff0000f0f00000ffff0000f0f0000000770077007700770077007700770077ff00ff00ff000000ff00ff00ff00000088888888888800008888888888880000ff88ff88ff88ff88ff00ff00ff00ff00ffffff00ff00ff00ffffff00ff00ff000f0fffff0f0fffff0f0fffff0f0fffff
  | 0, 9 => 0xffff00000000ffffffff00000000ffffffffff88ff00ff00ffffff88ff00ff00ff00ff00ff00ff00ff000000ff000000ffffffffff00ff00ffffffffff00ff00ffffff0000000000ffffff0000000000ffff0000ffff0000f0f0000000000000000000ff00ff00ff000000ff00ff00ffffff0000ffff0000cccc000000000000
  | 0, 10 => 0xff880000ff880000ff880000ff880000f0f0fffff0f0fffff0f0fffff0f0fffff0f00000f0f00000f0f0000000000000ff0fff00ff0fff00ff0fff00ff0fff00ff88ff88ff88ff8888888888ff88ff88f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a000ff00ff00ff00ff00ff00ff00ff00fff0f00f0ff0f00f0ff0f00f0ff0f00f0f
  | 0, 11 => 0xf000ff00f000ff00f000ff00f000ff0080808888808088888080888880808888ffff0000ffff0000ff880000ff880000ffff0000ffff0000aaaa0000aaaa0000f0f0f0f0f0f00000f0f0f0f0f0f000000f0f0f0f0f0f0f0fffffffffffffffff0000000000000000ffffffffffffffffffffff00ffffff00ffff0000ffff0000
  | 0, 12 => 0x80808080808080808080808080808080ffffffffffffffff8888888800000000f7f70000f0f00000f7f70000f0f0000077777777777777777777777777777777ffffffff00000000aaaa00000000000088888888808080808080808080808080ffffffffffffffffffffffff00000000ff88ff8800000000ff88ff8800000000
  | 0, 13 => 0xfffffffff0f000000000000000000000ffff8888ffff8888ffff8888ffff8888ccccccccccccccccccccccccccccccccffffffff00000000f0f0000000000000ffffff00ff88ff00ffffff00ff88ff008888888888888888888800008888000077770000777700007777000077770000ffffffffffffffffffff0000ffff0000
  | 0, 14 => 0xff88ff88ff880000ff88ff88ff880000ff00ff00ff00ff0000ff00ff00ff00ff00000000000000007777777777777777ff88ff88ff88ff888f888f888f888f88f0f7f0f7f0f7f0f7f7f7f7f7f7f7f7f70000ffff0000ffffffffffffffffffff0f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f08888ffff8888ffff8888ffff8888ffff
  | 0, 15 => 0xff00ff00f000f0000000000000000000f0f0f0f0f0f0f0f0f0f00000f0f000000000ffff0000ffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0f0f0f0f0f0f0f0f0f0f0f0fffffffffff88ff88ff88ff88ff88ff8800000000000000000000ffffffffffffffffffffffffffff00000000a0a0a0a000000000
  | 1, 0 => 0xffffffff0000000000000000ffffffff88888888888888880000000000000000f0f70000f0f70000f0f70000f0f70000ffffffff888888880000000000000000f080ff88f080ff88f080ff88f080ff88f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0fffffffffffffffff8888888888888888f0f0f0f0f0f0f0f08080000080800000
  | 1, 1 => 0xf0f0f0f0f0f0f0f7f7f7f7f7f7f7f7ff0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0ff0000ffff0000ffff0000ffff0000fff0f08080f0f080808080808080808080887788778877887788778877887788770f0ff0f00f0ff0f00f0ff0f00f0ff0f0ffffffff00000000aaaaaaaa00000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 1, 2 => 0xffff0000ffffffff0000ffff00000f0f00000f0f00000f0f00000f0f00000f0f0f0fffffffff0f0f0f0fffffffff88888888888888887777777777777777f0f0f0f0f0f0f0f0a0a0a0a000000000ff88ff88f080f0808888888880808080ffffffffcccccccc0000000000000000f0f0f0f0f0f00000f0f0f0f000000000
  | 1, 3 => 0xffffff00ff00ff00000000000000000000000000ffffffffffffffffffffffff80800000808000008080000080800000ffffff00ff00ff00ffff000000000000ffffffffffffffff8888000088880000fffffffff0f0f0f0f0f0f0f0f0f0f0f0ffffffffffff0000ffffffffffff0000ffffffff00000000ff88ff8800000000
  | 1, 4 => 0x88888888777777778888888877777777ff00ff00ff00ff00f000f000f000f000f0f0f0f0f0f0f0f0f0f000000000000000000000ffffffff0000ffffffffffffff00ff00ff00ff008800880088008800f0f00000f0f00000000000000000000087878787878787878787878787878787ff00ff00ff00ff00ff00ff0000000000
  | 1, 5 => 0xfffffffff0f00000f0f00000f0f00000ffff0000f0f00000ffff000000000000ffffff88ff88ff88ffffff88ff88ff88ff00ff0000ff00ffff00ff0000ff00ffffffff88ffffff88ffffff88ffffff8888888888000000008888888800000000fffffffff0f0f0f0f0f0f0f000000000f0f08080f0f08080f0f08080f0f08080
  | 1, 6 => 0xffffffff0f0f0f0fffffffffffffffffff88ff88ffffffff88888888ff88ff88ff88ff88808080808080808088888888888888888080808080808080ff88ff88ff88ff888888ff888888ff88ffff0000ff880000ffff0000ff880000ff88ff88f888f888ff88ff88f888f8880000ffff0f0fffff0f0fffff0f0fffff
  | 1, 7 => 0xfffffffff0f0f0f0fffffffff0f0f0f0ffff0000ffff00000000ffff0000ffff0f080f080f080f080808080808080808ff88ff88ff80ff808888888880808080ffffff00ffffff00ffffff00ffffff00ffffff00ff00ff00ff00ff00ff00ff00f0a0f0a0f0a0f0a0a0a0a0a0a0a0a0a0ffff0000ffff0000f0f00000f0f00000
  | 1, 8 => 0x88880000888800008888000088880000ff88ff88f080f080ff88ff88f080f080ff00ff00f000f000f000f000f000f000ffffffffffffffff80808080808080808888ff88ff88ff888888ff88ff88ff88f0f0f000f0f0f000f0f00000f0f00000888888888080808088888888808080800f0f0f0ff0f0f0f00f0f0f0ff0f0f0f0
  | 1, 9 => 0x88888888888888888888888800000000f0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0f0000000000000f0f000000000000080808080f0f0f0f080808080f0f0f0f0ffffffff888888888888888888888888ff00ff00f000f000ff00ff00f000f000ffffccccffffcccc0000000000000000ff88ff88ff88ff88ff880000ff880000
  | 1, 10 => 0xf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0f0f0f080f0f0f080f0f08080f0f080808f8f88888f8f88888f8f88888f8f88888888777788887777888877778888777700000000ffffffffffffffff00000000f00ff00ff00ff00ff00ff00ff00ff00ffffff0f0fffff0f0fffff0f0fffff0f0ff88ff88f080f080f080f080f080f080
  | 1, 11 => 0xfff8fff8fff8fff8f8f8f8f8f8f8f8f8ff88ff88ff88ff0088888888888800000f7f0f7f0f7f0f7f7f7f7f7f7f7f7f7ff0f0f0f0f080f080f0f0f0f0808080800000ffffffff00000000ffffffff0000f0f0f000f0f0f000f0f0f000f0f0f000000000000f0f0f0fffffffffffffffffffff8888888888888888888888888888
  | 1, 12 => 0xffffffff00000000cccccccc00000000aa88aa88aa88aa88aa88aa88aa88aa88f0f0c0c0f0f0c0c0c0c0c0c0c0c0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0ffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000fffffffffffffffff0f0f0f0f0f0f0f0ff00ff00ff0000000000000000000000
  | 1, 13 => 0xff00ff00ff00ff00ff00000000000000c0c0ccccc0c0ccccc0c0ccccc0c0ccccf0f0f8f8f0f0f8f8f0f0f8f8f0f0f8f8ffffffccffffffcc00000000000000000f0f7f7f0f0f7f7f0f0f7f7f0f0f7f7fffffffffffffffffa0a0a0a0a0a0a0a0fff0fff0fff0fff0fff0fff0fff0fff0f000f000f000f000f000f000f000f000
  | 1, 14 => 0xaa88aa88aa88aa88888888888888888800ff00ff00ff00ffffffffffffffffffffffffffffff0000ffff0000ffff0000cccccccccccccccccccccccc00000000ffffffffffffaaaa0000000000000000cc33cc33cc33cc33cc33cc33cc33cc3300ff00ff00ff00ff000000000000000088008800880088008800880088008800
  | 1, 15 => 0xffff0000ffff0000ffff0f0fffff0f0ff0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f355555555555555555555555555555555ff00ff00ff00ff00cc00cc00cc00cc00ffffffffaaaaaaaa0000000000000000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeff00ff00ff00ff00cc00cc0000000000f0f0f0fff0f0f0fff0f0f0fff0f0f0ff
  | 2, 0 => 0xf0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0ffff0000ffff0000ffaa0000ffaa000033333333333333333333333333333333cccc0000cccc0000cccc0000cccc0000f0f00000f0f0f0f0f0f00000f0f0f0f0ff00ff00ff00ff00a000a000a000a000ff00ff88ff00ff88ff00ff88ff00ff88
  | 2, 1 => 0xffff0000ffff0000ffff3333ffff3333f0f00000f0f00000c0c00000c0c00000ffaaffaaffaaffaa0000000000000000f0f0c0c0f0f0c0c0f0f00000f0f00000ff00ff00ff00ff00ffffffffffffffffffffffffccccccccffffffffccccccccff000000ff000000ff000000ff000000ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0
  | 2, 2 => 0xffff0000cccc0000ffff0000cccc0000ff00ff00ff00ff00f800f800f800f8008f888f888f888f888f888f888f888f888c8c88888c8c88888c8c88888c8c8888ffff0000ffff0000ffff0000ffffffffffff0000fcfc0000ffff0000fcfc0000ffff0000ffff0000cccc0000cccc0000000000000f0f0f0f000000000f0f0f0f
  | 2, 3 => 0xffffffffffffffff000000000f0f0f0fff88ff88ff88ff88ff888888ff888888fff0ff00fff0ff00fff0ff00fff0ff00f0f0f0f0f0f0f0f0c0c0c0c000000000ffff0000ffff0000eeee0000eeee0000aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0cc88cc88cc88cc888888888888888888f0f0f0f0f0f0fffff0f0f0f0f0f0ffff
  | 2, 4 => 0xffff000000000000ffff00000000ffffffff00000000ffff888800000000ffccffccffccffccccccccccccccccccffaaffaaffaaffaaaaaaaaaaaaaaaaaaf0f0f0f0f0f0f0f0f080f080f080f080ffffaaaaffffaaaaffffaaaaffffaaaaf0f00000f0f00000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
  | 2, 5 => 0xffffffffffffffffff00ff00ff00ff000f0f0f0f0f0f0f0f0f0fffff0f0fffff0f7f0f7f0f7f0f7f0f7f0f7f0f7f0f7fffffff00ffffff00ff00ff00ff00ff00ff00ff00ff00ff00f0000000f0000000fffffffffff0fff00000000000000000ffff8888ffff8888ffff0000ffff000088ff88ff88ff88ff88ff88ff88ff88ff
  | 2, 6 => 0xff00ff00ff00ff00ff00ff00cc00cc00ffff0000ff000000ffff0000ff000000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0ff00ff00ff00ff0000000000ff00ff000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0cf0f7f0f7f0f7f0f7f0f7f0f7f0f7f0f7ffffffffffffffffaaaaaaaaaaaaaaaaffff0f00ffff0f00ffff0f00ffff0f00
  | 2, 7 => 0xff000000ff000000ff000000ff0f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cffffffff00000000fffff0f00000000000ff00ff00f000f000ff00ff00f000f0fffff0f0ffff0000fffff0f0ffff0000cccccccc00000000cccccccc0000000000000000ffffffff00000000f0f0f0f0ccccccccc0c0c0c0ccccccccc0c0c0c0
  | 2, 8 => 0x777777770000000077777777f0f0a000f0f0a000f0f0a000f0f0a000ffff0f0fffff0f0fffff0f0fffff0f0f00ff000000ff000000ff000000ff0000f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8cccccccccccc0000cccccccccccc000000ff00ff00ff00ff008800880088008888ff88ff88ff88ff8888888888888888
  | 2, 9 => 0xffff0000ffff0000f0f00000f0f0ccccccccc0c0c0c0c0c0c0c0c0c0c0c0f0f0fffff0f0f0f0f0f0fffff0f0f0f0ff00ff0000000000ff00ff00000000008888aa888888aa888888aa888888aa88ff80ff80ff80ff80ff80ff80ff80ff80fffffffffffffffff0f00000f0f00000ff00ff00ff000000ff00ff0000000000
  | 2, 10 => 0xff00ff00ff00ff00cc000000cc000000ff88ff88ff00ff00ff88ff88ff00ff00cccccccccccccccc0000000000000000aaaaaaaaaaaaaaaaaaaa0000aaaa0000a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5f0c00000f0c00000f0c00000f0c00000ffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000
  | 2, 11 => 0xff00ffffff00ffffff00ffffff00fffff0f0f0f0f0f0f0f0f0f08080f0f0808088888888888888888f8f8f8f8f8f8f8fffffffff00000000eeeeeeee00000000aaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a0ffffff00ffffff000000000000000000ff88ff88ff88ff88f888f888f888f888f0f00000f0f00000a0a00000a0a00000
  | 2, 12 => 0xffffffff00000000ffffcccc000000000000000000000000ff00ff00ff00ff00ff00ff00ff00ff00ff00ffffff00ffffffffffff88888888ffffffff8888888800007777000077770000777700007777ffff0000ffff0000f8f80000f8f80000ffff0000ffff0000aaaa000000000000ff00ff00ff00ff00ff00f000ff00f000
  | 2, 13 => 0xff00ff00ff00ff00ff00ff00fffffffff0c0f000f0c0f000f0c0f000f0c0f000ffffffff00000000fafafafa00000000ffffffff00000000ffaaffaa00000000f0f0fffff0f0fffff0f0f0f0f0f0f0f077007700770077007700770077007700ff88ff00ff88ff00ff88ff00ff88ff00f0f0f080f0f0f080f0f0f080f0f0f080
  | 2, 14 => 0xff80ff80ff80ff800000000000000000ff00ff00ff00ff000f000f000f000f00f8f88888f8f88888f8f88888f8f8888800000000ffffffff33333333ffffffffcccccccccccccccccccc0000cccc0000ffffffaa00000000ffffffaa00000000000f000f000f000f000f000f000f000ff0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0
  | 2, 15 => 0x888888880000000088888888f0a0a0a0f0a0a0a0f0a0a0a0f0a0a0a0ff88ff88ff88ff88cc88cc88cc88cc88007700ff007700ff007700ff007700ffc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ffffffff00000000fff0fff0000000008888ff888888ff888888ff888888ff8888ff88ff88ff88ff0000000000000000
  | 3, 0 => 0xff00ff00ff00ff00ff0fff0fff0fff0ff080f000f080f000f080f000f080f000ff00ff00ff00ff00ff00ff0088008800ffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f0f000000000f0f0f0f0000000080ff80ff80ff80ff80ff80ff80ff80fffffff0f000000000fffff0f00000000088888888ffffffff88888888ffffffff
  | 3, 1 => 0xffffc0c0ffffc0c0ffffc0c0ffffc0c0ff00ff00ff00aa00ff00ff00ff00aa00ffffffff00000000c0c0c0c000000000ffffffffffffffffaaaa0000aaaa0000ff0fff0fff0fff0fff0fff0fff0fff0f0f000f000f000f000f000f000f000f00ffffffffffccffcc0000000000000000f0f0f0f0f0f0f0f0f0f0f0f0ffffffff
  | 3, 2 => 0xfff0fff0f0f0f0f0f0f0f0f0f0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3f0f0f0f0ffffffff00000000ffffffff0f0f0f0ff0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0fffffffff0f00000fffffffff0f00000ff00ff00ff00ff00fff0fff0fff0fff0ffffffff00000000f8f8f8f800000000ffff0000ffff0000ffff000088880000
  | 3, 3 => 0xffffffff000000008888888800ff00ff00ff00ff00ff000000ff0000c0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f0ff00ff00ff00ff00aa00aa00aa00aa00ffff0000ffcc0000ffff0000ffcc0000ffffffffffffffffaaaaaaaa00000000aaaaaaaaaaaaaaaa0000000000000000fffffffffcfcfcfc0000000000000000
  | 3, 4 => 0xffff0000f8f80000ffff0000f8f8000000000000000000000f0f0f0f0f0f0f0f77777777707070707777777770707070f0f08000f0f08000f0f08000f0f0800000ff00ff00ff00ff77ff77ff77ff77ff00ff00ff00ff00ff00cc00cc00cc00ccffffffffffffff00000000000000000000000000000000008888888888888888
  | 3, 5 => 0xfffffffff8f8f8f80000000000000000ccccccccccccccccc0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f0f0f0fffff0f0fffff0808080f0808080f0808080f08080808c888c888c888c888c888c888c888c88ff00ff00ff00ff00ff00ff00ff000000f0f0f0f0f0f0f0f0a0a00000a0a0000000ff00ff00ff000000ff00ff00ff0000
  | 3, 6 => 0xffff8080ffff8080ffff8080ffff8080aaaaaaaa55555555aaaaaaaa55555555f0f0f0f0fffffffff0f0f0f0ffffffff00000000f0f0f0f000000000f0f0f0f0ffffffffffff0000ffffffff0000000055775577557755777777777777777777f0000000f0000000f0000000f0000000fffffff0fffffff0fffffff0fffffff0
  | 3, 7 => 0xff00ff00ff00ff00ffffffffff00ff000000000000ff00ff0000000000ff00ff0077007700ff00ff0077007700ff00ff0f080f080f080f080f080f080f080f08f0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c088888888aa88aa8888888888aa88aa880f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3f77777777000000007777777700000000
  | 3, 8 => 0xff08ff08ff08ff08ff08ff08ff08ff08ff00ff00f000f000ff00ff0000000000ff00ff00fa00fa00ff00ff00fa00fa000000ffff0000ffff0f0fffff0f0fffffffff000000000000000000000000000000000000000000000000ffff0000ffffff00ff00f0000000ff00ff00f0000000ff00ff00ff00ff00fa00fa00fa00fa00
  | 3, 9 => 0xffff0000ffff0000fafa0000fafa00000000ffff0000ffff0000ffff00000000ff00ff00ff00ff00ffffff00ffffff0000ff00ff00ff00ff00ff00ff000000000000ffff0f0fffff0000ffff0f0ffffff0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0888888888f8f8f8f888888888f8f8f8f77777777777700007777777777770000
  | 3, 10 => 0xffff0000ffffffffffff0000fffffffff0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0ff00ff00ff00ff00ff00ff00f000f00088888888ff88ff8888888888ff88ff880000ffff0000ffff0000cccc0000ccccffffffffffffffff8800880088008800ffffffff00000000ffffffff33333333f0f0f0f0f0f0f0f0f0f0f0f080808080
  | 3, 11 => 0xfffffffffffffffff0f0f0f000000000f0f0c0c0f0f00000f0f0c0c0f0f00000ff00ff00ff0fff0fff00ff00ff0fff0fff00ff00ff00ff00ff008800ff0088000000000000000000ffffffffffff00000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0af0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfcff88ff88ff88ff88ffffffffffffffff
  | 3, 12 => 0xf0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0ffffcc00ffffcc00ffffcc00ffffcc00ffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0000000000000000ff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000ff00ff00f0f0f0f0f080f080f0f0f0f0f080f080f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0
  | 3, 13 => 0xffff0000ffff0000000000000000ffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000000000000000ffff000000000000fffff0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5ff77ff77ff77ff777777777777777777cccc3333cccc3333cccc3333cccc3333ff88ff88ff88ff88f080f080f080f080
  | 3, 14 => 0xff88ff88ff88ff88ff88ff8888888888f0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f300ff00ff00ff00ff00f000f000f000f08f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f00ff00ff00ff00ff33ff33ff33ff33ff8a8a88888a8a88888a8a88888a8a888877777777777777777070707070707070ffffffffffffffff0000ffff0000ffff
  | 3, 15 => 0xffff0000ffff0000a0a00000a0a00000f0f0f0f0f0f0f000f0f0f0f0f0f0f000ffff8888ffff0000ffff8888ffff0000ffffffff00000000ffffffff0000fffffff0ff00ff00ff00fff0ff00ff00ff000f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5fffff888888888888ffff888888888888
  | 4, 0 => 0xfff8fff8fff8fff8fff8fff8fff8fff8f0f0fff0f0f0fff0f0f0fff0f0f0fff0f0f08080f0f08080f0f00000f0f00000aaaaaaaaaaaaaaaa5555555555555555ffffffff00000000ffffffff77777777ff00ff00ff00ff00ffccffccffccffccffccffccffccffccffccffccffccffccff00ff00ff000000ff000000ff000000
  | 4, 1 => 0x88ff88ff88ff88ff00ff00ff00ff00fff7f7f7f7f0f0f0f0f7f7f7f7f0f0f0f0ffffffffffffffffffff000000000000ffff000088880000ffff00008888000000ff00ff00ff00ff00ffffff00ffffff0f0f0f0f0f0f0f0f0f0f0f0f0000000088ff88ff00ff00ff88ff88ff00ff00ffffffffffffffffff000000000000ffff
  | 4, 2 => 0xff88ff88ff888888ff88ff88ff888888ff00ff00ff00ff000000ff000000ff000000000000000000fffffffff0f0f0f088ff00ff88ff00ff88ff00ff88ff00fffffffffffffff0f00000000000000000ffff0000ffff0000ffff7777ffff7777f0f0f0f0f0f0f0f0f0f0f0f0f0f00000ffffffff0f0f0f0f0f0f0f0f0f0f0f0f
  | 4, 3 => 0xfffff0f0fffff0f0f0f0f0f0f0f0f0f00000f0f00000f0f00000f0f00000f0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0fffff0f00000000000000000ff00ff00ff00ff00ff00cc00ff00cc00ffffffff00000000ffffff0000000000fffffffff0f0f0f0ffffffff00000000888888888888ffff888888888888ffff
  | 4, 4 => 0xf5f0f5f0f5f0f5f0f5f0f5f0f5f0f5ff0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0fafafafafafafafafafafafafafafafa0000888800008888000088880000888800000000ffffffff00000000ccccccccff88ff8888888888888888888888888807070707070707070707070707070707
  | 4, 5 => 0xffffff00ffff0000ffff0000ffff0000ffffffffffff88880000000000000000ff00ff00ff008800ff00ff00ff008800000000000000000000ff00ff00ff00fff0f0f0f0f0f08080f0f0f0f0f0f0808000ff00ff00ffffff00ff00ff00ffffff0f0f0f0f0f0f0f0f0f0f00000f0f0000ffff0000ffff0000fff00000fff00000
  | 4, 6 => 0xffffffffff00ff00ffffffff000000000000ff00ff00ff000000ff00ff00ff000f0f08080f0f08080f0f08080f0f0808fffff0f0fffff0f0ffff0000ffff0000ffff888800000000ffff88880000000088888888808000008888888880800000ff00ff00ff00ff008800880000000000f0c0f0c0f0c0f0c0c0c0c0c0c0c0c0c0
  | 4, 7 => 0xff00ff00ff00ffffff00ff00ff00ffff77007700770077000000000000000000ff00ff00ff00ff0080008000800080000f0f0f0f0f0f00000f0f0f0f0f0f0000ff80ff00ff80ff00ff80ff00ff80ff00cc88cc88cc88cc88cc88cc88cc88cc880033003300330033333333333333333377777777777777777777777700000000
  | 4, 8 => 0xffff000000000000ffff0000007f007f007f007f007f007f007f007f00ff00ff00ff00ff0fff0fff0fff0fff8888888888888888ffffffffffffffffffff0000ffff0f0fffff0000ffff0f0f000000000f0f0f0f0f0f0f0f0f0f0f0f00ff00ff0fff0fff00ff00ff0fff0fff00000000ffffffff00000000ffff0000
  | 4, 9 => 0xffff0000ffff0000ffff0000f0f00000ff00ff00ff00f000ff00ff00ff00f000ff00ff00ff00ff00ff77ff77ff77ff770000ffff0000ffff0000888800008888ffffffff0000ffffffffffff0000ffffffff0000ffff0000ffff0000aaaa0000ffff0000fff00000ffff0000fff00000ff88ff00ff88ff000000000000000000
  | 4, 10 => 0xf888f888f888f888f888f888f888f888007700770077007700000000000000000000ffff0000ffff3333ffff3333fffff0f0f0f0f0f0f0f0f7f7f7f7f7f7f7f7ff00ff00ff00ff00f000f00000000000ff00ff00ff00ff00ff55ff55ff55ff55ff88ff88ff00ff008888888800000000f0f0f7f7f0f0f7f7f0f0f7f7f0f0f7f7
  | 4, 11 => 0xff00ff00f800f800ff00ff00f800f800f0f0f0f0f0f00000f0f00000f0f00000ff00ff00ff00ff00ee00ee00ee00ee00ffffffffff88ff88ffffffffff88ff88ff00ff00ff88ff88ff00ff00ff88ff880f0f0f0f0f0f0f0f080808080808080877777777777777777777000077770000ff88ff00ff88ff008888000088880000
  | 4, 12 => 0xf8f8f8f8f8f8f8f88888888888888888888888888888888888888888fffffffff0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0ff00ff00ff00ff00880000008800000088888888888888888888ffff8888fffffffff000fffff000fffff000fffff000f0f0f000f0f00000f0f0f000f0f00000ffffffffffffffffff88ff88ff88ff88
  | 4, 13 => 0xaaaa0000aaaa0000aaaa0000aaaa0000ffff0000ffff0000ffff0000ff000000ffff00ff00ff00ffffff00ff00ff00ff0000ff000000ff000000ff000000ff00ffff8800ffff8800ffff8800ffff880008080808080808080808080808080808f0f0f0f0f0f0f0f0f0f0f000f0f0f000ff00ff00ff00ff00ff88ff88ff88ff88
  | 4, 14 => 0xf0f00000f0f00000f0f00000f0fffff0808ffff0808ffff0808ffff0808ff80ff80ff80ff8080808080808080800f0f0f000f0f0f000f0f0f000f0f0f00f8f8f8f8f8f8f8f8000000000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0000000000000000000000000ffffffff
  | 4, 15 => 0xffff0000f0f00000ffff0000f0f0fff0fff0fff0fff0f0f0f0f0f0f0f0f070707070707070707070707070707070ffffff00ffff0000ffffff00ffff0000fffff8f8fffff8f8fffff8f8fffff8f8ff88ff88ff00ff00000000000000000000ff00ff00ff00ff00ff00ffffffffff0f0f0fff0f0f0fff0f0f0fff0f0f0fff
  | 5, 0 => 0xffff0000ffff0000ffff5555ffff5555ffffffffffffffffccccccccccccccccf0f08080f0f00000f0f08080f0f0000088888888888888888080000080800000f0f0f0f0f0f0f0f0f0f0f0f0f000f000ff888888ff8888888888888888888888007700770077007700ff00ff00ff00ffffff0000ffff0000ff000000ff000000
  | 5, 1 => 0xcccc8888cccc8888cccc8888cccc8888ffccffccffccffccff00ff00ff00ff00fafaf0f0fafaf0f0fafaf0f0fafaf0f0aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0ffaaffaaffaaffaaffaaffaaffaaffaacccccccccccccccc8888888888888888f0a00000f0a00000f0a00000f0a00000a0a00000a0a00000a0a00000a0a00000
  | 5, 2 => 0xffffffffff00ff00ff00ff00ff00ff00ffffffffffffffffffffccccffffccccffffccccffffccccffffccccffffccccffccffccffccffcc0000000000000000ffffffffaaaaaaaaffffffffaaaaaaaafcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc0f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a00f000f000f000f000f000f000f000f0
  | 5, 3 => 0xfffffafafffffafafffffafafffffafaa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaa44444444444444444444444444444444ffffffffcc00cc00ffffffffcc00cc00ffffffff80808080ffffffff8080808033333333333333332222222222222222ffffffffffffffffffffffffaaaaaaaaffffffaaffffffaa0000000000000000
  | 5, 4 => 0xaaaaaaaaffaaffaaaaaaaaaaffaaffaa33333333333300003333333333330000fcfcccccfcfcccccfcfcccccfcfcccccbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbfff00000fff00000fff00000fff00000aaaaaaaaafafafafaaaaaaaaafafafafccccffccccccffccccccffccccccffccaaaaaaaaaaaaaaaaaaaaaaaa00000000
  | 5, 5 => 0x5555000055550000555500005555f0f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5ffffaaaaffff0000ffffaaaaffff0000fcfcfcfc00000000fcfcfcfc00000000ccccccccccccccccccccccccffffffff8888aaaa8888aaaa8888aaaa8888aaaaaaaaaaaaaaaa0000aaaaaaaaaaaa0000ffff0000aaaa0000ffff0000aaaa0000
  | 5, 6 => 0xff00ff00ff00ff00aa00aa00aa00aaddccddccddccddccddccddccddccddccf0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0aaaaaaaaaaaaaaaa8888888888888888fffffffffffffffff8f8f8f8f8f8f8f8fafafafafafafafa0000000000000000f0c0c0c0f0c0c0c0f0c0c0c0f0c0c0c0fffffffff000f000fffffffff000f000
  | 5, 7 => 0xccccffffccccffffccccffffccccffff0000cccc0000cccc0000cccc0000ccccaaaaaaaa88888888aaaaaaaa88888888ddddddddddddddddddddddddddddddddf5f5f5f5f0f0f0f0f5f5f5f5f0f0f0f0ffffffffffffff00ffffffffffffff00cccccccc88888888cccccccc8888888855005500550055005500550055005500
  | 5, 8 => 0xffffffff00000000ffffffff555555550c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cff00ff00cc00cc00ff00ff00cc00cc00ffffffffffffffffffccffccffccffccaaaaaaaa00000000aaaaaaaa0000000050505050505050505050505050505050ffffffcc00000000ffffffcc00000000cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf
  | 5, 9 => 0xf0f0f0f0f000f000f0f0f0f0f000f000aaaa8888aaaa8888aaaa8888aaaa8888fff0fff0fff0fff00000000000000000fcfcfcfcfcfcfcfccccccccccccccccccc00cc00cc00cc00cc00cc00cc00cc00f0f0a0a0f0f00000f0f0a0a0f0f00000ffffaaaaffffaaaaffff0000ffff0000bbbbaaaabbbbaaaabbbbaaaabbbbaaaa
  | 5, 10 => 0xafafaaaaafafaaaaafafaaaaafafaaaaf0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0ffffffffffffffffcc00cc00cc00cc00c0c00000c0c00000c0c00000c0c00000ffccff00ffccff00ffccff00ffccff00ffff0000fafa0000ffff0000fafa0000fa00fa00fa00fa00fa00fa00fa00fa00aaaaaaaaaaaaaaaaa0a00000a0a00000
  | 5, 11 => 0xccccccccddddddddccccccccddddddddff888888ff888888ff888888ff888888c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8a0a0a0a0f0f0f0f0a0a0a0a0f0f0f0f00000000000000000aaaaaaaaaaaaaaaa55554444555544445555444455554444a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a805050505050505050505050505050505
  | 5, 12 => 0x55550000555500005555000055550000f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0ffaaffaaff00ff00ffaaffaaff00ff00fffffffffafafafa000000000000000033333333333333333030303030303030aaaaaaaaa0a00000aaaaaaaaa0a0000055555555505050505555555550505050aaaaaaaaaaaaaaaaffffffffffffffff
  | 5, 13 => 0x550055005500555555555555555555ffffffffffffffffcccccccc00000000f8f8f8f8f8f8f8f8f0f0f0f0f0f0f0f0f8f8f8f800000000f8f8f8f800000000fffffffffffffffffffff0f0fffff0f055555555000000005555555500000000fff0fff0ff00ff00fff0fff0ff00ff00afafafafafafafafafafafafafafafaf
  | 5, 14 => 0xaa00aa00aa00aa00aa00aa00aa00aa00ffffaa00ffffaa00ffffaa00ffffaa0077777777777777770000000000000000f8f8f8f888888888f8f8f8f88888888800000000ffffffff55555555ffffffffccccccccccccccccccccffffccccffffdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcf0f0f0f0000000000000000000000000
  | 5, 15 => 0xf8f8f8f8f0f0f0f0f8f8f8f8f0f0f0f0ffffffffffffffffffffffffffff0000bbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaaffffeeeeffffeeeeffffeeeeffffeeeeffff0000ffaa0000ffff0000ffaa0000fafafafafafafafaf0f0f0f0f0f0f0f0f0f0c000f0f0c000f0f0c000f0f0c0000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c
  | 6, 0 => 0xf800f800f800f800f800f800f800f800f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3ffffffffaaaaaaaaaaaaaaaaaaaaaaaafffffffffffffffffff0fff0fff0fff000000000000000005555555555555555ffffffffffaaffaa0000000000000000ffffffffffffffffcccc0000cccc000022222222222222222222222222222222
  | 6, 1 => 0xfffffffffcfcfcfcfffffffffcfcfcfc00000000cccccccc00000000ccccccccfcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0f0f0f0f080808080f0f0f0f080808080faf0faf0faf0faf0faf0faf0faf0faf0f0f0fafaf0f0fafaf0f0fafaf0f0fafaccccccccffffffffccccccccffffffffffff0000ffff0000fcfc0000fcfc0000
  | 6, 2 => 0xffccffccccccccccffccffccccccccccfffffffffffffffff000f000f000f0000f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5f00cc00cc00cc00cc00cc00cc00cc00ccffffffffcccc0000ffffffffcccc0000f0f0a0a0f0f0a0a0f0f00000f0f000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0000ffff0000ffff0000aaaa0000aaaa
  | 6, 3 => 0xffffffff00000000ffccffcc00000000f0f0a0a0f0f0a0a0a0a0a0a0a0a0a0a08a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8afffffffff8f8f8f8fffffffff8f8f8f8ff88ff8888888888ff88ff8888888888ff00ff0000000000000000000000000055555555555555550000000000000000cdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcd
  | 6, 4 => 0xfafaaaaafafaaaaafafaaaaafafaaaaabbbbbbbbaaaaaaaabbbbbbbbaaaaaaaaf0f0f0f0f0f0f0f0c0c00000c0c00000f0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a00f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0affcc0000ffcc0000ffcc0000ffcc0000fffafffafffafffafffafffafffafffaffffffffa0a0a0a0ffffffffa0a0a0a0
  | 6, 5 => 0x88888888cccccccc88888888cccccccc8888888888888888aaaaaaaaaaaaaaaaffffffff00000000ffffaaaa00000000ffffffffffffffffffffff00ffffff00ffffccccffffccccccccccccccccccccff33ff33ff33ff333333333333333333fffffffffffff0f0fffffffffffff0f0ffaaffaa00000000ffaaffaa00000000
  | 6, 6 => 0xf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0ffaaaaaaffaaaaaaffaaaaaaffaaaaaa00880088008800880088008800880088aaaaffffaaaaffffaaaaffffaaaafffffafafafaaaaaaaaafafafafaaaaaaaaaffffaaaaffffaaaaaaaaaaaaaaaaaaaaff00cc00ff00cc00ff00cc00ff00cc0033333333333333333333000033330000
  | 6, 7 => 0xaaaa0000aaaa0000aaaa0000aaaaddddddddddddddddccccccccccccccccfcccfcccfcccfcccfcccfcccfcccfccccfcccfcccfcccfcccfcccfcccfcccfcc00ff00ff0000000000ff00ff00000000ffffffff00000000ff00ff0000000000f0f0f0f0f0f0f0f0f000f000f000f00033223322332233223322332233223322
  | 6, 8 => 0x330033003300330033003300330033aaaaaaaaffffffffaaaaaaaaffffffff00000000aaaaaaaa00000000aaaaaaaa00000000555555550000000055555555f8f0f8f0f8f0f8f0f8f0f8f0f8f0f8f0ffffffffffffffffffff8888ffff8888ffffffccffffffccffffffccffffffccffffffffeeeeeeeeffffffffeeeeeeee
  | 6, 9 => 0xccccddddccccddddccccddddccccddddffffffffccccccccffffffff00000000ff000000ff0000000000000000000000ffffffffffffffffeeeeeeeeeeeeeeeeffffccccccccccccffffccccccccccccfcfc0000fcfc0000fcfc0000fcfc000032323232323232323232323232323232ffffffffff000000ffffffffff000000
  | 6, 10 => 0xfff0fff0fff0fff0ff00ff00ff00ff00ffeeffeeffeeffeeffeeffeeffeeffeea8a88888a8a88888a8a88888a8a88888fff0fff0f0f0f0f0fff0fff0f0f0f0f0cccccccccccccccccfcfcfcfcfcfcfcfddddddddccccccccddddddddccccccccccccccccccccccccddddddddddddddddffffffff88008800ffffffff88008800
  | 6, 11 => 0xff00ff0088008800ff00ff0088008800aaaaaaaaaaaaffffaaaaaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaafff0f0f0fff0f0f0fff0f0f0fff0f0f0fffffffffffffffffafafafafafafafaffffffffffccffccffffffffffccffccff008800ff008800ff008800ff008800fffffffffff0fff0fffffffffff0fff0
  | 6, 12 => 0x55555555444444445555555544444444aabbaabbaabbaabbaabbaabbaabbaabbffffffffffffffffff00ff0000000000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff0055555555555555555555555500000000ff00000000000000ff00000000000000fefefefefefefefefefefefefefefefe
  | 6, 13 => 0xf8f80000f8f80000f8f80000f8f80000f8f8f0f0f8f8f0f0f8f8f0f0f8f8f0f0ffffffffffffaaaaffffffffffffaaaaff00f000ff00f000ff00f000ff00f000ffffffffffff8888ffffffffffff8888ffffffffff00ff000000000000000000ffffffff88888888ffffffff00000000ffffffffffffffffff000000ff000000
  | 6, 14 => 0xccccccccccccccccfffffffffffffffffffcfffcfffcfffcfffcfffcfffcfffc00003333000033330000333300003333ffffffff88880000ffffffff88880000fff0fff000000000fff0fff000000000ffffffffffffffffffffffff88888888babababababababababababababababaffffaaaa00000000ffffaaaa00000000
  | 6, 15 => 0xffaa0000ffaa0000ffaa0000ffaa0000ffffffffffffffffffffaaaaffffaaaaffffffffffffffffc0c0c0c0c0c0c0c033333333000000003333333300000000ffffffffccccccccccccccccccccccccffccffccff00ff00ffccffccff00ff00fafafafaf0f0f0f0fafafafaf0f0f0f0fcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0
  | 7, 0 => 0xffaaffaaaaaaaaaaffaaffaaaaaaaaaafffffcfcfffffcfcfffffcfcfffffcfc00aa00aa00aa00aa00aa00aa00aa00aaffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffffccccffffccccffff0000ffff0000ffffffffaa00aa00ffffffffaa00aa0033330000333300003333000033330000fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0
  | 7, 1 => 0xffccffcc00000000ffccffcc00000000fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf00000000000000000ccccccccccccccccfffffffffafafafafffffffffafafafaffffffffffffffffffaaffaaffaaffaa33333333333333330000000000000000fafafafa00000000fafafafa00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x100100cc02004003
  | 4, 0, 0 => 0x1e0741c00d0000081306c0540001a0080a04d000038190600540000201c130150000380a05c0540000203816001000008150240340000e028140210000080a04c0540000e0480902100000811024034000100280903d0000380a0340c40000b0280902100000807018054
  | 4, 0, 1 => 0xe0b4090b10000082b0940340000204c2a0150000a40a0a0084000020442700d0000100e0580340002302826089000028180940540000e02824015000008070240040002302809089000038180840540000a060130150000080a0800040380a034080154000080e07c034
  | 4, 0, 2 => 0x1a0380a06100003834024334000290282403d000038070600540000201c1c0c9000008310040340000204c210150000380a0c00540000e028180150000081904c0540000202828015000038290bc0840000401c0900d0000080a0b80f4000040282000d0000081d070004
  | 4, 0, 3 => 0x20283f015000038290c02c40003e0f41c0210000f00a0340340000201c3b00d000038340e83340000a04c3901500008c0a0e00340083701c1c00d4000080a0d8054000020382b00d023028090200f50000e0601b01500000807024354
  | 5, 0, 0 => 0x82901c1c0200f6000020c4070240350003e0284a070085000020380a09c0350000201c1c1240350003e028480700850000e0b41c11c2c5000460f82d0700350000202421094035000230a40a0702250000202416094035000020381b114035000231100a10c0350000e0f834070335000020384206c035000021041c100035
  | 5, 0, 1 => 0x1e15c0a0700350000e0281811403500002038560240350000b0f855070085000021501c1000350000e1080a060035000020380a14c03500002038520240350000e0b41c1442c5000020f8500700350004f0f80a0700350080e0241600c0860000213807070035000101340a0700f50004c12c07070035000020a407070005
  | 5, 0, 2 => 0x59008290281350082301c1c00c056000020385f178035000021740a0700550000e0f82d070335000020a4130a8035000020285c024035000020380a0240050080e028090200f6000020385b0240350005a0383e0b41c50001e03819070035000020a40a04c055000000080a04c054000590080e0280950000216007024035
  | 5, 0, 3 => 0x210407190035000021a00a0240f50000a024250e4035000021182919c0350003e0541c0e40350000203809004035000020380a198055000020380709c035000020f8651900350000e024210e40350000e024160e40350003e028630700f5000020383e188335000610380a0240850000e1800a0700c50080e0280d00c056
  | 5, 0, 4 => 0x590080e01c095000020382906c0350000e0400a024035000720403e0281c5000020383e1c41c5000020a4071c0035000230f80a0706f5000230f81c084225000021b807024035000020286d04c0550000e0f80a0600550003e0286c0700f5000021ac07070035000020286a03c475000020a4071a4035000020380a0e0035
  | 5, 0, 5 => 0x3e0281c1f02250000e0f81c1ec08500002038190240350003e0281c0a00850000e1e80a0700850007908c3e0281c5000020a40a0a00350000b0f80a0700850000e0f8780702c5000231dc0a070035000020380a070765000020380a1d4055000021180a024035000020380a1d0035000020387309c0350000e0a42d0702c5
  | 5, 0, 6 => 0x3e01c6c0700f50000201c1c0d44750000e0d01c0cc4750000e0f8120700850001e0f80707003500002038192040550000208c070240350000e0a40a060035000020a41904c0350000e0f83419033500002038292000350000e0d01c0cc7f5000100f87e0700f5000020382919c335000100f80a0700f50003e0281c1f4085
  | 5, 0, 7 => 0x3e0281804c8650000b0f807070085000020f8850700350000e0a40a0c003500002038090840350000e0d01c1443350000203809058035000020380a0248450000220c1c094035000020280904c0350004108c0a070225000590084101c1c5000020383e070825000230f8070706f5000020380a02433508c0a0700803c476
  | 5, 0, 8 => 0xe0a4070600350000201c0900c0f5038600281c02005600002038810840550000e028890240350000e028880600550000e0f80a070875000020288104c055000100f8070700f5000020a41308403500002028090940350000203819070005000020f815070035000020381b00c0550000215c0a070005000040380a024035
  | 5, 0, 9 => 0xe0281800c0550003e0b41c0942c5000020380a0e8335000020380a0249150000e0f890070085000020281311c865000020f00a024035000100f80a1a80f5000020382923c035000020388e0240350000202881094055000022340a070035000020281c04c0550000203829230035000020380a22c035000020f81c228035
  | 5, 0, 10 => 0x3e0f46d2200850000201c1c03c05500002038290a80350000225c3e0281c5000020a40a0d803500002038092580350000b0f8120700850000e0f81c2543350000e0f81c0bc08500002038290bc035000020383e028945000020380a0600550000e0f893070085000590080e028275000020380a2480350000e0a41806c035
  | 5, 0, 11 => 0xb2800a070085000231100a07022508c290281c0200f6000100f80a1900f50000201c1c00c9f50009e02c3e0281c5008230a4072740360000e0a4340703350000227007070035000020380a26c0550000b0f80a1900850000b0f89a0700850009908c0a0240350000e028090e40350000201c090940350000e2600a070055
  | 5, 0, 12 => 0xe0f8a50700850003e0281c2900f5000020380a070325000230f80a0702250380a0240d00c086000100281c03c4750000e028810e40550000e0281828c86500002028131140350000e0f86c070a25000020383e284035000021080a04c035000020380a0240c50000b0281c02047500029028130e40350080e01c0900c086
  | 5, 0, 13 => 0x80e01c1c020056000100281c1440f5000020380a0243550000e0481c0204750000e028aa0200550003e0b4150700350000e280120700850009e0383e0481c50000e0f8a907008500002038a80240350000e0f80a29c0350000e0b4a60702c50000b0281c144085000020f807070005000460f8340703350000e0f812190085
  | 5, 0, 14 => 0x20a4070180350003e0281c0900f5000020380a024225000020f81c2c0035000590080e0a41b5000230f8af0700350000e0481c144085000020f80a04c055000020f815190035000ae0f80a070085000022b4070700350000e01c090e4035000020a40a0fc0350000e2b00a070035000022ac1d070035000020f815188035
  | 5, 0, 15 => 0x380a06005400002028b80240350000e0f81c2dc2c5000230f807070225000b60380a0340350000203883070035000020380a2d4035008230280900c0f6000020541c00c4750080e0dc0a0700360000e0f82d2d02c500002028b3094035000020380d058035000b21800a07003500002038b119c035000022141c114035
  | 5, 1, 0 => 0x2038092f4035000020380a0ec0350003e0d01c094335000020380a2f00350005903829028185000022ec07024035000020387e024035000020541c1440350000203827084035000020381609c035000022e807070035000020380a024035000021340a1a80f500002038b9024035000020380a0982250000e0a40a060055
  | 5, 1, 1 => 0x20380a0b803500002038c2024035000100a40a0700f5000020380a0980350000e0f834304335000020380a2040550000e0f81c3000350003e0b4b80702c5000bf038340240350000203829058035000020f80a070be50004101c1c0e4035000020a40a04c0350000b0a40a070085000021183e2d00350000202827094035
  | 5, 1, 2 => 0x20380a32c0550000e0a4120700850001e0a4070700350000e328340703350000215809094035000020380a024c95000023200a0700f500002028c70d447500002038c619c035000590080e02421500002054c5070035000590080e024165000020f8af0700f5000020380a310055000020380a30c0350000e0f82d0702c5
  | 5, 1, 3 => 0x2038d0070035000610f8150700850000e0f81c0c02c50000203807024035000020383e2d03350000b0f80a33c0850000217c5e094035000230f80a1902250000e0f8ce070035000020380a0e80350000e0f8cd0706f50000e0a4cc0e4035000020380a0180550080e02809020056000590080a024255000590083e0541c5
  | 5, 1, 4 => 0xd30383e0281c500002038d20700350000e0f81806c865008230a40719c0360000202c0a02403500002038072040550000e0a419060035000020a415070035000020c40e058035000020a40704c035000020380906c03500002344070240350000e028270e4035000020a485070035000230281c0884750000e0a40a05c035
  | 5, 1, 5 => 0x20f86507003500002038d60240350000b0f81c084085000020f8b807033500002038740840350000e028530e40350000203873024035000020388106c055000020f807354035000230281c144225000020381600c0550001a0080e0288150000e0f81233c085000020a41306c035000020281300c055000020f80a350035
  | 5, 1, 6 => 0x2028c703c0550000e0f8550700850000e028cf02047500002104070700350000e2800a33c0850000203812024035000100f81c0840f508c2901c1c00c0860000e0280906003500002038091000350000e0282d02403500002038d7024035000590380a02439500002038c5188035000022ec1d070035000020a41b094035
  | 5, 1, 7 => 0xe0a40a090035000020380a2cc035000020281328c86500002038dc0240350000e028810600550000e0a40a1980850003e0281c36c0350000e0a418084035000020a40a26c0f50000e028aa21047500002038da024035000020389a024035000020380a050035000d90383e0d01c5000290281804c035000020f807360035
  | 5, 1, 8 => 0xe0281811c8650000215007070035000230f80a10c225000020382933003500002038e10242c5000230281c088e05000020380a04c0550000e0f8340706f500002038df0580350003e0481c0940850000e0281c060055000020f8d5100035000020380a378035000230f85b07022500002038093740350002902818094035
  | 5, 1, 9 => 0xe0a41b0e40350000e0f82d1902c500002038293102c5000020f815070335000020c40a0800350000e0f86c0702c5038230280900c086
  | 6, 0, 0 => 0xe3a4e80703900d80002ca00286d220086000020f80a10c2500d80008c440286d2202260000e0f80a39ce600d8000080e0f8e5070036000020383e3901c00d8000403e0281c00c0f6000e3008e20f80a0718000084101c6d07003600002038e12981c0b18000000e0f834070335000020383e01c1c00d800008071b48800c9f60009e02c3e0286d2218000080e0a407274036
  | 6, 0, 1 => 0x20380a024a300d8000383e1b06d220a26000020385f3b88800d8000083e3b41c094036000020a40a2042500d800264230281c144036000610f80a070250218000380a070510e4036000020a40a0701300d8000080e0f80a070ec60000201c1c1442500d800164020383e028c160000b0286d2200811d8000080e0f81c3ac036000020383e3a81c0b1800164020f8070700f6
  | 6, 0, 2 => 0x3e070210943900d80008c3e0281c0200f600002038290702100d800008100f80a0700f600002038073dc0311d8003d8020281c094036000f508c3e0281c00d80002c3e028f42200860000e0f80a070b700d8000080e0f80a070f36000020380a3c88800d8000380a0703900cf16000000080e0282700d4000080e0a4193c00360003e028891701c00d8000080e3bc0a070036
  | 6, 0, 3 => 0x590080e0f80a3dd8000400a1b48803c4760000e0f8121b4fd021800008d10f807070036000590080e0a40a1918000080e3f01c084036000020380a070fb11d800164020383e2381c6000020380a2041c0158002fc0e0f82d070036000021a03e0702103d8000080e028fa024036000020f8071c01c00d8000080e0f8a8190036000020380a3e41c00d8000080e0f8f8070036
  | 6, 0, 4 => 0x2038230280900d8000080e02867114036000020a40a0702500d8000383e2946d2200860003e0286d220a403d80002c3e028884100860000202903220c911d80008c3e0286d220226000020380a2044721980003829028670e40360000e0f9020703900d8000080e02901070036000024000a0702500d800008ff0f80a070036000020383e0701b00d8000080e0f8fe070036
  | 6, 0, 5 => 0x22ed0901c1c00d8001183e0d06d220336000020382901cc700d8000780e0f80a07003600002038a80700311d8000080b0f80a07003600002039083a01c00d8000080a3f01c094036000020383e41c1c00d8000080e0f9060700360000e0a40a2a83900d8000080e0a40a06003600002038880242100d800009050f80a0700360000e0f812070030218000080e22009058036
  | 6, 0, 6 => 0x243c3e0281c00d800008460f80a070336000020383e4381c00d8000403e028884100f6000020f80a0702800d8000083e0286d1710d6000020387a0281c00d8000383e01c640e4036000020383e1f86a00d8000080e0f90c0700360000e0b4a61b4880b18000080e028aa1140360010b0380a0703900d80002c0a1b4881440860010a0080e0280900d80016402038ca0281c6
  | 6, 0, 7 => 0x20383e4601c00d800009170f80707003600002039160281c00d8000080e0f915084036000020383e4509600d8002780e0f8121b4886000020380a2d00311d8000383e2a46d2200860000244c3e0281c00d8000080e0281c0d4476000020f815070030218000080e0f8120700860000e0a40a2241c00d800009120f80a070036000590083e029110718000383e0d01c440036
  | 6, 0, 8 => 0x20383e0281c47d8000f82d0546d220036000020391e0281c00d800038a00486d220086000020f80a0707d00d8000080e474e80700360000e0f86d470880218000083e0291b0700360000203819070030158000080a22009094036000020383e1b51a0cd800038100f81c084036000020f8152201c00d8000080a17c1c09403600002038b94640311d8000080e0f81c1ec036
  | 6, 0, 9 => 0xe0a4980281c00d8000080e028c700c056000020383e028640898000080e1902100c4760003e0282d2e01c00d800009220380a024036000022ac2901c1c00d8000080e0f81c19c336000100286d2205103d8000383e1481c0e4036000020a4070700303d800164020383e070966000590080e0f9210718000080e0f9200703360000e0a40a39c8800d800038121b488020476
  | 6, 0, 10 => 0x100f80a0702500d8000083e01c1c49c0360000e0f8560703900d8004980e0f80a070036000020383e0708000d800038070703900c476000590080e029254918000080e0a523070036000020383e384b40b1800008460f81c084036000590080e1340a071800000590080e028095000020380a20451219800164021040e0281c6000020380a0250400d8000383e048f4220086
  | 6, 0, 11 => 0x2038070241c00d8000383e0282d07003600059264230f80a0718000092c0f807070036000020f8151b4fd00d8000080e0f8d7070036000590383e0281c0e58000080e2a01c14403600002038290289b00d8000080e01d2b070036000590083e01c1c095800038ac0286d220036000020383e0281c4a9800009290f80707003600002039280702100d8000080e0a48e070036
  | 6, 0, 12 => 0xe0281c0e53400d8000080e02924024036000020383e0713300d8000080e0f9320700360009908c3e16c1c00d8000080e0281c0884760000e0f85b0703900d8000080e029310240360000e0f8341b41c0cd800009300f80a070036000020392f0286411d8000383e0281c060036000020383e0712e00d8000080e0a41c4b403600002028640940311d8000080e0f81c100036
  | 6, 0, 13 => 0x20380a1b42700d8000080e4bc0a02403600002029280702500d8000080e0a4f0084036000590080e028a60718000080e0f8120700360000e0f8344e0880cd8001300e1800a070036000ae0f80a1b4880218000080e4dc0a070036000020383e33c2100d8000080e028b4144036000022ed360281c00d8000080e0f93507003600002038440286400d8000380b0f80a070086
  | 6, 0, 14 => 0x20383e0713e00d8004f40e0f80a070036000020f8190702500d8000080e0a40a4a003600002038640845100d8002d8020380a024036000020380a0713c00d8000093b0f807070036000020f80a2e06400d8000380a4e888244476000020f86d220b000d80008c3e2bc6d2200360000e0486d220510218000f80a1701c0e4036000590080e0281c28d8000383e0281c4e4036
  | 6, 0, 15 => 0x2038090580311d800038a0028f42200860000e0a40a2043900d8000080e0281c00c7f6000020380a0714100d8000086e028c700c476000020f80a33c2500d80208c0a0700303c477000020380a5001c00d80003807070510e40360009908c3e0284300d800038100f80a0700f60000e0f80a10c3900d8000083e01c1c4fc036000023443e0704000d8000082902911070036
  | 6, 1, 0 => 0x20546d2200311d8000080e02881114036000020383e3681c00d8003d80e0281c0e4036000020383e2681c00d8000383e028aa51c036000020383e5181c00d800009450f81c258036000020f8070714400d80000829028f0094036000020394319c0311d8000080e1080a20403600002038090840311d8000380a3d088020476000230f80a508880898000080a444fc070036
  | 6, 1, 1 => 0x4c0394c01c1c00d800008681340a0700f6000020f80a52c2500d8000080e0280900c0f6000020380a070510898000080e52807070036000020383e5241c289800008bb0f807190036000020f85601c1c00d8000080a2e01c00c47600002028641442500d8000080e0f87e190036000023d43e0281c03d8000080e5200a07003600002038290709600d800008460f80a304036
  | 6, 1, 2 => 0x20f8e12e01c0b18000080e3154e220036000020381c084030158000080e0281c00c476000bf0080e0a46700d800264230a40a070036000022ec073a01c00d80008c44029422200360000e0a40a0703900d8000383e0281c0c0036000020a4070702500d8000080e2e41c00c476000020f94d0702500d8000383e1b4882dc2c6000230f8071b4880898000080a0242500c476
  | 6, 1, 3 => 0x2038290646400d8000080e0f81c084336000022ec070700311d8000380a39cfc221556000021340a1b55403d8000080e0f86d54c036000020387e0700311d8000080e0f9520700360000e028fc0703900d8000080e0f8071a80360000202c3e01c1c00d8000080e0281c114036000024240a0713f00d8000383e0281c545506000680f80a0703903d8000083e0281c53c036
  | 6, 1, 4 => 0xe0f80a39c1c00d8000080e028fc398036000020f85c5601c00d8000080e0f8e10702c6000020546d2205100d800008463280a070036000590080e0286d0258000080e029570700360000e0a40a2a803021800164020383e2a01c6000020394319c5100d800008ba01c6d220036000020395601c1c00d8000080e0f8b400c2c6000021b80a31c5100d8002fc0e0f834190036
  | 6, 1, 5 => 0x590080e0f80a2d1800130022ec0707003600002038290281c0318000080a2e01c1440360080e0a40707003021c000383e0295c070036000020f81c04c2100d8000f8341b488094336000020383e1b55b0cd8000080e4bc0a070056000020f807070035698000080e5640a0700360000e028880243900d800008bb424da070036000020281c09403015800008bb4240a190036
  | 6, 1, 6 => 0x20380a0705100d800104071b4880e40360000257c3e01c1c00d800164020383e190216000bf038340700311d8000080e0f95e070036000000080e0a41b00d4000080e3281c19c0360006e0f8070703900d8000083e0281c094336000020394a3a01c00d800038101340a070036000020f8070707c00d8000080e0f80a57403600002038ca4801c00d8000080e0f80a024036
  | 6, 1, 7 => 0xe0f8070701800d8000080e3081c00c476000022ec070705100d8000f82d2e06d2202c600002039650281c00d8000080e1f81c144036001640383e01caa00d8000083e028c758c0360000e0f82d01c1c00d8000080e0281c00cf16000020f80a1b4882f98001640e0f807070396000020f9620281c00d8000f80a1b4885840860080e1800a07003015c000080e5800a070036
  | 6, 1, 8 => 0x590083e028640958000080e0f968070036001670383e0281c00d8000083e028c700c356000020380a0700f0158001183e0281c0e4036000bf0080e0280900d800008290f80a04c0360010b0080e5980a0718000083e15864094036000020f81c0842500d8000080e0f81c230036000022c83e0281c00d8000383e1b4883000360000002c3e0281c0214000380a1903900c476
  | 6, 1, 9 => 0x403e0281c03d400164020380a1916a6000020383e028810158000080e0f8900700360000e0f82d1b4880b18000080e02809094036000020383e0541c00d8000080e0f81c23c036000590080e0702111d8000080e028091900360000e029280703900d8000080e0f902070036000020381c5a82100d8000080e0f80a304336000020f89a0541c00d8000080e5a407070036
  | 6, 1, 10 => 0xe0f81c0601b00d8000080e2700a07003600002054c51b48800d8000080e5bc0a070036000020383e5b81c00d8000080e0a4a8070036000020383e16c1c0898000383e0641c0e4036000021743e0281c00d8000083e01c641a4036000020380a070c911d8000383e5b40a070036000020f8af1b48803d8000396c0f80a0700360000e0f8890702100d8000083e5ac1c094036
  | 6, 1, 11 => 0xe0f80a0717400d8000080e0f8c10840360000e0a40a3c03900d8000080a0716a094036000020383e028752198000080a5cc8803c476001720383e0281c00d80042c020380a0700360000e0f80a33c3900d8000080e3a01c5c4036000021581c0940311d8000080e028090e4036000020383e5c01c00d8002fc0e0d01c1440360000e0f89a0d01c00d80008c3e02888070226
  | 6, 1, 12 => 0x590080e1100a0718000f80a2241c094036000020f80a5e42500d8000080e0281c00c9f6000020380a070035e18000080e0281c00d776000590086e0f80a31d8000080e028f0114036000020f8b8070030b18000080e0281c5d8036000020383e5d46700d800164020281c094476000020383e3906400d8000080e0f893070036000020383e01c6400d8000080e0293a024036
  | 6, 1, 13 => 0x2038291902100d8000086e0f80719c036000020383e5f81c00d8000000e0a40a060035000590083e0546d2218000080e0297d070036000020383e0702f00d8000080e0281c5f0036000020383e02843089800038ca0d06d22033600002038290296a00d8000080e0281c088e060000e028641443900d8000080e0297b0240360000e5e83e0281c00d800164020383e50c676
  | 6, 1, 14 => 0xe0a4070703900d8006100e0f81c60c036000590080e070211458000080e0281c608036000020f80a3042500d8000080b0f812070036000230f80a1b4fd0898000080e0f8f70840360000e028090e40311d800164020f80a2e01c6000026043e01c1c00d8000080e3280a070336000021042301c1c00d8000383e029805fc036000020384416c1c00d8000080e028c5070036
  | 6, 1, 15 => 0x20383e6181c00d8000080e0f856070036000230f8070703900d8000080e0f8d508403600002038070704500d8000080e0f81c0a803600002038e40700311d8000080e0f81b1900360000e0f8cd1b4881bd8000080e01c1c00c476000000383e0481c021400008d10f80719003600002038a001c1c00d8000080e1080707003600002039850281c00d8000083e0281c0d8036
  | 6, 2, 0 => 0x20f80a6301c03d8000080e62c1c628036000020383e0281c62580042c020380a070476000020a40a1902500d8000080e1100a10c036000590080e0f80a0718000383e02863070036000020383e6201c00d8000085607051094036000020f88e0702500d800008580f807070036000230f80a070030898000080e61c0a0700360004c0394c0286400d8000383e3386d220036
  | 6, 2, 1 => 0x202c3e0286400d8006540e0f80a070036000020383e6501c00d800164020281c144256000590080e0f87e0719930080e0f81c27403700002038290281c0898000080e6480a0700360000e0f9910281c00d8000080e3281c084036000026403e0281c00d8000083e028f709403600002038291b41b00d8000098f0f807070036000020398e0281c00d8000383e0298d070036
  | 6, 2, 2 => 0x20381c06c0311d8000080a1b45c11d996000590080e028f711d8000080e0f80a07198600002344070700311d800008230f80a0702260000e0281c0e4030158020f807070030200f7000020383e65c1c00d8000083e4441c084036000020380a0713400d8000080e0f9960700360000e0f80739c1c00d8000080e0f85b070036000610f8151b488021800164022ec3e01c1c6
  | 6, 2, 3 => 0xb0f80a1b41c02180008c0a1b488088476000590080e0a40a6818000383e0281c67c0360000e0f80a070390cd8000383e028cb2a8036008230f8070709d00dc000080e0281c678036000020f80a1701c00d8000383e6741c0e4036000020f8561782500d8000080e0f80a07000600002038076701c00d8000099b0f80a070036000020383e01c0900d8000383e0299a070086
  | 6, 2, 4 => 0x2038e40705100d8000080e1341c084036000000080e0242100d4000080b2800a07003600002038070705100d800008410381c084036000000080e0241600d40208c290281c00c0f70000e0f80a1b4894358000080e0281c00ce06000020380a0702700d80042c590080e070216000020383e0281c685800008680380a024036000023280a0702500d8001c8021a03e0281c6
  | 6, 2, 5 => 0x2038e10280900d8003d8020380a070036000020383e6901c00d8000080e0281c68c036000020380a02403219800164bf0383e0d01c60000203807070033c58000080e0281c688036000590080e0a4190718000f80a070130e403600002038290288100d8000080e0286a00c4760000202c0a0700311d8000080e0f8192a8036000610383e0281c0218000080e49524084036
  | 6, 2, 6 => 0x2038d21b48800d8000080e0281c6a00360010b164020281c095800164022ed090281c60000269c3e0281c00d8000080e0f81c6982c60000e0f80a1b01c00d8001640203829028c760009908c3e0702100d8000083e070960940360000e0f81c0843900d80000829028b8070036000020286d1719c6658000403e0286d0700f6000020383e029a500d8000383e0d01c0202c6
  | 6, 2, 7 => 0x20383e6ac2100d8000080a49524094036000020281c04ca300d8000084d0281c094036000000080a0242500d4000080e3a40a024036000021040a0702500d8000383e0282d1900360000e0f89a0b41c00d8000080e0a40a310036000000083e0541c00d4000080e6a80a070036000020383e35c6400d8001640e0f80a190396000020383e6a41c00d80034c0e0f80a1b4886
  | 6, 2, 8 => 0x22b40e0281c00d8000080e070a3084036000020383e4d46400d8000080e0f80a071af60000e0f82d6b8880b18000080e2981c084036000020383e6b41c00d8000080e0280900d9960000e0f80a0b41c0b18000080e0701b14403600002344070705100d8000383e0281819003600002038ca028c100d8000080e0a40719c036000020383e6b01c00d8000080e0f864100036
  | 6, 2, 9 => 0x26dc3e01c1c00d800038290286d06003600002038291f81c00d8000383e0286d6d80360000e0f9b5071b400d800008680f80a0700f6000020383e0486400d8000080e0a4072a8036001b308c3e0281c00d8000080e029b200c476000020391d6c41c00d80008c0a1b4881442260003e0281c0943900d8002fc0e0f81c254036000020383e2941c00d800009b00f807070036
  | 6, 2, 10 => 0xe0282d0700311d8000080e0a40a32c03600002038d70700311d8001640e0281c0e4476000020380a1a85100d8000080b0281c1440360000e0281c5a83900d8000383e029ba0e403600002038b10281c00d800008680f87e0700f6000020383e071b900d8000080e028090800360010b0080e01c1c00d8000080e0a40a6e0036000022ec2901c1c00d8000080e0f89a188036
  | 6, 2, 11 => 0x20380a071bd00d80002c3e1b488084086000020383e06c032198000080a070a30940360000e0f80a33c030218000383e0486d0700860000e0281c0600311d8000080e0286700c056000020380a024030218000080e0704000c47600002028a60702500d8000080e0f81c6f0036000590083e1581c0958000080e0f9bb070036001640380a2a80311d8000083e2e06d220336
  | 6, 2, 12 => 0x20f8070700370d8000080e28012070036000590080e028090718000080e0f89a19003600002039430280900d80064c0e0f8cd070036000020f80a071c203d8000080e7040a07003600002039320704500d8000080e4d41c00c47600002039c00281c00d8000080e02888024036000596fc020380a0718000080e0a40a018036000020380a17c1c00d8000394c0281c6f8036
  | 6, 2, 13 => 0xe0f8e735c1c00d8000383e3842d0702c6000020383e2681c0b18000086e0f8070700360000e0f80a3043900d8000f8070703900c0f6000022ac570281c00d8000080e7180a0700360000203829028a300d8000080e7140a07003600002038120700311d8000080e028aa00c056000990f80a0707c00d8000080e0f8da190036000021183e5ec1c00d8000083e0281c710036
  | 6, 2, 14 => 0x2104071b48800d800038100f80a070036000020f80a071cb00d8000080e0f8d52580360000e0f80a2a8032118000080e0f80a454036000100f86d2202103d8000080e0a46d728036000020f80a20413219800008ab03819070036000020383e029c900d8000080e0f80a72003600002038293a06700d8000080e71c1c08403600002038540702100d8002fc0e0a434070036
  | 6, 2, 15 => 0x20383e7401c00d8000080e2800a1900360000e08c3e0281c089800008290288804c0360000e0f8551b4880218000080e028070240360000e0403e1f81c00d80003829028640e4036000020f9cf0281c00d800164020383e3901c6000020383e204212198000383e2381c0e4036000590080e0f8070718000083e0281c738036000027340e0281c00d8000080e0281c730036
  | 6, 3, 0 => 0x21183e0281c00d8005900e028aa1440360000e0f80a7503900d8000380a0b41c144036000020380a1904500d8000080e35c1c144036000020f80a071d300d8001640e0281c1443960000203829029d200d8007440e0f80a070036000230f807070030218000083e0281c0fc03600002038da0700311d8000080e0286400c476000020389a0700311d8000383e028f70e4036
  | 6, 3, 1 => 0x20f80a20425219800364020383e0281c6000020f8071701c00d8000080e4d41c144036000022b83e0281c00d8000080e02888204056001d80080e0281c00d8001640203829070216001d70f8070703900d8000380a07018144036000020383e7581c00d800008460f9ae220036000020381c1005100d8003640e0f8341b4886000021043e01c1c00d8000080e7540a070036
  | 6, 3, 2 => 0x2039dc0281c00d8000080e0f819070036001db0080e0f80a0718000080e0f81c768036000020f9d90702500d800164020394a0281c6000590080e0f81c06d8000383e028e71900360000e3280a0703900d800164023443e01c1c6000020383e384640b18000080e0f8b408403600002038ba0281c00d8000080e0481c1440360000e0f86d634880b18000f80a1b48836c036
  | 6, 3, 3 => 0x3e028e744488555800164020a40a0702560000e0f80a77c1c0218000080e0f9de070036000020f8070181c00d8000080e0a40720403600002039dd0281c00d8001840e0f807070086000020380a6706400d8001644c0394c0281c6000020f8a80702500d8000080e671ca070036000022ec0e0280900d8000383e0b4880702c6000020a4560702500d8000080e0f80710c036
  | 6, 3, 4 => 0xe0f8071b01c00d8000083e028b40940360000e0f81c2583900d800008070705151003600002038e93a06400d800164020383e0286a6000590080b0f80a0718000080e0f9e1070036000230f85b1b488089800008bb01db10700360080e0a40a07008015c003d80203807070036000020380a070080158000080e0f9e00700360000e0f80a060032198000080e02925464036
  | 6, 3, 5 => 0x3e0486d220250218000080e0f9e7070036038230281c00c0811dc000080e0286400cf160000e028e70700311d8000080e3841c11c2c6000021183e3841c00d800009e60f807070036000020f80a444e600d8000080e0f81c795e460010b1640e0281c0e58000080e3681c144036000020380a1905100d8002fc460f834070036000020389a0705100d800039e30281c788036
  | 6, 3, 6 => 0x20380a204030158000383e0b46d3f42c6000020383e5341c00d8000083e19021094036000020383e7ac1c00d8000383e0d06d2206f60000e029254903900d8000080e029ea00c47600099104230281c00d8000384d0281c0e4036000000380a0243900d40016402039560281c6000020f80a7a48800d8000080e029e8070036000410380a0703900d8000085617c1c094036
  | 6, 3, 7 => 0xe0f86c1b4880b1800008680f8070700f6000020383e029f100d8000083e1f81c00c0f6000020f80a071f07bd8000080e0f80a0706f6000e30083e01c1c00d8000f807070250e4036000020383e070210898000085401c6d22003600002038293901c00d8000080e0a407070036001ee7b40e0f80a07180008c3e0281c7b0036000230286d220223818000080e0a48106c036
  | 6, 3, 8 => 0x100f80a5cc8803d8001840b0f80a070086000021b83e0704000d8000080e3180a0700360004c0080e0280900d8000080e7dc0a0700360000e0f82d070030b18000080e0a41931c036000020383e7d81c00d8000083e0546d220336000020380a071f500d8000080e0a5f4084036000020380a071f300d8000080e0f9f20840360000208c3e01c1c00d8000080e1916a084036
  | 6, 3, 9 => 0x590383e0282d0718000086e0f8c70840360010b0080e0286400d8000080e0a41c06c036000021046d2204000d8000080e0281c00c056000590080e0f8d7071800008d10a40707003600002038072200900d8000080e4bc1c0844760000212c3e01c1c00d8000083e0281c0942260000e0281c28c3900d8000081c0842500c4760000e028a60703900d800009f80f807070036
  | 6, 3, 10 => 0x2039696181c00d8000080e0f99d070036000020383e071fa00d8000380a39c1c144036000590383e0281c0618000080e1dc0a07003600002038e1070510b18000080e0f81d070036000590080e0f81c1018000080e1101c084036000020383e071f900d800165640383e028aa6000020383e0b41c0b18000383e0d06d22033600002039c101c1c00d8000080a1916a094036
  | 6, 3, 11 => 0x202c290281c00d8000092f0281c094476000020a40a31c0303d8000f80a1286d220086000590080e0f81207180016402039690281c6000020f8b80702100d800008071b48812403600002038540709600d8007f00e0f80a07003600002039fb0281c00d8000083e01c1c258036000790080e0f80a0718000382d1b48811c2c6000460f82d1b48800d8000080e0f80a070336
  | 6, 3, 12 => 0x101340a1b48803d8001304b01c6d220036000020f80a5841c00d8000082902911220036000020f94319c2500d800008440281c094036000021a03e0286a03d8000083e0281c04c0360000008c3e0281c0894000083e029ff070036000020383e7f81c00d800009fd0f807070036000021040a01c1c00d8000780e0a40a0700360000e0403e01c1c00d8000080e268c5070036
  | 6, 3, 13 => 0xe0a40a2041800d8000080e0fa0507003600002070211442500d800168020383e3841c6000020f8070700803d8000080e0f80a1b6046002030383e0281c00d8001640203a020281c6000021183e01c1c00d8000080e8040a024036000020383e1586400d8000080e0f81c084036000020383e0701600d8000080e8000a07003600002038071900311d8000080e0f80a09c036
  | 6, 3, 14 => 0x20383e16c6400d8000080e3dc2100c4760000e0f80a204392198002fc0e0f8340703360000203a070641c00d8000080e5301907003600002038074a01c00d8000080e0280931c0360000e0f86d225ca6658000083e1406d220036000020fa060702500d80013c3e0286d220036000590080e0f8da0718001c8020f807070036000590080e0f80a191800164020383e2681c6
  | 6, 3, 15 => 0x20382935c1c00d8001640e0a40a070396000020f87e0702500d8000083e0285c19003600002038560700311d8000080e0f80733c036000020f85c7281c00d8000383e2a01c0e40360000e0b46d220510b18000083e0281c094036000020380a8241c00d8000080e0f96b070036000020383e0281c8218000080e02834024036000020383e3841c0cd8001840e0f812070086
  | 6, 4, 0 => 0x2028f70940311d800164020380a0704560000e0286d22447665800008541b488100036000020380a0720b00d8000080e0f81c8280360000e0a40a0701800d8000080e0a41c100036000590080e0281c11d8000080e0288128c866000590080e2800a07180016402038420281c600002160070700311d800038100f80a1a80360000e0a40a0b41c00d8000080e0a4073c0036
  | 6, 4, 1 => 0x2038290481c00d8000080e0fa0e070036000028343e0281c03d8000080e0a40a04c036000020385b0700311d800008230f81c100036000610383e028640218001840e0f89a070086000023440e0280900d8000080e0a532070036000028303e01c1c00d8000080e01c64144036001930383e0d01c00d8000080e0f80a5e40360000b0f8551b4880218000383e028b40e4036
  | 6, 4, 2 => 0x20285c0700311d8000080e0f80a072136000028483e0281c00d8000083e01c1c00c0f60000e0f8640843900d8020380a0700803c47700002038070240311d8003d8020380a190036000020383e8441c00d8000080e52819070036000022ed090702100d8000080e0f81c840036008230a40a01c1c00dc000080e0281c83c036000020382931c2100d8000080e02809034036
  | 6, 4, 3 => 0x80e08c290286700dc000080e0f923070036000590080e0299c071800164020383e0280960000e0f81c3303900d800278610383e0281c6000020380a8501c00d8002fc3e0d01c094036000020383e01c1c1bd800008290641c09403600002038e90641c00d800038980f80a070036000590383e028e70718000080e028a62d00360005a0383e0b46d221800008ab0f807070036
  | 6, 4, 4 => 0x2190383e0281c0218000f80a190250e4036000020f81c1009600d8000080b0f80a33c03600002038293681c00d8000080e0a49a07003600002038560705100d80000829028c7094036000610380a0700811d8000080e0f80a8600360000e0f82d1b4880cd8001840e2800a0700860000203a170281c00d8000080e0284300c476000020281c0961600d800854020383e0281c6
  | 6, 4, 5 => 0x590080e0281c3c58000080e01c1c00c05600002038600641c00d800264230f80a070226000028743e01c1c00d8000383e0281c0e42260000e070210e40311d8000080e0f80a750036000020383e0712d00d800164020380a070516000020f807070038718000080e0f9490702c6000021a03e0286403d8000080e86c0a070036000590080e3a4e80718008680e0f80a070036
  | 6, 4, 6 => 0x20380a0242700d8000383e0281c888036000020383e02a2100d8000080e0f8561780360003e0286d2206303d800164020f81c0842560080e0a41907003021c000080e0a46700c2c6000020385b0705100d8000080e0f867880036000020fa1f01c1c00d8000083e1581c878036000020383e028d500d8000380a1916a0e40360000e0f80a0d01c0cd800009d70f807070036
  | 6, 4, 7 => 0x590080e0a40a19d8000392f0281c0e44760000a070250e40311d800068020380a070036000020f80a1a80303d800898020383e8941c60000e0f80a0701700d8000080a1701c1440360000203a240280900d8000083e0287088c036000020a40a1c02500d8000080e7ec0707003600002038090702100d8000080e0241c058036000020383e01c1c0cd8002fc0e0f834304036
  | 6, 4, 8 => 0x2028090702500d8001640203829028aa60003e0546d2203900d8001840e0281c144086000020f807070037bd800264231100a0700360000e0f94319c3900d8000080e028431440360000e1100a0703900d8000080e0f81c89c036000021b83e01c6400d8000083e01c1c04c0360006e0f80a31c3900d8000084101c6d3f4036000021a00a0700f11d8000083e0546d56c036
  | 6, 4, 9 => 0x80e0280900d40208c3e01c1c19c037000021040e0281c00d8000080e0281c8a80360000e070211443900d800164020383e01c646038230a40a07003021c000080e495242e40360010b164020380a0718000f80a2e01c0e4036000020383e0722900d8000080e0a4e10702c60000e0403e0286400d8000080e0f81c258036000020383e4841c00d80000a280f80a070036
  | 6, 4, 10 => 0x20f8e40702500d8000080e0fa2b0700360003e0286c1b48803d8000083e01c1c094036000020383e028d800d8000080a2e0a6070036000021183e0286400d8002fc0e32834070036000021b8070700311d8000080e0f81233c036000020f81c04c1b00d8000080e1347e070036000020380a5f48800d8000080e0a40a0240360000e028e73f01c00d8000080e1340a070036
  | 6, 4, 11 => 0xbb0f8070703900d8000281c144250e4036000020380a0723100d8000383e1f81c0e40360000e0400a0700311d800008bb15c0a070036000020394a0702100d8000080e0fa303dc036000028bc3e0281c00d800008460f834070036000020380a4a06400d8000080e0f80a0722e60009908c3e0281c00d8000080e8b40a070036000020380a0722c11d8000383e0281c0e4036
  | 6, 4, 12 => 0xe028f70e40311d8000082907021094036000590080e0f856071800008b20a40a070036000020383e0646400d80008c3e0286d2206f6000022ec0e0641c00d80008c3e1b488084226000590080e01c1c11d8001300e5301c084036000020383e01e3200d8000083e0704000c0f6000020380a024030b18000085f3b888094036000021a00a0705103d8000080e01c1c5a8036
  | 6, 4, 13 => 0x20383e02a3800d8008dc020380a024036000020f81c06c2500d8000080e0281c8d8036000bf0080e0f8b400d8000080e0f81c8d4036000028d03e01c1c00d8000080e0f86a0840360000202c3e0702100d800008460281c00c47600002038295a01c00d8001c8100f80a1b4886000028cc3e01c1c00d8000383e0281c290036000020383e1c46d221800000020a40a04c035
  | 6, 4, 14 => 0x203a3b01c1c00d800038290641c0e4036000020a45d0281c00d8000080e0a43e06c03600002039560702100d8001314c0281c094036000020382902881015800164020383e16c1c6000000080e028810154000080e0f807304036000020383e0281c0318000080e028093dc036000020383e8e9ca00d80016402039920281c6000020380a4923900d8000094a0281c094036
  | 6, 4, 15 => 0xe0400a0705100d8000086e0f8a831c036000020383e0723c00d8001e4230f80a1b4886000020382901c6400d8002ed090281c0e4036000020380a33c0311d80003829028c70e4036000000383e0b41c0b14000080e2800a33c036000020f80a1a82500d8000080e0641c1140360000b0f80a1b4880218000080e0641c00c476000020380a1b4881d98000086e01c1c144036
  | 6, 5, 0 => 0x3e0286d2207c0898000080e0281c9040360000e0f80a0724000d8000383e1b4881ec086000590080e0a40a2058000080e1500a0700360000208c3e01c6400d8000080e8fc0a070036000025580a0702500d8001640203807070516000020380a31c4500d8000080e0281c00e3e6000020383e1541c00d800164020383e028436000020380a0723d00d8000080e0f8073dc036
  | 6, 5, 1 => 0x20f80a0709b03d800038341b4880cc7f6001640383e2a82100d8000383e0b41c084036000100f87e1b48803d8001640e0f81c084396002440080e0f80a68180000a430f80a070036000020383e0724200d800008460281c144036000f6164020380a0718000f80a0701804c0360000e0f8341b4fd0cd8000403e0286d2200f6000020383e16c4300d8000f80a1b4881f4086
  | 6, 5, 2 => 0x20383e2a01c00d8000080e0281c0cc7f600002038291581c00d800264020380a024036001d70f80a0724700d8000383e0281c1980860000e0f834070030cd8000083e01c1c58c036000020380a0724600d8000083e028b82d003600002038290286600d8000080e0286400c056000024c03e0702100d8000080e328070700360000e0f81c0602100d8000080e0281c914036
  | 6, 5, 3 => 0x20380a33c5100d800590020380a0240360003e0282d0702500d80000a4a0f80a070036000020f8d70702500d8001643e0281c094396000029243e0281c00d8000083e01c1c00c356000590080e0a40a0718000080e0f80a190336000020383e2681c0cd8000080e0281c00e48600002038190705100d8000080e5a41c0840360000208c070700311d8000f856070250e4036
  | 6, 5, 4 => 0x20c40e0280900d8000083e028131900360010b16402038070718000080e9340a070036000020380a0704900d80003829029800e4036000020382916c1c00d8000083e0281c9300360024b0f80a0712700d8230f80a070030200f70003e0281c0602500d8000383e0281c0900360000e028090703900d8000080e0f834070336000020f81c1002500d8005903e028aa094036
  | 6, 5, 5 => 0x4c12c0e0281c00d8000080e1100a070226000020f8120702500d8002fc020f8b80700360000e0a43e0281800d800009690281c09403600002038290281c0018000080e01d254900360000e0d06d2203311d8000080e1585f0700360080e0a40a0700803dc000080e13407070036000000080e01c0900d400008230f85b0700360000e0f8121b4880218000084103807070036
  | 6, 5, 6 => 0x20383e9501c00d8000080e02a530700360019308c3e0281c00d8000080e0f81c3300360000203a520281c00d800264230f8070700360000e0f8070703900d8000f8071b06d2200f6000020380a0725100d8000080e0fa50070036000020380a0703311d8000084e0380a0700360000293c3e0281c00d8000080e9380a07003600002038290646700d8000080e0f864084036
  | 6, 5, 7 => 0x20f8da0702500d8000083e029490700f6000020f80a1902500d8000080e0281c210476000020f89a0702500d8000080e0280900c056000020383e1b48820980008c3e01c6d2206f6000020383e070c40b18000083e0281c9540360000208c070705100d8000080a0701300c476000590086e0f8070718230286d2200803c4770000203829064aa00d8001840e0a40a070086
  | 6, 5, 8 => 0x20380a070039598000080e070211140360004108c0a1b4880898000080e0a40a06c036000020383e0281c0898000080e0702100c47600059009cd0380a0718000080e01c1c28c036000020381c0580311d8000080e2801c08403600002038420702100d80016402104071b488600059038100f80a0718000080e0282700c4760000e0a41c0843900d8000080e01ca6070036
  | 6, 5, 9 => 0x20383e8386400d800760590080e0281c6000020383e02a5900d8000a40a070250e4036000020380a0725800d8000080e1340a1a803600059008460f80a071800038341b488144336000020383e95c6700d8000080e0a40a7d0036000590080e0286411d8000394a0281c0e40360000e0f81c06c3900d8000080e0a40a1d4036001b30383e0281c0218003443e01c1c0e4036
  | 6, 5, 10 => 0x20f8071900303d8000080e070a306c0360000e0f80a1a83900d80002c3e0281c0e4036000021600e0280900d8000080a07045094036000020f80a1281c00d8000080e0f81c9680360000b0f8071b4880218000080a0702500c476000590080e02928071800164020380a024036000020380a070510cd800008680a40a0700f6000022800a0702500d800008420281c094036
  | 6, 5, 11 => 0x20f80a2e01c00d800164020383e028cf60000203a600281c015800039560281c0e4036000020281c04c5100d8000080e0a41c6f0036000020f8151b48800d8000080e97c0a070036000590080e0f8190718000080e0fa5e070036000020380a9741c00d8000080e0280919c0360025c038600281c00d8000080e0f809084036000020383e0241600d80003a5b0281c0e4036
  | 6, 5, 12 => 0x20383e02a6300d8000080e0f8b9070036000590080e028641458000086e0a407070036000029883e01c1c00d8000080e0f807204866000020f80a0242500d8000080e0702100cf16000020383e9841c00d8000383e0286d220876000020383e8181c00d8000080e07021144036000020380a024aa00d8000403e01c6d2200f6000590080e0a40a3c18000083e3841c0942c6
  | 6, 5, 13 => 0x2038290648100d800008bb0f807070036000680403e0281c03d800164020382901c1c6000020383e02a6600d8000080a07051094036000020383e1f81c00d800008e93a01c094036000590080e0280911d8000083e0281300c8660000e040290281c00d8000080e0fa65070036000020380a0726400d8000080e028c100c4760080e08c0a07003015c00008070700303c476
  | 6, 5, 14 => 0x20f80a018c700d8000088d0286d220036000020383e2041b2198000080e0f8072d00360000e0f81c1003900d8001640208c3e01c1c6000020383e9a41c00d8001840e0f80a33c086000590080e9a00a0718000383e35c1c0e4036000020281c094033c580038c590083e01c1c600002038ca0286400d8000083e1b488228036000020382919c2100d8000080e0a40a99c036
  | 6, 5, 15 => 0x29b83e0281c00d8000383e0481c0e40360010b0080e0702100d800039690281c0e4036000029b40e0281c00d8000083e0285e0940360000e0f80a0481c0218000095f0281c9b0036000029ac3e01c1c00d8000080e0f97527403600002038292a82100d8000080b0f855070036000020383e7d26a00d8000000210407070035000020383e2bc1c00d800008460a40a070036
  | 6, 6, 0 => 0xbf0383e0d01c00d8000080e0a4190700360000e0281c060a300d80042c590080e0286460000e0f80a07270021800164020380a070056000020380a9bc0900d8000f82d1b4880942c6000021b83e01c9d00d8000080e070215d8036000020a40a19c2500d8000383e2406d220086000020383e1909600d8000080e3200a070036000020383e77c1c0b18000380a0b4a6070036
  | 6, 6, 1 => 0x20383e0727400d8008640e0f834070036000020383e19c039cd8000080e02928114036000020a40a2a82500d8000080e0281c8580360000e8343e0281c0218000080e37c0a02403600002038290286900d8000080e1340a190036000021040e0286400d8000080e028c11440360019308c3e01c1c00d8000080e0fa720700360000201c1c1440303d8000080e0fa71070036
  | 6, 6, 2 => 0x20381c2580311d8000083e01c1c9dc036000020383e01c1c0898000086b0380a070036000029d83e0702100d800264230f80a1900360000e0f8da0703900d8000383e028640e403600002038297841c00d8000383e2681c0e4036000020383e3081c00d8000083e524070700f6000020f8071902500d8000080e0281c9d4036000020f81c04c2a00d80042c020281c094036
  | 6, 6, 3 => 0x29f03e01c1c00d80000a7b0f8070700360000b0f8121b4880218000080e02809084036000020380a2986400d8000080e02809058036000021b80e0280900d800164020383e0702160000e0f86d220950cd8000080e0281c00e7a6000020380a2040900d8000080e0281c9e4036000610080e0280900d8000080e01c645a8036000020383e0727800d800164020f80a070136
  | 6, 6, 4 => 0x21b83e01cc700d8000083e1581c0940360000e0281c1143900d800264230281c00c476000020f80a0727f00d8000380a0703900c476000020392f01c1c11d800008230a4070700360000201c1c0940311d800038a00281c0e40360000e1080a0703900d8000080e9f80a0240360000225c3e0286d2218000080e0a40a1c0036000020382902a7d00d8000080e028a3190036
  | 6, 6, 5 => 0x20380a0728100d80002c3e0281c00c08600002038290298000d8000083ea00070700360000b0f89a1b4880218000080e02809070036000020a40a2041300d8020383e0281c020057000020f80a0541c00d8000080e0292b070036001bf0080e0281c00d800164020f80a070256000020383e99c6700d8000383e02881060866000024d83e01c1c00d8000080e11007070036
  | 6, 6, 6 => 0x20383e01e8400d800008bb0f81c10003600002038292042100d8000083e01c1c1a403600002038290741c00d8001840e0f81c084086000020381c2585100d8000080e0fa8307003600002270071b48800d8000383e3841c0e42c6000590080e0281c5a98000083e16c1c094036000020383e10c2100d800008460f81c19c036000020383e02a8200d8000083e2e007070036
  | 6, 6, 7 => 0x80b0f80a070086038291800a07003021c003d8020381c08403600002038290281c0cd8000383e0282d2d00360080e01c1c00c0811dc000080e0fa850700360000e0f80a0243900d8000080e0286400e3e6
  | 7, 0, 0 => 0x203a8b0f80aa280370000e028a61b4880e4037000020380a3d088144037000020383ea246d220037000024bc3e0281c094037000020383e01e88070037000590080e0f80a0700870000e0f80a39c8841003700002a1c3e0286d220037000020383e15888070037000020383e384884102c7000020380aa181c1440370006102c3e0286d220087000000080e0f8e407003600002038290f807070037000000080e0f807070036
  | 7, 0, 1 => 0x21a00e0a40a070037000020383ea3c880840370000203a8e0f80a0700370000e0f80a070aa00c087000590080e0f80a2201c7000020383e028641a4037000020392f1b4880844770000212c3e01c6d220037000020383e5d40a070037000020383ea340a070037000020f80a1b488094227000020380a1b68c144037000021b4880842500c477000000380a070510e40360000203a010f80a190037000020380a2219ca28037
  | 7, 0, 2 => 0x2a540e0f81c084037000020383e02a8622294700002038441b488084037000020383e1b4887e4037002930080e0281c00c477000020383ea480a070037000020383e0b46d2202c70000e0f80a4c489070037000590080e0f9430281c700002039c101c6d220037000590383e0282d1b4887000020380a1b48800c057000590080e0f86d35c887000020383e1b488a44037000020383e0281ca40037000020380a2219c410037
  | 7, 0, 3 => 0x2990080e0f80a070037000020383e0286d222987000020380a0700311d557000020383e0702100c0f70000203a970f80a070037000bf0383e0d06d070037000020383e1b59d22003700002038290646d070037000020383e1b4887e8037000020383e16c880700370000e0286d39c88144037000020383e1486d3f403700002a580e0f80a070037000000080e0a41c08403600002038e11b4881442c7000590080e0f86d220407
  | 7, 0, 4 => 0x2039fb0286d220037000020f8071b488258037000790080e0f80a1b4887000590080e0f9660281c7000020383e028341900370000e0f80a1b69d0e40370029c0080e0f80a070037000590080e0f9351b48870029b0080e0f80a07003700002038e93a088410037000020383e4d46d398037000020383e01c1c00c2c7000020383e0286d220337000020380a2228a144037000021b83e02807070037000020383e02888a68037
  | 7, 0, 5 => 0x80e5280a070036000590080e0f8121b4887000000080e0f81c06c036000020383e0281c00c05700002038071b4fd00c477000020383e0486da8003700002a7c0e0f80a070037000020f8b81b48808403700000008d10f80707003600002038293840a0700370000203a8b0f807070037000020383e0281c51c037000020380a22104144037000020f80a1b69e09403700002038541b488258037001fc0383e0286d220037
  | 7, 0, 6 => 0x590080e0f80aa91047000021a03e0286d5500f70000203aa30f80a0700370000e0403e01c6d220037000020f80aa3c88094037000020389a3146d2200370004c0080e0281c144037000020383e0286da88037000020383e1586d3f4037000024bc0a1b488094477000020380a2210400cf1700226164020383e0281c7000022ed090286d070037000020f80a2205c070037000bf0383e0d138220037000020f80aa8488094037
  | 7, 0, 7 => 0x20f80a1b488584037000020f88841021094037000590080e0f80a01c1c7000021100a1b4880940370000e0f80a1b6a70e4037000020f80a1b48804c0370000008c3e0286d2202260000203a010281c00c477000020383e02888a980370000e0f80a1b4640e4037000020f80a1b4887fc037000001300e5300a070036000020383e7f86d2200370000e0f80a3e81c0e4037000021040a01c6d220037000020383ea9407070037
  | 7, 0, 8 => 0x20f80a0702500c0f7000020383e02aab220037000020383e028649f403700002038294240a070037000026040e0f80a070037000021040e08c0a07003700000008290281c0940360009908c3e0286daa403700002038e90a40a070037000590080e0f80a1b4fd7000020f80a1b6aa0940370000e0f80a1b6a90e40370000203aa80f80a070037000021b80e0f80a19c03700002a543e0281c094037000020f80a2e06d468037
  | 7, 0, 9 => 0x20383eab86d220037000590080e8080a1b4887000021183e01c6d220037000023440e0f80a190037000020383e16c6d3f4037000021b80e0f8a8070037000000080e0f80a1a8036000000080b0f80a070036000020386d4902100c477000020383e1b488084037000020382902888204037000610383e0288807008700002ab40e0f80a070037000020383eab00a070037000020380a070c700c47700002038072201c144037
  | 7, 0, 10 => 0x2b00080e0f80a0700370000e0f888070210e4037000020fa061b488094037000590080e0f80a070037000590080e0f8da1b4887000720083e01c6d220037000020383e0281c6f8037000590080e0f89a1b48870000e08c3e0281c0e4037000021b48808451094037000f60080e02888070037000020383e0281cabc037000020380a0d01c00c4770005a0080e0f8e11b4887000590080e0f86d070217000020f8071b4880200f7
  | 7, 0, 11 => 0x263c0e0f80a0700370000e0286d0703900c4770010a0383e0281c0e403700002038291800a070037000020383e0281c00eb27000020380a0705100cf17000bf0383e0d06d22033700002038521b48800c477000020383eac46d220037002930080e0281c144037000020f80a1b45c3f4037000021600e0f80a070037000000080e5580a07003600068038100f80a0700370000e0f80a1b48900d997000020383e01cfd410037
  | 7, 0, 12 => 0x10b0080e02888410037000020fa925ec8809403700059008bb0383e0281c7000020383ead46d220037000020286d4902500c477000020f80a1b488094037000020383e02819070037000020383e02925070037000020f80a1b511ad0037000020f8561b41c094037000020383e5ac6d220037000020383eacc0a070037000020383e0286d222087000020380a0705100d557000020383e3846d220337000610383e0486d220087
  | 7, 0, 13 => 0x20380a1b409070037000020383e0281cae0037000023440e0281c00c4770000e0403e0286d550037000020f87e1b488094037000020380a1b488adc03700002038561b48800c477000610383e0286d3f4087000020f86d2205c728037000590083e0286d0702570080e0f80a070030200f800002038071b4fd144037000020383e02ab63f4037000000080e0291900c47600002038290281c00c087000bf0080e0f80a070337
  | 7, 0, 14 => 0x20383eaec6d220037001ee164020383e0281c7000020380a3f088070037000f60080e0286d3f4037002ba0080e0f80a070037000590080e0286d220477000020380a1b4e600c477000020380aae48800c477000021a03e028880700f7000020380a1b6a000c4770000203a010281c144037000590080e2800a1b488700002160071b48800c477000020382950c0a07003700002038a00286da800370003e02888070250e4037
  | 7, 0, 15 => 0x20383e01db10700370000e0f80a1b488224037000020380a070c7144037001220383e0281c0e4037001930383e0d06d220037000020383e02ac0070037000590080e0f80aa181c70000e0f86d3f4210e4037000020f80aafc88af8037000590080e0f80a3a01c7000020386d3f0d7220037000020383e1b6bd0840370000e0f80a070f00e4037000020383e1b488828037000020380a494f700c477000020383eaf0fd084037
  | 7, 1, 0 => 0x80e0f8d7070036000001640e0f80a0703960000203ac40f80a070037000020383e01ec30700370000e0f80a071040e4037000028343e0286d2200f7000020383e0281cb08037002c10383e0286d220037000020385b1b48800c4770000e0f80a1b4881e0037000590080e0f80a3d0887000020383e0281c00d507000610383e0281c00c087000020383e148884100370000208c3e1b488100037000610383e2686d220087
  | 7, 1, 1 => 0x80e0f81c100036000590080e0f80a070477000020383e4d53a220037000020380a0d01c144037000024883e1b66f084037000020383e8446d220037001930080e0f80a070037000005900e0f80a2a8036000022ed091b488084037000020383e1b488840037000000383e0282d070036000020383eb140a070037000020383e0281c5a8037000990080e0f807070037000590080e0f80a1b68c7000bf0080e0f81c084037
  | 7, 1, 2 => 0x590383e0286d39c887000020383e0286db20037000020383e52407070037000020383e070640840370000e0f80a1b6b40e4037000020f80a0702500def7000020286d2205c00c477000020383e0286d222137000020f8071b48800c0f7002c70383e0286d220037000020383e3906d070037000020383e1b5242e4037000020383e01c6d0700370080e0286d2200803c478000000383e0281c060036000020383eb0088b18037
  | 7, 1, 3 => 0xbf0f8341b488094037000020383e01c6d2206f7000590080e0f80a2228a7000590080e0f80ab2c1c70000e0f80a070396d0037000020f80a1b6bd094037000610080e0f80a070087000020383e8900a190037001640080e0f807070037000020383eb286d220037000020383e07021094037000020f80aaf0fd094037000000080e0f93507003600002038521b48814403700002b240e0f80a070037000020382902807070037
  | 7, 1, 4 => 0x21b83e01c88070037000020380a1b6ce00c4770000208c3e02807070037000590080e0286d2219c70000e0f80a1b6a40e4037000020383e0281c00ecd70000203a01b2c88084037000020383e0281c878037000021a03e0286d3f40f7000000080e0f812070036000020383e01d382200370009e1840e0f80a1b4887000000080e5a40a070036000020383e02acc0700370003e0286d3f4250e40370000e0286d070510e4037
  | 7, 1, 5 => 0x20380a070fd00c477000020383e2386d22003700002b483e0286d220037000020383e070210e4037000020383eb440a070037000610380a1b48802047700059130020383e0281c700002038291b41c084037000bf0083e0281c094037000020383e01c6db4003700061038a00286d2200870000e0f80a4c41c0e4037000020383e02acf070037000020286d2202585803700002038ca1b57b220037002150080e0f80a1b4887
  | 7, 1, 6 => 0x20380aae488144037000020383e5246d2202c7000020f80a070640940370000e4bc3e0281c0e4037000020383e4e81c084037000590080e3a4e81b4887000020383ea96d42200370021a0383e0286d220037002190383e0286d2200870000e0403e02888070037000020f86d22040258037000020383e65888410037000023440e0281c144037002930380a1b6c300c4770000203ad30f80a07003700002038561b488144037
  | 7, 1, 7 => 0x20383e02abf07003700002a2c3e0286d1700370009908c3e0286d220227000028743e01c6d2200370000e0f80a1b4880e42270000e1b4880843900c477000590080e0f8072201c7000020383e5d407070037000026c00e0f80a070037000020383e1b41c06c037000590080e0286d220517000021a03e0281c00c0f7000020f8071b48800e1c7000023443e01c6d070037000020380a1b4e6144037000610383e028f4220087
  | 7, 1, 8 => 0x22ec0e0a40a070037000020f8561b488878037000026dc0e0f80a0700370010a0383e4e8880840370004c0394c0286d0700370000203a240281c00c477000020380a2206400c477000020383ea48070700370000e0f80a0d06d220337000028040ab2c88094037000020383e49488084037000020383e5ec1c0840370000275c3e01c6d220037000020f80a2205c410037000590080e0286d220f17000020286d2205c670037
  | 7, 1, 9 => 0x20383e01c6d220337000020f80a070250e4037000020383e1b6d7084037000021183e028880700370000e0f80a1b488888037000020a40a1b41c094037000020383e0299a070037000020383eb586d220037000020383e02ad5070037000590083e1b488084257000000080e0f8da07003600002038290f80a190037000020385b1b488144037000000080e0f80a190036000000080e0f89a070036000020fa1f01c6d220037
  | 7, 1, 10 => 0x2260080e0fa251b4887000020383e1b6d9084037000020380a22128070037000020383e01c6d4c59970000202c3e0286d070037000020286d2205c144037000020f80a4e81c094037000020383e071e5084037000020383e1f9732200370000e0f9b50281c0e403700059a4c020383e0281c7000020f80a1b55400c0f7000020383e1b520b6003700002039fb01c6d220037000590080e0f80a070517000020383e50888084037
  | 7, 1, 11 => 0x20f80a49488094037000020f80a5ec1c094037000020f80a1b511220037000021a00a1b48803c4770000e0403e0286d3f4037000020382902a860700370000e0f80aa3c880e40370024b0083e0281c0940370000e4bc0a1b4880e44770000203829028e80700370000a1b4880943900c477000590080e0f80a071557000bf0080e0f80a304037000590080e0f80ab6c1c7000590080e0f80a071a07000020383e0286db68037
  | 7, 1, 12 => 0x20f8071b48800def7000020383e02881070037000020380ab748800c4770000e0f86d222dc0e403700000038290281c0e4036000020380aa18fc070037000020383e064880700370009908c440286d220037000020383e0286400c2c7000020383e0281c00dc37000610080e0f80a070037000590080e0f8071b4fd70000e1100a1b4880e4037000020383e1b48889c0370010a0f80a4e888094037000020380a1b6ce144037
  | 7, 1, 13 => 0x20383e0281c084037000590080e8043e0281c7002930380a1b6c3144037000020383e02adf220037000020f80a5088809403700002038290281c00c477000021b80e0f80a070037000020380a070fd144037000000080e0281c00c476000020383e0281c8b00370000e0f80a0703900c0f70000203ade0f80a070037000610380a1b488144087000000080e2800a070036000000080e1080a070036000020383e3280a070037
  | 7, 1, 14 => 0x20380a1b51900c477000020f80a1b6d9094037000020383e5301c0840370010b164020380a1b4887000021183e0286d3f40370003e028b81b4880e4037000020383e1b4888a4037000590080e02925220477002e00080e0f80a1b6db7000020383e6b888084037000020383e1b488258037000020383e0d01c00c2c7000020383e4846d22003700002038290281c114037000000080e0281c114036000028a03e0286d220037
  | 7, 1, 15 => 0x4c0080e0a40a070037000590080e0f80a0d01c7000020383e01d20070037000020383e0281c310037000020383e0286daa42270000203a240281c144037000020380a22064144037000020383e01c6db88037000020383e0286db84037000020383e01c6d4680370000e0286d39cfc220037000021040e0286d220037000590080e0f8070700370000e1b488084510e4037000590080e0f80a070c77000020383e9f80a070037
  | 7, 2, 0 => 0x2039e30f80a070037000020f8e41b488094037000020f8071b488094037000020383e0286d222e470000e08c3e0281c00c0870010b164020383e0281c700002028b82986d220037000020380a0700311c2c7000000383e028e707003600002038100f80a070037000020383e02888b8c037000bf038ca0d06d220037000020380a3f088410037000020383e01c1c19c037000000080e0f8e10702c6000020384d1f86d220037
  | 7, 2, 1 => 0x21183e0d06d220037000590383e0286d070397000020f94c0281c094037000020383e1340a070037000000080e0f80a024036000021040e0f80a070037000021a00e0f81c084037000590080e0f8521b4887000020380a2200900c4770009908c3e0286d220037000020f80a6b8880940370000e0fa925ec880e40370000203ae50f80a0700370000e0286d4903900c477000020380a1b4888b04770000e0f80a1b4880e4037
  | 7, 2, 2 => 0x20383eb986d220037000020f86d2204000c0f70000e0f80a1b41c060037000021a00a1b4881440f7000020383e1b41c100037000bb0f8071b4880e40370000a1b488144250e40370000e0f87e1b4880e40370000e0400a1b48800c477000020383e01c1c2a80370000e0f80a0b46d070037000020382901c88070037001d70383e0281c0e4037000020383e1b4d7070037000000080e0299c070036000bf0080e3280a070037
  | 7, 2, 3 => 0x20383e0281cba8037000020380ab7488144037000000080e3a4e80700360000203ae90f80a070037000020383e4d46d070037000590080e0f8561b4887000020383e0702100c867000020f80a1b66fabc037002370080e0281c00c477000020383eba01c0840370000208c3e01c88070037000590080e01c6d2204770004c0394c1b488084037000020383e0285c070037000020383e0281cb9c037000020383e0281c6e0037
  | 7, 2, 4 => 0x21180a1b48800c477000590080e0f80a1b4e67000590080e0f80aae4887002930080e0a40a070037000020383ebb00a07003700002bac0e0f80a070037000020383e0486d070037000020383e1b55408403700002038290281c144037000000080e0281c14403600002038440286daa4037000020383e3841c084037000020383e028cb0700370000e0f8071b48822403700059008d10383e0281c70000e0f80a1b488290037
  | 7, 2, 5 => 0x20383ebb40a070037000020383e028a6070037000590080e0f85b1b4887000020380a3f50400c477000020f80a01c1c00c0f7000000083e0702109403600002038e90f81c084037000020f8563b888094037000590080e6480a1b4887000020383e02806070037001930080e0f807070037000028d03e01c6d220037000000080e0281c00cf16000021a03e0281c0940370000202c3e1b488084037000020383e0281c254037
  | 7, 2, 6 => 0x20383e02af13f4037000020383e0281c00ef070000e0f80a1b6bd0e4037000020383e0286dbbc037000020f80a0702500c8670000e0f80aaf0fd0e4037000020383e0702100d997000020383e01c6d490037000020383e0281c28c037000020383e02924464037000021183e0286da30037000020383e0281c9b00370000e0f80a1b6ee2200870004c5300a1b488094037000020383e4241c084037000020380a2201c00c057
  | 7, 2, 7 => 0x20383e02888070337000590083e0286d2205c7000020383e3a01c19c0370000203a010a40a0700370000208c3e01c6d3f4037000020f80a1b554094037000020383ebd00a070037000020380a0705100c2c7000990080e0f80a190037000020f8e10281c0940370000e0f80a1b488bcc0370000e0f80a070395fc037000020383e3a120070037000020383e02af2220037000027b40e0f80a070037000020380a07051510037
  | 7, 2, 8 => 0x20383e1b4888f0037000020383ebe46d220037001220f80a1b66f0e4037000bb4240a1b4880e4037000020383e0288e070037000020383e1b488be0037000000383e0b46d2202c6000bf0383e0281c0e4037000020383e3686d070037000020383e2686d070037000020383ebdc1c084037000020383e1b5ca070037000000080e0a40a19c03600002bd83e01c6d220037000020383e0281c00ef57000027980e0f80a070037
  | 7, 2, 9 => 0x2038540286d220037000020383e01e6f070037000020f80a2201c04c0370000203a3f0286d220037000020383e0281c00de47000000080e0a40a2a8036000590080e01c6d2205170000e0f80a070640e4037000020f9090281c094037000020383e1546d220037000020383ebe80a070037000023a43e0281c094037001640080e0f80a190037000590080e0f80a1b6ce7000025140e0f80a0700370000e0400a1b488144037
  | 7, 2, 10 => 0x80e0f807190036000f6164020380a1b488700002038230f80a0700370000e8040ab2c880e40370000042c020380a070036000021a00e0f80a0700f7000020383e0281c748037000020383e0702100c08700002bec3e0286d2200370000e0f80a1b48890003700059a4c0e0f80a1b6c37000e30080e0f80a070037000590080e0f80a070fd70000e0f80a070250e4037000020f80a0702500d997000020382902834070037
  | 7, 2, 11 => 0xe0a40a1b41c0e4037000020383e1b488560037000590383e1b488084397000020383e02afd4100370000203a01a2c0a070037000990080e0281c00c4770000290c3e0286d220037000020f80abdc1c094037000020383e1b488908037000020383e01d73220037000021180a1b488144037000020398b0f81c084037000020380ab0c1c00c477000020383e2201c0840370000e0f80a0703978803700002bf00e0f80a070037
  | 7, 2, 12 => 0x20380a1b41c114037000020380a3f504144037000024c03e1b4880840370005a0080e0f80a07003700002038ca01c6d220037000590080e0fa240281c7000590080e0f80a220647000020380a1b41c00c4770010a0080e0f80a070037000020383ebfc0a070037000020383e0286d3f433700002038a00286d070037000020383e1b6d7258037002fe0080e0f80a070037000020383e50c1c0840370000e0f82d1b488084037
  | 7, 2, 13 => 0x20380a4e08800c47700002a543e39103220037000023440e0a40a07003700002a543e01d03220037000020f8071b511220037000020383e01c88c00037000020383e0702160c0370000e0f80a0b46d468037000020380a1b4880cc7f70000212c0e0f80a070037000020f80a071f0094037001640080e0281c00c477001d70f80a1b48891c0370000e0f8341b48800c3370000e0f80a4e81c0e4037000027e00e0f80a070037
  | 7, 2, 14 => 0x590f80a1b488094397000029243e0286d220037000020383e01c81070037000020f80a1b7012200f7000020f80a2201c094037000020383e029df070037000590080e0a40a1b4887000020383e0281c00c337000020383e2686d220337000610080e0f8070700370000e0f80a494880e40370000e0f80a5ec1c0e40370000208c071b48800c4770003e1586d220250e4037000020383e2a06d220037000020f80a0702500c087
  | 7, 2, 15 => 0xe0f80a1b4e7070037000020383e01c1c084037002e00080e0f80a0700370000203b040f80a070037000020383e0286dc0d997000020383e3846d0702c7000590080ea2c0a1b6f77000020f9430281c094037000020383e0286d223027000021b80e0f807070037000000080e01c1c00c4760003e0282d1b488094037000020383e1b53172999700002038e20f80a070037000029283e0286d220037000020f86d35c88094037
  | 7, 3, 0 => 0x590080e0f80ab748870000e0f80a1b6d90e4037000020383ea957b220037000020383ec1c0a0700370010b16402038071b4887000024880e0f80a070037000020380a1b4881240370024b0f80a1b48849c03708c3e0286d220030200f8000000080e0f856070036000020383e0281c258037000020383ec186d220037000020383e1b4fd084037000020383e0d06d220337000020f86d22040094037000020383e02b05070037
  | 7, 3, 1 => 0xbf0083e2e06d220037000020383e0281c00c8470000e0f80a071510e4037000020385617c6d220037000020384d01c6d220037000027f40e0f80a0700370000208c3e16c6d220037000020fb080286d220037000021040e01c6d220037000590080e0a43e0281c700000164020383e0281c6000020383e01e3a220037000020f9351b488094037000020383e0286d024037000590080e02888070477000020383e02a25070037
  | 7, 3, 2 => 0xe0f8071b4880e4037000020383ec2c0a070037000020f80a01c1c094037000020383e0281c6d0037000020fb0a1b488094037000020383e01ebc22003700002038e93a06d070037000020380a1b4880cc4770000293c3e0286d220037000000080e0f85b070036000990080e0281c144037000020380ab0c1c1440370004c12c0e0286d2200370000e0f80ac241c0e403700002038440286d220227000020f8121b488094037
  | 7, 3, 3 => 0xe0f94c0281c0e4037000020383e0281c0200f7000020f8072201c00c0f7000020380a1b53111d9970019308c3e0286d22003700002038460f80a070037000590080e0f80a1900370000e0f80a6b8880e4037000020383e02b0c070037000023d40e0f80a0700370000203a520286d2200370009908c3e01c6d2200370000e0f8e41b4880e4037000020f80a1b4fd094037000020380a1b41c144037000020383e2041c06c037
  | 7, 3, 4 => 0x20383ec340a070037000020f80a1b488954037000590080e0286d3f447700002038570f80a070037000021a00e1340a070037000020f86d07021094037000020383e7d01c0840370000208c071b488144037000020383e0286da30337000022ec0e0f81c084037000590080e0f80a0702c7000720080e0f80a070037001640080e0281c144037000020383e02931070037000000083e0285c070036000020380a1b41c00cf17
  | 7, 3, 5 => 0x20383e0286d220227000001840e0f80a070086000020386d2202100c47700059009cd0380a1b4887000000080e01c1c14403600002038a01b488084037000020380a299ae22003700059038100f80a1b48870000e0f80a07039c38037000020392f0f80a070037000000080e0f80a10c03600002038072986d220037000020f8da1b488094037000610080b0f80a070037000020f80a5246d2200f7000020f89a1b488094037
  | 7, 3, 6 => 0x20384d0286d550037000022ec3e0281c094037000020380a07051a40037000020383e3d088084037000590080e0281c00c477000003d8020380a070036000590080e02888070517001b30383e0286d220087000d10f8071b4880e4037000020383ea181c084037000680383e0281c0e40370030f0080e0f80a070037000020383e3a01c084037000000080e0a40a20403600002038298900a070037000020f86d4450e220037
  | 7, 3, 7 => 0x20380a0706700c477000020383ec486d2200370000e0f80a0703900c867000020383e6d40a070037000020380a4801c00c477000020383e07021c44037000020383e0702100c47700059008460f80a1b48870000e0f86d22089728037000021600e0281c00c477000020383e1b68c084037000020f8071b4fd00c0f7000000383e070210e4036000020380a1b531671997000020380a1b51a00c477000020f80a1b488c40037
  | 7, 3, 8 => 0x20383e01cfa070037000020f80a1286d2200370010b0080e0286d0700370000e0f80a1b5540e4037000020286d2202500c477000590080e0f80a3f50470000e0f86d39c880840370000e0f8e10281c0e4037000020380a4941c00c477000020380a1b488144337000020383e028645a8037000022800a1b4880940370000203a0c0f80a070037000020383e1b488c54037000020380a07051c50037003130080e0f80a070037
  | 7, 3, 9 => 0x80e0a40a070036000020383e02889070037000020380a070aa00c477000020386d2219c084037000020383e2386d3f4037000020383e35c8800d557000020383e01c6daa4037000020383e02b16070037000020f80aa181c094037000020f80a070c700c0f7000020380a1b53114599700002038ca028880700370000b0f80a1b4880e4037000020f80a3a01c094037000020383e01c6d190037000020383e2228a084037
  | 7, 3, 10 => 0x590080e0286d3f4517000020383e0281c00f19700000008680f80a0700f60000e0f9090281c0e4037000020383e02b18220037000022ac0e0f80a0700370004c0080e0f81c0840370000203b170f80a070037000020f80a1b68c094037000020f80a44488070037000000f80a070250e40360000e3a43e0281c0e4037000020383e0281c00c0f7000020383e9786d220037000020383e3846d4682c7000020f80a3d088094037
  | 7, 3, 11 => 0x20383e1100a0700370000203a010f8d7220037000020386d220211440370031c0080e0f80a0700370003e0286d39c880940370000203b1b0f80a07003700002038230f807070037000020383e028ea070037000020383e1486d070037000020f8e11b4880942c70000e0286d2208900c477000020f80a2e06d2200370000e0f80a0703900d997000020f80a0702500c477000020383e0281c00f1a700002038e1028a6070037
  | 7, 3, 12 => 0x2038290281c00c2c7000020383e1b4882e403700002038071b41c00c4770010a0080e0f807070037000020383e0281c880037000020286d2219c094037000029883e01c6d2200370010b164020380a2201c700244164020383e0281c70000e0f80a2041c060037000020386d2202100cf17000020383e9846d2200370000e0f80abdc1c0e4037000020383e2201c258037000020f80a2228a094037000020383e1b71d084037
  | 7, 3, 13 => 0x59264020383e0281c7000020380a49524220037000020383e1b488c78037000610080e0f812070037000590080e0f80ab0c1c70004c0083e0281c094037000020384d02888070037000000080e02888024036000021040e0288807003700002038ca0286d3f4037000020383e07021628037000020380a1b51a1440370000201c6d2200303c477000020383e0281c00c917000590080e0281c144037000020386d490b900c477
  | 7, 3, 14 => 0x20286d220510940370000e0f80a22089a28037000020383e1f86d2200370000275c0e0f80a0700370000e0f80a0703900c087000020383e028a8070037000023a4e81b488094037000020380a07067144037002930080e0f81c084037000020383e9946d220037000028740e0f80a0700370000e0f80a1b705b0c037000020380a4801c144037000020383e070211440370000ec7c3e0286d220037000020383e0281c00e1c7
  | 7, 3, 15 => 0x20286d2202500cf17000020388e1b48800c477000e3164020f8071b48870000e0f80a2208941003700059590020383e0281c70000e0f80a4e81c00c0870009908c3e028880700370000ea2c3e0286d2240370000e0f80a2201c0e4037003200080e0f80a070037000022ec3e01c6d220037000020f8072201c094037000680403e0286d2200f7000990080e0f85b070037000020383e87c0a070037000000086e0f807070036
  | 7, 4, 0 => 0x20383e1b52000eb27000020383e1b488c8c03700000038100f80a070036000024880e0f807070037000020383e1b4fd2580370000e0f86d220400e40370000203b220f80a07003700059008230f8071b488700002039080f80a070037000020380a070aa144037000020383e9a46d2200370000203b210f80a070037000bf0080e0f97b070037000020383e01c1c3c00370000e0f9430281c0e40370000e0f86d35c880e4037
  | 7, 4, 1 => 0x21040e0286d3f40370000e0f80a0486d2200870000257c0a1b4889b0037002930083e0281c0940370000e0f9351b4880e40370000203a010f81c08403700000164020383e01c1c6000610080e0f80a190037000020f80a07051094037000020383e01c1c410037000020380a9bc1c00c4770000202c3e1546d2200370010b164020380a1b4fd7000020380a1b488244477000000084101c6d220036000020383e2bc6d220037
  | 7, 4, 2 => 0x20383e070c7084037000020383e77c6d2202c70000e0282d2986d220037000990080e0f80a10c037000020383e02924410037000029b83e0286d220037000020380a2201c28c037000021b80e0f80a190037000000080e0286400c4760000e0f8121b4880e4037000020383e0281c04c0370010b0080e1b488084037000020384d0286d3f4037000020383e02881190037000020380a29888070037000020383e02ac8410037
  | 7, 4, 3 => 0xbf0383e0d06d22003700002038290646d2200370000e0f80a01c1c0e4037000020f8071b4fd0940370010b164020380a0700370000e0f80a1b4889c0087000020391d0f80a07003700000008460f80a070036000020386d220215d8037000020383e0281c00def7000020383e01c6dad0037000020383e0286dc98037000020383e1b725220037000020380a5cc8800c477000020383e02864084037000020383ec906d220037
  | 7, 4, 4 => 0x203b280f80a070037000028043e0281c094037000020383e2686d56c037000020383ec9c0a070037000020383e01d31070037000020383e0281c00ca27000000080e029280700360000e8343e0286d220087000020383e238884100370019308c3e01c6d2200370009908c3e0286d3f4037000020383e0d01c084037000020383e9c86d2200370000e0f80a1b4fd0e40370000201c6d2205100c0f7000020383e9c46d220037
  | 7, 4, 5 => 0x20383e3086d220037000020f80a070c7094037000020f94901c6d2200f7003290080e0f80a070037000020f80aa191107003700002038ca0286da30037000610080e0281c00c4770010b0080a1b488094037000610080e2800a070037000020383e1b4889d0037000bf0080e0f9ae220037002190383e0d06d2200370080e08c3e0281c19c038000bf0080e0f80a07003700002a540a40c8800c477000020380a2230000c477
  | 7, 4, 6 => 0x20f8071b4889dc037000020380a0702100c477000020383e01c6d220227000020383e3840a2d0037000020f80acad03220037000020380a2232a00c477002190080e0f80a070037000021b80e0281c00c477000020388e1b488144037000020380a2986d3f40370000e0f8da1b4880e4037000020392f0f807070037000020380a2041c00c47700002038290f8190700370000e0f89a1b4880e4037000000080e0f819070036
  | 7, 4, 7 => 0x20383e0281c788037000020380a9bc1c144037000020383e1b51a00c2c7000020383e028646e0037000990080e0a40a07003700002038290f80a31c0370000203a7e0281c00c477000000080e0a40a3c0036000023440e0f81c08403700002cb00e0f80a070037000020383e1b4889e0037000020f80a0d01c094037000000080e0f80a33c0360025c0080e0f80a070037000020386d2209600c477000020383e0281c094037
  | 7, 4, 8 => 0x29f03e01c6d220037000000080e02864144036000020383e0298c070037000020383e0706700c2c700099008230f80a070037000020f80a1b5311719970000e0f80a2232f0e4037000020383e0281c0e4037000590080e0f80a1b72e7000020383e4801c00c2c7000bb0383e0281c0e40370032d0383e0286d220037000590080e0f86d220217000020383e1b4e60840370003e0286d39d112200370000203a010286d490037
  | 7, 4, 9 => 0x9908c0a1b48800c477000020f80a1b4889fc037000020383e01e8f2200370000e0286d2203900c477000020392f01c6d220477000020f80a1c01c094037000590080e0f80a1b51a70000201c6d2202500c4770000e2800a1b4880e4037000020380aaf08800c477000028cc0e0f80a070037000020380a1b4fc070037001640080e0a40a070037000020383ecc40a070037000020380a5cc88144037000020383e02888cc0037
  | 7, 4, 10 => 0x20f86d2205c084037000000080e0a407070036000024d83e01c6d22003700002a540e0f8e4070037000bf0080e0f8e1070037000590080e0f80a070677000020383e50c0a19c037000020384401c6d220037000023443e0281c094037000028d00e0f80a0700370000203a600a40a0700370000e0f80a3a01c0e4037000590080e0f80a4801c7000000080e0280900c476000020f8561b4880940370024b0080e0f80a070037
  | 7, 4, 11 => 0x610080e0281c144037000020383e02b32070037000020383e2a088070037000020383eb317b2200370000e0f80a1b68c0e4037000020383e0286db5c037000020f80a0546d2200370000e0f80aa18e7221557001bf0080e0286d220037000020383e01c1c00c0f7000590083e0286d220257000020f80a1b4e609403700002a540a40c88144037000020380a223001440370000e0f80a3d0880e40370000203a241b52000c477
  | 7, 4, 12 => 0x20383ea0c6d2200370000e0f8e11b4880e42c7000021b80e0281c144037000020f85b1b488094037000590080e0f80a070aa7000020383e0281c794037000020383e0286400ef57000020380a2041c144037000020f8b801c6d220037000590080e0a40a2201c70000b0f80a1b48800c0870000e0f80a0703900c477000020fa8001c6d22003700000008230f807070036000020380a1b488024037000021183e1b488480037
  | 7, 4, 13 => 0x202c3e0286d220087000020383e02809070037000f60080e1b4880840370000e0286d2219c0e4037000020380a07051cd40370080e01c6d22003020478000020383e02b09070037000020f80acd01c094037000020383eccc0a070037000020383e0281c544037000020383e070fd084037000022ec3e1b488100037000020383e02a86398037000610383e1b488084087000020386d22096144037000020380a07021144037
  | 7, 4, 14 => 0x20383e8901c084037000020383e22064084037000020380a1b6ef00c477000020383e3906d220037000100f80a1b48800c0f7000e3008e20f80a1b488700002038230f80a19003700002038e12986d2202c7000000383e0d06d22033600002038071b52400c477000020383e01c6d220037000020383e02b370700370004c0383e0281c0e403700002038290281c00c057000000080e0281c00c0560000203b360f80a070037
  | 7, 4, 15 => 0x20383e02888ce0037000022ec3e028070700370009908c0a1b488144037000020383e0288100c8670000203a070f80a070037000020380a3e81c00c477000610f80a1b488094087000000080e0f80a0703360000e0286d220510e4037000020383e0287e070037000020383e1b4d7ad00370000201c6d22051094037000020380aaf088144037000020383e1b4883a82c7000590083e01c6d2200f70000e3a4e81b4880e4037
  | 7, 5, 0 => 0x230f80a1b4880200f700002038291b4880840370000203a241b520144037000020403e0286d2200f7000f60080a1b488094037000f508c3e0286d220037000020383e02b390700370000e0f80a1b4882dc037000020383e0286d220f370000e0286d2203900cf17000020380a1b6a900c477000590080e0f80a1b5247000020f80a070fd0940370010a0080e0f80a1900370000e0f8072201c0e4037000020f80a40c8800cc97
  | 7, 5, 1 => 0x590080e0a40a070037000020fa240281c094037000020f80a22064094037000021a00e0f80a0700370000e0f80a070510e4037000000083e0281c04c036000020383ecf40a070037000020383e0281c58c037000bf0383e0b46d220037000020f8e1028b8070037000021a03e1b4880840f7000020383ecf088084037000020383e0281ccec037000020383e3e06d2200370003e1b488084250e4037000020383ece80a070037
  | 7, 5, 2 => 0x590080e0f80a9bc1c700002038290f81c084037000000080e0f81c084036000020383e0281c00c357000021a00e0f87e070037000020383e158ee220037000020383e028880702270000e0f9021b4880e403700002038880702100c477000023fc3e0286d220037000020383e1b48806c03700002038230281c00c477000020383e02b3e220037000020383e3f86d220037000020f80a0702549c037000023443e01c6d220037
  | 7, 5, 3 => 0x20394a0f80a070037000020383e01c1c00ca27000020f80a07025cfc037000024143e0286d220037000590080e0f80a5cc8870000e0f8121b48800c087000020383e3840a07003700000164020383e028646000020a40a1b488094037000bf0383e028340700370000e0f8071b4fd0e4037000020382902819070037000020383e01c6daf4037000020383e01ebc3f4037000020391d0f807070037000024880e0f80a190037
  | 7, 5, 4 => 0xe0f80a070c70e403700002038e90f80a070037000020392f02888070477000020380a3e81c14403700002028880702500c477000020382902a862200370010b0380a1b4880e4037000020383e0281c708037000590080e3280a1b4887000022ed0901c6d220037000bf0080e0f8070700370000202c3e0286d2200370000e8043e0281c0e403700002039083a06d220037003400080e0f80a070037000020383e41c6d220037
  | 7, 5, 5 => 0x20383e4c5ca070037000020386d3f42100c477000020384402888070037000020383e01c1c094037000020f8151b48800c087000020383e0486d2200870005900a950f80a40c887000020380a1b6a91440370000e0f8341b488440037000590080e0f80a223007000021183e0286d220337000020383e01c1c190037000020a43e0281c094037000000083e0281c094036000020383e0702100c2c700002d040e0f80a070037
  | 7, 5, 6 => 0x590080e0f80a2041c7000000080e0281c5a80360000e0403e1b488084037000020285f1b4880940370000203a0101ecb220037000020383e1b4881ec0370000e0f80a0d01c0e4037000020383e4606d2200370000245c3e01c6d220037000024880e0281c00c47700059184020383e0281c700099038230f80a070037000020383e0281cc0c037000020383e029311900370000244c3e0286d220037000020383e0286d3f4227
  | 7, 5, 7 => 0x20392f0f80a190037000020383e028cd070037000020383e01c1c0e4037000020f80a2e088070037000590080e0f86d220967000590080e0f9211b4887000020383e1b488480337000590080e0f80a070217000020383e0281c00e947000020383e0286d2211f7000590086e0383e0281c700000164020380a070476000020f80a1b4881f4037000020391d3a06d220037000020f80a46c6d220037000020383e0281c440037
  | 7, 5, 8 => 0x20286d3f42500c4770000e01c6d2203900c477000021183e1b488084037000590080e1340a1b488700059008410380a1b488700002038600f80a070037000020383ed0c0a070037000020f80a0702500c2c7000020383e95c0a070037000020380a1b6b400c477000020383e0281c00c2270000203888070211440370003e0282d2e06d22003700002039560f80a07003700002038230281c14403700002d080e0f80a070037
  | 7, 5, 9 => 0x20380a4c41c00c4770000e0f80a4e88800c917000000080e0f80a3040360010a0383e01d3a220037000d10383e0281c0e4037000000083e01c1c00c0f6000100f80a1b488094037000020f8071b48849c0370000e0f8561b4880e40370080e0a43e0281c00c088000020383e0281c00c087000020f8560281c094037000020383e0281cd10037000020383e0281c198037000020392f0286d3f4477000020383e0281c7c0037
  | 7, 5, 10 => 0xe0f80a1b746d14037000020383e50c0a0700370000e0f80a0b46d2200370000203a8b2386dbdc03700059264230f80a1b4887000024b03e01c6d220037000020383e1b4d7220037000590383e0286d2203970000e0f80a1b4e60e403700002038074ac6d220037000590083e01c6d220257000020383e0286d2212a7000020398b0f80a070037000590080e0f80aaf0887000020383e3f50408403700002038440286d3f4037
  | 7, 5, 11 => 0x9908c3e16c6d220037000020380a1b4880884770000e0f85b1b4880e4037000590080e0fa241b5207000020383e01c6db64037001840080e0f81c084037000020f80a2e06d3f4037000020f80a0702588c037000020392f0281c00c477000022ec3e01c88070037000020383e0281c5c40370000e0f80a1b488060037000020383e1b4884b8037000020288807051094037000020383e1f888070037000020383e1b488100037
  | 7, 5, 12 => 0x20f80a3f504094037000590080e028a61b4887000020383e0486d220037000000080e0f80a3dc036000020383e0286400c0f7000020380ab2c88d1c037000024880e0281c144037000000080e0a40a190036000020383e5980a070037000020383e0281c60c037000022ed360286d220037000020386d3f4211440370000e0f80a3d08800c0870000e0f80a6001c0e40370000e02c3e0286d2200870000e0286d220394d0037
  | 7, 5, 13 => 0xe0403e0286d2200f700002039690f80a070037000020f8071b4884fc037000023443e1b488100037000020383e530070700370013d0383e0286d220037000020383e02888d24037000020383e028e4070037000020383e02807070037000020380a1b4884f0037000024ec3e01c6d220037003480080e0f80a0700370003e0286d2205c0e40370000e0f80a1b4884e4037002260080e0f80a07003700000164020380a070516
  | 7, 5, 14 => 0x20383e2686d220037000021b80e0a40a070037000029880e0f80a070037000025143e1b48825803700059009ed0383e0281c7000020f8071b488510037000000080e3280a0700360000203829028810700370000203a8b0f88e070037000022ec3e01c6d3f4037008230286d2200303c478000610080e0a40a070037000020286d3f451094037000020383e1f86d3f40370000e01c6d220510e4037000990080e0f81c084037
  | 7, 5, 15 => 0x20383e5246d220a27000023443e028070700370000e0fa240281c0e4037000020392f0281c144037000020f85601c6d220037000021a00e0f807070037000020383ed280a07003700002028b81b48800c477000590080e0f80a1b6a97000023d43e0286d2200f7001640080e0f81c084037000590080e0f80a3e81c7000020380a0700303c47700002038290281c084037000020383e3686d220037000f60380a1b4880e4037
  | 7, 6, 0 => 0x20383e0281c00f4d7000e3164020383e0281c7000020383e029f40700370004c0394c01c6d220037000000080e0f81c258036000020383e16c6daa4037000021a04d0286d2200f7000020383e0281c1d4037000022ec0e0f80a070037000020383e02b4c070037001b30080e0f80a070037000990083e0281c094037000020380a1b48814422700002d2c0e0f80a070037000020383e0281c06c0370000257c3e0281c094037
  | 7, 6, 1 => 0x20f8e12e06d2202c7001ee0080e0f80a070037000000080e02925490036000000080e1340a07003600000000020380a02403500000008410380a070036001640083e0281c094037000020383e38407070037000022ec073a06d2200370000e0a40a1b4880e4037000bf0383e0d06d3f4037000590080e08c3e0281c7000020383e01c1c00c8670000042c590080e0281c6000020386d220b900c477000020f94d1b488094037
  | 7, 6, 2 => 0x383e0281c0e4036000020383e0281c00e7370000e0f80a1b489070037000000083e01c1c094036000020383e1b48808433700002038e90f807070037000022ec071b48800c477000022ed090286d3f4037000020387e1b48800c4770000202c3e01c6d220037000020380a1b488114037000024240a1b4884fc0370000e0f80a1b488545507000029ac0e0f80a070037000680f80a1b4880e40f7000020f80a1b48853c037
  | 7, 6, 3 => 0x22ed093686d220037000020383e3846d2202c7003500080e0f80a070037000bf0080e0f80a190037000020383e0281c114037000020380a0705100c0f700002118ca0286d220037000020383e1b531085997000020383e01c1c00d997000020383e2800a07003700002038420f80a070037000020383e02b4f22003700000264230f80a0700360034e0080e0f80a070037000020383e424070700370000e0a43e0281c0e4037
  | 7, 6, 4 => 0x80e028a6070036000bf0080e0f834070037000021a00e0f80a1a80370004c008bb01c6d220037000020383e02b523f4037000020383e01ccd070037000590080e0f86d3f42170000e0f80a1b6c3d10037000590080e0f80a070f0700002028b81b488144037000020383e01ef70700370000e0f80a5706d220037000020383e02b51220037002e0164020383e0281c7000020f8071b48800d5a7000590080e3883e0281c7
  | 7, 6, 5 => 0x20f80a1b531095997000bf038341b48800c477000020383e0281c9dc037000020383e0281c698037000020380aaf0fd00c4770004c0080e0f80a0700370000e0f80a0703900c2c70000e0f80a0d01c00c087000020f80a1b488094337000590080e0f80a8941c7000020383e02864094037000000080e0281c28c0360000e0404d0286d220037000020f8071b4881f0037000020380a4910400c47700059009220383e0281c7
  | 7, 6, 6 => 0x590083e0286d3f4257000590383e01c6d220397000020383e01c6dd54037000bf0080e0281c00c477000020383e0299c0700370000e0f80a0703991c037000020383e070219a80370000203b540f80a070037000020383e028640e4037000590080e0f81c0840370000257c3e01c6d220037000020f8561b4fd094037000020383e02b53220037000020383e2386d070037000020383e01c1c00c0870000e0286d3f43900c477
  | 7, 6, 7 => 0x20383e0281c10003700002038c21b48800c477000029f00e0f80a070037000022ec071b488144037000020383e07067084037000020383e02a67070037000020f80a9bc1c00c0f7000029ec0e0f80a07003700002039650286d220037000020387e1b4881440370000203b560f80a070037000020383e0281c00cc97000020383e50c070700370000e0f82d01c6d220037000020380a1b48800cf17000020383e028d7070037
  | 7, 6, 8 => 0x590080e4bc3e0281c7000020383e02812070037000020383e0281c00cf17000590083e0281c094037000020f89a0546d220037000020383e070aa084037000021b80e0f80a31c03700002038230a40a070037000460f80a1b4880e4037000020380a0702500c4770010b0080e5980a1b4887000020f86d22021094037000020380a0706400c477000020383e0281c6280370000002c3e0286d220086000610080e0f80a33c037
  | 7, 6, 9 => 0x20383ea000a070037000020383e0281c9c0037000020383e01c6d3f4037000020f96b1b488094037000000403e0286d2200f6000020f80a07067094037003580080e0f80a070037000020383e2406d220037000020383e14a8f220037000020380a0703900c477000020383e0546d220037000590080e1b4880844770000203b570f80a0700370000e0f80a3f5040e403700002039360f80a070037000020383e4086d220037
  | 7, 6, 10 => 0x80e0f80a2048660000203a010f80a070037000020383e5c06d220037000bf038341b4881440370000203a0d0f80a0700370000e0f89a0d06d220037000020380aaf0fd144037000020389c0286d220037000020396f0286d220037000020383e5b86d220037000020383e16c6d2202270035a0080e0f80a070037000020383ed640a070037000020383e028b8070037000020380a1b4883244770000e0f96d0286d220037
  | 7, 6, 11 => 0x20383ed6c0a070037000020f8b81b48800c2c7000024880e0a40a0700370000e0f8e10282d070037000020383e028da070037000bf0080e0281c144037000590080a1b488094477000020383e2680a070037000020383e1b48824c0370010b0080e0286d220037000020f80a070aa09403700002038290f80a19c03700002038e81b4885c4037000020383e0281c1a4037000021586d2202500c4770000e0286d3f4510e4037
  | 7, 6, 12 => 0x20383ed7c0a070037000023443e01c6d3f4037000020380a070641440370000016402038290281c6000020383e02834070037000020383e0281c7b0037000020380a1b488088e070000e5e83e0286d220037000590080e1100a1b4887000020383e0286dd78037000020383e0286dd7403700002038290f80a2a8037000020380a1b48800c9f7000000080e0f8a8070036000020383e5300a1900370000203b5c0f80a070037
  | 7, 6, 13 => 0x1840383e1b48860c037000590080e1b488084517000020380a0241c00c4770000202c3e0486d2200370004c0394c0286d3f4037000590083e028b81b4887000026043e01c6d220037000000080e0f80a2d003600002038ca0286d220337000021042301c6d220037000020384416c6d220037000022ec0e0f807070037000990383e0281c0e4037000020380a070510940370010b0080e0f80a070037000590080e0f80a0700f7
  | 7, 6, 14 => 0x20383e1586d220037000230f8071b4880e4037000020383e01ce8070037000020f80a07025878037000020f80a1b45c00d997000020383e02870070037000020383ed800a07003700002038071b48800c477001640383e0281c0e4037000000383e0486d220086000020383e0281c9f4037000020380a2211900c47700002038a001c6d220037000021a00e0f80a190037000020383e9bc1c084037000020380a070510e4037
  | 7, 6, 15 => 0x3630080e0f80a070037000590080e0f80a1b48870000e0f80a1b48818c037000020383e6206d220037000021586d22051094037000020383e0281cb60037000020382915c0a070037000021603e01c6d220037000230f80a1b48800c227000020383e01cf422003700002039870286d220037000020383e0286dd88037000023440e0f80a070037000020383ed840a070037000000080e0f8640840360000202c3e0286d3f4037
  | 7, 7, 0 => 0x20383e16c6d220037000020f80a9bc1c09403700059008bb0f8071b4887001950383e0286d220037000590080a1b488144257000590080e0f87e1b488700002039920286d220037000020383e01c1c00c47700002038ca1b488084037003640080e0f80a070037000020383e3840a1900370000263c3e01c6d22003700002038294bc0a070037000020398b1b4886280370010b0080e0286d220477000000383e01c1c0e4036
  | 7, 7, 1 => 0x20383e4240a190037000022ec0e4240a070037000000083e0286409403600002038e90f80a190037000610080e0f81c08403700002344071b48800c477000021a00e0281c00c4770000208c3e0286d2202270004c0080e5300a070037000020383e0286dd980370083e01c6d220030200f8000020383e02980070037000020383e22300084037000020383ed940a070037000020383e3840a0702c7000020f80a2041c04c037
  | 7, 7, 2 => 0x10b164020386d220217000020383e0286d221a17000020380a0700311c867000000080e028645a8036000023280a1b488094037000020383eda00a07003700072008680f80a1b48870004c0080e0f8070700370000e0f80a1b4880e4337000000080e0f80a070226000020383e0286dd9c037000021b80e0f81c084037000000080e0702100c476000020380a1b488678037000020383e2041c08403700002038071b488670037
  | 7, 7, 3 => 0x2038071b48800cf17000610083e0281c0940370000202c0a1b48800c477000610383e0286d2200870036b0080e0f80a070037000020384d1b4880840370000202ca00286d22003700002038071b488144037000021040e1b488084037000020f80a2230009403700002038e9028e807003700002038e10281c00c477000020383e0281c00f6a7000020383e01c1c2740370000e0f80a1b5310e5997003690080e0f80a070037
  | 7, 7, 4 => 0x202c3e028f4220037000000080e4bc0a070476000020383eaf0880840370000e0f8341b4880202c7000021b83e0281c094037000000080a0702500c476000020383e1b4fd10003700002038e90281c00c477000020383e01c1c100037000020f80a2041c094037000022ac0e0a40a0700370000e0f80a0b46d3f403700002038290281c00c0f7000020383e1b4d73f4037000590383e0286d3f4397000592fc0e0f8341b4887
  | 7, 7, 5 => 0x80e1100a0700360010b164020286d22025700059008bb4240a1b4887000020383e01c1c144037000020383e1b4886982c70000e0f80a1b06d220037000000086e0f80a31c0360009908c3e1b488084037000592fc020383e0281c70000208c3e0281c00c0f7000020f86d22096094037000020383e0286400c0870000e0f86d220210e4037000020383e2681c00c087000020f80a07021094037000020383edb00a070037
  | 7, 7, 6 => 0x24a40e0f80a070037000021340a1b488094037000590080e0f80a070647000020383e50c0a190037000021040a1b488094037000020383e0486d3f40370000e0f89a0b46d220037000000083e0546d220036000590383e0281c0e4037000020383e0281c49c037000020380a07051cec037000020383e0281c0202c7000020383e1581c094037000020380a1b4886a003700002038290f80a204037000000080e0f94319c036
  | 7, 7, 7 => 0x20383e2946d220037000026c03e01c6d220037000020f80aaf0880940370009e0080e0f80a070037000000080e070211440360000e0f80a070670e4037000020383edb80a07003700002038a61b488084037000020383e6b46d220037000000083e028b80700360000e0f80a0b46d2202c7000020392c0f80a0700370036d0080e0f80a07003700002344071b488144037000590080e0f80a070257000021a00e0281c144037
  | 7, 7, 8 => 0xe0f80a070aa0e40370010b0080e01c6d220037000020383e0281c06003700002038e10281c144037000020380a07003020477001640080e0f80a2a8037000020383edbc0a070037000020383e0282d0700370000e0f9b51b4886d0037000020380a0705100c867000590080e0f80a070397000021a03e0286d2200f7001b308c3e0286d220037000020391d6c46d2200370003e0286d220250e4037000bf0383e1b488254037
  | 7, 7, 9 => 0x2028a61b488094037000590083e1586d220257000024ec0e0f80a07003700002039430281c00c4770000e0282d1b48800c477000020383e3686d3f4037000020386d35c8800c477000590380a1b4880e447700002038290f80a070037000000080e0f80a070036000020383e2686d3f4037000020383e1b5ca3f40370000202c0a1b488144037000020383e02807190037000020383e01c1c31c037000021a03e1f86d2200f7
  | 7, 7, 10 => 0x20f80a1b488710037000020f8071b48800dc3700002038a00486d220037001930383e3346d220037000020f80a1b4887080f7000020383e0281c4fc037000596fc020380a1b4887000020383e3e81c0840370000e5300a1b4886f80370000e0f80a0703900d50700000008bb0f807070036000020383e0d007070037000000080a07051094036000000080e0f87e07003600002038e90281c144037000020386d2204000c477
  | 7, 7, 11 => 0x20380a01c1c00c47700002038a00286d3f403700002038541b488084037000020383ecf57b220037000020f80a070259b0037000020383e0281c00c2c7000020383e0702100de470000e0f8e10b46d2202c7000020383e2686d2202c7000021b83e01c6d22003700002dc00e0f80a0700370003e01c6d2203900c0f7000020383e0281c510037000025140e0f81c08403700002038121b48800c477000990f80a1b4881f0037
  | 7, 7, 12 => 0x20f80a1b488738037000020383e0281cd1c037000027340e0286d220037000990080e0f80a070227000020383e0281c91c037000020380a1b488730037000020f80a3e81c0940370000e0403e0286d220037000bf0080e0a40a070037000023440e0f807070037000020f80a1b48872c037000022ec0e0f8da070037000022ec0e0f80a190037000020383e1580a07003700002038230f81c084037000020380a1b4fd00c477
  | 7, 7, 13 => 0x590380a1b4881443970025c0080e0a40a07003700002038290281c094037000230f8071b48800c08700002038da1b48800c477000020389a1b48800c477000020383e0281c26c037000590080e0f94c0281c70000e08c3e0286d220227000020383e0286ddc4037002370080e0f80a0700370000e0403e1f86d220037000002fc0e0f834070036000000080e0a419070036000020380a0705100c087000590080e0f8071b4887
  | 7, 7, 14 => 0x1d70f8071b4880e4037000020383e7586d22003700000008bb4240a070036000020386d22040144037000021043e01c6d220037000021183e0286d220037000000080e0a40a31c0360000203b730f80a0700370000e0f80a9bc1c0e4037000020383e0285b07003700002039430281c1440370000e0282d1b488144037000020383e028e8190037003720080e0f80a070037000022ec0e028e8070037000020386d35c88144037
  | 7, 7, 15 => 0x59008d10f8071b4887000990080e1100a07003700002038ba0286d22003700059008680383e0281c7000020383e0702125803700002038121b488144037000020383e070f0084037000020383e0286400c477003740080e0f80a070037000022ec0e0281c00c477000d90080e0f80a1b488700002038290281c0e4037000022b83e0286d220037000000383e028640e4036000020380b0f80a0700370000208c3e0281c094037
  | 7, 8, 0 => 0x4c0080e0f80a1900370004c008bb0380a070037000610383e0281c0e4037000590080e0f80a0708670000e0f80a77c6d22008700002039dd0286d220037000610383e01c6d220087000020383e0281c00d5a7000591300e5300a1b4887000020380a01c1c14403700000164020383e070216001840080e0f80a070037000020383e0646d220037001db0080e0f80a1b48870000e3280a1b4880e4037000020383e3841c00c2c7
  | 7, 8, 1 => 0xe0f8071b06d2200370000e0f86d220960e4037002440080e0f80a0700370000201c6d22051510037000000083e1581c0940360000e0f80a070210e4037000590080b0f80a1b4887000020f80a070f00940370006e0383e0281c0e4037000000380a0703900c476000022ec076c46d220037000020383e0281c1f0037000f60080e01c6d2200370000e0f80a2041c0e4037000020383e7806d220037000590080e0f8e10281c7
  | 7, 8, 2 => 0x410380a1b4880e4037000021585f1b488094037000990080e0f80a070037000590080e0f9090281c7038230286d22003020478000020395f0f80a07003700000164020f80a070256000590080e3a43e0281c700002038e11b48811c2c7000021183e3846d220037000020383e1b488795e470010b1640e0286d22039700002038da1b488144037000bf1183e0d06d220037000020389a1b4881440370000e78c0a1b488788037
  | 7, 8, 3 => 0x3e01c6d220250e40370004c0080e0281c00c477000020383e1b488084227000020383e02864144037000020382901c6d220037001ee7b40e0f80a1b4887000022ec0e0281c144037000020383e02949070037000230f80a1b4887b0037000020392f0f81c084037000020383e5346d220037000020380a2041c28c037000000080e02809070036000bf008460f80a07003700099104230286d2200370000e1340a1b4880e4037
  | 7, 8, 4 => 0xe0f82d1b48800c2c70000203a600f80a070037000020380a1b4887d40370000203a070a40a070037000bf0080e0f81c19c0370000208c3e01c6d220037000021a03e01c6d2200f700002038295300a070037000020f87e1b48800c0f7000020f80a1b4887c1ef70000e78c3e0281c0e4037000020383e0286d2206f7000e30083e01c6d220037001640080e0f80a070037
  | 8, 0, 0 => 0x164020383e02888071c000080e0f80a1b488dd40380010a0080e0f80a1b4fd00e0000080ea2c3e0286d070038000020383e02b091b48800e0000083e0286dcd088094038000024880e0f80a2201c00e0000080e0f80a1b41c00c2c8000020383eccc0a1b48800e0000080e0f80a1b4885440380000e0f80a1b6cb2203900e0000080e0f86d220fd08403800002bd80e0f80a1b48800e000000000080e0f80707003600002038230f80a1b4fd00e0000080e0286d22021144038
  | 8, 0, 1 => 0x20383e02b391b48800e000000020383e0286d4c5997000000080e028884105100dc000083e0286d220fd094038000020380a1b4880705100e000008bb0f80a01c6d220038000020380a3e86d2200311e000000020383e0286d220337000020383e0287e1b48800e0000080e0fa241b488084038000020383ea480a5ec8800e000000020383ea480a070037000020383e02b371b48800e0001300e0f80a1b4880e4038000020383e0286d220033ee0000080ecd83e0286d220038
  | 8, 0, 2 => 0x2038230286d2200311e0000083e0286d2202549c038000020392f0f80a2201c00e000a4c0e0f80a1b4880e403800002a540e0f80a40c8800e0000080e0f80a1b511220038000020fa240286d2202500e000008680383e0286d22003800000164020383e0286d3f5c000383e0286d220510e4038000020383ecf40a1b48800e0000083e3840a2e06d220038000020383e0286d2233b00e0000080e0fb3a0286d220038000024880e0f80a1b4fd00e0000080e0f80a4c488070038
  | 8, 0, 3 => 0x20383ec9c071b48800e000000020383e0286d468037000020383e01c6d2200328a0000083e0286d22025cfc038000020383e3840a1b48800e000000590080e0f80a070037000bf0383e028341b48800e0000080e0f80a1b6ee2200380010a0080e0286d2200311e0000080e0f80a1b6e8220038000020391d0f8071b48800e000164020383e0286d2226f80000203b760f80a1b48800e000000020383e1b488084037000021a00e0f87e1b48800e0000383e0286d2203900d558
  | 8, 0, 4 => 0x203a8b0f86d2202100e0000080e4bc3e0286d3f4038000000083e0286d2202500dc000080e0f86d2202100c2c800002d040e0f80a1b48800e0000080e3a43e0286d220038000020380a3e86d2205100e0000080e0fb780286d220038003770080e0f80a1b48800e000000020383e0281c19c037000020383e0286d221c200e000000020383e02920070037000bf0080e0f8071b48800e00003a010f80a1b4880e4038003400080e0f80a1b48800e0000080e0f80a1b5313f4038
  | 8, 0, 5 => 0x10a0080e0f80a2210400e0000080e0f80a1b488440038000020383e028880700303e0000383e028341b4880e4038000000080e0f80a070aa00dc00009220380a1b48800c47800059184020383e0286d2220002640e08c3e0286d220038000000080e0a40a2201c00dc000080e0f80a1b488c0c038000990080e0f80a1b41c00e000184020383e0286da80038000020383ede40a1b48800e00000a950383e02888070038000020383e1b531221ca00e0000080e0f8071b488094038
  | 8, 0, 6 => 0x20383e0286d221f000e000428020380a1b488144038000020383e02a861b6b400e00000a8b0f80a1b488094038000020383e01c6d4e88800e0000083e0286d2202500c2c8000020383e0286d2200308a0000000e0f80a1b488224037001640080e0f80a1b41c00e0000080e08c0a1b488144038000020383e028cd1b48800e0000080e0f8071b4880e4038000590080e0f80a1b4880860000080e0f80a1b48800e94800000164020380a1b48811dc000080e0286d2210400c478
  | 8, 0, 7 => 0x590080e0f80a1b4880720000080e0f9430286d220038000020383e0286d3f40303e000000020383e0286d490037000020398b0f80a1b48800e0000080e0286d4908800c47800002a540e0f80a1b4fd00e0000080ede83e0286d220038000020380a1b5312200311e0003440e0f80a1b4880e4038000000083e01c6d2200303dc000080e0f8071b57b220038000000080e0f8071b41c00dc000080e0f80a1b48800c088000020f8560286d2202500e0000080e0f80a1b488d10038
  | 8, 0, 8 => 0x203a8b0f80a1b53100e000000020383e02a6f070037003480080e0f80a1b48800e0000080e0f80a1b488df0038002260080e0f80a1b48800e000000590080e0286d220517000020380a1b4884105100e0000080e0f80adec6d220038000024880e0286d2205100e0000080e0f80a1b48860c038000000080e0f88e1b48800dc00610020383e1b488084038000020383ea480a1b41c00e0000080e4bc0a1b48800c478000020383e0286d2217100e0000080e0f80a1b4fd00f198
  | 8, 0, 9 => 0x29880e0f80a1b48800e0000080e0286d4c488144038000020383e0286ddf48800e000164027b40e0f80a1b4888000000080e3280a1b48800dc000080ea2c3e2386d2200380000e0f80a1b4883f43900e000264020383e1b488084038000020383e1b488b0c2100e000000020383e02973220037000020383e530071b48800e000000000080e0f80a190036000020383e028e41b48800e0000080e0f80a01c6d220038000020383e029312210400e0000080e0286d4c488670038
  | 8, 0, 10 => 0x257c3e0286d2202500e000008d10f80a01c6d2200380000e0fa240286d2203900e0000080e4bc0a1b488144038000021a00e0f8071b48800e0000080e0f80acac6d22003800000184020383e0281c00dc000080e0fb4a0286d220038000590080e0f80a1b41c00e00000002a543e02903220037000000083e0286d4448800dc00000020383e02888c00037000590080e0f80a3e86d2220002fc020383e02888070038000020380a1b48800c0f11e0000080e0f8e81b57b220038
  | 8, 0, 11 => 0x42c590080e0286d221c0038c590080e0f80a1b4888000000080e0f86d2209600dc0000b7e0383e0286d220038000000080e0f80a0702100dc00008bb0383e0286d220038000020383e028880702500e0000383e0286d22039d14038000000086e0383e0281c00dc00000000080e0281c00c476000020383e02b4c1b48800e0006cc020383e0286d220038000990083e0286d2202500e00000b4b0383e0286d220038000020f80a1b488b0c2500e000000020383e02881070037
  | 8, 0, 12 => 0x383e0286d2203900dc00000020f8071b48809403700002038e90f8071b48800e000000020383e02abc220037000024880e0f8521b48800e0000080e0f80aa186d220038000bf0080e0f80a1b4fd00e0001650a0080e0f80a1b4888001ee0080e0f80a1b48800e0000080e0f8e1029ae220038000000080e1340a1b48800dc000080e0f80a2201c0e403800000008410380a1b48800dc000080e0f8e101c6d220038000000080e0f80a8e88800dc0016402038230f80a1b4888
  | 8, 0, 13 => 0x80e028a61b48800dc002fc020383e0d06d220038000020383e01ccd1b48800e0000080e0f8071b488bdc038002e0164020383e0286d222000008680383e0286d5500380000203a8b0f80a8e88800e00016402038e20f80a1b4888000000080e0fa241b52000dc000080e0286d2205100c0f8000020383e0286d3f42500e0000080edfc3e0286d220038000020383e01c6d220036660000009908c3e0286d2200370034e0080e0f80a1b48800e0000080e0f90901c6d220038
  | 8, 0, 14 => 0xbf0080e0286d2200311e0000383e0286d2203991c0380000203b540f80a1b48800e000164020383e1b488084038000020383e01c6d220030220000080e0f80a1b4889dc038000020383e0286d221a600e000130020383e0286d2200380000e0f80a1b4880e4030b2000164020383e0286d2210480000e0f80a0d06d22003022000164020383e02a251b4888000020383ee000a1b48800e000000000080e0281c14403600059009220383e0286d2220000080e0f80a1b4fd0e4038
  | 8, 0, 15 => 0x2930080e0f80a1b48800e000000020383e0286daa4037000020383e029351b48800e0000080e0286d2202500c478000bf0080e0f80a1b68c00e000000020383e0286d190037000000080e0f80a3e81c00dc00164020383e0286d4c4888000020383e0286d2204000e00000a7c0383e0286d220038000020f80a1b4889bc0303e0000080e0f94c028880700380000203b560f80a1b48800e0000080e0f80a1b48800cc98000020383e1b4884802100e0000080e0f80a1b4d7220038
  | 8, 1, 0 => 0x20383ea000a1b48800e00000002038230f80a070037000020383e0286d2227000e0000083e0286d4c488170038000020383eb006d2202100e000d60020383e0286d220038000020f80a1b4884802500e0000080e0f80a22104e04038000021a00e0f80a2201c00e0000080e0286d2203900c4780000203b570f80a1b48800e0000080e4d83e0286d220038000590080e4bc3e0286d2220000080e0f80a0486d220038000020383e0286d220033c6000164020f80a1b488094038
  | 8, 1, 1 => 0x20383e0286d0702100e0000080e0286d5ec8800c478000021b80e0f80a1b41c00e000000020380a1b41c00c47700000428020383e0281c00dc000080e8043e0286d220038000020383e0286d2041c00e0000080e8343e0286d220038000024880e0f80a1b52000e0000080e0f94c0286d3f4038000610080e0f80a1b41c00e000d68020383e0286d220038000000080e0f8880702100dc000080e0f80a2e06d220038000020380a1b53a2200311e000428020383e0293a220038
  | 8, 1, 2 => 0x590080e0f80a1b48803e000000020f80a2201c094037000021a00e0f80a1b4fd00e0000080e3a43e02888070038000020383e028341b48800e0000080e0f80a1b4887b0038000020383e1b488086c600e00000b830383e0286d220038003820080e0f80a1b48800e0000080ed703e0286d220038000020383ed6c0a1b48800e0000383e3840a0b46d220038000020383e028da1b48800e0002fc020380a1b488144038000020383e2680a1b48800e0000080e0f8e102888070038
  | 8, 1, 3 => 0x20383ed800a1b48800e0000080e0f8e10286d3f4038000020383e1b4889bc2100e00000000164020383e0281c6000020380a1b4881443900e000000020383e0281c4100370000203b840f80a1b48800e000000024880e0f80a070037000000080e0f86d3f42100dc00000020383e0281c3c0037000022ec0e0f8071b48800e0002640e0f80a1b4880e4038000020380a1b4881442500e0000383e0286d222c30e40380010b0080e0f80a1b48800e0000080e0f90902888070038
  | 8, 1, 4 => 0x20383e4240a1b4fd00e0000080e0f80a2201c00c088000020380a1b57b2205100e000000020f80a1b4fd094037000000080e0286d0705100dc000080e3a43e0286d3f4038000000383e01c6d2203900dc00d8c020383e0286d22003800002a540e0f80a1b6ce00e0000080e0f80a1b488b60038000000080e0f80a1b6b400dc00008d10383e0286d220038000020383e01e861b48800e0000080e0286d4e888144038000020383e01ce81b48800e0000083e0286d22025878038
  | 8, 1, 5 => 0x80e0f80a1b488089c000080e0286d22051e14038000000080e1b4880840311dc000080e0f80a1b734220038000000080e4bc3e0281c00dc00008bb039090286d220038000610080e0f86d2202100e000008680380a1b48800c4780004c0080e5300a1b48800e0000080e0f94302888070038000020383ed940a1b48800e0000080e0f8e10286d2202c8000020f80a1b4889bc2500e000000020383e02931070037000020383e01c6d2200311e000d90020383e0286d220038
  | 8, 1, 6 => 0x2038230f80a1b41c00e000000020383e02a8f220037000000080e4bc0a1b48811dc00000020286d2202500c47700002038e90286d2200311e0000080e0f8071b488100038000610083e0286d2202500e0000080e0f80a01c88070038000020383e0286d3f4030220000080e3a40a3a06d22003800002038e10286d2200311e0000080e45c3e0286d220038000020383e0286d22003daa000264020383e0286daa4038000020383eda00a1b48800e000130020383e01c6d220038
  | 8, 1, 7 => 0x80e0f80a0700303dc000080e0f80a1b48849c038000020380a1b4881473b00e0000080e0f80a1b4880202c8000020383e1586d2202500e000000000080e0a40a070036000020383e8900a1b48800e000a4c020383e01c6d220038000000080e1100a1b48800dc000080e0f8071b488144038000020380a1b48800c476660000080e0f86d2201c084038000592fc020383e0286d222000008230f80a1b48800c0f8000020383e2686d220030220000083e0286d22021094038
  | 8, 1, 8 => 0x203a010f8071b48800e000164020383e0286d220398000020383e1b57b220030b20000083e0286d2201c094038000022ec0e0f80a2201c00e000278020383e0286d220038000000080e1b4880845100dc000080e0f80a01c6d3f40380000e0f80a1b4884803900e000000020f80a2e06d220037000020392c0f80a1b48800e000db4020383e0286d220038000590080e0f80a1b488096000008680380a1b4881440380010a0080e0f80a1b41c00e0001640e0f80a1b4880e4038
  | 8, 1, 9 => 0x8bb0f8071b48800dc000080e0f83401c6d220038000000080a1b4881442500dc00000020383e1f86d22003700002038e90286d2205100e000164020383e0286d5ec888000020383e02a862201c00e0000093b0383e0286d220038000020383e028e82201c00e0000080e0a43e0286d220038000000080e0286d4900311dc00000020383e0286d220037000590080e0f80a1b53a2220000080e3840a1b488144038000020380a1b48800c0811e0000080e0f80a0b46d220038
  | 8, 1, 10 => 0x2e180e0f80a1b48800e0000080e028071b48800c4780000e0f80a1b488b0c030220000083e0286d220259b0038000020383e0286d220030b20000080e0f86d2202100de4800002dc00e0f80a1b48800e0000080e0f80a1b488510038000025140e0f86d2202100e000008bb0383e0286d3f4038000020383e028880700311e0000080e0286d2205100d998000020383e0286d2213f00e0000080e0f8fa1b488084038000000383e028880703900dc000383e0286d2203900d508
  | 8, 1, 11 => 0x2fc0e0f8341b48800dc00000020383e0286daf4037000020380a1b48814403022000000020383e02abc3f4037000020383e0286d2234700e000264020383e0286d220228000020383e0286d2224700e0000080e0faa50286d2200380004c0080e0f80a2201c00e0000083e028fa1b4880940380000203b870f80a1b48800e000008d10383e01c6d220038000020383e028e81b4fd00e000008bb0383e3686d220038000020383e1580a1b48800e0000080e08c3e1b488084038
  | 8, 1, 12 => 0x20380b0f80a1b48800e000008230f80a1b488094038000020383e028884137c00e000000022ed090286d2200370000203b730f80a1b48800e000000bf0080e0f80a0700370000e0f80a1b4889bc3900e0000080e8043e02903220038000020383e0285b1b48800e000008bb0380a3a06d220038000020383e0286d3f40311e0000080e0fb880286d220038000590080e0f94c0286d2220000000e0f80a1b4fd0e40370010a0080e0f86d2202100e0008dc020383e0286d220038
  | 8, 1, 13 => 0x203b8a0f80a1b48800e000610020383e0286d220038000020383e0286d22003e260000000203a0102acb220037000024880e0f86d2202100e0000080e0f8e11b48800c2c80004c0080e0f80a1b4fd00e00026402038440286d22003800059008680383e0286d2220000080e0f86d220212580380010a0083e0286d2202500e000000020383e0281c094037000020383e0286dc048800e0000080e0f80a2201c144038000022ec0e0286d2200311e000000020383e0281c190037
  | 8, 1, 14 => 0x83e1586d2202500dc000383e0286d220210e4038000000380a1b4880e40311dc000080e0f80a1b4e7220038000590080e0f80a1b78c2220000080e0f80a1b4881f0038000590080e0f8e10286d222000000020383e0293a0700370004c008bb0380a1b48800e0001840e0f80a1b4880e40380038b0080e0f80a1b48800e0000080e0f8071b4883f4038000020383e0286d2200356a000000020383e0281c0e4037000020380a01c6d2205100e000000590080e0f86d220217
  | 8, 1, 15 => 0x20383e028342201c00e000164020383e0286d2219980000e0f80aa186d39c8800e0002fc021183e0286d2200380000203b8e0f80a1b48800e000264020383e0286d220038000590080e0f9090286d2220000080e57c3e0286d22003800000164020f80a1b488095c000080e0fb8d0286d220038000590080e3a43e0286d2220000080e0f86d4c488084038000020383e890071b48800e0000010a0383e0293a220037000020383e0286d3f45100e000009220f80a1b488094038
  | 8, 2, 0 => 0x590080e0f80a1b488022000008d10383e02888070038000000080e0f8e41b48800dc00000020383e01c6d220037000020f80a1b5312202500e0000080e8043e0286d3f40380000e0f80a1b4880703900e0002fc020383e1b4884800380000e78c3e0286d2203900e000164020383e0286d222f78001640080e0f80a1b48800e000130020380a1b48800c478000022ec0e0286d2205100e0000080e0f80a5246d220038000000080e0f80a1b6d900dc000080e4bc3e1b488084038
  | 8, 2, 1 => 0x4c0080e0286d2205100e000898590080e0f80a1b488800000008d10f8071b48800dc00000021a00e0f80a070037000590080e0f9660286d2220000080e0f8071b48800c2c8002990080e0f80a1b48800e0000080e0f86d2202100c0f80000203a970f80a1b48800e0000080e0f80a1b488a400380000203a8e0f80a1b48800e0000080e0f80a0d06d3f4038000000380a1b4881443900dc00000020383e5300a070037000024bc3e0286d2202500e0000080e0f8071b488a20038
  | 8, 2, 2 => 0xe08c3e0286d2203900e0000080e028341b48800c478000000080b0f80a1b48800dc0000aad0383e0286d220038000000080e0f8e10281c00dc000083e0286d2202500c0f8000026040e0f80a1b48800e00000841038230286d220038000000080e0f80a07003219c00164020383e028071b48880000203a010286d2200311e0000004c0394c0286d2200370000e0f80a3e86d2203900e000008d10383e0286d3f403800000000020383e0702100d8000080ea8c3e0286d220038
  | 8, 2, 3 => 0xbf0080e0f80a1b4880ce000164022ec0e0f80a1b4888000020383e029251b48800e0000080e8043e028884100380000263c0e0f80a1b48800e0000080e0f80a1b48800eb28000020380a1b488144033c6000000020383e0281c00d997000021600e0f80a1b48800e0001a00e0403e0286d220038000000080e0f9090281c00dc00ac0020383e0286d22003800000000020f80a0702500d800164020383e0286d220038000000080e3a43e0281c00dc000080e0f80a1b4886f8038
  | 8, 2, 4 => 0x20383e0286d222c200e0000080e0a43e02888070038000000080e0f80a2201c00dc000080e0fa240286d3f4038000020383e0286d220035420001840e0f80a1b48800c088000020383e01db11b48800e0004880e0f80a1b4880e4038000000080e0f80a07003021c00164020383e028e81b4888001ee164020383e0286d222000ae8020383e0286d2200380000203a010286d2205100e000008d10380a1b48800c4780080e0f80a1b48800c0803e400000020383e02af7070037
  | 8, 2, 5 => 0x20383e02acc1b48800e0000383e0286d220396d0038000610080e0f80a1b4880220000080e0f86d22021094038000020383e524071b48800e0000083e0286d2202500def8000000080e0f86d2204000dc00164020383e0286d220478000020380a0d06d2205100e00064c020383e0286d220038000000080e0f9430281c00dc000000e0f80a0b46d220037000990080e0f8071b48800e0002fc020383e1b488084038000000080e0f86d35c8800dc00000590383e0286d220397
  | 8, 2, 6 => 0xe4bc3e0286d2203900e000008d10380a1b488144038000000080e0f80a1b4fd00dc000080eb4c3e0286d220038000000080e0f80a01c1c00dc000080e0f86d220210e40380000203a8b0f80a2201c00e0001644c0080e0f80a1b4888000020383ea480a1b6d900e0002fc020f80a1b4880940380000e0f80a1b5312203900e0000080e0f80ab3c6d2200380000208c3e028071b48800e0000080e0f80a1b48800ecd8000020383e0286d2221e00e000000020383e0486d220037
  | 8, 2, 7 => 0x20383e0286d2200370e000184020383e0286d2200380024b0083e0286d2202500e000000022ec0e0f80a070037000020383e1b4887942100e0000383e6d40a1b4880e4038002930080e0f80aae48800e0000080e0f80a1b4fd00c2c8000590080e0f80a1b4881460000083e0286d220250e4038000020383e0286db548800e000000020383e3686d220037000000080e0f89a1b48800dc000080e8900a1b48800c478000026c00e0f80a1b48800e000008680f80a1b48800c0f8
  | 8, 2, 8 => 0xe0f80a0703900d800164020383e01c6d220038000000080e0f80a3d08800dc000080e0fa7e0286d220038000020383e5306d2202100e000000020383e028e8070037000020383e0d06d220030b20000080e0f80a1b488084038000590080e8043e0286d2220000080e0fa2402888410038000021b80e0f80a1b48800e000000020380a1b48800c477000020383e0286d2222c00e0000383e0286d2203900c0f8000000080e2800a1b48800dc000080e0f80a1b488204038
  | 8, 2, 9 => 0x1d70383e0286d2203900e000000020380a1b488670037000bf0080e3280a1b48800e0000083e5300a1b488094038000021040e0f80a1b48800e000008680383e1b48808403800002039e30f80a1b48800e000038230f80a1b48800c0880010b164020383e0286d2220000080e0286d2200311c2c800002038100f80a1b48800e000000020383e3846d2202c7000590080e0f80a0d06d222000000020383e0281c00c4770000203a240286d2205100e000000020383e0286da30037
  | 8, 2, 10 => 0x83e1b4880842500dc000080e3a43e1b488084038001930080e0f8071b48800e000264020383e0286d3f4038000000080e0286d220033c5c00008680f80a1b488094038000020383e0286d2209500e00000aeb0383e0286d220038000000080e0286d2205100dc000080e0f8e11b48808403800059008d10383e0286d22200000002038e93a06d2200370000203ae90f80a1b48800e0008dc020380a1b48800c478000020383e0286d222e700e0000004c0080e0f80a070037
  | 8, 2, 11 => 0x23a43e0286d2202500e000009450383e0286d220038000000080e0f8071b4fd00dc000080e8043e0293a220038000bf0383e0286d2203900e0000080e0f86d222f7084038000020380a1b488144030b20000083e3840a1b488094038000027b40e0f80a1b48800e0000080e0286d22051510038000020383e0286d22003bc20000080e0f86d2202100d998000020383ea480a2201c00e000000020383e0281c144037000020383e4246d2202100e0000083e028071b48800c0f8
  | 8, 2, 12 => 0x20398b0f86d2202100e0000383e0286d22039788038000000080e0f80a070c700dc0000afc0383e0286d22003800002038230f80a1b48800e0000010b0080e0286d220037000021a00e0f80a1b48803e0000080e0f86d2202100c088000e30080e0f80a1b48800e0000383e0286d220250e4038000020f80a1b488094036660000080e8043e0297b220038000020383e01c6d2226f00e0000000203a010f80a070037000020383e0286d220037920000083e4240a1b488094038
  | 8, 2, 13 => 0x80e01c6d2200311dc000080e3883e0286d220038000020383e029df1b48800e0000080e0f80a1b48800c338000610080e0f8071b48800e0000083e0286d2202500c088000020383e1b4880858300e0000084b0383e0286d220038000020f80a1b4887c02500e000168020383e0286d220038000590080e0fa240286d222000000020383e02834070037002fe0080e0f80a1b48800e0000080e8068b0286d220038000990080e0286d2200311e0000083e0286d222f7094038
  | 8, 2, 14 => 0x20f80a01c6d2202500e0000080e0f80a1b4886d0038000000080e0f85b1b48800dc00264020380a1b4881440380000e0f80ac246d2203900e0000383e0286d221510e4038000590080e0f80a1b4fd00e000000590080e0f80a1b4887000020383e02a251b48800e000000023440e0f80a070037000024880e0f80a1b48800e000000020383e1586d220037000020383e0286d2209600e0000080e0f8071b488084038000020383e0286d4c4036660000080ec103e0286d220038
  | 8, 2, 15 => 0x20383e0286d3f6c200e000000610383e0286d220087000000080e01c6d2205100dc00a4c020383e0286d070038000020392f0f80a1b48800e0001840202c3e0286d220038000021a00e1340a1b48800e000008bb0383e1b488084038000020383e0286d3f6b800e000164020383e0286d2202c8000720080e0f80a1b48800e0000383e5300a1b4880e4038000020383e0286d2200803e0000080e1183e0286d220038000020383e01c6d2201c00e000008f50383e0286d220038
  | 8, 3, 0 => 0x80e0a40a1b48800dc000080e0f80ac586d220038000020f80a3a06d2202500e0000080e0f8073e86d2200380000e0f8e10286d2203900e000c4c020383e0286d220038000020383e6d40a1b48800e0000080e0f86d2202100c478000021600e0286d2200311e0000000e0f86d220210e4037000022ec3e0286d2202500e0000080e0286d22051a40038000590080e0286d2200311e000000f60080e0286d220037000680383e0286d2203900e0000080e0f8e81b488084038
  | 8, 3, 1 => 0x59264020383e0286d222000184020383e0486d2200380004c0083e0286d2202500e0000080e0f86d22021628038000590080e0286d2205100e00000002038290f80a07003700000000020383e0281c00d8000080e08c3e01c6d220038000020f80a1b4880940311e0000080e3840a2986d22003800000008680f80a1b48803dc000383e4240a1b4880e40380004c0080e0f86d2202100e0000003e0286d220250e40370000e3a43e0286d2203900e0000080e0f80a1b48800c0f8
  | 8, 3, 2 => 0x20f80a1b4881442500e0000080e0286d2226f00c47800000038100f80a1b48800dc00009220383e01c6d220038000020383e0286d3f42100e000000020380a1b4fd00c477003200080e0f80a1b48800e000000020383e0281c00c2c7000610080e0f80a1b4fd00e000264020383e16c6d220038000020383e87c0a1b48800e000009d70383e0286d2200380000e0f80a1b4880e40302200000a1d0383e0286d220038000020383e1b4880845100e0000080e0f80a1b48800e1c8
  | 8, 3, 3 => 0x20380a1b4880840311e000864020383e0286d220038000020392f0f8071b48800e000ca4020383e0286d220038000610080e0286d2200311e00018402038a00286d220038000bf0080e0f80a1b48800e0000080e0f80a1b48800ca28000000080e0f80a3f50400dc000080e0f8341b4880840380000e0f80a01c6d2203900e00042c590080e0286d220038000020391d0f80a1b48800e000000021183e0286d220037000020383e0286d220037be000000590080e0f8071b4887
  | 8, 3, 4 => 0xbf0080e0f8e11b48800e000008d10f80a1b488094038000028d00e0f80a1b48800e0000383e028e81b4880e4038000020380a1b4880700311e00092c020383e0286d22003800000264020383e0281c00dc002640208c3e0286d220038000020383e0286d2203900e0002ec0e0f80a1b4880e4038000020380a1b4889bc5100e0000080e9f80a1b48800c478000023440e0f86d2202100e00000b2c0383e0286d220038000020f80a0d06d2202500e0000080e0f80a1b488094038
  | 8, 3, 5 => 0x20383e0286d221e500e0000383e0286d2203900c47800000008230f8071b48800dc00184020380a1b48814403800000590020383e0281c00dc000080e0f8071b48800c0f8
  | 9, 0, 0 => 0x80e0f80a1b48800c4780000e0f80a1b4880e40370080e0f80aa186d2200380080e0f80a3a06d220038008bb0383e0286d2200380080e0f80a01c6d2200380080e0f80a1b48800c0880080e0f80a1b488bdc0380080e0f80a1b48800d9980080e0f9090286d220038000020f80a1b4880940370080e3a43e0286d2200380080e0f8e10286d220038000020383e1b488084037008680383e0286d2200380080e0f94c0286d220038
  | 9, 0, 1 => 0x20383e028880700370080e0f80a1b488480038164020383e0286d220038000020383e01c6d220037264020383e0286d2200380080e0f80a1b488b0c0380080e0f80a1b48800c2c8000020383e0286d2200370080e0fa240286d2200380080e0f80a1b4883f4038008d10383e0286d2200380080e0f80a0d06d2200380080e8043e0286d220038a4c020383e0286d2200380080e0f80a1b488144038130020383e0286d220038
  | 9, 0, 2 => 0x80e0f80a1b4880940382fc020383e0286d220038000000080e0f80a0700360080e0f80a1b48800c0f80080e4bc3e0286d220038000590080e0f80a1b4887009220383e0286d2200380080e08c3e0286d2200380080e0f80a3e86d220038000020380a1b4881440370080e0f80a1b4880700380080e0f80a1b488084038000020380a1b48800c477184020383e0286d2200380080e0f80a1b4889bc038000020383e0286d3f4037
  | 9, 0, 3 => 0x80e0f80a1b4880e4038
  | 10, 0, 0 => 0x20383e0286d220037
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 34
  | 4 => 54
  | 5 => 64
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
  | 0, 0 => 0xff00000f83e0000fe0001fffffc08e0c03188f8c0003fc031fffc00000000000000000000007ffffe2380fffffffffffff0000000001fffe000000001fffffffe00000000000000000000003180007ffffffff8000000000
  | 0, 1 => 0xfffff800000000000000001fffff0001ffffe001fc00000000000001806311c07fffff8063fff80000000000000fffff8000fffff00001fe0001fe0ff0df07c1f0dfc0003fc031fffc1806311f1ffff8000000000000000000
  | 0, 2 => 0xffffffffff9fe73b8fe000000000ff0c0000180d8c000003fc00003e0f80003f80007f8063fff8300c623800000fffff800006018000c7fe0001fe0ff0df07c1f0c00000003fce0003e7f9c003fffff8000000007ffff80000
  | 0, 3 => 0x7f8600000c06c60000000000001fffffffe000000000000003e0000003f80006000630238300c623e3ff0000ff07f8600000c06c7fffe01fe70001fffffffffc000000001fe1be0003e1bfffff8000000000300c62380
  | 0, 4 => 0xffff00ff38000f9fe73b8380001fe018c08e0c03188f8ffffc00001fffc00003ffc07fff8000000000300c000000000000000000fffff00001fffffffff0000000000000003fffc03e01e41f07c1e4000007f80600000300c00063
  | 0, 5 => 0xff0000ff07f8600000c06000001fe018fffe0c0300018ffffc000000003e0f83e1807f80007f83fc300000000000000000007fff00000c47c6000001fe00000000000018c0003fc031ffffff063ffff80007ffffc0000300c00000
  | 0, 6 => 0xff00c7ffffffff00001fffe00000fffff3fcfffe700003fffff811c0000000007f800000000007c1f07c300ffff00ff07f8600000000000001fe018fffe00000000000003ffffffffffffff11ffffff8000000000000060300
  | 0, 7 => 0xfffff800000000000c60001fe000fff1ff801ff1f0000003fc00003e0f80000000007f80600007ffff800630000ff00c7fff06018c47c6000180018ff8e0c03188f8c0003ffffffffc00000003f80007f80600000300c623e3
  | 0, 8 => 0xff0007ff80000000000000001fe00001ffffe001fffffc03fce000000f9c000000007f80000007fe007fc7c0000c000c000006018c47c60001fe018ffffff801ff1f00003fc001ffe3ffffffe3e7fffff807ffff83e0ffff80
  | 0, 9 => 0x7ffffffff000000001fe000fff1fffffffff00003fc001ffe3ff000003e7fffff8003ffc7ffffffffc0000000000000fffffff8000001fffff0001f07c000003fffc03ffe001c0000001c180007ffffc0006398e00000
  | 0, 10 => 0xff00c0000ffc18000fffffe01fe0fffff07c1ffffc000003fc00003e0f80000000007f807fffc7fe0fffc7c0000ff00c7fff06018c47fe380001fe0cc0df07c1a0dfffffc03ffe001c00ffc01c1807f807f8003cfc1f003cff
  | 0, 11 => 0x7ff8f8000ff8f8000000000c08e0000188f8c0003ffffe0003ff060003f80007ffffc0001b46d0006bff0000ff00000f83e0f86fe01fffe01f00f3fffffffffc0000000000003fffffffff80007fffffffc7ffff8007f
  | 0, 12 => 0x600600000c06c7ffffffffffffe0c03188e00000003fc00003e7f9c003fffff9fff9cfdc7cff39dc1cffff000000000368da00000000000000c00c0000180d8fffffffffffffffffffffc000000000000007fe0c7ff80
  | 0, 13 => 0xffff00ff0000000000000000001fffffc08ffffff88fff8383c3839e19f1cc7399f9ffff8000000007c1f0000000000ff00c7ff8fffffff8fe000180018c08e0c0300018c0000fffce0003e7f9c000e7fffffffffffffffff8007f
  | 0, 14 => 0xff00c0000ffc18ffffe0001fe000fff0007fe00e0c0000000000003e7f9cee0e00007f8063fff83e0c63fe3ffff00ff3ff86f9fe7fbefffffe00000fffffffffffffc03fffc03e01e7e0f83e1bfffffe00063fff8300c7ffe3
  | 0, 15 => 0x7f800000000001fe0001fe0ff0df07c0001fffffc00001fffc00003fffffffffffffffff800007ffff00ffff00f807907c1f079fe0001fe018ffffff831ffe00000000001fffffffffffffffff8000000001806068300
  | 1, 0 => 0xffff00000000000000000fe000180018c08e0000000000000003fce0003e0f9c003fffffe0006302380000000000000000007ffff8000ffffffe0001fe0ff0c0f83e0f203ffffffffffffc1806311f1ff80007f83fc30000000063
  | 1, 1 => 0xffff00f8079fffff3f938380000380ff0df0181f0dfffffffc000001fff00001fe0000007f830030000060363ffffc0ff3e040063e7c40c1fe01fe01fff0c0f83ff0c03fffc000000000da36b55c00e0e660e6b32b9b46d6abeb
  | 1, 2 => 0xffff000007ffffffff000fe0001fe01f00000f83e0000003ffffffffffc1f07c1e7f8000600063023fcff39dc1cff0000ff07f86300c0d0600000000000ff0c0c03188f8fffffc3839e19c0000000007f80007f800007c1f07c300
  | 1, 3 => 0xff0007ff800000000000001ffffffffffffffffffc000000000000000000003180007f8003ffc7ffff80000fffffffffffff06018000c7fffe01fe0ff0df07c1f0dffffffffffe0003fffffffffffff8000000007fe0c7ff80
  | 1, 4 => 0x3fff39fb806018c47380001fe000fff1f0001f01f3fc0003fc1fe1be0f80000000007ffffffff800007ffff0000ff0007ff806000c40c0000001fe00000000000000003fcfc00f80f80701f0fb180007f8003ffc7fe007fc00
  | 1, 5 => 0xffff00ff00000f83e0000fe000001fe00001ffffe000000003fc031fffffffffffff8000007ffc003ffe007fc030000ffffffffffffffffffe00000000000000c03188e03fffc03fc1fe1be0f83e1800000007f830037c1f06037f
  | 1, 6 => 0xfffffffff07c1f079fffffffe018ffffffffffff8c0003fc031fffc0000301b1800060006302380000603630000ff00c7fff06018fffc60001fe0180001ffffe001fc000300031ff1fff063ffffffffff807ffff83e0ffff80
  | 1, 7 => 0xffff00ff07f86fffffffffe0001fffff000000001ffe000003fc03001e418060104000007f8003fff0300c623e30000ffffffff8fffffff8fe0001fe000fff1ff801ff1f0700000701fe18c030341b580007ffffc0007c1f00007f
  | 1, 8 => 0xc000c000006018000c6000000000ff0dff831ffffc000000001fe03e0003e03e7ffffffffffff80000603630000ff00c7fff06018ffffe000001fe0ff01f07c0001fc00000000180181806311f1807f807f83fc303e0f83cff
  | 1, 9 => 0xc000c604706018c4701fe01fe01f00f3f07c1f0c000000000000003e0f8000000000007f83fc3000006037fffffc000c604706018c47c6000000000ff01ff801ff1f38383fffffe19c00000000000007f8063fffffe0c0007f
  | 1, 10 => 0xff0000ff07f86c0300e06e6000001fe0ff0df07c180dfc0003fc03f811c1f07f11f1ffffe00060fdc0300c1dc630000fffffffffffffffff0001fe0001fff03f003ff03f3fc03ffffffe1bfffffe1bf8000000003fc37c0007c37f
  | 1, 11 => 0xff00ffffc7ffffe3f8fc7fe0001fe018fff00c03188f8fffffffffe01e7ffffcfe4e7f80000003fc37c1f07c363fffffffff800000000ffffe000001fe0ff01f07c1f01fc0003fc03e01e7fffffffff80006000630238300c623e3
  | 1, 12 => 0xffff000000000c731ce6700000198018ccae6d031aafaf800003fc1e01b00c0381b9f000007f83c037c1f07037f0000fffff8000fffffffffe0000000000001ffffe001fffffffffffffffe0f83e1bf80007f80000000000000000
  | 1, 13 => 0xff0007ff8ffc0000001c1c001c00f0cf80601ccfcffc0003fc1ff1fe0f83f1fff0707ffffffff8000000000ffffff00f9ff907c1f3f901ffffffffffffe60181a0daffc03fffc1fffbfff83ffbf8000000003fc07c0007c07c
  | 1, 14 => 0xcc00c665706018c47c7fffe01fff000fffffffffffffffffffe0003ffffc003ff070787073c33e398e73380fffffffffe65700000000003e3fe03e3f0c18e1c7cc1c3fffc03ffe001c00000000000006000030200300062060
  | 1, 15 => 0xfffff8000fffff079fffe0001fe0ff0df1fc7f3dff8f8ccf8ca66a325c94aa0a00007f8003ffc6380073070ffffcc1cd66570000000001f9f9f9f9efcefef7bdeefec0003fc001ffe31c00398007fff807f83fc3fc1f07c3ff
  | 2, 0 => 0xfc0000ff07e06f83e0f06ffc00001fe0ff0df07c1f0dfc0003ffffe0003ff368003f8f8f878f8c3cc1c6718cc0c0000f0e0e0000c731c000e6000001fe0ff0df07c0001fc0003fc001ffe0c0003403400007f8003fffffe007fffc
  | 2, 1 => 0xfffff8000fffff198fe000001fe0000180600001cc7073fc735fffc0000000007000007f83c037c1f00007f0000ff0007ff8ffffffffffffffe1c1cf0cfffffffffcc0003fc0000003ff000003e0e007f8e03fff7fe607ff7f
  | 2, 2 => 0xf0e0e0000fffff000e60001fe000fff1fc001f81f00003fc03181fc1f0631ff180007800730238380e623e30000fffff8000fffff000fe0001e1ffc0001ffffe001fc0003ffffe00031cc70003980007f807c03c8000000000
  | 2, 3 => 0xfffffffffffff00000000000001fe018ffffff83188ffc0003fffc1ffe3fff83fe3fff80007f83fc360180703000000fffff8000f7bde000f638399839accae60181a0dac0003c0031e19c1806311f1ff80007f83ffffc1f07c37f
  | 2, 4 => 0xffff00000000000000fff01fffe000000001fffff88e038383ff839ffff1cc7399f98e0e7f8e6bfff9b46d6abebff0000ff07f86f8000f86fe3839fffffccaffffffaaffc000003fc00003e0f83e1bf8e00000e03303180606836b
  | 2, 5 => 0xfffffffffffffffc00ff8f801fffe01f00f20f83fffe03ffffffffe01e41fffc1e4000007fffffffc7fe007fc7c0000ff0007ff8f8000000f9fffffffe0fffc00000000000003fffff811fffffc003fffffe07fff023831ffe23e3
  | 2, 6 => 0xff0007ff8ffc00ff8e00001fe0000001ffffe001f3800003801fe1be0c03e1bf80007f8003ffc000000007c00e0ff00e007907c1c07901fffe01fe7ff0df07cff0dffffffffffffffcda36b55f580007ffffc03c7ffff83c7f
  | 2, 7 => 0xffff000000007000000070001fffe01f00f20e0380c203fffc000000003fffffe1807fff807f80003001ff80383ff00fffff8000ffffff86ffc1c00000000018e639cce000003ffffffffc00000003ff070007003c036398e733f3
  | 2, 8 => 0x3fff39fb80000000038000001fe0cc01f07c1a01fc03ffffffe01e7ffffc1e7f8000007ffc000001ff80003ff00c0ffc7fc7fe3f8fc7ffc1c1e1c1c00018e639ccfcffffc03ffe001c0006001c1ffffe07fff0238300c623e3
  | 2, 9 => 0xffff000007fff00000f8601c1c001c00f00d80601c0dcffffc03fc1fe1be0f83ffff80000000000007fe007fc000000c000c665706018d57c60001fe000fffdff801ffdfffffffffffffffe0f80003f80007f80000007fe007fc00
  | 2, 10 => 0xff0007ff8c7000000e00001fe000fff1ff831ffff38383c3839e19c0000000000e0e660e6b32b9b46d0006b1ce3331c2e62e314c5d2ed6000001c000001f0600001ffffffffffffffc00000003f80007ffffffff8000000000
  | 2, 11 => 0xffffff0007fffffc00ffff9fe0001fe0ff0df07c180dfc000300031811c1f07f1ff1ffff8000000007bdef7bb801c1c001c06606300c0d06d60001ffffffff000000000000003fc031fffff8063f1ff8000007f80000180600006b
  | 2, 12 => 0xffff000000000fffffe67000000000000001ff801ff1f00003fc001ffe3ff003fffe7fffe00063023ffffffffe3ffff000001fb8000003b8000001fffff0001fc7f0001fc0003ffffe0000da368000000007f8003ffc7fe007c07c
  | 2, 13 => 0xff0007ff8ffc00ff8fe000001c00ff01f0601f01fffffc000000003fafebf5c07fff8000000007fe6d7ff80ffff00ff07ffff83e0f86fe00007e0003f71f3800770700003fc031ffe3ff063fe3f8000007f83fc37c1f07c37f
  | 2, 14 => 0xff0007ffe00000000000001fe000fff00f8000f000000303ff1811ff8fe311ff80007ffffffff9c6718cc7fe0e0f0e0e7867c731c000e63838000000001fffffffe0003fc0003e00040007c00407f80007f83fc3781e07837b
  | 2, 15 => 0xc000c604700000000c6380000380cc0df0181a0dfc0003fc031ffff1c06399f9ffff807f9c003801f380380e00000e007806c0300e06e7fffe000000001fffc1ffc00000300031fffc18063fff1ffffe07fff0238000000000
  | 3, 0 => 0xff0007ff8ffc1fff9f8000000000ff01f0001f01fc0003fc001ffe3ff003fe307fffff807c03cffffffff8000ff00000000007c1f07901fffe01fffc00e007ff80f8ffc00000000003fffffe18000007ffffffff8300c623ff
  | 3, 1 => 0xe000ffffff806fffffe06fe0001fe000cca1ff801ff1f3fffc00000000300c0381807ffffffffffff9b46d0006b00ffff00ffff9ffc1fff9f80001fe00000f00f8000f003ffffff839fffc0000000007f80007f83fc37c1f07c37f
  | 3, 2 => 0xff0000ff07f86f83e0f86fffe3e01fe0ff0df1fc7f3dfffffc000000003fffffffc07f80007f83fc37c1f07037fffff00ff00000fffffffffe0001fe000fff1fffc1ffdfffffc000000003f8fe3f1c000007ffffc0007ffff80063
  | 3, 3 => 0xfffffffff00000000c7fffe01fff000e007fe0000f800003fc1fe1b00c0381bf80007f8003ffc1b4006a8680000ffe0e0000fffff000ffffffffffffffe6d1b5aae00707330735995c0000000007ffff87ff3ff38000000000
  | 3, 4 => 0xc0ffc0000fffff000fe00000000000000f83e0f203fffc03fc07e03e7f9cee0e0000007f830007c1f06007fffff00fff8007f9fff3bf3ffffe01fff000e0063800e0ffffffffffffe000000000000000000000000300c623e3
  | 3, 5 => 0xffffc0ffc7fc70000000001c1c1e1c1cf0cf80601c0dcffc0003fc1fe1be0f83ffff80000000030037c0006037f0000f000c606707018c67c60001fe000fff1ff801ff1f3fc0003fc1fe18c03000035ffff807ffc000001ff80383
  | 3, 6 => 0xfffffe006fffffc06fe383867c6533506d1b5aae53fc03fffffffffe0f83e1bf8000007f83fc3000000007ffffffffff8000ffffffff01fffe67fe73351f3fce770700000000000003e0000003e7f807ffffffff7fffffff7f
  | 3, 7 => 0xff0007ff8fffffffff8000001fff000e000000000ffffc03ffe001c00f9c000180007f806003c83e0c03c80ff0000e007f86f83e0f86fe000198018ccae0c03188fac7ffffc03e1fe41f07c7e407fff8000000007cff39dc00
  | 3, 8 => 0xff00c7ff9ffc18ff9f8000000000ff01ff801ff000000330001ff43ff003fe3e7fff800003fff83e0ffff8000000000000000000000000000000000000000001ffe000000000000003ff003fe3e00007f8003ffc7f4007e87c
  | 3, 9 => 0xfffff8000febfa000fffffe00000fffe00001ffe000003fc001ffe3ffffffe3fffff807ffc003801ff80380ffffff00fffff00000fff01fe0001fe0ff0c60181a0dac0003fc03f81fc1806311f1ffff9fff9c0007cff39dc1c
  | 3, 10 => 0xffffffffffffff000fffe0001fe0ff0df07c1f0dcc0003fc001ffe3ff003fe3e00007f8063fff8300c623ffffff000007fff00000e6701ffffffffffffe0c00188183fffc000000003fffffffc67f80007f83fc37c1f07c363
  | 3, 11 => 0xffffffffffffff83e0f8601c00001fe00001f07c1c0dfc0003fc03fffe7ff003fe3e00007f8003ffc7fe006207c0000000000000fffffffffe0039fe01f00a20f83e0a203ff8003fc1ff9fe0f83f9ff80007f8063fffffffffffff
  | 3, 12 => 0xff0000ff06606f83e0f86fe0001ffffff0c1fffffcc1ffffffffffffffc1f07c1e40007fff807c03c80000000000000fffffffffffc00ff8fe0001fe000fff000000001f3fc0000001fe1be0f83e1bfff80007f83fc37c1807c37f
  | 3, 13 => 0xffff000007fff0000000001fffe000000001fffffffffc0000000000003fffffffc00000000003fff8000000000ffe300ff2ff86f83e5f86fffffffffe7fff1f3fce770707c7fc38381e631cc70663980007f8063ffffc0007c37f
  | 3, 14 => 0xff00c7fffffc18fffc7fe3e01fe0ff3df07c1f3dfffffc03ffe001c00f800181807fff807f03f83e0fe3fe3ffff00fff800738fff19f1e00019801ac08e0d03588f8ffffcfffce7ee3e0f80e00e7ffffffffffff800007ff80
  | 3, 15 => 0xfffff8000300c0000d7fe0001fe0ff01f07c1f0dfc0003ffffe0003fffff11ffffff8000000007fffffff800000ff0007ff8fffe0ff8f801fffe01ffffe0f83e0f20003fffc03e01e73fcfcbe4a0000600063023fffffe23e3
  | 4, 0 => 0xff00ffffc7fffffff8ffffffe0001fe0fffdf07c1ffdfc000003fc1801be0f80003f8e0e660e6b32be4b9295414ffff000000000ffffffff380001fe000fff1ffe39fffff8383ff839ffffffc73ffff80007f80000007fe000007c
  | 4, 1 => 0xffffc0fffe047003ff00707fffe01fe0ff0df3fcff7dfffffffffffffffffffc000000006000600007ffff80063ffff00fff8007003fffff0601fffe01f00f20f83e0f203fffc03ffe001c18fff11c1fffffffffffff8000000000
  | 4, 2 => 0xff00c6047ffc18ffffe0001fe000fff000001ff0000000000000003fffffffffffffe07ffc003831ff803e3fffffffffff8600000000000001fffff0001ffffe771fffc0003fc1fe1be0f83e1bfffffff807c03c83e0f83c80
  | 4, 3 => 0xff00fffffff86f83e0f86fffe0000000ff0c00001f0c03fc0003fc1fe1bfffffe1bfff807ffffffc300000000000000ff0007ff8ffc00e60f9fffe000000001fffffff003fffc03fc1fe1bfffffffc00000600063fff8300c623e3
  | 4, 4 => 0xe3ffffe3f807907f3f07901fe0001fe0ff0dfffffffffc0000000000003e0f83e1bfff8e667febfebff5fd7ebff000000000604700000c47000001ffffffffe00000001cc000300031811c1806311f1807f9f801c01c00e0381c00
  | 4, 5 => 0xfffff8000fffff000fffffffffffc08e00000000000003fc0018103ff003fe3e0000000000000001ff80383ff0000ff06006f83e0f86fffffe01ffffffe007fe00e0c03fffc03e01e41f07c000000007ffffc0007fff00007f
  | 4, 6 => 0xffffff0007ff8ffffffff000001fe000fff000001ff1f00003fc03e01041f07c10407f807ffffffc37ffff8007f0000000000000fffffc470000000000000000c03188f8c0003fc001ffe01800310007000007003fc36018070373
  | 4, 7 => 0xff0007fffffc00ff8f800007e0003f7000000000000003fc001ffe0000030030007fff807c00003e0f83c800000ff0007ff8ffc00ff8fe0001e0018f0cf8e031ccfcc7c7c007c60000e338c66067fff9fff9cfdc7cff39dc00
  | 4, 8 => 0xfffff800000000000fffffe01fff0002007fe00203fffc03ffe001c1fffc1fc18000600063023ffffffffff0000fffff8079fffff000fe0001fe01f00f20f83e0f203ffffffffe01fc00ffc01c180007ffffffff800000007f
  | 4, 9 => 0xfffff8000fffff000fe0001fe000ff01ff801ff1f00003fc001ffe3fff9ffe3e7fff800003fff8000062380ffff000007fffffffffff000001fffff0001ffffe001ac0003fffc00003ffffc003f80007f8063ffc0000000000
  | 4, 10 => 0xc000c7fc7fe018fc7fffffe01fe700000000000003fffc00001fffce338fffc67f80007f83fc37cff3fdf7f0000ff0007ff8f8000f80000001fe000fff1ffe4bff1f00003fc001ffe01806311c07fff807f83fdf7c1f07df7f
  | 4, 11 => 0xc00007fc0ffc00ff8f9fe0001fe00001f07c0001fc0003fc001ffe3de003dc3c7fffff8063fffffffffffff0000ff00c7fffffc00ff8fe01fffe01f00f20c03008203fffcfffce7ee3e7f9c000e00007f8063ffc0300c00063
  | 4, 12 => 0xff00c0ffc7fc706018c47c6000180018c08e0c03188ffff00003f01fe1be0f03e1bf80007f8003ffc03000000600000c000c604706018fffc60001fffffff01ffffff01fc000003fc00003e0f83e03ffffffffffffffffe0c7ffff
  | 4, 13 => 0xcc1cd0000368da000d60001fffff0001ffffe001f3fffc03ffe001fffffc01c18000000003ffc000007fc000000fffffe040fffffc40fe00018001800820c03008203fc0003fc1fe1be0f83e03f80007f8003ffc7fe0c7ffff
  | 4, 14 => 0xff00000007900000079000001fffff0083ffffe083fc0003fc001fff80000301b180007f807c03c03e0f83c00ff00c0ffc7fc70000000000000001fe0ff0df07c1f0dfffc0003fc1fe1be0f83e1bf8000000000000000000007f
  | 4, 15 => 0xffff000007f8600000fff01fe01fffe0fffdf07c1f0dfffc0003fc07e03e0f80e00e00007ffffc0007ffffffc7fff00fffffffc7ffffffc7fe0001fe000fff00000000003fffc03ffe001c00ffc01ffffffff807c03f83e0f83f80
  | 5, 0 => 0xfffff8000fffff2a8fffffffffffffff8e639ccfcc000003fc00003e0f8301bf80006000630238000000063ff0000ff07f86f83e0f86f80001fe018c08e0c03188f8ffffc03fce000000ffc01c180007ffffc0007fe000007c
  | 5, 1 => 0xf0e0e6047c731cc47e7c1c1ffc1cffffff801ff1f3fc0333ff5fe1bfafebe1bf8e0e000e033031b46d6abeb1c1cff1cd7fffffcdafffffc1c1e1c1cf0ce0c03188f8c0000007000003e0300003f8000000e00000180600006b
  | 5, 2 => 0xffffff0007ff8ffc00ff8f9ffffffffffffffffffccfff8383fffffe19ffffff99fff0707ff073fff8000000000ffffcc1cd6657ffffffffd7ffc1e1ffcffcffe7f9fcffc03fffc03e01e41a06814407f80007f80003001f000303
  | 5, 3 => 0xff1cfffffffd7ffffffd7fe383800380ccae60181aafaf8380c3808608304c1088087ffff80003c307ffffffff0ffff000006006ffffffffc63e3e1e3e30f306118422023fffffffffffffffffffff58e0e7ffffffff8000000000
  | 5, 4 => 0x1c1cff1cd7fff368dad57fe3e3e1e3e30000719c6330338383c3ff9e19ffcff399ff8f8fe78fef3ef9f67deefef0000ffff00000fffe0000fe3839fe39fccfe6d1b5aafaf8383c3839ffff1cc73fff98e0e660e6b32b9b46d6ab80
  | 5, 5 => 0xe3e30000019a8000002a801ffc601fe0ff5df07c1f5dfc7073ffffe0003fffff55fffff00000000007f9fe7f380e0e0f0e0e7867c731ce67fe383980018ccae0c031aaf8c7073307340000da36b55f58000660e680007ffff8006b
  | 5, 6 => 0xffff00fff8007000da00707c1c1e7c1cf3df9ee39ddfdffc0003fc1fe1be0f8341bf8e0e660e6b32b8300c623e3ffffffffffffffe3f8fc7fffe3999ffaffae0000000003800003801e01be0c0381bfffff800003fc07ffffffffc
  | 5, 7 => 0xfffff0e0e7fffc731cfffe7c1c000000f0ce00001cce00707300031811cda36b55f1f1f1f9f1f7cf7e7b9ef77f7ffe300ff07f86f97e5faeffffffffffffff1ffffffffff838300031811f1cc7399f18000198000cd464a0015414
  | 5, 8 => 0xffff000000000ffffffff2801c1e001c00c20e0380c2000003c0001e183ff003fe387fffffffffffffff8e7ffff1c1c000000000368dad5701c60001c60330190640500538380000000003fffffffc0707ffff07fc3fe3f8ff3ff3
  | 5, 9 => 0xff00000007f80f83e0f86f800019839ac08e6d1b588faffc03fffc1fff80000000007ff0787ff3ff3e398e733f30000f00007860c7000e60e0380001fe00001f07c1a0dfc7073fffff995fffffc003f8e0e678fef32b9f67deabef
  | 5, 10 => 0x1c1cff1cfe65737cdfd57d7fe0001fe0f00df07c1f0dfffffffffffffff1c0039838000000700000060180000730000ffe0e7ff8fff1cff8fe000199ffa0001ffffe001fc000330001ff43fa003f43e0e0e660e6b32b980600006b
  | 5, 11 => 0xe0e0f3e3ef9efc731ce67ee0001fe018c08fff83188fff800303831e11f18c6391f98e00007f83fc3180606837f0000000000000368dad57d7c1c067c65304192e4a44050700300731991cd836351f5807199801401400a0281400
  | 5, 12 => 0x33e328000c972500028380001fe0ff0df07c1f0dfc7073fc001ffe3ff36bfffe7fffe67febfeb80000000001f1f0f1f18798380e01801838380038000006d1b5aafaf8f8c038c0660325c94aa0a0e0e660e6b32bffffffffff
  | 5, 13 => 0xe3e300e328000c97252a829fffffffffffff8e639cce03fc0303ff1ff1fe0f83e1bfff800000000007f1fc7e380fffffffffffffffffff86ffc7c600000000192e4a55003fc03fc001ffe3fff83ffbe0e7fff8e7f33f9be6febfeb
  | 5, 14 => 0xcc000665036800d50d00001fffffcca1fffffaa1fffffcfffce7ee00000000007f80600063023ff1fc7e3e30000fffffffffc97252a8ffc1c1e1c1cf0cf8e639fffcf8f83c38f9e79f3ccf3b9fbff800000000000000000000
  | 5, 15 => 0xff0000ff07f86fe3f8fc7ffffffffffffffffffffffffc7c7f3c7f79f7cda36b55f5fe7e7ffffff3bffffffbbff0000ff1cd0000fffff000fffe3999ffaffaff07c1f0dfc000003fc1e003e0f83803f80707f807c03083e0f83080
  | 6, 0 => 0xc00007fc0fe000fc0f9fe3e01fe3ff0df07c7f0dffffff30735995cda36b55f5fffffffffffffffff07ff7f0000000000000c97252a829fffffe39afffe0000000003fffffffffffff1cc7000398e0e060e083081846108808
  | 6, 1 => 0xfffff0ffe7fe7fffffffffe0001e1c1cf0ce00000001cfff8003fc1fe1bfcff3f9ffff800000030037c1f07c363ff00ccff07fd6febe0fd6fffe3801fe0ffaff07c1fafff8383fffffffff1cc7399ff80007ffffc0007f9fe0007f
  | 6, 2 => 0xe0e0f0e0e7867fff1cfffe7ffffffffffffff0001f01f38ffffc03e67e41f07cbe4070700070700038018e00383fffff0e0e0000ffffffffe6380001fe0cc0df07c0001fc00733003401441a06814407fff800003fff800006ab80
  | 6, 3 => 0xffff000000000fff1cfff00380001fe0cc0c60181a0dac007330035815c1a06b15f1ffffe07fe3fe3ffffffffff0000c000c6047ffc18fffc6000000000000000000000038f8ccf8ca66a00000000007071f9f077c37e3b8ef37f3
  | 6, 4 => 0x1c1cccffd6657febfad57fe3e3f9839accae7d9f7bbfaffc0003fc1fe1b00c000039ff80000e03fc37c1f07c37f001cff00d007907c1a079000001ffc1c0001ffe38001fffc73ffff5fffffffebffffffff800e033037fffffffeb
  | 6, 5 => 0xf0e0e786706018c47e6000180018c08e6d1b5aafaffffc000000003fffff55c07fffffffffffffffffffc7fe0e0ffffff867c731ce67e63e3ffe3e3fff0719c633033ffffffffffe1bfffffffff8e0e0000000007fe6d7ff80
  | 6, 6 => 0xff00001c06606f83e0f86d63839fe39accafff9b5aaffc000000030001c0006001c1ffffe60e6bfff9b46d7ffebff1ccc1cd6657febfafd7d63839fffffccae6d1b5aafac0003fc001e183ff003983e0f8f878f8c3cc1c6718000c
  | 6, 7 => 0x1c1c00000665700000d5701c7c7e7c7df3df8e639ccfcf8383c3839ff9ffcc73f9fff0707ff073c3fe3f8e73ff3ffff000000000003ff00701fffe000000001ff801ff003fc0003fc1fe1be0003e03e0e0e078e083cc1c6610cc0c
  | 6, 8 => 0x1f1f001f18000000e3000003839ffffffffe6d1b5aaffc000330735995c000000035800019f194cd40000000014ff00c0ff07fc6fe3e0fc6ffffffffffffffffffff88fff8383fffffffffffffffffffffffe7e7bf3bfffffffffb
  | 6, 9 => 0xe3e3f0e0e79efc731ceefe7ffffe1c1cf0cffffffffe000003fc00000000000000007fffffffffffffbdef7bbfbe0e0f0e0e7867fffffe67e60001e1ffc0001fe7f8001fc7c70307c41e40e238864067fffff80000007ffffffffc
  | 6, 10 => 0xff00ffff07ffeffc00ff8f9f9f9fff9efffffffbdffffc000300731811cd836311f5ff80007f83fc37fff07ff7fe0e0f0e0e7867c7f1fe7fe7c7c7e1c1cf0cf9ee7bddfcf8383c3839e19f3dcf7bbfbffffe000030207fffffffe0
  | 6, 11 => 0xc00006040ffc00ff8c038399839afffe6d1b5aafac707330735995cda36b55f5ff807fff83fc37fff07c37fffffffffffffffebfafd7ffffffffc1cfffffffffffffc0003fc0018103ff003103e7fffffff83fff7fffffffff
  | 6, 12 => 0xe3e330e021820c97252a8203e3f983fbccae6d1f7aafaffffffffffffffff003fe007ffffffffffffffffffffffffffffffffffffffffffff9c7c667c65335192e4a550000000000000003ff00000007ffe7e7ffbffbffdff7fbff
  | 6, 13 => 0xc0ffc0000fe3f8000fffe0181ff8ff0dfc7f1f0dfffffffffff995ffffffffff80007f8003fc07fe007c07cfffffffffe047fffffffffffffffe000fff00000000003ffff00031811ffffffffc07ffffffffffffffe000007c
  | 6, 14 => 0xe0e0f0e0e7867ffffffffffffc1ffffcffffffff9ffffc7c7c000001e600000066007fffe000600007fffffffe3ff00000000000fffe0ffe01fffffffffffffffffffff8c7c73307f59f5cfa3eb75f78e0e0000000007ffffeab80
  | 6, 15 => 0xff1cd0000ffcda000ffffffffffffffffffffaaffffffffffffffff00c0381b98f8f8000000001c6718cc00fffff0e0e7867c731ce67e7c1c1fe000fff1ffe39ffff3fc7003fc1fe1bfafebf5fffff0787ff3ff3fc1f07c37f
  | 7, 0 => 0x1c1ccc1cd6657ffcdafffd7ffc1fffffffcfffffffcffc707000734001c0036801c1f0007ff003fff7ff807ff7fe0e0ffffff867fffff000ffffff98000cca1ffffffffa000003c7c60000e338c00067f80787ff3fc37f9fe7c37f
  | 7, 1 => 0x1c1c0000000001ffe39ffe03fc03c3fc1ff9bfcf83f9bf80000000000006398e733f3ffffccffd7fd7fffffffffffffffffffffffff9b5ffffc7c7c3c7c61e600000000007f8e0000000007f5fd7eb80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x920055ff42a82fa3e8402ff6d6dfffffd58ffffff88ffdb5b7fdb71fffeb7042ff6f7fffd5495eabeffffffffa1fffffffffffffadeb7bfdbdffff55257aafbfffffffe84000155b50aa0be852100bffffffffffffffd6f5bdfede
  | 0, 1 => 0x9292fffffaa82adeb7000bd2525fffff5505ffffe805fdb5b6a802155f7ff563ffd0fffffffffffffd6f5bdfede9292fffffaa82fffff402fffe00abfe8ff0df47d1f0dfdb5b7fdb71ffffff563ffffffffd5495eabed6f5bdfe80
  | 0, 2 => 0x556d42a8200000000bcda00aada8ff0df4291f0dfe4a4bffffeaa0bffffd00bfb6b6ffb6e3fffffeac7ffff9292fffffaa82fffff402fffe00abfe8ff0df47d1f0dfe4a4957fdeaa0be8fbd00bfffffd5495eabeffffffffa1
  | 0, 3 => 0x6d6dff6dc7fffffd58fffffffff55257aafbfffffffe84000155b50aa0be852100bf9212601263023ab0ac623e3ff0055ff47f86fa3e8f86ff2524012470000a47de80485b40155b51fe1be8523e1bfffffd5495eabeffffffffa1
  | 0, 4 => 0x9292009238000002a700000dadbfedb8ffffffab1ffffdb5b40000155f400002ff407fffd5495eabeffffffffa19292aa92b8000fffff40243fffffffffffff5bd6f7fb7803fea802e01e41705c1e4000007fb6e15417feac2017f
  | 0, 5 => 0xff0055ff47f86fa3e8f86fedadbfedb8ffffffab1ffffffffeaa4af55f7fffffffd0ff802affa3fc3541505c25e6d6d556d47ffffa148fffff2400abfe85505f47d0805fdb5b7fdb71ffffff563ffffc9497ffffd5417ffffa017f
  | 0, 6 => 0xffffffffffffffffffffffedada00000aafa000017fa02dadbfffffab1eb7ade116f7f80004902a827d1f47c321fffffffffffffadeb7bfdbdfffffffffffff5bd6f7fb7bffffffffffffffffffffffffffd5495eabeffffffffa1
  | 0, 7 => 0x9292fffffaa82fffff402fe9293fe920fff1ff801ff1f24a4bffffeaa0bffffd00bfc9497ffffd5417ffffa017fffffffffffffffffffffffedadbfedb8ffffffab1ffffc000155b50aa0800000002f36b6ffb6e3fffffeac7ffff
  | 0, 8 => 0x4949ff4907ff8adc00bf8b92525fffff5505ffffe805fe4a480248e000000a9c000024a4ffa483ffc7fe007fc7c2424c024c604756158c47c6dadbfedb8ffffff821ffbfb6f6fff6efffe3ffffffebeb6ffd5005eabe82e0bdfe80
  | 0, 9 => 0x9292aa92b8000fffff40243ffffffb77fffbfffffffff52527fd241ffe3ff003fe3e7fffffeddfffefffffffffddbdbaa92bd578fffffffa432525fffff5505ffffe805fc909000910001c00000014149497ffffd5417ffffa017f
  | 0, 10 => 0xff6dc2a82ffd58402fffedaabfe8fffff47d1ffffe480157fd0aa0be8fa100bfa4edffa4dfffc7fe0bffc7c6d6dff6dc7fffffd58fffff7c00abfe8dd0df47d1a0dfedad802dbe001c00ffc01c1c936aaffa157dfd1f423dff
  | 0, 11 => 0x4949554907ff8fa000ff8f8484880488c08ea429188f8e4a4bffffeaa0bffffd00bfc9497ffffd5417ffffa017fff0055ff47f86fa3e8f86fe01ff5401700f2afabe8f6840000000000001485210090ededffffffffd7ffffffd7f
  | 0, 12 => 0x240040244600652148c06c7ffffffffffffffffffffffe4a49fffdeaa0beffbd00bfeded9fed9cfdc54f539dc1cffffaa92bd57dffffffff42484980498c08eac2b188f8fffffffffffffffffffffffb6b6d50042abeffeac7ffa1
  | 0, 13 => 0xfffffffffffffadeb7bfdbd6d6dfffffd58ffffff88fff9393c3939e19f5cd7399f9ffffd5495eabeffffffffa1dbdbffffffffafffffffafe484980498c08eac2b188f8e4a48ff6ce2a02a7a9c000e7ffffffffffffffffffffff
  | 0, 14 => 0x6d6dff6dc7fffffd58ffffe9293fe920fff15ba917f574000000000000000000000036b6ffb6e3fffffeac7ffffff9255ff7ff86fa3eff86fedada00000aafaa4291ffe8403fea802e01e55f57d1ed0b6b6e01263abfab0ac7ffe3
  | 0, 15 => 0x4949ff4907ff8adc00bf8b9fe00abfe8ff0df47d1f0dfdb5b40000155f400002ff4036b6aab6a3fff800005fede00ffaa00b807905c1707900dadbfedb8ffffffab1ffffc0000000000001485210090ffffd5495eabeffffffffa1
  | 1, 0 => 0xffffaa92bd57dadeb7bfd00484980498c08e0802108b0a4a4957fdeaa0be8fbd00bffffff55b7fabfd6f5bdfec26d6d556d47ffffa148ffffffe00abfe8ff0d505417097bffffffffffffffffffffffff802affa3fc37d1f47c37f
  | 1, 1 => 0xffaa00b807905c1707900fa00aafa8ff0df4391f0dfc9093fd240aa17ff001017e5b002affa35437d1f46037f9292c0923e040562a7c40c0db2554017aa080b82f70803fffeaa4af55f7fffffffd09e1e661e6b32bbb4ed6abeb
  | 1, 2 => 0x6d6d00000557d52148fff4201255401700000b82e0000003fffdb7eabec1705c1e6f121260126302382008422c2ff0055ff47f86fa3e8f86fedadbfedb8ffffffab1fffffffffebdbff5feb7adeff697f802affa3fc37d1f47c37f
  | 1, 3 => 0xdbdbffdbbfff8adeb7bf8b80000aada85504a4290805fc00010091080094852100b1ededffeddfffc7ffffffd7dffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd5495eabeffffffffa1
  | 1, 4 => 0x2424954984ac556158c477a9293fe920fff1ff801ff1f3fc0157fd1fe1be8fa3e1bf80002ab6a1541000000005e4949ff4907ff8ffc00ff8f92400abfe855055054000178936da891f80f94f53f0fb1a4a4ffa483ffc7fe007fc7c
  | 1, 5 => 0xfffffffffffffffffffffff2525fffff5505ffffe805ffffffffffffffffffffffffa4a4d51222abd7fe007fc22ffffffffffffffffffffffe484900010808aac2b188e87ffffffffffffffffffffffdb002affa35437d1f46037f
  | 1, 6 => 0x556d42a8200000000bdffffffffffffffffffffffdb5b7fdb71ffffff563ffff9212601263023ab0ac623e36d6dff6dc7fffffd58fffff2525fffff5505ffffe805fdb5b7fdb71ffffff563ffffb6b6800002abe800005fe80
  | 1, 7 => 0xfffffffffffffffffffffff2525fffff55055bd6e0017801b6a802001e4170401e4036b6ffb6e3fffffeac7ffffdbdbffffffffafffffffaffb7b7ffb77fff1ffd6fff1f1f40155f51fe1be8723e1bfc9497ffffd5417ffffa017f
  | 1, 8 => 0xc024c200256158402c6dadbfedb8ffffffab1ffffd2527fd241ffe3ff003fe3e7ffffffffffffffffffffff6d6dd56dc7fff56158fffffb600abfe8ff05f47d1f05fc909300931811d5856311f1807fffb6fd57d82e0b83cde
  | 1, 9 => 0x2424c024c604756158c47c7fe0001240aa09f47d1f0c864800024800003e8fa1009092002ab6a3543290a46037fffffeab6ff57fffffffffc69293fe920fff1ff801ff1f3dbdbfffffeb9eb7ade996f36b6ffb6e3fffffeac7ffff
  | 1, 10 => 0xff0055ff47f86fa3e8f86fffe00abfe8ff0df47d1f0dfc92dba893f811d5f57f11f1a4a4e01261a9d2b0ac3dd630000556d42a8252148402fe936caa937ff03f402ff03f3fe4bffffffe1bfffffe1bfb6b6ffb6e3fffffeac7ffff
  | 1, 11 => 0xff6dffffc7fffffff8ffffedadbfedb8ffffffab1ffffe4bfeaa4ae01e417adc1e407f802affa3fc37d1f47c37f6d6d556d47fff00000bfdbdb600abfe8ff05f47d1f05fc0000000000001485210090db5b755b7f023fffffe23e3
  | 1, 12 => 0xffffaa92bd57dffffffff42585998598ccaeed2b1aafafd80157fd1ea1be8fa381bffb002affa3d437d1f47037f9292fffffaa82fffff402fe0000000000000a429080487ffffffffffffffffffffffa4a4ffa483ffc56e005fc5c
  | 1, 13 => 0x4949ff4907ff8ffc00ff8f9c8c8a1c88f0cfa4691ccfcffc9157fd1ff1fe8fa3f1fffffffffffffffd6f5bdfede49ffaa00b957905c173f901ffffffffffffffffffffffffd27fffd1fffbfffa3ffbfa4802aa483fc07d0007c07c
  | 1, 14 => 0x2c2ccc2cc665776958d57d76d6c016df000ea47fe80e8ffffffffffffffffffffffff272787273c33eb9ae733f3fffffffffffffadeb7bfdbca4a5e0a43f0c1ae147cc1c2dad802dbe001c00adc014100006000030202b00062060
  | 1, 15 => 0x9292fffffaa82fffff402fffe00abfe8ff0df47d1f0dff0f0ccf0ca66a225894aa0a24a4ffa483ffc7fe007fc7cffffeebeff77fadeb7bfd95f9f9f9f9efcefef7bdeefed2527fd241ffe3ff003fe3e7f922affa3fc3fd1f47c3ff
  | 2, 0 => 0xfe0055ff47e86fa3e8f06fffe00abfe8ff0df47d1f0dfe4a4bffffeaa0bffffd00bf8d8d878d8c3cc146518cc0c8080f0e4e2802d735c402e72400abfe85505f47d0805fd2527fd241ffe3ff003fe3e36b6ffa483ffeffe007fefc
  | 2, 1 => 0x9292fffffaa82fffff402ff2400abfe85505f47d0805fdf5f7fdf75fffeb724aff6f7b002affa3d437d1f47037f4949ff4907ff8ffd48ffafbfffff5edffaffffffffffcc0003fd240aa03ff001003e3ea4ffbea3fff7fee47ff7f
  | 2, 2 => 0x9292faf6fa802fffff402e69293fe920fff1ff801ff1f091b7a893181fd5f5631ff19252701273023ab8ae623e39292fffffaa82fffff402ff2525fffff5505ffffe805fe4a4bffffeaa0bffffd00bf80000000000000000000000
  | 2, 3 => 0xfffffffffffffadeb7bfdbcdadbfedb8ffffffab1fffff6d27fffd1ffebfffa3febfff802affa3fc37d1f47c37f9292fffffaa82fffff402fe78799879accaeed3b5aafad9193c1931e19f5c56399f9ff802affa3fc37d1f47c37f
  | 2, 4 => 0x6d6d00000557d00000bfd01ffff55257aafbfffffffe87b7b7ffb79ffffffd73ffffbebeffbeebfffffeed7ffffff0055ff47f86fa3e8f86ff7d7dfffffddaffffffaaffe480157fd0aa0be8fa100bf9e00221e23303390e46836b
  | 2, 5 => 0xfffffffffffffffeb7ffdfc01ff5401700f20b82e0f2024bfeaa4ae01e417adc1e406dedffffffffd7ff5bffc7e4949ff4907ff8ffc00ff8f9fffffffffffff5bd6f7fb7adadbfffffab1ffffff11ffdb5b605b7f023ab1ffe23e3
  | 2, 6 => 0x4949ff4907ff8ffc00ff8f92525ffb775501ffffe805f7b40157b51fe1be8d23e1bfa4a4ffa483ffc56e005fc5c00edaa00a007905c1407901ff24abfefff0df47dff0dffffffffffffffffffffffffc96dfffffd57d7ffffa3d7f
  | 2, 7 => 0x2424000000005000000050001ff5401700f20b82e0f203fffeaa4af55f7fffffffd0db5b005b7c003801ff80383ff92fffffff86ffffff86ffc9c941014a0cbae6b9cce84000155b50aa0800000002f7272787273c33eb9ae733f3
  | 2, 8 => 0x154900a8000000000393400abfe8dd05f47d1a05fe4bffffffeabefffffd1effc949005b7c001001ff80103ff24d5ffc7fc7fe3f8fc7ffc9c9e1c9cf0cfae6b9ccfcedad802dbe001c00ffc01c1db5b605b7f023ab1ffe23e3
  | 2, 9 => 0x6d6d00000557d00000bfd01c9c9e1c9cf0cfae6b9ccfcffdb557fd1ffffe8fa3ffffa4a4d50002abc7fe007fc202c2cc024c645756158d57c6da93feda8fffdffa91ffdffffffffffffffffffffffffa4a4ffa483ffc7fe007fc7c
  | 2, 10 => 0x4949ff4907ff8ffc00ff8f8dadbfe930fffbffab1ffff79393c3939e19e1485299691e1e661e6b32bbb4ed6abeb3cc3663c6e62e735cdd2ed70000abda85505f4690805ffffffffffffffeb7adeff6f00002ab6a1541000000005e
  | 2, 11 => 0x6d6dff4907ffdffc00ffdf9fe00abfe8ff0df47d1f0dfc909300931811d5856311f1ffffd5495eabeffffffffa13c3ccc3cd6657769dad57d7b7b7ffffffff55bd6f7f179b5b7fdb71ffffff563ffffc9002affa15417d1f42017f
  | 2, 12 => 0xffffaa92bd57dffffffff420000000000000a4000800812527fd241ffe3ff003fe3e7ffff55b7fabfffffffffe34949000001538000003b8012525fffff5505ffffe805fe4a4bffffeaa0bffffd00bfa4a4ffa483ffc7fe007fc7c
  | 2, 13 => 0x4949ff4907ff8ffc00ff8f99200abda8ff05f4691f05fffffeaa4af55f7fffffffd0ffffd5495eabeffffffffa1ff6d55ff47ffffa3e8ffffe92927e9203f7153800770712527fdb71ffebff563febfff802affa3fc37d1f47c37f
  | 2, 14 => 0x6d49ff6d47ffeadc00bfcbc9293fe920fff15b8017f172d89357ff1ab1ff8fe311ff80002ab6a1541000000005ee4e4f0e4e7867d735ce67e7ffff55257aafbfffffffe8402d80002e00040005c00407f802affa3fc37d1f47c37f
  | 2, 15 => 0x40244200200000000847800aafa8dd0df4391a0dfdb5b7fdb71ffffff563ffffdb5b00491c0028015380280e40050e447806d2348e06e7ffff55257aafbfffffffe85b5b700931d5fd58563fff1db5b605b7f0238215bc22c2
  | 3, 0 => 0x4949ff4907ff8ffc00ff8f89200aada8ff05f4291f05fd2527fd241ffe3ff003fe3e7fffd5495eabeffffffffa100ffaa00b807905c17079016d6c816dfc00ea47ff80f8ffe4aaa4af5413fffffe19092126ab6e3563ab0ac623ff
  | 3, 1 => 0xf692ffffffa86fffffe06fe9293fe920fff1ff801ff1f3fffeaa4af55f7fffffffd0fffffffffffffffffffffff49ffff49bfff9ffc17ff9f800935400000f00b8000f003ffffffffffffeb7adeff6f7f802affa3fc37d1f47c37f
  | 3, 2 => 0xff49ffff47ffefffe8ffefffe36bffebff3df5fd7f3dfffffeaa4af55f7fffffffd0ff802affa3fc37d1f47c37fffffffffffffffffffffffe9293fe920fff1ffa91ff5f7fffeaa4af55f7fffffffd0c9497ffffd5417ffffa017f
  | 3, 3 => 0x556d42a8200000000bd6d6c016df000e007fe00e0f900157b51ea1b48d2381bfa4a4ffa483ffc7fe007fc7c9292fffffaa82fffff402ffffffffffffffffffffffffcf0f330f35995c9224a55657ffffffffffffd6f5bdfede
  | 3, 4 => 0x9292fffffaa82fffff402fe000000000000000000000036f6cff6ce7ee2a7a9cee0e49002affa35417d1f46017fb6b600b6f8007003ff007076d6c016df000e007fe00e0fffffffffffffeb7adeff6f0000000000000290a420121
  | 3, 5 => 0xfffffffffffffadeb7bfdbdc9c9e1c9cf0cfae6b9ccfcffc0157fd1fe1be8fa3e1bf92002ab6a35437d0a46037f2464e024c606757158c67c69293fe920fff1ff801ff1f3fc0157fd1fe1be8fa3e1bfdb5b005b7c003801ff80383
  | 3, 6 => 0xb692fffffea86fffffc06fe787932a3299aaed3b5aaed7fc0157fd1fe1be8fa3e1bf80002ab6a1541000000005efffffffffffffffffffffffa7a667a67335112d4e55050000155240aa03e8001003e7fedfffffffff7fffffff7f
  | 3, 7 => 0x4949ff4907ff8ffd48ffafa0000004880004000000000a4a4802d9e000800a9c00010036d5004003c82e0803c80ff0055ff47f86fa3e8f86fe484988598c48eac2b188fac27fea802e15e41705c7e406ded95491ca9c54f539dc00
  | 3, 8 => 0x496dff4987ff9ffc10ff9f89293fe920fff1ff801ff1f12527fd241ffe3ff003fe3e36b6800002abe800005fe809292aa92b8000adeb700000000000000000000000000012527fd241ffe3ff003fe3e24a4ffa483ffc7fe007fc7c
  | 3, 9 => 0x9292fffffaa82fffff402fedada00000aafa000017fa012527fd241ffe3ff523febedb5b005b7c003801ff803836d6d00000557d00000bfd01fe00abfe8ff0df47d1f0dfc909300931811d5856311f1eded9fed9cfdc54f539dc1c
  | 3, 10 => 0x9292fffffaa82fffff402fffe00abfe8ff0df47d1f0dfd2527fd241ffe3ff003fe3e12126ab6e3563ab0ac623ff6d6d00000557d00000bfd01fffffffffffffffd6fffbfbfffeaa4af55f7fffffffd0ff802affa3fc37d1f47c37f
  | 3, 11 => 0xfffffffffffffffffffffffec00abfe8f50df47d1c0dfd2527fd241ffe3ff003fe3e24a4ffa483ffc7fe007fc7c00000000000005214840242017d5401700a20b82e0a203fd9157fd1ff9fe8fa3f9ffb6b6ffb6e3fffffeac7ffff
  | 3, 12 => 0xff0055ff47f86fa3e8f86ffa5a5ffffff5c5fffffcc5ffffffffffffffeb7adeff6f007fd5005c03c82e0b83c804949ff6d47ffaffc00ff8fc0000aa92055000000000173fc0157fd1fe1be8fa3e1bfff802affa3fc37d1f47c37f
  | 3, 13 => 0x6d6d00000557d00000bfd01ffff55257aafbfffffffe84000000000000148521009080000000000000000000000ff8255ff6ff86fa3edf86ffb7b7ffb67fff15bd4f7f1722627c3938b46b5cd7166b9b6b6ffb6e3fffffeac7ffff
  | 3, 14 => 0x6d6dff6dc7fffffd58ffffffe12abfe8ff3df47d1f3dfedad802dbe001c00ffc01c1927ff5127f03fabeafe3fe3b6b600b6f8007003ff0070648699049ac08ead2b588f8f6f6cff6ce7ee2a7a9cee0e7ffffffffffffd6f5bdfede
  | 3, 15 => 0x9292fffffaa82fffff402fffe00abfe8ff0df47d1f0dfedadbfffffab1ffffff11ffffffd5495eabeffffffffa1db49ffdb07ff8fffe8ffafa01ff5401700f20b82e0f20003fea802e01e41705c1e405b5b755b7f023fffffe23e3
  | 4, 0 => 0xff6dffffc7fffffff8ffffffe92abfe8fffdf47d1ffdfed80157fd1aa1be8fa301bf9e1e661e6b32b924494aacaffffaa92bd57dffffffff429293fe920fff1ffa91ff5f7b7b7ffb79ffffffd73ffffa4a4ffa483ffc7fe007fc7c
  | 4, 1 => 0xb6b6c0b6fe047043ff84787ffb6fffefff7df7fdff7dffffffffffffffffffffffffc949755b7d0017ffffa0163b6b600b6f8007003ff0070601ff5401700f20b82e0f202dada02dbf011d58fff11d1fffffffffffffd6f5bdfede
  | 4, 2 => 0x6d6dff6dc7fffffd58ffffe9293fe920fff15b8017f1700000000000001485210090db5b605b7d003ab1ffa03e3fffffffffffffadeb7bfdbd2525fffff5505ffffe805fffc0157fd1fe1be8fa3e1bfffffd5495eabed6f5bdfe80
  | 4, 3 => 0xff92fffffff86ffffff86feda0000000aa080000170803fe4bffffffe1bfffffe1bfffc97ffffffc356f5bdc25e4949ff4907ff8ffc00ff8f9ffff55257aafbfffffffe87ffffffffffffffffffffff9212601263023ab0ac623e3
  | 4, 4 => 0x82ffaa82b807905e3707901fe00abfe8ff0df47d1f0dfc0000000000001485210090ff9e6effebfebff5fd7ebff242400000404500000845000000aada855040000000179b5b7a8931d5ffff563fff1806d95001c01c00e0381c00
  | 4, 5 => 0xdbdbffffffffafffffffafffffffffffffff5bd6f7fb792527fd241ffe3ff003fe3e0000000000000000a400101ff0055ff47f86fa3e8f86ff6d6c016df000e007fe00e0c03fea802e01e41705c1e4049497ffffd5417ffffa017f
  | 4, 6 => 0xffffffdbbfffdfffffffffa9292aa920fff0000017f17002daa802e01041705c10407fc97ffffffc37fffffc37fb6b6aa92bc045fffffc4742484980498c08eac2b188f8d2527fd241ffe3ff003fe3e76802af6a3fc37d1a47c37f
  | 4, 7 => 0x4949ff4907ff8ffc00ff8f892927e9203f7153800770712527fd241ffe3ff003fe3e007fd5005c03c82e0b83c804949ff6d47ffaffd48ffafec8c9e0c98f0cfae2b1ccfcc48480048600000028c00006ded9fed9cfdc54f539dc1c
  | 4, 8 => 0x556d42a8200000000bd256c0125700020056e00202dad802dbe001c00ffc01c19212601263023ab0ac623e39292fffffaa82fffff402fe00000000000000000000002dad802dbe001c00ffc01c180002ab6a1541000000005e
  | 4, 9 => 0x9292fffffaa82fffff402fe9293fe920fff1ff801ff1f12527fd241ffe3ff003fe3e36b6800002abe800005fe80ffffaa92bd57dffffffff432525fffff5505ffffe805fe4a4bffffeaa0bffffd00bfa4a4ffb6e3ffd56e085fc5e
  | 4, 10 => 0x6d24d56dc7fc7fe158fc7ff25240124700000054e00001b5b40000155f400002ff407f802affa3fc37d1f47c37f4949ff4907ff8ffc00ff8f89293fe920fff1ff801ff1f1b5b7fd261fff7ff563fffeffa4aaffa3fdf7d1f47df7f
  | 4, 11 => 0x4949ff4907ff8ffc00ff8f9fe00abfe8ff0df47d1f0dfd2527fd241ffe3ff003fe3e7ffffffffffffffffffffff4949ff6d47ffaffc00ff8fc01ff5401700f20b82e0f2036f6cff6ce7ee2a7a9cee0e24a4ffb6e3ffd7feac7fd7f
  | 4, 12 => 0xff24d5ffc7fc7fe3f8fc7fe484980498c08eac2b188f8ff40157f51fe1be8f23e1bfa4a4ffa483ffc7fe007fc7c2424c024c604756158c47c7b725fffffff05ffffff05ff6c0157fd1fe0be8fa3e0bffffffffffffffffffffffff
  | 4, 13 => 0x1010cc3cd2202769da402d72525fffff5505ffffe805fedadaaadbe001fffffd01d1a4a4800002abc000005fc009292fffffeac2fffffc42fe00490001000820802008203fc0157fd1fe1be8fa3e1bfa4a4ffa483ffc7fea47fd7d
  | 4, 14 => 0x6d0000000790000007901256dfffff5587ffffe887fdb527fdb51fffbff523ffbf806dd5005c03c02e0b83c00ff24d5ffc7fc7ac2b0bc5bc0000aada85504a4290805fffe4bffffffe1bfffffe1bf80000000000000000000000
  | 4, 15 => 0x6d6d00000557d00000bfd01fe93fffe8fffdfffd1ffdff6c00576c07e02a0a80e00e6dedffffffffd7ffffffd7fffb6fffffffc7ffffffc7fedadbfe930fffb5b8217fb72dad802dbe001c00ffc01c1927fd5005c03e82e0b83e80
  | 5, 0 => 0x9292fffffaa82fffff402ffffffffffffffffffffffffed80157fd1aa1be8fa301bf9212601263023ab0ac623e3ff0055ff47f86fa3e8f86fe4849fedb8d58fffab188ffe4a480248e000000fbc0080c9497ffffd5417ff5ba007e
  | 5, 1 => 0xa4a4f0e4e6847d735cc47e7dbdbffdbcffffffc29ffbfbfc4377ff5fe1bfafebe1bf9e1e661e6b32bbb4ed6abeb7d7dff7dd7fffffddafffffc9c9e1c9cf0cfae6b9ccfcc400155f50aa0be872100bf8800221e21101390e42016b
  | 5, 2 => 0xffffffdbbfffdffeb7ffdf9fffffffffffffffffffffffdbdbfffffeb9ffffff99fff6f6fff6f3fffd6f0a5fedeffffeebeff77fffffffffd7ffc9ebffcffcffe7f9fcffc03fea802e01e41705c1e405b00005b20003001f400303
  | 5, 3 => 0xffbefffffffd7ffffffd7fe785888788ccaee4391aafaf0300c300860820481088087ffffd695febefffffffff1ffffeab6ff57fffffffffc636361e3630f305194633033fffffffffffffffffffffffffffffffffffd6f5bdfede
  | 5, 4 => 0x3c3cdd7dd6ed7769dad57fe36361e3630f305194633033db93d7ff9eb9ffcff399ff9f9fe79fef3efbf6fdeefef9200ffff42a82fffe8402fe78799879accaeed3b5aafafb7b7c3939f5ff5cd73fff99e1e661e6b32bbb4ed6abeb
  | 5, 5 => 0x4141000001128000002a801fe82abfe8ff5df47d1f5dfefafbfffffbb5ffffff55fffff2504952ab2ff9fe7f3a1e4e4f0e4e7867d735ce67e6585980498c8aeac2b1aaf8cf0f330f35995dda76b55f5c949775f7d1017ffffa016b
  | 5, 6 => 0xb6b600b6f8007003ff00707cbcbe7cbcf3dfbeeb9ddfdffc0157fd1fe1be8fa3e1bf9e1e661e6b32bbb4ed6abebffffffffffffffffffffffffe79bbffaffaf595657ab7b900157b51ea1be8d2381bfffffffeddfffefffffffffd
  | 5, 7 => 0xededf0e4e7d7fd735cfffe6c8c800000a0ca000014ca00f0f320d35915dda76b55f1f3f3f9f3f7cf7efbbef77f7ffc377ff6ffaefb7edfaefffffffffffffffffffffffff939382939c19f5cd7399f1a0a099a080cd444a0015414
  | 5, 8 => 0xffffaa92bd57dffffffff4201c94001400c20a0280c2012527e9001f5e3ff003fe387ffffffffffffffffffffff3c3c881094455769dad574386002386033011044050053fffeaa4af55f7fffffffd0f27ffd727fc3febfaff3ff3
  | 5, 9 => 0xff0055db07f84fa3e8f86fa68699879ac48eed3b588faffd27fffd1fffab7a82ff2f7ff27afff3ff3ff9fe7f3ff4040f04007860d7000e60e17c00abfe8dd0df47d1a0dfefafbfffffbb5ffffff55ff9f1f679fef36bbf6fdeabef
  | 5, 10 => 0x3cbeee3cfe65777ddfd57d7fe00abfe8ff0df47d1f0dfffffffffffffffffadfff7f4000287221401691a420173c9c9ffede7ffafff5cffaff2525fffff5505ffffe805fd242375241ff43fa003f43e1e1e661e6b32bbb4ed6abeb
  | 5, 11 => 0xe4e4f1e5e78e7d735ce67ee4849fedb8d58fffab188fff909343931e11f58d6391f99e002abea3743390e46837f00000000000005214840243858467865314112c4a44050f09310f31991dd876351f5806191001401400a0281400
  | 5, 12 => 0x828233c3288808962500029fe00abfe8ff0df47d1f0dfdf5f7fd665fff7ff76bfffefffffffffffffd6f5bdfede1b1b0f1b1879828ca31981878799879accaeed3b5aafaf0f0ccf0ca66a225894aa0a1e1e661e6b32bbb4ed6abeb
  | 5, 13 => 0x82820082280000022500001ffffffffffffffffffffffffc9357ff1ff1ff8fe3f1ffff92404942aa2ff1fc7e3a1fffffffffffffffffffffff878645045225112c4a55003fd27ff6c1fff3fffa3ffbe9e7ff71e7f33fbbeefebfeb
  | 5, 14 => 0x808cc080665076800d50d13535fffffdda5fffffaa5ff6f6cff6ce7ee2a7a9cee0e7f92605b63aa3ff1fc7e3e30000556d42a8200000000bdc9c9e1c9cf0cfae6b9ccfcf9f93c79f9e79f7cdf3b9fbff80004902a82541505c200
  | 5, 15 => 0xff24d5ffc7fc7fe3f8fc7ffffffffffffffffffffffffcfcff3cff79f7dfb7ef77f7ff7f7ffffff7bffffffbbff9292fffffaa82fffff402fffe79bbffaffaffd7f5fafff480157fd1ea0be8fa380bf807b55005c03082e0b83080
  | 6, 0 => 0x4900d54907fc0fe000fc0f9fe24abfebff0df47d7f0dffffffbafbfddffffffffff5fffffffffffffffffffffff00000000000000000000001fffffffffffff5bd6f7fb7bffffffffffffffffffffff8c0c060c083081044108808
  | 6, 1 => 0xffffffffffffffffffffffe0000a0c885004000000014bff93d7ff9ff9ffcff3f9ffff80205b23a837d1f47c363ff08ddff47fd6febe8fd6fffe58abfe8ffaff47d1fafff9393d7b79eb9f5cd7399ffc9497ffffd5417ffffa017f
  | 6, 2 => 0xededfae4e7d7ffff5cfffe7fffffffffffffffd6fffbf907fea802e45e41705cbe405252005270003801ae00383fffffaf6ffd7fffffffffe77c00abfe8dd0df47d1a0dfc00f220024014412048144036b6800002abe800005fe80
  | 6, 3 => 0xffffaa92bd57dffffffff437c00abfe8dd0df47d1a0dfc90f320935815d5a56b15f1fffffffffffffffffffffff6d6dea24c757fffd58fffc6929354000aaf15b8017f0030f0ccf0ca66a225894aa0a7273f97277c37ebbaef37f3
  | 6, 4 => 0xbe3cddffd6ed7febfad57fe7e7f9c7dbcebefdbf7bbfaffc0157fd1fe1be8fa3e1bfff802affa3fc37d1f47c37f007daa009007905c12079010101ffdbc5505ffeb8805fffdf7ffff5fffffffebfffffffff75f7fbbfffffffffeb
  | 6, 5 => 0x2424d064c684756158c47e6484980498c08eac2b188f8ffffeaa4af55f7fffffffd0ffffffffffffffffffffffff6f6ffffffae7fffffe67feb6b7feb63fff15b9477f173ffffffffffffffffffffffbebed5084aabeffeed7ffa1
  | 6, 6 => 0xff0044be47706fa3e8f86d67879fefbaddafffbb5aaffc909000930001c0056001c1bebee61e6bbbfbb4ed7ffebff3cccbed7757febfafd7d77d7dfffffddaffffffaaffd0103fd241eb83ff003983e0d8d878d8c3cc146518cc0c
  | 6, 7 => 0x2c2c0000044550000095501cfcfe7cfdf3dfbeefbddfdfb793d7b79ff9ffcd73f9fff276fd7273c3febfae73ff3b6b60092b8005003ff00703ffff55257aafbffd6fffa83fc0157fd1fe1be8a83e13f0c8c878c883cc146410cc0c
  | 6, 8 => 0x1212001218000000a3000007879bafbaddaeed3b5aaffc000110b108808000000025000008a0804400000000014ff00d5ff47fc6fe3e8fc6fffffffffffffffffffffffffffffffffffffffffffffffffffff7f7ffbffffffffffb
  | 6, 9 => 0xe5e5f0e4e796fd735ceefe7fffff5edffaffffffffffcc0003fd240aa02b7000002e7fffffffffffffffffffffff6f6faf6ff867fffffe67e72501ebffc5505fe7f8805fc6c60346c41e40a228864067fffffeddfffefffffffffd
  | 6, 10 => 0xff49ffff47ffeffea0ffcfdfbfbfffbefffffffbdffffcd09310f31891dd876311f5ffa4ffffa3fff7fff47ff7fe4e4f0e4e7867d735ce67e7cfcfe5cddf2dfbeefbddfcf9393c3939e19f5cd7399f9fffff5495fabeffffffffe1
  | 6, 11 => 0x4949ea0007578ffc00ff8c078799879accaeed3b5aafaefafbbafbf995ffffff55f5ff807fffa3fc37fff47c37ffffffffffffffffffffffffffffffffffffffffffffffc0003fd241ab03ff003103e7ffffffffffffffffffffff
  | 6, 12 => 0xc3c332c229928896252a8207c7d987dbccaeed3f7aafaffffffffffffffffadfff7f7fffffffffffffffffffffffffffffffffffffffffffff878667865335112c4a550500002a80000003ff00100107ffe7efffbffbffdff7fbff
  | 6, 13 => 0x9200d5ffc2a82fe3f8402fffe01abff8ff0dfc7f1f0dffffffffffffffffffffffffa4807fa483fc07fe007c07cfffffffffffffffffffffffffffffb77fffb5bd6f7fb73ffffaadbfd5ffffffffff1ffffffffffffffff5bffefe
  | 6, 14 => 0xe4e4f0e4e7867d735ce67e7ffdbffffcffffffff9ffffc24240000014600000066007ffff55b7fabfffffffffe3ff49aa920557cfffe8ffe43ffffffffffffffffffffffcfcf334ff59f5dfa7eb75f7df5f55495e22afffffeaba1
  | 6, 15 => 0x1010ff7dd2a82ffdda402fffffffffffffffffffffffffffffffffffffffffffffff8d8d85090c28c146518cc00fffffaf6ffd7fffffffffe7dbdbff934fffbffeb9ffff7fcf377ff5ff5ffafebf5fffff27afff3ff3ff9fe7f3ff
  | 7, 0 => 0x7d7dee3cd777fffddafffd7ffedfffffffcfffffffcffcd0d000d34001c0076801c1f6a4fff6a3fff7ffa47ff7ff6f6ffffffae7fffffe67ffffffdd357eefbffffffffa448483c6c60a00a328c00067fc07afff3fc37f9fe7c37f
  | 7, 1 => 0x1dbdb55014aafbffeb9ffe87fd03d7fd1ff9bfcfa3f9bf8000000000000290a420121fffffffffffffffffffffffffffffffffffffffffffffc6c6c3c6c61e60a328c66067f9e44494aaaaff5fd7eba1
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 91 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 91 (i % 8)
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
  | 6 => 184
  | 7 => 460
  | 8 => 179
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0x4255889141ed8dba41c67b9d4166e4b840956540404a68d73f4703b73c609f2b3bca9f273bc6d6613ad129553a7efe6a38ee78973662344c34ff7c91340dfc6033ebe16031d5528f30c7179c2fac031f2cce67d029d444ed29d1f33d2824784127d0e66f25b0080b25aa7a6623b6e1ba2359fd45233af722224aeefb222b92601f2b81521e2d045a1dfb976e1d81b4331cbeba001c6ac5251b2ee2491a2f51451a049e2f1902c9631873365c155b73c91415007713d6401c132724e712cc181c12b58a6112836710121c68650fff061c0f53e3df0cba8d700cae7aed0c9f47c80b2684ba09c8166109784a48092e4d9707cc3bbf07879fed04e0013601748fd0
  | 6, 1 => 0xa96e05a9a8f6f390a5f27a9aa3fff58fa36d74d1a1795c2ca0bc88af9f554fc99e30a0099d7d8d759a93dfd598e48e94983da39993455fb6933c837a92fc241c92e32ffc92b1cd1c8b75c99d8af4fa3f86e1de1b85369dbf84d4cdec83555c0e8344559f8007adf879bf23c678dd72f676a391bb757006ee744efcae7365936273635a6c6ee2ae096e6a23896e20e48e6c9f88616ae504ab6a751fc7694fae93648796bc63718b1f5dca129c5d7dd6935c6a7c075c38cc4a5a7a1e6b58b77139584d19bd5712125f56c5509955aafffb5580e7885515ed1b5483f57753d5f6fe53cd1a225386e24f5066f54d4d376966490f17c148df4d2d468fa783462ec78e
  | 6, 2 => 0xffe5b52fffa850b3ff474cd5fb2db031fa01a82df9748282f67a7facf3d5049df114375ff02c5e96ef4a0703eed712c4ee8ff454eda829b5ecf0d34feaa8c36fea1111ede8534829e654bb7ae548a8e1e2cc8dfde227e5b4e1ab0c43e0e2b996df5cdb1ede507814dbc8c1aada415f24da30ca5dd99360abd8acaa62d537dd35d3f6416ad2be05b4d0f7405dcdc978a2cce8bde8ccae789acc2b54f2c98ef43ec812f23ec6777a88c6616e53c5b4aaa9c184400ec0c5ed4fbfe0b08fbdce25a4bcdf98adbbf76b8abb980394b41a3a69b3449aa5b1b2af90b05ec419af90737e
  | 7, 0 => 0x169622a11677a17616368bbc15e7beba146ac20b143d22131416aabb13ecef1313c5c67013bc826f124f981e12344f221221086011ed677b1130462f10c14a9310967d651069f2810fd0eae90facef040f3ad1d20f2023d90e5f34850db22c3a0d9a56f70cff68d80cbe7aec0ca87f650c7697f70c0222b40bfedf310b9cd77b0b802fe30b20270b0aea45ef0ae22cb80a9d55300a43a2c80966f608091783d607ffdc3107c4f17b065ed0da061b55f705d3068805adbcb604bc78390472acc6044cf92903a89988039d8bc80399da280320e63702f837d302c47006029867730285c8da01c1d4af01c0a2e700ddacaa008d077d00605906005fcfe3002bd691
  | 7, 1 => 0x32f7a626327e91ab3272b14032607e9c31e4291430fdb5983029ed1b2f2ce4cc2e51cea52e17c79a2df7d7e62db8c1c32d8fa4172d6bd8602d3c4e342d0d19992d0125432cd3970b2ccc94c92bb7946e2baa47172ba14e5f2b9b32122ac0ddcb2aafe87f2a97ccdf29539c7b28a59e02288d48cd27b71d74279a9358279654aa26bde4b6260f2fa525e1be8e25b8ea7e24b2ba812465667b2464766323d66c012398168023087ec122e324e621d7624f2161c55120e552502086e9f01e99ebb21e41b2d41dd37b561cef15081cd9d5571cadccc41c9b82401bcad3701b5428471a74c35919f698881838238b17c6f8dc17bf34b4175808f017252f9516e7bec5
  | 7, 2 => 0x517d03ef51133db95105728150f67dc1508cb812503fd8fd4fe661fa4fdc9dd44f794c924f73a01a4f29e0d14e1cfbd54deb8f024ddd2f934dda79054d5727714ccfb0684c999c884c76b6584b81d44b4b4f885c4a3fadf2495d7fa149597aea491ea3b24843f1aa47f532794764b0df449cab7f44904b1443c3903843c02be1421dfd1941e3be1f41c9edef4142a8e640cfa0e04084be1e407c882140383abf3efaae843e7c5ddf3e06d4c33dda2b833da231ab3d7fd1de3d79f0be3d6746f53cf1a6fe3caadeff3be9cdba3b56b80b3aef2e743a333ad639573dc0393eacb737740d64375c31ee3720725736d49c3a36c340c735d32f5834fd8f94341521d8
  | 7, 3 => 0x6e056f4a6d9071996d5aa46c6cb4bfe26c125dab6b78404b6afe209f6a73980168b22b446899fba0681506ba67d40c3f6769073667536c9b67019dd064e7d4c564c9de6564c70bfb63ea43a363e0daa362feb19d62ccf2c4629bae856274d6bf617e618d6107235260fd27c85f58cc9f5ef28c9d5e7703d75d81b6995d384a345ca815a85be9bf4c5bb1851f5b956cea5aa9b1995a85d80d5a659f5159b50b9858b6eb94588dd5fc584ff6c55815251d57b394f0577cac4656e883d356a5ccac55d0870855cf1240558bea725529bc29550a335a54d8d7de548979ee5476faa353f4d42853e2c52953bf626a535ab97552b0354c5243579d51c743a151b27c0b
  | 7, 4 => 0x8f42a3bd8e59410e8e13ba918d86b0a18d31ab898d03730c8c1c3a878b72dc828b64c9e78b518bd38b313f378aac88d48a6c67b38a31b5208a09ebf989e1cbbf881d97e087f8a546876543ae86d79ddc86a7c7fb8698f62585966c7e857a9b80854bebae84601a8283b5fb2483b3d1098389f4fc82f6cf8d82af60f181f16497816145a28146080f7f6e3ca77f34ac6f7f16c98d7e09bf007ddf8e827d6d98b07b87862a7b694c667b2df68d7a7d51517a07dea079a807f87920274f78df8a7778d1f4b478273e6277cf2def758df98c74c31e3374a16c39746f70fc744b2fc6741eb359724d3479709007b36f61bd9c6f57ddfd6f2616a76ef8c2376e41797c
  | 7, 5 => 0xbc6a13d8bb8d5eefbb892955bb24627ebac9d606b7dc52c9b79c3501b78e6097b777c4cfb6b87180b69d1d95b67ab347b5a4d64fb4dfba77b4d43015b3bc974bb38e477eb28eac9cb011af5caf18598aae42d19aacf61d51ac645fd4ac013418ac004ad6ab8d39dcaa2adcf2a95aa311a89574a1a7d16fdaa6665f46a642e238a63c2308a616e4bfa36dbfe0a2991fa6a2100302a11191f49ee8402f9dbfc3e49d94ea5e9ce7d7389cb58dde9ba45ba499e8769b9983301d9791fc0b9751a6df97033c9d960e62e595dcf3a895100f30941c9e3293d61521929de6e291bc48de919ca98d913e13e590eeab1490ccaa019067aa98901edd42901d9a778f7a7b72
  | 7, 6 => 0xf0c94cbff09ba2f8f0231878efd9d97dee9f484bee587d50edc4ae98ec8fcaccebf8487beb28e637e8e4a77be7f6cbebe6ec0f69e6e9c486e604c103e58bbf71e52a800ee4cead20e48c223be463942de3c547c2e107de7edff62bbedfa6d682de2370f6ddf1c139dc450630dc3c0e65db57c61ada706628d8ec1a34d87e4588d833a1aad739dc77d720df28d6cee20ad64436d4d52fafa0d4d7b492d3c64810d3b0f850d2cf5a4ccffc8818ce442986cdd53e1bcd2f4bf5cc77db55cc6645b8cba9652fc88dd324c7a849aac444f3fac3a682a9c3613a05c35f9b58c277d0b9c24e5a2fc20dd4c9c14785d5c0b3ed53bee0b8f1be3d9a8dbe31eb63bd22ef2d
  | 7, 7 => 0xff897d3bfda27ac9fa7a216afa195623f8bae7d6f5a6ed2ef5158d84f4ad077ef40ccddff2eaf353f1d55635f18e6104
  | 8, 0 => 0x3958a0f338e13390378e462f375cae6736b8da2f3674907335758c3a353ad8eb31cd2cc231caa44b315793512eaf12402e4d59812e1d54c32dbc729b2d8692982d35ae4d2b6edaf12aa02e0c29d9da5e29bd37e229a87ee2298a64c9281f543527fbd72724ebbc0224b5eed523c8f7f12337f35b1f233dd1194af0fa1795e89715d5932113753dcd134c04e312859ef011f56dd81133706110fb98ac0fccaf800f3fa5900ebc67fb0dd52f760dcb36fc0d3268a60c0d30c80a39349c0a332f5109d68ccf09b19a35089092cb0833f08107b290a5078c2302074f616d0542e9eb053879fc04d926380373a72902aad2c502364b0c00e490f200e34df10079ee1b
  | 8, 1 => 0x77e7dc9d775fe21d76ce8273758352767506df3b74c2d76b748f851c73f5bfea73ce2ab6738e4b246ffad12e6fdeeb236db13d6a6ce1db266be756ea69dfb634696c7d4d687be4eb661c891c658d4dec657e3cb1653f837664fe0ced64bf7039632cf89862c0d36d61ea5a3f615fcb7160e283725dfdfb1f5df503545ab1743c5aa50f2358d9d417586cdc5d57071c3855ca6f1f53064a7252d9dbb350a5f51e4d654bd94d625a1e4b77e89b4b68370a4a46c813493fdda94917934747e83f484732c7a146710d20465f838145189047437784f043007ac4426ce24241ce8a6741063c8740c7e7073ff68f7c3d4653de3d421e443c82caf53c1a0eb13ad1ad2e
  | 8, 2 => 0xf6ba45b7f65a6128f4062968e98d012ee7484ecae1b418c1e04b7191e02ff8c6dfdc66f4def13f23d9ce1a0cd5785759ce88a557cad798a1c2838668be137c31bbec2fc5bb73ec4ebac7e909b91526ddb359fd8cb2f317faafb0ccd5ab8343f3a61d6b52a390573ea31aba40a02f27be9c2db84895f6170295cf9faa95beaa3695a5e4029575775e93676f2d92e93b1e9222e770913f15cc8e6174548dbb17a38b1feaf78a5c003185618e778552cf1784515c628245fc6c81a96b4a7d7af2fe7b9511f57abae5c17a73dcc5
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x1004040000000000000000002008084101000000000000000000080202000000000401010820210404000000000000000000000000000080202000020080800000000010406008080000
  | 6, 1 => 0x1004060080800008020200000000000000000000000000000000000001004060080800008020300404000000000000010040400004010180202000000000000008020200000000000000
  | 6, 2 => 0x80203004060080c01018020200002008080000802030040600808000000001004060080c01010000000002008080000802030040400000000000000000000000401010000000000000000000
  | 6, 3 => 0x104060080c01010000000000000000000802020000000000000080202000000000000000000100404000040101000010040400000000000001004060080800008020200002008080000
  | 6, 4 => 0x20080800008020200002008080000000010040600808000000000000000000000000000000000000040101000000000000004010100000000000000401018020200000000000000
  | 6, 5 => 0x10040400000000000000000000000401010000000000000040101000000000000000000000000000000000401010000100404000040101
  | 7, 0 => 0x2000000000000000000000002008080000000000000000000410100000000000000000000000100404000000000000000000400000000000000000000000800008020200000000000000
  | 7, 1 => 0x80202000000000000010000300404000000000000010040400008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 7, 2 => 0x10000000006008080000000000000000000000000000000000000800000000000000000000000000000000000008000000000000040000000000000000000000000001
  | 7, 3 => 0x2000000000000000000000004000000000000000000400000000000002000000000000000000000000208080000
  | 7, 4 => 0x80000000000000000000410100000000000000000000000000002008080000000010040400000000000003004042080800000000000004000080000
  | 7, 5 => 0x80001000000000000000000000002000000000000008020200000000000000000000000000000000080203004040000800000000000000000080000
  | 7, 6 => 0x2000040000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000100000000060080800000000200000000000000
  | 7, 7 => 0x40000800000000000000000040101000010040400008000000000000000000800010000000000000080000000000000000000000000001004040000c0101
  | 7, 8 => 0x2000000000000000000000000000000000000020000000000000000002000040000000000000000000000000001000030040400008000100000000000000800010000000004000000000
  | 7, 9 => 0x80202000000000000000000000000000000000000000000000008000000000000000000800000000000000000080000000000000400000000100000000000000000018020200000000000000
  | 7, 10 => 0x40000800008020200000000000001000000000600808000000000000020080800000000000000000000000802020000000000000000001004040000401010000000000000084101
  | 7, 11 => 0x20080800008020200000000000001000020000400000000000002000020080800000000200002008080000000010040600808000000002000040000000000000000000000040101
  | 7, 12 => 0x2000060080800010000000000000080000000000000000008000000002000000000000008020300404000080001000020000000000000000002000020080800000000100404000000000
  | 7, 13 => 0x400008000100002000040000000000000100406008080000000000000400000000100002000000000c0101802020000200808000000000000060080c01010000200006008080001
  | 7, 14 => 0x802020000000004010180203004060080c01010000000002008080000
  | 8, 0 => 0x2000000000000010000000004000080000000000000000000000000000000000000000000000000000000000000000020000000000000100000000000000000000000000004000000000
  | 8, 1 => 0x2000000000800000000000000000000000000000000400008000100000000040000000000000000004000000000000000000000000000000002000000000000010000000004000080000
  | 8, 2 => 0x2000040000000000000000000000080000000020000400000000000002000000000000010000000000000000000000000000400000000000000000000000800000000200004000080000
  | 8, 3 => 0x40000800010000200000000000000000000000400000000000000000040000000000000200000000080000000020000400000000000000000000000000010000000004000080001
  | 8, 4 => 0x2000040000000000000200004000000000000020000000008000000002000000000800000000000000000000000000000000400000000100000000000000800010000000000000000001
  | 8, 5 => 0x40000800000000200000000080000000020000400008000000002000040000800000000000004000080001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 1 => checkCutEntry dom_119 roots_119 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 19 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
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
private theorem z4_48 : ∀ i, 48 ≤ i → i < 62 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 14 48 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 62 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 z4_48))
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
private theorem z5_400 : ∀ i, 400 ≤ i → i < 407 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 400 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 407 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split (range_split z5_144 z5_160) (range_split z5_176 z5_192)))) (range_split (range_split (range_split z5_208 (range_split z5_224 z5_240)) (range_split z5_256 (range_split z5_272 z5_288))) (range_split (range_split z5_304 (range_split z5_320 z5_336)) (range_split (range_split z5_352 z5_368) (range_split z5_384 z5_400)))))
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
private theorem z6_752 : ∀ i, 752 ≤ i → i < 768 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_768 : ∀ i, 768 ≤ i → i < 784 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_784 : ∀ i, 784 ≤ i → i < 800 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_800 : ∀ i, 800 ≤ i → i < 816 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_816 : ∀ i, 816 ≤ i → i < 832 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_832 : ∀ i, 832 ≤ i → i < 848 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_848 : ∀ i, 848 ≤ i → i < 864 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_864 : ∀ i, 864 ≤ i → i < 880 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_880 : ∀ i, 880 ≤ i → i < 896 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_896 : ∀ i, 896 ≤ i → i < 912 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_912 : ∀ i, 912 ≤ i → i < 928 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_928 : ∀ i, 928 ≤ i → i < 944 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_944 : ∀ i, 944 ≤ i → i < 960 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_960 : ∀ i, 960 ≤ i → i < 976 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_976 : ∀ i, 976 ≤ i → i < 992 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_992 : ∀ i, 992 ≤ i → i < 1008 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1552 : ∀ i, 1552 ≤ i → i < 1568 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1568 : ∀ i, 1568 ≤ i → i < 1584 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1568 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1584 : ∀ i, 1584 ≤ i → i < 1600 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1584 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1600 : ∀ i, 1600 ≤ i → i < 1616 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1616 : ∀ i, 1616 ≤ i → i < 1632 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1616 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1632 : ∀ i, 1632 ≤ i → i < 1648 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1632 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1648 : ∀ i, 1648 ≤ i → i < 1657 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 1648 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1657 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)))) (range_split (range_split (range_split z6_208 (range_split z6_224 z6_240)) (range_split z6_256 (range_split z6_272 z6_288))) (range_split (range_split z6_304 (range_split z6_320 z6_336)) (range_split (range_split z6_352 z6_368) (range_split z6_384 z6_400))))) (range_split (range_split (range_split (range_split z6_416 (range_split z6_432 z6_448)) (range_split z6_464 (range_split z6_480 z6_496))) (range_split (range_split z6_512 (range_split z6_528 z6_544)) (range_split (range_split z6_560 z6_576) (range_split z6_592 z6_608)))) (range_split (range_split (range_split z6_624 (range_split z6_640 z6_656)) (range_split z6_672 (range_split z6_688 z6_704))) (range_split (range_split z6_720 (range_split z6_736 z6_752)) (range_split (range_split z6_768 z6_784) (range_split z6_800 z6_816)))))) (range_split (range_split (range_split (range_split (range_split z6_832 (range_split z6_848 z6_864)) (range_split z6_880 (range_split z6_896 z6_912))) (range_split (range_split z6_928 (range_split z6_944 z6_960)) (range_split (range_split z6_976 z6_992) (range_split z6_1008 z6_1024)))) (range_split (range_split (range_split z6_1040 (range_split z6_1056 z6_1072)) (range_split z6_1088 (range_split z6_1104 z6_1120))) (range_split (range_split z6_1136 (range_split z6_1152 z6_1168)) (range_split (range_split z6_1184 z6_1200) (range_split z6_1216 z6_1232))))) (range_split (range_split (range_split (range_split z6_1248 (range_split z6_1264 z6_1280)) (range_split z6_1296 (range_split z6_1312 z6_1328))) (range_split (range_split z6_1344 (range_split z6_1360 z6_1376)) (range_split (range_split z6_1392 z6_1408) (range_split z6_1424 z6_1440)))) (range_split (range_split (range_split z6_1456 (range_split z6_1472 z6_1488)) (range_split z6_1504 (range_split z6_1520 z6_1536))) (range_split (range_split z6_1552 (range_split z6_1568 z6_1584)) (range_split (range_split z6_1600 z6_1616) (range_split z6_1632 z6_1648)))))))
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
private theorem z7_2112 : ∀ i, 2112 ≤ i → i < 2126 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 2112 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 2126 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 z7_240)))) (range_split (range_split (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304)) (range_split (range_split z7_320 z7_336) (range_split z7_352 z7_368))) (range_split (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432)) (range_split (range_split z7_448 z7_464) (range_split z7_480 (range_split z7_496 z7_512)))))) (range_split (range_split (range_split (range_split (range_split z7_528 z7_544) (range_split z7_560 z7_576)) (range_split (range_split z7_592 z7_608) (range_split z7_624 z7_640))) (range_split (range_split (range_split z7_656 z7_672) (range_split z7_688 z7_704)) (range_split (range_split z7_720 z7_736) (range_split z7_752 z7_768)))) (range_split (range_split (range_split (range_split z7_784 z7_800) (range_split z7_816 z7_832)) (range_split (range_split z7_848 z7_864) (range_split z7_880 z7_896))) (range_split (range_split (range_split z7_912 z7_928) (range_split z7_944 z7_960)) (range_split (range_split z7_976 z7_992) (range_split z7_1008 (range_split z7_1024 z7_1040))))))) (range_split (range_split (range_split (range_split (range_split (range_split z7_1056 z7_1072) (range_split z7_1088 z7_1104)) (range_split (range_split z7_1120 z7_1136) (range_split z7_1152 z7_1168))) (range_split (range_split (range_split z7_1184 z7_1200) (range_split z7_1216 z7_1232)) (range_split (range_split z7_1248 z7_1264) (range_split z7_1280 z7_1296)))) (range_split (range_split (range_split (range_split z7_1312 z7_1328) (range_split z7_1344 z7_1360)) (range_split (range_split z7_1376 z7_1392) (range_split z7_1408 z7_1424))) (range_split (range_split (range_split z7_1440 z7_1456) (range_split z7_1472 z7_1488)) (range_split (range_split z7_1504 z7_1520) (range_split z7_1536 (range_split z7_1552 z7_1568)))))) (range_split (range_split (range_split (range_split (range_split z7_1584 z7_1600) (range_split z7_1616 z7_1632)) (range_split (range_split z7_1648 z7_1664) (range_split z7_1680 z7_1696))) (range_split (range_split (range_split z7_1712 z7_1728) (range_split z7_1744 z7_1760)) (range_split (range_split z7_1776 z7_1792) (range_split z7_1808 (range_split z7_1824 z7_1840))))) (range_split (range_split (range_split (range_split z7_1856 z7_1872) (range_split z7_1888 z7_1904)) (range_split (range_split z7_1920 z7_1936) (range_split z7_1952 z7_1968))) (range_split (range_split (range_split z7_1984 z7_2000) (range_split z7_2016 z7_2032)) (range_split (range_split z7_2048 z7_2064) (range_split z7_2080 (range_split z7_2096 z7_2112))))))))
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
private theorem z8_848 : ∀ i, 848 ≤ i → i < 854 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 848 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 854 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)))) (range_split (range_split (range_split z8_208 (range_split z8_224 z8_240)) (range_split (range_split z8_256 z8_272) (range_split z8_288 z8_304))) (range_split (range_split z8_320 (range_split z8_336 z8_352)) (range_split (range_split z8_368 z8_384) (range_split z8_400 z8_416))))) (range_split (range_split (range_split (range_split z8_432 (range_split z8_448 z8_464)) (range_split z8_480 (range_split z8_496 z8_512))) (range_split (range_split z8_528 (range_split z8_544 z8_560)) (range_split (range_split z8_576 z8_592) (range_split z8_608 z8_624)))) (range_split (range_split (range_split z8_640 (range_split z8_656 z8_672)) (range_split (range_split z8_688 z8_704) (range_split z8_720 z8_736))) (range_split (range_split z8_752 (range_split z8_768 z8_784)) (range_split (range_split z8_800 z8_816) (range_split z8_832 z8_848))))))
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
private theorem z9_48 : ∀ i, 48 ≤ i → i < 49 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 49 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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

def target (x : Fin 7 → Bool) : Bool := (340282357487990106622946986068677754880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [4, 10]⟩, ⟨.or, [3, 11]⟩, ⟨.and, [4, 9]⟩, ⟨.and, [6, 12]⟩, ⟨.or, [7, 14]⟩, ⟨.or, [10, 13]⟩, ⟨.and, [15, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_109641__k11_aux

theorem PEqualNP.Outside.V_meta_109641__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282357487990106622946986068677754880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282357487990106622946986068677754880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_109641__k11_aux.upper, PEqualNP.Outside.V_meta_109641__k11_aux.lower⟩
