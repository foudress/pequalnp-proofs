import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_97258__k12_aux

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

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0x555555f0555555f0555555f0555555f0555555f0555555f0555555f0555555f
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_101 : Nat := 0x33000000330000003300000033
def goal_101 : Nat := 0x505050555555555555555555f5f5f5f0505050555555555555555555f5f5f5f
def roots_101 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0x55555550555555f055555550555555f055555550555555f055555550555555f
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_93 : Nat := 0x333333330000000033333333
def goal_93 : Nat := 0x5555555055555550555555f0555555f05555555055555550555555f0555555f
def roots_93 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_109 : Nat := 0x3333000033330000333300003333
def goal_109 : Nat := 0x50505055555555555555555555f555f050505055555555555555555555f555f
def roots_109 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_117 : Nat := 0x330033003300330033003300330033
def goal_117 : Nat := 0x5050505555555555555555555555f5f05050505555555555555555555555f5f
def roots_117 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0x505050505555555055555550555555f0505050505555555055555550555555f
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0x303030303333333033333330333333f0303030303333333033333330333333f
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0x101010101111111011111110111111f0101010101111111011111110111111f
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_29
def pairsG : List (Nat × Nat) := [(5, 1), (9, 1), (17, 1), (5, 4), (9, 8), (13, 12), (28, 12), (17, 16), (21, 20), (28, 20), (25, 24), (28, 24)]
def r1sG : List Nat := [5, 9, 17, 5, 9, 13, 28, 17, 21, 28, 25, 28]
def r2sG : List Nat := [1, 1, 1, 4, 8, 12, 12, 16, 20, 20, 24, 24]
def mpG : Nat := 0xfff
def pool6G : List Nat := [14349703905537]
def xsM : List Nat := roots_29.map (· &&& dom_29)
def goalM : Nat := goal_29 &&& dom_29
def NN : Nat → Nat
  | 4 => 3
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd7564fbb865805664ea4f45b
  | 5, 0 => 0x86580566
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x444444470303030cccc00033003300888888883030303
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6a546a146884
  | 5, 0, 0 => 0x6a14
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 30 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xa40b69fc4e725bf496
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff8368f80c70007c97
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_29 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_29 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_29 == dom_29) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_29 goalM u ys) : RunD dom_29 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_29 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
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
  scr dom_29 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_29 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_29 roots_29 goal_29 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_29 goal_29 := by
    have h0 : isConstB dom_29 goal_29 = false := by decide +kernel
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

end S_29

theorem low_29 : Lower dom_29 roots_29 goal_29 6 := S_29.noCircuit

def isoMv_101 : List (Nat × Nat) := [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]
theorem low_101 : Lower dom_101 roots_101 goal_101 6 :=
  lower_iso isoMv_101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29

namespace S_61
def pairsG : List (Nat × Nat) := [(5, 1), (9, 1), (17, 1), (33, 1), (5, 4), (9, 8), (13, 12), (28, 12), (17, 16), (21, 20), (28, 20), (25, 24), (28, 24), (33, 32), (37, 36), (41, 40), (45, 44), (60, 44), (49, 48), (53, 52), (60, 52), (57, 56), (60, 56)]
def r1sG : List Nat := [5, 9, 17, 33, 5, 9, 13, 28, 17, 21, 28, 25, 28, 33, 37, 41, 45, 60, 49, 53, 60, 57, 60]
def r2sG : List Nat := [1, 1, 1, 1, 4, 8, 12, 12, 16, 20, 20, 24, 24, 32, 36, 40, 44, 44, 48, 52, 52, 56, 56]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [49672051818753]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 4 => 4
  | 5 => 18
  | 6 => 9
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x3efbd9ae29c3586d0e48d5030c61704c
  | 5, 0 => 0xeaf833c09ff4ad1b9d5df0fd935627307d69c49d6567bf1c61c1332d4a1886f44610d22545a0ae9d44417414382135f51be960571bde044018b99235107f9fde05d65b6e0182928b
  | 6, 0 => 0xe3c1d732a323d1d66c6cc4666921a5eb6888f6dc36487f0130ead9672f8f293226460bbe
  | 7, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8888888888008803333000033330000cc88cc88cc88cc03030303030303030ccccccccccccc0c3300330033003300c0c00000c0c00002222222222222222
  | 0, 1 => 0xcccccccc88008803322000033220000cccccccc000000033332222333322228888000088880003333333333330000cc008800cc008803322332233223322
  | 0, 2 => 0xcc88cc00cc88cc0000033330000333300cc00cc00cc00cf3333333111111114444444444444447330333033303330c000c000c000c000000000003030303
  | 0, 3 => 0x8080808080808082222222222220000cccccccccc0000033333333333033300c0c0c0c0c0c0c0f333333330303030c8c8c8c8c8c8c8cb333333333003300
  | 0, 4 => 0x3333330033333300
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x2891004188107418510040c20404
  | 5, 0, 0 => 0x506084015d1821005282101015c18210053460936d5a1826405606100554d1971005344015594a18401555060844d4d1924405182100414f182100534e084014d30210b5
  | 5, 0, 1 => 0x2860844d4608401e5
  | 6, 0, 0 => 0xd1821135346084013600a18210053460840166360182100634608401f600d184015534620210063460844406
  | 7, 0, 0 => 0xd1821005
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x5bd0d5f87e13ffff75b56d1ffffbbce738ad0b402deb7f
  | 0, 1 => 0xffd0d5f87e13ff0047fffff581609fffe339ce717fffff
  | 0, 2 => 0xff3fcc0781ec6318efff488a42901ef7bce98a60000926
  | 0, 3 => 0x1284a2b7ac33ffe447ffefb49525dffdb67ffffffffcea
  | 0, 4 => 0x7f9fe6
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1f07c031cc701b46d0ffffa18e6380c030000000f
  | 0, 1 => 0xffc001806003ff0007c1f0f000001fffc0300c006398ef
  | 0, 2 => 0xc731c00f83fce338ffffff0ffffe1ef7bc01806000192f
  | 0, 3 => 0x3ffc007ffef0c9725fff9b40da36ffff8e0
  | 0, 4 => 0x7f9fe0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 23 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 23 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 1
  | 5 => 8
  | 6 => 8
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x25f4cc
  | 5, 0 => 0xf6b9c127f3dfe92e653667d8449fb97143e2c35c4108eb631aa932a1017d67d4
  | 6, 0 => 0xc57e2f84c2a4578bb9bca21d782e51cd755479d4653667d81acbddc71944d73e
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x2100210000000000a100a100e1000000
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_29 roots_29 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 16 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_61 == dom_61) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 18 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 18 → Z 5 i = true := (range_split z5_0 z5_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 9 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 0 = true)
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
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_61 goal_61 := by
    have h0 : isConstB dom_61 goal_61 = false := by decide +kernel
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

end S_61

theorem low_61 : Lower dom_61 roots_61 goal_61 8 := S_61.noCircuit

def isoMv_93 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32)]
theorem low_93 : Lower dom_93 roots_93 goal_93 8 :=
  lower_iso isoMv_93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61

def isoMv_109 : List (Nat × Nat) := [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]
theorem low_109 : Lower dom_109 roots_109 goal_109 8 :=
  lower_iso isoMv_109 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61

def isoMv_117 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)]
theorem low_117 : Lower dom_117 roots_117 goal_117 8 :=
  lower_iso isoMv_117 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61

namespace S_125
def pairsG : List (Nat × Nat) := [(5, 1), (9, 1), (17, 1), (33, 1), (65, 1), (5, 4), (9, 8), (13, 12), (28, 12), (17, 16), (21, 20), (28, 20), (25, 24), (28, 24), (33, 32), (37, 36), (100, 36), (41, 40), (45, 44), (60, 44), (108, 44), (49, 48), (53, 52), (60, 52), (116, 52), (57, 56), (60, 56), (65, 64), (69, 68), (100, 68), (73, 72), (77, 76), (92, 76), (108, 76), (81, 80), (85, 84), (92, 84), (116, 84), (89, 88), (92, 88), (97, 96), (100, 96), (105, 104), (108, 104), (113, 112), (116, 112), (121, 120), (124, 120)]
def r1sG : List Nat := [5, 9, 17, 33, 65, 5, 9, 13, 28, 17, 21, 28, 25, 28, 33, 37, 100, 41, 45, 60, 108, 49, 53, 60, 116, 57, 60, 65, 69, 100, 73, 77, 92, 108, 81, 85, 92, 116, 89, 92, 97, 100, 105, 108, 113, 116, 121, 124]
def r2sG : List Nat := [1, 1, 1, 1, 1, 4, 8, 12, 12, 16, 20, 20, 24, 24, 32, 36, 36, 40, 44, 44, 44, 48, 52, 52, 52, 56, 56, 64, 68, 68, 72, 76, 76, 76, 80, 84, 84, 84, 88, 88, 96, 96, 104, 104, 112, 112, 120, 120]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [133562628112641]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 4 => 2
  | 5 => 41
  | 6 => 378
  | 7 => 528
  | 8 => 142
  | 9 => 12
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x3fbf921a330348da
  | 5, 0 => 0xa7c727a09c563287777de8754e4a27ba4c2bc8a0466affcd3f00f3753c5e2e013bf5790d3a597dfa37228c163624429134f084a42ccf092a2540e35e212193531c67c6001a08d6561729a4f9118617fa109fb0f0105a351e0ffe7b710c5766b10bcc6a050944daae08e36f3408acc19207f03577073060c00710462e06cec75a049de9590439523903cce49203adbbc001e2f90301bb18ad019404950037a86300063029
  | 6, 0 => 0x98075b60917ece50917a5d308f9f45b08a7b2f1086e525907f3fa0007ee438d07bd2f1a075ddf1207535a5f074bb131072d7d1c06b17dac0699dcad06964af5065aa186061e9bc105746dff055d1dbe05516c260533ebc60529debf052133d2051eb86d050111cb04eaf3c704bd88d504ae3dd404a7300704a488b70492cfcb046729520421878703db74c40391d5390364dc0d03588275034f24d00344e6ac030f9b680259f124022a63620210b50801f0613e01edf75301ddbd0701940495018ecf1701811ed9015a3f65014780df0126929b011df60700eb2e9900e4892f00df593200d34c78008a5857006bd2eb0035888b00356bc0000be1c10003a96a
  | 6, 1 => 0x175b1ee8172dcbfa16d4355e16be4d7016ab3a00167d9ea91678227b1667b8dd162825d4161f456f16056ef316056a9515d5f6fb159255e5149a56711483d4de1386c4da1311409f12b327c7125ad43712561f1d1200610a11727dc2116c45f311318b6210801cd6106ddb910fed7bfd0fc464460f949b870f7a311e0f7662300f6c74580f5f08340f19b92a0eebc8da0eaaffa90e8dd5110e87b8150e3865580dee394a0dc45c1b0d8575620d79264c0d4e77150cb261300ca9bc000c7095430bc5ee0b0bc1e98e0bc1584b0b98a7da0b969aa30b71e2ea0b4e96300ae4d7b10ad060080a53b6c30a3c0eda0a1b42ca09e639e909c60b03099631e209829d51
  | 6, 2 => 0x25cae9ec25c558a125a5ca43256e2b59250e05142491c16d2488068a242a885223a23ab3235d98eb2355914a22daff3f227a8ec52253971f222eb2b421f7a93f21e0f65d21d518cc21a8499d219d452a219351c32129e4dd20d6847a209e64de207bf7a920532d9d20262631201099101ff4c0a31ed800cc1e0d217a1df704d31d99a4b31d2f68fb1d0a8c431cc66ba41cc3a3e71ca0f5321c8e848d1c4620821c0121101be3ae741bba51a51ba5cac81b92a4551b37ae971b319e181afc6f771afa08d91aeecc141ad99a5e1a7794fd1a57c4341a3f1a2c1a29ac091a08d65619c3467019aec7a019a2984d1957b36518e7837018887631188346341841d438
  | 6, 3 => 0x3a8fc3c03a7691a63a5a8af73a2b83ed3a2a3fde3929c11638b27d8b38ae578037d0d7d336e5fe9836dad98736bee460361050b035c3fee83585c01534d9bbe634845b6033fcbec6339c82f4334a1c2b3318e629330a680332f7071732ef45163238cf73323201f031c9f38831a1daee316e722b30a1804430742b85306f198d3037bee22fb094f72eea369b2e0ba5df2debd2c62d9872632d54e4332d2d0b152ce8141a2c589fa92c50593e2bf08fa22bbea73f2b07da182ad197882ab52da12a68f9902a1cfc2c2a06edc729e79b7b2991e26b298591d02969cd802965edee28a7fe472890731027f99c80271e1e2027033b712701bfa726648636263a61a3
  | 6, 4 => 0x614f0634611fd8e85dd2e8465d8afa145d3153455cf43ac65a1f4d7159f1b6ea59d3edaf59730fdd5514c3b054a34a595209f3c2512350344cedfe9a4cbc2fde4c8d10e04c6592f24c44e47f4c11d8324bc720584b9428cd4b5825ac4a504bdc4a4c33834a43af7d4a1071c5497dba7549220298491c365448d3823447f5b13d47b66c3b46fd55d7467e24024577303d443e4d4b43d8bfab43c0a876439913704380d24942c35cc7425b204b4209e9a541bee60741bed2e141b0eb1341406f714122750c40d937e740beddfb40943d88401dba333fdad4123f898fb73f3b45de3f19fb873e84a2053debe89e3d1e4d193cec1b1a3ca31e123b569d903b1e036b
  | 6, 5 => 0xf72e383ae9837ca8e3d1637cdde18b71d3fef3e9d3cd7e04ce3bc318ccb3eccbc29fdf5ec1b10438bc1edb09b71e4c67b2ee7a2cad0a3efaa45dc14da40897799f0775f69cc7529c9b81fee99732806e95596deb9436f7cb9297232791ef3579919f35f390d33ed48f7fd4848a50c40487af082086fb1b7d854fa09585418c9882e883d0820dc59781c8cb387f16c30e7cb3ff167aee59e678e15c8677a31d1b777de87577547dac760e4996748d49fa73bf584e726cceb370c6b0f96f3923156b80eaad6b3b7b7769d37890696b829f684f3479665399be65bb0662659d60a3643bf21962d409c9
  | 7, 0 => 0x8a7b2f108a07c07086a2527085ec5790844ddd6083a5ec50817f6ad07ffb15807931b6007929c0b076ad8e6076a5619075afd05073bee2d073b0a4f06f13a5906568ec405c14ae505ac0b1b051ee7a504fa3f0304ed1e6a047b1ca404704ef40465e36604463b0e04379b69042f29ea03efc0e003dd0e9403bce48503b3892d039fb809036b6abd034aa5c103333d7302f83f6502ee3e9902d7911602c9f30a02ac38df0279f9b8025a4d4f024cee800200d37401b15e0f01a76382019ad4490171bb04016ac53c0168a79d0151682a0144e1bd013d18e40102eb8c00faad7400e4045000df5932009be52900390f300036dc9700251e970003a96a0000119d
  | 7, 1 => 0x13e9595c13bed0d1139664ce1325ec9f129bc39b126712581235a1e712201b401202652f11d4182111bd13d3116c45f3114e2ece1129173b1101d1b11072af59101e933b100820ea0fdd283e0fc074fd0fb02c820f7662300f59c65c0eeb4cdb0ed2eef00eac73060ea7424d0e96e7200e2cdcc20e096ec80de121fc0db529d30d8daa6c0d679fcb0d4731710ce1beb50cc0bae70c88bcba0c6e0e470c6dae540c68a7c00c56900e0c3fbd0b0c0609be0bb8a66f0ba4d8330b89cd9a0b67bd460b3713320b31c0ac0af87f920ac4e2e20aab08720a62bdd90a1006fc09b737a0099d7140099456460978add10948fa84094666690927660a0918207608cb0fd0
  | 7, 2 => 0x1f73fed61f4a4fc01f1ff8561f08ea981eed12c81ec88b981ea7fd0a1e9324341e6f98d71e320fac1d92751a1d864a9d1d79ff131d3108e51d306a4c1cfd6e391cfab5271ce8f9b61c93bd371c7cb7321c7632281b93ade21b92a4551ac52c4a1ab57a251a9e14f31a9c2c671a918e861a8ff2ac1a7077851a46aae11a0dc1c819f0db82198e1865197874081938ec4218834634187c135c180870ea17e5f7ae17bf43cf1799d41c1799aaf516ff063a16e7088e16c8e97f166cdaaa165640571650405f164b42e9162711e015d7542415c611c3158821c4151e03bd14e719c014d8f04f1483a4fb14823eb7146215a6144f46b614494dc21434f74d13ff8bbb
  | 7, 3 => 0x2f3d97f72f2400ed2eeedf512e7578732e712c1a2debd2c62d9872632d83fffc2d7224a92d4da25c2d3dbfe22ce8141a2c9d045f2c850da92b7952da2b55d49f2b1d7fb22ad197882ac1a2b22a6d9dd42a67f5c52a0aff5a29f33b6d28f21bd028b2a2d127f99c8027a7cc3627802071271cf329270ad7bc268f39dd2657bc4a25cc3af22560a0ee2540cc6e2531976e249f864b242ef64524289dc02371c76e22f4a5a522b4244222b07b82223936e821f9b9702163af2f215b4408215b24a221144c73210f54ea20dc710720d48c0220c53c9520b75be2209f68b5207e74e32078ecb02056c0d6204c29bc2038b7131fe9c0c91fe22ba51fc994651f7a0d54
  | 7, 4 => 0x3e9b90c13e6af7833e5b42803e3771b43e374d7b3e1693493d271c123cc075043cbcc68e3c94e64b3bc2e5393ba19ce33b8da5b83b33c3a93a015c4839f3e6af39eaa4d339a3879b39602a4a395fab57393a922f3927c33f38f0e70338d7bb3838b27d8b3837e15737f6dc3e37e184e837980d6937739b6b374c725436ee3cc236dad33b36b386a936a41541363a796836384b853636c496361161f035cdf27035ac0fb83597b3d6353ae7113455dbbc3406e40533a1c5f43319a193328aca9e327466433235863631fe80d231d083a031a1daee31330c23312f80a931093301310469f330b33d4e309122f8307a9abc3033b55730128c4d2ff452e22f3dc11e
  | 7, 5 => 0x51d6f300516897b8511ddf2a51003b3450cbb0415016f2b64f6ccf4e4f537f514f0ad8964ebd63a34ea08cac4e1fd4564d744abb4cfd29d44c8370014c808f324c664e5c4c28123f4bdac9b84b5825ac4b25f9214b21c4544b1274f54ae7541e4a50d0294947030f4933233d4921532748c6e0c84862939b480502b247eeb05347b0060d467aa3ce4633a12b45e6329b4560cec54527ecfe451819b544d19c824463678f4448f0e2443e4d4b440c64c243941f04435df81f435c3fd942fbb87242f9c1a1429d354d4271a6944254ab70415b69874159ac47413a29ce410c6afa40eb475940c65cfc408d6ae23fee656b3fdad4123fd80c553fc708fa3f30a5cb
  | 7, 6 => 0x7b183ea27ad8154b792676287745efa074127cfd73bf584e73a4cf5170e2f41570c1f6a36fa9aee16f7fe5716ed349f46e90daf96e233fba6e108e796d91dfc16d27c1686af1c5df6944944d68c140ca67c3c78d6762968766889adf6662d88265c5c01864c7496b640a3b5e6380ad7c622a09d86210feb761f4fa23616de1d8616da557613e3baa60de8c47607cf4825fea29e95dc76da85db144e25da62bb15d8afa145d5145255bc6b94b5b80f1ee5b34d2b35ad47a4e5a35e393596219b5593fa48458962cb2587fa77b56115ef555e532fb5574e9fe553a068e54ce137d5385c90552e3b16252d7b0ab52c889c152a2bbdc526ef2fb5264818b51ee8ea7
  | 7, 7 => 0xccb3eccbca7d32f1c2db2614bf8f4a80bf0ae04bbdf27411bccdf528bb10deaaba1e1facb71e4c67b269bc25b1f68453b1de94a5b1a451efb1308628b12455cdb03fa5c4ad0a3efaaa3cf322a9ecf39ca9de53f7a9d94eafa911ef3ea85306b7a6429db7a3006c0a9fd4e8ba9ede45a59d9715e59d60a79d9c87305e9c5614da9c48f4419c2e904a9b85ef679b74e3949b10b8719a12a4809a0064ed9899462c97a7667e96075cb49443ae4b92003df1915b0bd08fe9e27d8d23843f8b54a5ab8a2fa0de8948a541891830c0880175818712558086025b4485817fc883893920833a83957fdad7737ea157677da4e1fe7d4ded177bd904937b94f6eb7b76b6a1
  | 7, 8 => 0xfae63196f9ff35f9f8b80639f73d5abdf6ac05cff6637fb9ec4f724cea2146efe269e89ce012d355dc454621d3fef3e9d28f9980d11e702dce112daaccd9d325
  | 8, 0 => 0x3033b5572d8e43d72cafd34f2ca26dcb2c9d045f2c6628232b73aa482ad086972a878ee729db9ada28abfdf4262edfa526162983252f7c5e24f80cdc248ffe432406641822b07b8222603e082246abd421b6d1f0213f522f1d0bd9b11cc2b5431a9e14f31a3d0cf51a12a5d819e891f219a215d2196183cc17d917ed16d6ef7a153d6e7714d8f04f14d0852814b04eb4142ec208123dccb8119cb185103812150fb02c820ee265060e0f31f90e0827b10e06cfa60dd00b7a0cbb2b5b0c62d5690bbe797909c26643089344dd083e9018066d7bbe05a6d9d305944d0f0567ecaf0346e47402a57e9e0250574a0217665501cda44e0151682a00665cd700352aeb
  | 8, 1 => 0xbd701fb7b71e4c67b2c7c3ae9d952cbd9c87305e9a334f3596996a1f9443ae4b8b54a5ab8948a54187b8ef6b86f18ffa85757f1184b1334f81cb292c7f3a531f7da4e1fe7b76b6a176b25d9a73bf584e7382905c731587a76b3e49c668351bb9666e0725616f10d0610a0b3d5f7ab8015f0c2edd5b6542875a47f63d59d819a251929d0651003b344f9b08724f3bfa6b4ee9cfaa4eaa13d34c664e5c4a6846ae49825b2547303248471f793246d7477246aad3964375749241951576417d97194151e967407e5c7740365e3c3e9472b43c7cb3ee3c3190c13b42634e39a8e24b37980d6936d3393f353bd0cb3436ad6b32ddb055328aca9e312a586c30c9d105
  | 8, 2 => 0xf9ff35f9f6637fb9ea2146efe269e89cde76ca0ed72497ddd388e19dd28f9980cce62546ca7d32f1c746a8d3bf8f4a80bdf27411bdb5ac1f
  | 9, 0 => 0xc3e03a50bdf274118b63455087b8ef6b73bf584e66f7d17c5588ceb150560ced328aca9e1a9e14f313fcf8380fb02c82
  | 10, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc00000000cccccccc000000033222220332222203322222033222220c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8cb3333333333333330000000000000000cccccccccc00cc00cccccccccc00cc033333333332222223322000033220000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c22222222222222222222222222222222
  | 0, 1 => 0xcccc8080cccc8080cccc8080cccc80833203320332033203320332033203320c800c800c800c800c800c800c800c8021212121212121212121212121212121cccccccc80808080cccccccc808080833330000333300003333000033330000cc00cc00cc00cc00cc00cc00cc00cc032323232323232322020202020202020
  | 0, 2 => 0xcccccccccccccccc888888888888888b3332222333322223333220033332200c8c8c8c800000000c8c8c8c8000000032320000323200003232000032320000c8c8c8c8c8c8c8c8c8c0c8c0c8c0c8c333333330000000022222222000000000000000000000000cccccccccccccccd2121212121212121212121212121212
  | 0, 3 => 0xc8c8c8c8c8c8c8c800000000000000033333333222220203333333322222020cccccccccccccccc88888080888880800001313000013130000131300001313cc008800cc008800cc008800cc0088022222020222220202222202022222020cccccccccccccccc80808080808080833333333222222223333333320202020
  | 0, 4 => 0xcccc8888cccc8888cccc8888cccc888a2222222222222222222000022220000cc880000cc880000cc880000cc8800033333333333333333300330033003300cc888080cc888080cc888080cc8880800000000333333330000000033333333c8c8c8c8c8c0c8c0c8c8c8c8c8c0c8c33333333222222220000000000000000
  | 0, 5 => 0xcccccccccccccccc84848484848484873332222333322003333222233332200cc88cc88cc88cc88cc88cc88cc88cc8b3333333222222223333333322222222cccccccccccccccc88888888880088032322020323220203232202032322020040404040404040404040404040404073222222332222003322222233222200
  | 0, 6 => 0xcccc0404cccc0404cccc0404cccc04073333333333333333333000033330000cccccccccccc0000cc00cc00cc0000013130000131300001313000013130000484848480000000048484848000000000330033003300330033003300330033888888888888000088888888888800033333333330022003322222233002200
  | 0, 7 => 0xcc0c0000cc0c0000cc0c0000cc0c000000033330000333300003333000033330c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0000000333333330000000033223322cccccccc04040404cccccccc040404053131313000000001313131300000000444444444444444444444444444444473223322332233223322330033223300
  | 0, 8 => 0x888888888888808088888888888880800000000000000003332333233323332ccc80000ccc80000ccc80000ccc800033333030333330303333303033333030c0c0c0c080808080c0c0c0c080808080000000003030303000000000303030300000000c8c8c8c800000000c8c8c8ca0202020202020202020202020202020
  | 0, 9 => 0xccccccccccccccccccccc0c0ccccc0c33333333333333333030303030303030cccc8880cccc8880cccc8880cccc88822202220222022202220222022202220cccccccc00000000cccc8888000000033333333222222223333333322002200c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c50101010101010101010101010101010
  | 0, 10 => 0xc880c880c880c880c880c880c880c882323232323032303232323232303230300cc00cc00cc00cc00cc008800cc008b33333333333333322222222202020208c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8e2222222222222220202020202020202cc00cc00c800c800cc00cc00c800c8000030003000300030003000300030003
  | 0, 11 => 0xc0c0c0c0c0c0c0c0c080c080c080c0833333333000000003232323200000000cccccccccccccccc88808880888088822222222222222222220222022202220cccccccccccccccc00000404000004073003311330033113300331133003311888888888888888880808080808080833223322332233223320332033203320
  | 0, 12 => 0xc0c0c0c0c0c0c0c0c000c000c000c0033333333333333330303030303000300cccc0040cccc0040cccc0040cccc00422222222222222222222222222002200888888888888880088888888888888033223320332233203322332033223320cccccccccccccccc00000000444444473333333333300003333333333330000
  | 0, 13 => 0x440044004400cc00440044004400cd31313131313131313131313131313134c004c004c004c004c004c004c004c033003200330032003300320033003200ccccc8c8ccccc8c800000000000000033113311331133113311331133113311cccccccc0c0c0c0ccccccccc0c0c0c0c3030303030003000303030303000300
  | 0, 14 => 0xc0c4c4c0c0c4c4c0c0c4c4c0c0c4c4f0303030303030203030303030303020888888888888888888008800880088033330000333300003232000032320000cccccccc00000000cc88cc88000000033330000333300003322000033220000ccccccccc0c0c0c0ccccccccc0c0c0c33333333222222223333333322220000
  | 0, 15 => 0x44444c4c0000000044444c4f3332222333320203333222233332020c8c8c8c8c8c8c8c8c8c8c0c0c8c8c0c000033220000332200003322000033220000444400004444000044440000444511113131111131311111313111113134c4c4c4c4c4c4c4c00000000000000033323332000000003332333200000000
  | 1, 0 => 0x4c4c4c4c4c4c4c4c0000000000000003333333322222222c0c0c0c0c0c0c0c0c0c4c0c4c0c4c0c5010101010101010103010301030103000000000000000000000cccc0000cccc0000000000000000033003300330033cc04cc04cc04cc04cc04cc04cc04cc040000000111111110000000011331133
  | 1, 1 => 0xcc88cc88cc88cc00cc88cc88cc88cc032323232323232323232323232303230888888888800880088888888880088022222222202020202222222220202020004c004c004c004c004c004c004c004c0320032003200320032003200320032ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc30203020302030203020302030203020
  | 1, 2 => 0xcccccccc000000000c0c0c0c000000003030303030303030302030203020302c8c8c8c8c8c88888c8c8c8c8c8c8888b30033003300330033002200330022000000000000000000c8c8c8c8c8c8c8cb0303030303030303030202030302020ccccccccccc0ccc0ccccccccccc0ccc30303030303030302020202020202020
  | 1, 3 => 0xcccccccccccc000088888888888800033333333333333332222222222202220cccc0c0ccccc0c00cccc0c0ccccc0c030303030303000003030303030300000cc00cc00cc00cc00c800c800c800c80333333330303030300000000000000000000cc0c0000cc0c0000cc0c0000cc0f3223322332033203322332233203320
  | 1, 4 => 0xcccc0000cccc0000cccc0044cccc00470303030303020203030303030302020cccccccc88888888cccccccc88888803323000033230000332300003323000000cc00c800cc00c800cc00c800cc00cb333333333033303000000000000000000000000cccccccc000000000c0c0c0f0303030300030003030303030003000
  | 1, 5 => 0xc0c0c0c0c0c4c4c0c0c0c0c0c0c4c4f30033003300333033003300330033300808080808080808080808080808080b3020000330200003302000033020000444444444c4c4c4c444444444c4c4c4f3333333333303030000000000000000cc00cc00cc008800cc00cc00cc0088033330000333300303333000033330030
  | 1, 6 => 0x44444444444444473333333333333003333333333333300444444444444444444cc44cc44cc44cf3330001333300013333000133330001ccc8ccc8ccc8ccc800000000000000022222222222022202222222222202220c0c08080c0c08080c0c08080c0c080833330303333303033333030033330300
  | 1, 7 => 0x404040404040c0c0404040404040c0f32233223322332233223322332033200000000044444444000000004c4c4c4f3332020333320003333202033332000cccc8888cc008800cccc8888cc00880333303033333030333330303333303030c0c0c0c0c0c00000c0c0c0c0c0c00011111111111133331111111111113333
  | 1, 8 => 0xcccccccc00000000cccccccc0000ccce22222222222333322222222222233338888888808080808888888880808080b3333333111111113333333311111111cccccccccccccccc000c000c000c000f3333333000000003333333311111111cccccccc8888888880808080808080822222222222222222222222220202020
  | 1, 9 => 0xc0c0c0c0c0c0c0f3333333333333333333222233332222cccc0000c8c80000cccc0000c8c800003030303030303030202020202020202cccc8888cccc8888cccc8080cccc80833333333333333333330333033303330ccccccccccccc8c8ccccccccccccc8ca0202020202020202020000020200000
  | 1, 10 => 0xc0c0c0c0c0c0c0c0c0c00000c0c000033333333333322220000000000000000cccccccc88888888cccc00008888000111111111111111111113333111133330000000000000000008800880088008a22222222222222222222020222220200c0c0c0c0c0c0c0c0c0ccccc0c0ccccf3331111333311113333111133331111
  | 1, 11 => 0xcccccccc00440044cccccccc004400473333333333333332222222222220000ccccccccccccccccc8c8c8c8c8c8c8cb32233223322332233220000332200008808880888088808880888088808880b3333333333322223333333333332222cccccccc00000000cccccccc0c0c0c0f3333333333333333303330333033303
  | 1, 12 => 0x8080000080800000808000008080100010001000100010001000100010cccccccccccccccccccc4444cccc44473333232333332323333323233333232000000440000004400000044000000462222222222222222323232323232323cccccccccccc8080cccccccccccc80833103310331033103310331033103310
  | 1, 13 => 0xc0c00000c0c00000c0c00000c0c0000000000011110000000000001111cc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0f3333320333333203333332033333320cccc8c8ccccc8c8ccccc8c8ccccc8c8f3333333333333333333333300000000444444444444444440404040404040433133313331333133313331333133313
  | 1, 14 => 0xcccccc0ccccccc0ccccccc0ccccccc0c0000000003300330000000000330033cccccccccccccccc0c0c0c0c0c0c0c0f3003300331133113300330033113311000000004444444400000000444444472323232323232323222322232223222cccccccccccccccccccccccccc00cc033323332333233323332333233323332
  | 1, 15 => 0xccccccccc4c4c4c4ccccccccc4c4c4c73333333333333333333332233333322444444444444000044444444444400033333300333333003333330033333300cc08cc08cc08cc08cc08cc08cc08cc080000000000000000030003000300030c0c04040c0c04040c0c04040c0c040433313331333133313331333133313331
  | 2, 0 => 0xc0c0c0c080808080c0c0c0c0808080b0103010301030103010301030103010ccccc0c0ccccc0c088888080888880833333333333333333333333033333330cccccccccccccccccccccc00cccccc033333333323232323333333332323232cccccccc08080808cccccccc0808080b3333333333333331111111111111111
  | 2, 1 => 0x444444444444444444440000444400033333333332233223333333333223322ccccccc0ccccccc0ccccccc0ccccccc30303030303030303030300030303000cccccccccccccccccccccccc444444440000000000003030000000000000303cccccccc00000000cccccccc00cc00cf3333333333333333322332233223322
  | 2, 2 => 0xc0c0c0c0c0ccc0ccc0c0c0c0c0ccc0cc3030303030303030300030003000300cccccccccccccccccccccccc8888888b333332233333322333333223333332244404440444044404440444044404443030302030303020303030203030302000000000000000cc00000000000000cf3333333333333333333333330303030
  | 2, 3 => 0xccccccccccccccccc0c0c0c0c0c000033333333303030303333333320202020ccccc0c0ccccc0c0cccc8080cccc80800000000000033330000000000003333ccccccccccccc0c0ccccccccccccc0c33333030333330303300300033003000c8c8c8c8c8c8c0c0c8c8c8c8c8c8c0c33333333303020203333333330302020
  | 2, 4 => 0xcccccccccccccccccccccccccccccc000000000333333330000000022222222cccccccccccccccc04040404040404073333333333333333320332033203320cccccccccccc4444cccccccccccc44440000003000000030000000300000003c8c8c8c8c800c800c8c8c8c8c800c8000000101000001010000010100000101
  | 2, 5 => 0xcccccccccccccccccccccccccccc00033333333333333333333333320202020cccccccc88888888c0c0c0c0808080830313031303130313031303130313031ccccccc8ccccccc8ccccccc8cccccccb3333333330033003333000033000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x38180a0440180802004
  | 5, 0, 0 => 0x5024420010281c1e090801140e0f070143ea1e050240a1d5038380a1c02281c36050d011414150680032a0b05024180450c02812050ba85812010004941c150a00008a0a0484c001250881c140908281c1e0e0281140e0a0683008a0b050240a085
  | 5, 0, 1 => 0x50c0020002286014090286540e0a048bc18a07170b4420450386c02000ea8b01409108ad40e0a048403ea07048a8001f503828121002281c1e0e1481140e280080008a27048042426503818020002289448010004940e230481408a0f0701444045
  | 5, 0, 2 => 0x71b82418045018d86a0100281c14090601140e091a04008a0b078240a19505024203302281c140c1901140e090a00010a270480462205
  | 6, 0, 0 => 0x391036011c81181409218008404604804003e2081180e0902850801f60382802391907d83c2704804000460881c7e09000f580e09000f47c2060582812001e811814090080078046038b812011c8118140900800241960882c1401000c98760a04804001f605024023a1c81180e0a1c00400046
  | 6, 0, 1 => 0x481428401101180e4f0d80400046050240a4e0004980e0a068007a1f6039341205260118960a048007a0462502402001f0118220705024924861602812012381181201000d044046038288c090080180e0e028007c0461d82812401481188a090a80400046038281c391e81180007078380a045
  | 6, 0, 2 => 0x382870010b89986c0a0080024326038281c001481180e0a04804005b60881c145a0080180e0902850b204603828b0001e81180e0a0295c000460382812560001180e0a008003a3260382802002a81180e0a00800a83260382812532901181215008007c1f603828a2010008180e2500800a0046
  | 6, 0, 3 => 0x38285a013201180e2704804c60460881c1e09008e580e0a31004001d6038281201001858c00a008006420605024be00110118145e00800640460c0281201000658160f0080064046038fc48001e81180e4d0481400046038285a012e9318140d000f4440460383c12050d01180e0a04814b8046
  | 6, 0, 4 => 0x382802003781180e0a029b8da046058280a401901180e0a36004006b60382812011c9ad80e2535004720461d82402001f0118d20a04800d0046050382a01000118160a0499c00046050e002001101180e0a0480400666050242a391e81180e650480400046220282a0d000118124e00800243e6
  | 6, 0, 5 => 0x389c12013d01180e09008007c796050541a4e000118f009008007c04603834003d1f01180e4404800ee0460382812760001180e0a0484c2e756018286a010001180e093a0007a04603894125f000118e67204804000463882486001f0118e027048044c04616028120100151806070517c00046
  | 6, 0, 6 => 0x502402004001181609000f47c046038dc12391e81181e090080024046038281201001758140900800fe0460383c02003681180e7e04804000460389c127d0001180e09008e4f804603824021a3d81180e092f8007c0460382428401481180e0902850980460382812172c8f580e0a0480432396
  | 6, 0, 7 => 0x50380a150001180e0a168042e7560383c12010021d8140902848800460382468391e811814730497c00046008e4643e1101190c0705024003d603828128500011822090a8500200603828120042011814090080024836038280a403681180e2500801040460881c1481008018e00a048042e266
  | 6, 0, 8 => 0x382812052e93180e0a02a30640460382402001f18580e0a000f5160460581c14090286582207051b002006038281201158e58000705024200450881c140100229814090086472226038380a142001180e2e04884000460382912881c81180e01000c87c206058280200190118121400800441f6
  | 6, 0, 9 => 0x38b4028d1f01180e0a0717c00046038285a751e8118160f0480400196038280a0d0c90180e0a07004007960502402002e88980e0f168240a0460382812050c8e580e27478040004603828128e0001186e090a804000460382812492401180e0a0481480876038b44a01468118960a0080064046
  | 6, 0, 10 => 0x502402394b81180e0a048012c0460382402191c8f980e0a04a5480046038292892000118160a04814324060382812054990180e0a04a4872046488281201000818160a070007a046038290205200118140927000249060389402003a81180e0a04814341f60382812000c92180e7e0481400046
  | 6, 0, 11 => 0x3828d8052001180e0a04804009e6038281a01001ad80e0900898f6046058280a001901180e9d04804000460382402002e8f980e0a07270000460382936001e8118140900800849a60382402004c8118580a0481518046039f930010001180e0a0484c720463001c36001e811814090286844046
  | 6, 0, 12 => 0xf028c4010001180e0f000f4640460881c4a09008e58160a04a8000046038291e001e81180e0a06804001960389c36010d0118763704804000460502402173a88980e3604804009f60382812010021d80e0a0085cb23260389c12010e86980e09008e438046038382801000118580a0480462206
  | 6, 0, 13 => 0x3a9012001e81180e090a00120046038281c010c8e590c0705004003260582812010006580e0a04a4c0200603828121a148118220a000f4642260382902010001180e0f04804001d6038280200518118220b050240a4060382812001ea8981409000f5420460c02812010001181601000c87c046
  | 6, 0, 14 => 0x382812050021d80ea8048040004603a9c12010001184a0900800240460583c120520011822070502442006038281221000ad80e0e02850000460485002002081181409008010e226038281c010017580e0a04a98000460382402001a1e580e090085cea3e65282812010001180e251200472046
  | 6, 0, 15 => 0x3ab012001e8118160a0481400196050b448010004980e09008010e3e60582812053701180e0a00801141f60882c14090080180e0a04815560460502526010008981409270007a9760382812001eaa980e0a0481410406038280a0d0006580e0a02834dc0460485428010007d80e0a5480472046
  | 6, 1, 0 => 0x382952010008180e0f0700472046038295c01000118060a04804722060582402000c8f98160f0480400046038501a001e81180e0a310007a04603a0402001f0118220a06804002260382402001f26980e14008e4640460582812392401180e0a049215a04603828120c2001182207050240a8c6
  | 6, 1, 1 => 0x502402000e88980e0a0d804001f60881c1a01000f98160900800380460582812052001180e0a04ac4006b603ac012001e81180e0a4c004720460382812010002180e440d8007a04603828003d1907d81409090e47a046038b812001e8118c02c0d804000460382812005781181409000e87a046
  | 6, 1, 2 => 0x128240239110118160f04814000465b02812010008180e0a048042eb560383c1c0500811814090080024266038281221000118e00a1c004000460881c1e09000f580e0a048e47a9a6050141a401101180eb40480400046160291e010001180e450480472046038242801002cd8580a0480564046
  | 6, 1, 3 => 0x160b8120100011814090a804721f6050240239208118160a0481400046038dd02010001180e0a1684cea0460382812670006580e2704805700460582812401481180e0f00801160460502526150080180e0a0480018046038141a401f01180e09029d0800460382428430001180e0a048044cb76
  | 6, 1, 4 => 0x382952001e81180e0a029b8640460382812001e81180ebc0480400046038281205080118c0bb0480400046038940200260118220712824003d60502402172c88980e4d048047204603ae812005c8118220705014803260881c4e09008c58160a0494c000460382812010801180e370480472046
  | 6, 1, 5 => 0x880400321f08980e45048007a0460382428002007d80e0a048042ec060391162001901181609008006804603814280d2001180e0f070007a0460182812001e88180e0a048017e0460382428011c87d8580a04804002b60389cc4010d01180e0a5f004000460001c14090601141409008017a046
  | 6, 1, 6 => 0x38e47a321f01180e0a04814800460382812492981180e0a04814dc0461602930010001180e37048007a04605024003d2081180e25350040004603828a6ad190119840a048007a0460382812010030580e0a200a4640463000c6c24008018220705225100060881c14391e8c980e05200c87c046
  | 6, 1, 7 => 0x382812000801180e0a048158004603828120c1481180e0a04900200460382812535681180e0a049b8200460382812050601180e0a049005204603828126e1481180e0a0480418046
  | 7, 0, 0 => 0x382812003a8f408e070502402881c811c0e0a04804b23902381c140902804800470581c14090290008e07138d812011c811c0e090a004003d02381c140900b18000470382812010031408e000582812001e811814090090072220238b1880a04804000473482812010010808e07048042e391f011c0007050e0020002301c14090080186047
  | 7, 0, 1 => 0x382812010033008e07658249c0100011c0e0a6502402170039101409008002404703828124e0b8007ae07050240a401c811c0607078240200023b240e0a04804000470382812010010040e0705024020064011d8e07050240200023980580a048007a047038240200468f808e7103828120546011c0e0a0702402000cb84414090080072227
  | 7, 0, 2 => 0x1c1401000c840c070502402003b811c0e0a048007a7b02381c142d04804001f70382812002012008e07050240a0124011c0e0a0480400d102381da00a008e464047038240200678f808e000500472321101181409008e49022023980060a1200400047038281243000f408e0767028020019011c0ecd04814020002382c1e090080080047
  | 7, 0, 3 => 0x1c140900800c2cd903828120100011c0e0a0481402400fb81c14d8048007a04703828480900b5c00e0713828120100359c0e0a6a824020002381c880900ac4000470382812010035008e0a04804002611011c0e0a0480400d30239c40e0a02834000470382812010034808e071b0285a2400801c0607050240a4002381c1e0a0080064047
  | 7, 0, 4 => 0x382812010037862e0705024023956811c0e0a6e804003202382c140900800dc047301a414090080008e1103828120129801c0e0a6e0240200023844e20705024003d7050142a01000c808e110382402001c8f9c0e0f04814020002381c140900801560470382812006d8f408e070532812001e811ce22c050040032023b680e0a0080064047
  | 7, 0, 5 => 0x38240a14000f408e070502402e200011c0e44138040032023844c00713824020077082c14090080008e11050240a0100089c220705038120100381c14e004804000470582812010b80008e07050240a012c811c0007008e4643e0230281201002dc440470881c14090080118edf03828120100011c14090280480220238000e0a168051a046
  | 7, 0, 6 => 0x3002c14090080008e18050249c0100011c0e0a74024020002381c140900801ce047038281201000e408e000382812010c8e580e0a0480400e602381c6c0a048e47a0473000c142d0080008e077282812011c811c0ee405025620002381c4e360d80400047001c014090080008c000382428010007d822030382402001f381c140900801c6047
  | 7, 0, 7 => 0x3828003d568c808e070502402000ca41c0e0f0702402000238440e0a76824003d70382994093380008e2c03824003d1f011c0eba1b024003d02381dd80a0700400047038280a0d008e408e077582812001e811dd407048042e001f38000e7e04804000460389c14091c8f408e000485002001101180e0a0480400e902381c140d0080080047
  | 7, 0, 8 => 0xb0140900a3008c070502402000ca1dc580705144020002381c140e00900720477881c1409008e408e07222e8120100011cd207050240a0002381c14f004804720470582812010010008e07050240019200f5c22070481402001f38440e0a0480400ef70881c1409008e47ae030389002001f011c0e0a0480400ee02381c1201002dc7c047
  | 7, 0, 9 => 0x300b01401000c808e07053b448001e811d880a0480400f30238000e3f048007a0460002c1401000c808c116201c140900801c5a250480400220238440e0a04804002970001c14090286808cea03824003d1f011c0ee405024003d02381c14097900400047038281201200a408e070502402001c87dc0e0a00a70003202381c14980480400047
  | 7, 0, 10 => 0x3bdc14090080008e071b0281201002ddcc00704805ae0002381c1409008e5ec0472202812011c88808e0705004860019011c00070502492480231a40e09008007c0470502402007aa5c08e07050240a0100011c0e0a270042e0019382c0e0a0481400047089800e0a048007ae2d04804003e11011c0e0a7a024020002381c140900800c2047
  | 7, 0, 11 => 0x38281201003e808e11038281200200f5c0e0a04805f23902393c140900800440470181c5a01000f808e072202812051c811c0e270506c003d02381c5c0a04804000470001c14090085ceac0705024025356811c140900800243d02381c14f80480400047038285a0e0080008e0722028120100075cd20705024a60002381c14050680080047
  | 7, 0, 12 => 0x382403001c8f808e0a44824003d11011c0e0a04804323902381c880a0480090047038281c050090008eff0382812011c811c940a12024020002381dfc0a0480400047038289c001e8c808e070502402397e811cd20705024003d4d382c0e09008007c047038284809008016ee077e09c12001e811c0e0a7d824020002381c4a090080072047
  | 7, 0, 13 => 0x38281201000f534e07818285a0100011d840a0480400b702381c0a1400800640470881da00a0480472e1103bf01409008e5c0e0a2c004005902381c14090290052047000440e0a000f464d0203828120100081c0e0a04804a600023c040e0a048007a047050249c011c88808e0b050240a0020011c0e4f050240a00023844e2070500400327
  | 7, 0, 14 => 0x382812010041408e000c028120100011a040705024028c02381d9c0a04a48000470389412050080008e2c0380400321f011c0e0927004723e02381c4e0a008e4640477502812012180008e000382812010021d80e0a04804623902381c140900801bc0473481c14091c8f408e0b0480400401f011c0e3605004723202381e080a0480400047
  | 7, 0, 15 => 0x3b901401000c808e070503802001c811c0e0a16804005002381c1409000f60e0470382802002022c08e00058281201000658000705025260100301c1409001b87a0477e02812010004808e0705024030600011c0e0a12024be000238000e0a40804000460382812011c8f408e071b028700100011ce20705024ce0002381c1409248007a047
  | 7, 1, 0 => 0x7501c14090080032e0316028120146811d222c05024020002381c140d27004000470001c14095300008c075d02812011c811c0e4504814020002381e102504804000470382836015880008e0b22028120100011c0e0a04814008c023c080e0a0680400047038281201000a408e003882812010008180607054200200023ba80e01000c87c047
  | 7, 1, 1 => 0x8182812010008808e0705025ba0520011c220786828120100381c140900c3000047038240200460f808e0b050249c0100011c0e0a04804ce3902381c142d3500472047053b412001e88808e0a0480400f511011c0efc050b40239023c2c0e0a04804000470382812010042808f0903828120100011c0e0a049007aad0238000e0a0480472046
  | 7, 1, 2 => 0x3ae814001e8c808e000382812011c87d814090b8007a2202381c1409008010e047038281205003bc08e07050240a391e811e2007050240a0002381c880a028340004700044160a0480400c0705024020087811ce20705144020002381c142d0497c00047038281200200f408f0e03828480100011c0e0a0480400290fb8440e0a0080080327
  | 7, 1, 3 => 0xd814090080024c078a02812001e811c0e0a028349c00023ba8140900801e60475b01c1409000f408e0707804004019011cc00713824023102381c14090085c005970382812011cc4c08e07138d812010b801c220705024024300381c140900c48000470382812010044408e070502400481e811c15083982402000238b00e0a0480472207
  | 7, 1, 4 => 0x38289201000c808e070502400591e811c0e271b024003d0238000e250480472046038281213001d408e070485c003d1f011c0e0a0494c723d02381c140933800800470018014090080040c07720281201001adc0e0a0480400b902381c142d00801040470002c1e090080008c00038280a0d2001180efc5d02402000238b00e0f0480400047
  | 7, 1, 5 => 0x3c34142d0080008e071b0281201003d5ce207050140032023828120500800820470881c12050a00400e0705004006e19011c0e0a04c5c020002381c1409270042e5977501c1e090080008e0705024003d8b011c000b050240a4002301c140900800c60471601c14090290008e07050240a0048011e2a0704804003e023b100e09008007c047
  | 7, 1, 6 => 0x382812001eab408e07050240a531e811ce20700800643e0238000e0a0488400046050240200370e808e0705026340100011c160a04804003d02381c6e090280400047038285a01001d408e0705026320100011c14090285402000fb8440e2705024023977501c14090290008e070480400501f011e300705024020002381c14090097c00047
  | 7, 1, 7 => 0x8f01c14090080008e0a04804008211011de207050240217003800160a0480400046038280a011c8c808e070502401001e811c2207720281201003b100e0a048e47a04703c7414090080008e0705024723d14811c0e0a0480400540239c4580a04814000470001c003d190f808c030502402008e011c0e27051680200023c6c0e0a0480472047
  | 7, 1, 8 => 0x6d01c1409008c408e0705490120100011c0e0a6c0240200023c8c0e0a04804000470181c14010020808e0705024020091011c140900800803a02381c6c0900ac4000470382813210080008e0705224123924011c0e0a0080090320238440e4405004003270382812010048008e0705024031f00011c4e0a04804001202381c6c0a0480400907
  | 7, 1, 9 => 0x50240200092dc08e0a048042e0093011c0e0a0480472cf02381c6e0900800520473001c14090080032eb616028120100011c0e0a048007af60238285a0900800240470002c14090280008c0705024020092811c0e0a028008032023ba80e0a04801ea3d70881c14890481400e7105024020079811c0e0a448240a4002381c1201002087c047
  | 7, 1, 10 => 0x881c1401000f464e0a04b742a0100011c6c0a04804722202381df8271680400047038d814001e8c808e0705024923924011c0086038281201003044e207050240a0070382812490092008e070481428010007dc0e0a008015a32023829940900800440470382812490090008e070502400191e811c0eeb05024020002381c0200200c87c047
  | 7, 1, 11 => 0x3829c009008e408e000382812001e87d80e0a04804dcad02381c1409338007a0477501c14091c8f408e000382812001e81180e0a04900724802381c140902900dc0470181c1424008e408e070502402000c965c0e8916894020002381dc80a04804001f79381c14090080008e0707824021700011c0e0a4482402000fbc080e0a2880400047
  | 7, 1, 12 => 0x38281205001b808e07050240a011c811c0e0a44824002902381c140902924000470382800391e8c808e07050249c0100065c0e0a44824723d0238000e25048007a046038281201202b408e07054a0120100011c000705014803202301c140900800dc047000441401000c844c07050249c1700241c0e0a44824a60002381c14092480400047
  | 7, 1, 13 => 0x382812050094c08e0705024dc391e811c0f2905024020002380c0e0a04884000478801c1409008e408e070514c003d19011c0e0a04924723d023ba80e090a0040004703804003d190f808e0707838020020011c0e0a04814004002381c1405000f464047038281201298e408e070542012011c811c0e0a44bb4003d02381c14090080090047
  | 7, 1, 14 => 0x388b01409008e408e0003828120537011800070522510000230000e0a1c8f464046038281239240f408e0705024004014811c0e0a0481400ad02381c140995004000470382812401c8f408f0b0382812011c811e2a0705024023902381c1409008e452047038281249000a408e070502402002a231c0e0a0480400ad02381c14092980080047
  | 7, 1, 15 => 0x1c1409200a408c07050240a001e811e580705024020002381c1409000e47a0470382812019580008e070502402001e811c0ef022824020002381c14091c8f55a0470382812010030008e000382812052001180e0900802003e02380c0e0a120007a047038281201298a408e0705124023919011c0e0a04814803d02381c1409298015a047
  | 7, 2, 0 => 0x382812003712008e0705024023924011c0e0a04924004802381c140902804dc047038281205248e408e070502402401c811c0e0a04804dc3902381c140924804720470001c14091c8f408c0705024003d14811e200705024003d0238000e0a0494d5a046038281253000f408e070542012001e811c0e0a0494c7aad02381dee0a048007a047
  | 8, 0, 0 => 0x1601c14090085c00048038281201000e47a048001a40e0a0480400047000285a0900800440479681c6c0a04804000484881c148904804000480001c4809008007c047003a80e0a048007a0470383c140900800800483481c1409008007a048000440e0a04814020070000c0e0a12004000470001c1409008016e0470001c140902804800476d1800e0a0480400048000b00e0a048007a047
  | 8, 0, 1 => 0x3881c148904804000480002c140900800800470001c9e0a0480400047038281205008007a0481601c140900800800480001c880a04804720478801c140927004000480001c5a09008007c0470001c140900800720470001c140900c00720470181c1409008007a0483001c140900a70000480002c0e0a04804000470001c5a2504804000470000c0e0a168040004703910140900801de048
  | 8, 0, 2 => 0x1c140900801180470001c14090094c000470382912090085c000480389c142404804000480001c140902804001f70001c15080480400047003a80e0a0080064047038281201298007a0480001c14090280400047000002207050240239603b4014090080072048000281201000e44404703bf0140900800720487501c14090080080048000b00e0a00800640470001c1489048007a047
  | 8, 0, 3 => 0x1c140900800520473881c14090085c000480001c140900801de0470001e060a04804000470001c1409008e47a047004400e0a04804000470001c14ed048007a0470382912090080080048038d8142d0480400048038d81409008004c0480382812dd27004000480000c0e09008007c0473001c14890480400048001800e270480400047000b1d40a048040004703bf014090280400048
  | 8, 0, 4 => 0x393c6c0a04804000480181c6c0a048040004803829120900800980480389c140900800720480001df80a0480472047038d814090080072048000000e0a000f464046001c40e0a00800640470001c1409001007a0470001c140900801200477501c880a0480400048810b00e0a0480400048001800e0a048007a047000000e0a0480472046004540e0a0480400047003100e0a0480400047
  | 8, 0, 5 => 0x1c140900800ea04700000160a04804000467501c1409008007a0480001c140100100640470001c140900a7000047000440e0a44824020070001c1409000f55a0471601c1409008007a0480389c140902804000480001c14090080104047038d8140902804000483001c1409008008004803910148904804000480001c14096e80400047001c4580a048040004703828120100100dc048
  | 8, 0, 6 => 0x1c140900800dc0470001c140924804000470382848090080104048000000e0a048007a0460001c14890481400047000002207050040032603b384e0a04804000483001c1409270040004803828120500800720480001c4e0a0480472047038291209008007a0487501df80a04804000480001c6c0a04804720470382a102d04804000481601df80a048040004800044e2070502402007
  | 8, 0, 7 => 0x3c504e0a0480400048000000e0a04814800460382912090080072048000000e01000c87c0460001c1409008015a0470382812dd0280400048038281201000f55a0480001c140902800800470001c140900800900470001c140902804720470001c1409008008004703828120500800520480001c1401000f4640470389c140900800f6048038281201001007a0481601c4e0a0480400048
  | 8, 0, 8 => 0x1c1409008e4900470001c140900900720470001c14092480472047000000e0a048e47a0460382812050080080048038281201000e49004803828120100100720480001c1409298007a047038285a0900a20000480001c1409028007a04703828124900800720480001c1409000e47a0470001c1409008007a0470382912090280400048
  | 9, 0, 0 => 0x1c14090080008c070502402001e811c000705004003202301c140900800800470001c1409000f408c0705224120100011dd4070502402000238b00e0a04804000470001c1409008e408c07050240a0100011c060705024020002381c14090080072047
  | 10, 0, 0 => 0xe0a0480400046
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 76
  | 9 => 67
  | 10 => 58
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff2227ffc008d4ddd6eebfe7fffffffffffffffff9110010fff3e7fff9cafffffff93f14aabbb5ddada1554cda66d6ff
  | 0, 1 => 0xf0fd97ecbfa5ccdbd6debde3ccd3c69e39c20008904484a1ff2ab7ffc4a9f0fd07e83f04ccd3c69e39c2fffff95584b1
  | 0, 2 => 0xfffffb77d6fff5fddfee3fd6ff2227ffc008f0fd07e83f04ffffffdfbdf3ff222377c008000006eeffeffff76fbb7b5e
  | 0, 3 => 0xfffff9110010ff6eb7ffd6adfffffb7596b50f026813405ac4d1c68e39c2504c926496a5fffff95584b1ff6effffc4b9
  | 0, 4 => 0xf5fddfeeffff554cda601614d0dd06e83f04ffffff9f39d2d0dd96ecbfa500ddd8003ff7fffbf7fffdebff6ef9110010
  | 0, 5 => 0xfffff95584b1f5fdc7eeffcedddfdefeffffff6effffd6fffffffb77d0daf0fd97ecbfa5000000000000d5ddc6eeffce
  | 0, 6 => 0xf0fd07e83f04fffffff93f14ffff279f3900f0f507a83b04ff2227bb4008332c3961c63d554c0266d60cfff3e7fff9ca
  | 0, 7 => 0xd0d506a83b040f02f817c0fb55444a22525e00ddd8003ff7ff2227ffc008ff2227bb4008aab325992900dddfdefe3fd6
  | 0, 8 => 0x554c9266d6ad000006eeffeff0fd07e83f04faffb7fdbfa5aa2ab5dd84a100444800125600ddd8003ff70008904484a1
  | 0, 9 => 0xfffffffdbfb5fffffdddadb1f4fdd7eebfe74448d24694e3ff2227ffc008ff6effffd0daaabbb5ddada1aab325992900
  | 0, 10 => 0xccdbd6debde35544ca66d2de332c3961c63dfffffb77c4b9554cda66d6ff554cda22525eccd3c69e39c211040820421c
  | 0, 11 => 0xaabbb5ddada1ff2227ffc008fffffb5794f3554cda4694f3fffff9110010ced3e69f39c2554cd84484b1dddfdedebdf3
  | 0, 12 => 0xaabbb59d2980fffffb33505af2fd27e93f04554cda66d0da554cc266d6cedcdfd6febfe7fffff9112910ffff27ffff0c
  | 0, 13 => 0x222039010031fff76fbb7b5eccd3469a3942ccd3c69e39c2fffff9110010eef3e79f39c2ff666fffd25e55404222504a
  | 0, 14 => 0x5f466a33525eaabbb5ddada1554cda0610d2f0fd07e83f04ff2227ffc008f0fd07e83f04ffbbb7ffeda9ff6effffd61c
  | 0, 15 => 0x9148002952f5fd97eeffadfffffffdbfb50d02d816c0fb0a0220110000afb36d9b695afff769110010ff2227ffc008
  | 1, 0 => 0x6aa7b4e000006eed6efaabbb5ddada1aab325d9ad2100000006c0eb00000060c62dccd3c69e39c2009100002f25
  | 1, 1 => 0xdddfc6feffcefffffffffdfb5540c266d0ca55089266c4a933242921421c332c3961c63deefbf7dfbde3889b94dcada1
  | 1, 2 => 0xff222333400855444a22525effffffffffffccd3c69e39c2000006eeffefaabbb5ddada1fffbf7fffdebaabbb15584a1
  | 1, 3 => 0xffff2377d60cfffffb77d4fbf5fd47ea7f4eaabb25ddad00ccd3c69e39c2ff66691100100d02c81640dadddbd6fefdeb
  | 1, 4 => 0xf0fd07e83f04aabbb5ddada1ff6effffd6ded0dd06e83f04332c3961c63dfff7e911001000ddd8001256aab3a5dda980
  | 1, 5 => 0x55444a22525eccd3d69e39e355444a22525ed0d506a83b04aaf76d993b56ffff69110010ccd3c69e39c2f0fd17e83f25
  | 1, 6 => 0x4882900ffffe7ffffceaab325f9ef2df0fd07e83f04fffff91100105548d266d4eba0b995ccada1f5fd4fea3f56
  | 1, 7 => 0x48000052dddfdefefdfb009100003b46f0fd87ecbf84f5f1c7eef9caf5fd4fea7f5e55440222520caab3fd9929f3
  | 1, 8 => 0xff2227ffc0eb554cda66d6ff55444a66d25effb327ffe908fffff931421cff2227ffe908ff6ef95584b1554cda66c4b9
  | 1, 9 => 0x222524efffffffffffff0fd07e83f0455444a22525ef5fddfecbfb5ffffffdfbdf3ffffffffffff000890400400
  | 1, 10 => 0xaabbb5d92d00fffff9110010ff6efff91614aab3259fe9eb00000060c62d554cda6496b555444a26d2fffaff27f93f04
  | 1, 11 => 0xff2227ffc008fffffb77d61cffffffffffffdddfdef83f145544ca2652deffffffffffffff2227ffd24effffffbf7bde
  | 1, 12 => 0x5004802405a222021010000fffffff93f14ffffffffffff020020010000554cda66d6ffffffb7ffffadeef3e79f39c2
  | 1, 13 => 0x5004802405a000000000000ddd7cebe7bdefcffd7febfe7f5fddfeeffffffffffffc018aab325992900fff7efbf7bde
  | 1, 14 => 0xfdffcffe7fde000c18000635fffffb33525eccd3c69e39c2009100002900fffffffffffffffffffff9daffffffffffff
  | 1, 15 => 0xffbbb7ffeda9ffffffffffffaab325992900fcffc7fe3fc6ddd7cebe7bde000000408421aabb25d92d00eefbf7dfbde3
  | 2, 0 => 0x55444a22525eaab3a59d2980faffb37596a5ffffffffbff7ffffffff3fd6ffffffffffffff666fffd25efffffd992910
  | 2, 1 => 0xaab325992900fffffffffffffefff7ffbfe7aabbb5dd2d80ffffffffe918000048000052ff2227ffc62dffffffffffff
  | 2, 2 => 0xaabfbdddafb555444a021052ffffffffd6fffdffdffeffffaab325992900a8bb95dcada1000018000031ffffffffedb9
  | 2, 3 => 0xfffffdddad10ffbbb7ffc4a9faffb7fdbfa50000d80000f3ffffb7ffffadfaffb79d3980ffffb7ffffadffbbb7ffeda9
  | 2, 4 => 0xffffffffffde00ddd80016f7fffff9110010ffffffdfbdf3ffff27ffff0c010008004018fff3e7fff9ca000000000000
  | 2, 5 => 0xffffffffff1cffffffffc4b9ff6efddd84b1aabbb5ddada1fffffffffffffff3e7f93900
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff0007ffc000c0c006003000003bb1dd8dbffffff8000000ffc3c7fff1c0ffc006003000003bb1dd8da000000000001f
  | 0, 1 => 0xf0fc07e03e00ccc3c61e31c00003801c0180ffc44e227240ff0007ffc000f0fc07e03e00ccc3c61e31c0003bb0000000
  | 0, 2 => 0xfffff800001ff0fc07e03e00000001dd8000003801c00c00003bb1dd8da0ff0000000000000007ffffff003bb1dd8dbf
  | 0, 3 => 0x3bb0000000ff0007ffc000fffff80000000f03f81fc1ffc0c006003000000000000000fffff8000000ff0007ffc000
  | 0, 4 => 0xf0fc07e03e1f000000000000c0c006003000fffffe1e31c0c0c00600300000fff8003fff003bb1dd8da0ff0000000000
  | 0, 5 => 0xfffffe227240f0fc07e03e00ccc3c61e31dfff0007ffc01ffffff8000000003801c00c00ffc44e227240c0c006003000
  | 0, 6 => 0xfffc4fe27e40ffffffe03e00fffc061e3000f0fc07e03e00000001dd8000333c39e1ce3f000000000000ffc006003000
  | 0, 7 => 0xf0c4062032000f03f81fc1ffffc44e22725f00fff80031dfffc44ffff240ff0007ffc000ffffffffffe0ccc3c61e31c0
  | 0, 8 => 0x7dfbdffc0f807c03c00f0ffb7fdbfa0000001dd800000c44800325f003bb0000dbf000000000000
  | 0, 9 => 0xfffffffdbfa0fffff9dd8da0f0fc07e03e00000000000000ff0007e00000ff0007ffc000ffffffffffe0003bb1dd8da0
  | 0, 10 => 0x3801c0180ffc44e22725f333c39e00e1ffffff8000000ffc44e22725f00000000001fcc03861e018033040820421f
  | 0, 11 => 0x3bb01c0180ff0001dd8000fffff8000000000000000000fffff8024040cfc3fe1ff1e0000000000000ccc3c61e31c0
  | 0, 12 => 0x3bb01c0180fffffe227040f0fc37e1be20000000000000000000000000ccc3c61e31c0fffff8003fe0fffc07fffe00
  | 0, 13 => 0x333c39e1ce3fffffffffffffccc3c61e31c0c0c3861c3180f0ffb0000000ffffffffffe0ffc44ffff25fffc046227040
  | 0, 14 => 0xffc7fe3ff3ff003b81dd8d80000000000000f0fc01c00c00ff00061e0000f0fc06003000ff3bb7ffcda0ff0007ffc000
  | 0, 15 => 0xfff8003ffff0fc07e03e00003bb1dd8da00c03c01e01df0f03f81fc1e0fffffffffffffffff8000000cc0007df8000
  | 1, 0 => 0x7ffffff000007ffc01f003bb1fdcfa0003bb1dd8da00000001fc1ff000001e1ce3fffc7ce3e73c000fff8003fff
  | 1, 1 => 0xccc3c61e31c0003bb1dd8da0000000000000000000000000333c39e1ce3f003831c18c3fccfbf7dfbde00003801c0180
  | 1, 2 => 0xff0006224000ffc44e02305f003801dd8c1fccc3c6003000000001dd8dbf003bb1c00c00fffbf7fffde0003bb0000000
  | 1, 3 => 0xfffc00000000fffff8000000fffc47e27e40003801dd8c00ccc3c01c0180ffc4480000000f03c81e41dfccc3c61e31c0
  | 1, 4 => 0xf0fc07e1fe20003801dd8c00ff0007ffc000f0c406203200303c31e18e3fffc7c800000000fff800325f000381dd8180
  | 1, 5 => 0xffc7fe2273ffccc3f61e31e000000000001fc0c006003000fffffffffffffffc48000000ccc0061e3000f0fc37e03e20
  | 1, 6 => 0x7ffffe0ffffc7ffffc0fffffffffffff3fc0fe07e00ccfbf0000000000000000000003801c00c00fffc4fe23e40
  | 1, 7 => 0xffc44e22725fccc3c61e31c000fff8003ffff0fc07e03e00f0c007e03000fffc4fe27e5fffc406227200ffffffffffff
  | 1, 8 => 0xff0007ffc1ff0003f80001ff00000000001fffffffffffe0fffff820421fff0007ffffe0ff0000000000000000000000
  | 1, 9 => 0x622725fffffffe03e1ff03807e00c00ffc44800001ff0fc07e03e00ffffffdfbde0ffffb7ffffbf000000000000
  | 1, 10 => 0x3bb1c00c00fffc00000000ff0007e00000ffffffffffff00000000001f000000000000ffc44e3ff3ffffffffffffe0
  | 1, 11 => 0xff3c3fffce20fffff8000000fffff9dd8dbfccc3c600300000000000001ffffc07fffe1fff0007fff25ffffffe3e73df
  | 1, 12 => 0x1f003831c18c20ffffffffffe0f0ffb7fdbfbf03003801c02000000622725ffffc07fffe00ccfbf7dfbde0
  | 1, 13 => 0xf004802405f0003f80001e0ffc7ce3e73dffcffc7fe3fc0fffc4fe27e5fffffffffc000fffff9dd8da0ffffffffffff
  | 1, 14 => 0xffffcffe7fdf003c38000e3ffffffe22725fccfffe1e3fe000fff8003fe0003bb01c019ffffffffff1c0ccfbf7dfbdff
  | 1, 15 => 0xffffffffffe0fffffffe3fdffffc07fffe00fcffc7fe3fc0ccc3c61e31df000001c18c20003bb1dd8da0ffffffffffe0
  | 2, 0 => 0xff000622401f003bb1dd8da0f0ffb0000000ffffffffbfe0fffffffe3fc0ff3bb7ffcdbfff0007ffc01fffffffffffe0
  | 2, 1 => 0xffffffe03e00ffc3c7fff1dffcfff7ffbfe0003bb1dc0d80ffffffffffe000004800005fff0007ffce3ffffffe1e31df
  | 2, 2 => 0x3fb9dd8fbfffc44e023040ffffffffc01ffcffc7fe3fdfccfbf7dfbde0003b81dc0d8000003800003fffffffffcda0
  | 2, 3 => 0xfffff9dd8c00ff3bb7ffc000f0ffb7e03e000003f80001ffffffb7ffffa0f0ffb61c3180003bb1dd8da0ff3807ffcc00
  | 2, 4 => 0xffffffffffc000fff800001ffffffe227240fffffe1e31c0ffffffffffe003000800401f000381dd81800f0048024040
  | 2, 5 => 0xfffffffffe00ffffffffc000ff0001dd8000333fb9fdcfa0fcfff7ffbfffffc3c7e03000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 302 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 302 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 302 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 302 then wireAt i else 0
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
  | 5 => 11
  | 6 => 378
  | 7 => 650
  | 8 => 179
  | 9 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xc0028daa5c56f2384e222e1d4b0266b841e52ee42f31adbe2d02325d1959ba9a15e59feb0b7eb76003faae90
  | 6, 0 => 0xb6623c90b1f1cc40b1b28700aea2f3f0aded78b0ad4ecbe0a306e6b09f9f31509d7b67009b19ae50974248c096af86b09577f51094c4cbc0942885b0938fc940920c110091f62d408e0513a0860049407ec874007daf5d507658637074e80e806fe23ef06f0b1cb06d2a9f90657b5bd0656eec8061b776c061a951d05e723b205d176c705bcd220057430c10565be2c053b3c2204958a0f0469507a041d32cc03d29e6a037de3a10379b731036c1ce60348823b0324d0eb030b84a902f791b302f6862102c57698029d88f3028646cf0283bf800273e6c501f59e4501ede67701e969b301ccbb4000d9540e00bdc80700b1c9cf00b113b9005c0120000e2fbf
  | 6, 1 => 0x15d60dcf15a3d2e115a022b61591ecbf1570d0e61569231e155bba751517209214c11261149b9d6d145f6ae11442cb2f1418d85b140692b813edcef413ba8b13139c658d137ed7a9132f309f130a147012ecbae712e3b13c1283d9df12742a49123590d711675fb8115ba2c4114f74fc1145ceb9113f8fb51132a3ce112e738610e619b9108ef43410847c2c101628970ffb70290fd2719b0faf572e0f8288700f752bb50f6ff8050f62b88a0f1b084c0ebedd240e83197d0e6486af0e09d8da0de775130dc820820d8308790d7e939a0d73c4de0d6af4b20d6191f70d1cbc860cda2a1b0cd4df360c62d37d0bf5e0e60be553150bce81e40bc464150b7aaa2a
  | 6, 2 => 0x258d2f072578e7d02568491d252a5810251f9dae25153e8324c0452024635127242f16fa23c7b0c023803b59236396e423214b6722ec787e22c13ba52297e4e4222ea5c022240db421e14ebc21c1959520e9dc8c20da530a20c14cd3205ec42f205387fb201002601f70735b1f504a3f1f45f1ca1f19797a1f15b8cf1f0b57361ee211a11e94baea1d8d3edf1d53f6871d50a66d1cf909ba1ce473d61cca8b731bf3702a1ba996ad1b7d20021b59f9b71b1c2fcb1ae278911a3d0cf519f626f6199c1804199a94c7198239e51952718d18f1093b18ea782817bf43cf1773a2b31770af8317148a4916f217d5169b38ed167c422d1650405f1629bce3161f3759
  | 6, 3 => 0x37a7883537214f2c36effa1f36b4114536ae73463659ec363651c7b535fbc31835a453d03598557435248aa1349f170f347d74ff34072abc33e4e865336da8c0335dcd863323d23b330b969932c61e5932c0fe9f32be8b51328aca9e303771ed300e8f9b2f97ba662eb63f662e3910312dd1c4c62dc827512d9611012d7f6fec2d79b0752d3f5c062cbf471e2c688ba42c6443fd2c2fa6e22c264be02c0550252bcdff712bba01312b955b202b58937c2adc43c32a98f8562a1d8fb129f12b3c29f0ce9f29cec54c29ca16e82968e6bc2851f92e282609b127faf43327b5891627b1a12927b1536a269038992640da03260b0e682600c54c25cac33325a76b20
  | 6, 4 => 0x54326c37536f0bf6529c1288521aa76951ed9d4251003b3450f4218c508168985004ea7c4e1c565d4da5f9004da0ee244d1f72474c32a4154c13653b4c0237b94ac7c6644a918dff4a3f69d549ffa561474b3be6474107a546ed5f2b4696d99645fb889a45cae78545c69dec45562cd2452baf59450febfb450ee6e1441280f043fe409a4379307d431f47ef42d3e37742c9e6fb4180540d4103d0c440fb895440dd88f4405281683fdf66f83fdabfd93fd80c553f88e9693f87c8f33f8478903f2575a23ee7cc8a3e26b92b3c62c6bf3c5ada4d3c00acb93bda405e3b50e0ed3b42634e3ac3255d3a77e8943a4b27f139a3879b38bb0a383891ac1a3823a518
  | 6, 5 => 0xe269e89cc3e03a50ba1b3075b2c45723aa3cf322a9ecf39c9dc6fd819d952cbd995a3716927f8450909d30ae8f10aeb68ed57bd48d4d7212887595558846a8528821ea428818e79f7ea157677e64344f7ad8154b7a9be7c179c2afbf797f7d0c76e6af2476c550db76195a387449ad3a731587a7718fc9736f18572e695897886859a71e66889adf66683ef465f8ab4864f5b9866421062e640bc5b961449010612465f7601dcfda5da3ea7b5d5a8b9e5ca5aa165b43a27e5b2d138f5af25cb458b46e3357f66e6a56d936485687b655565592f455fdf2be554a2eb3553de3fa54ddb09c54b1c873
  | 7, 0 => 0x5c30ab9058f21cd0567ecaf04f0f98a04ed9a1504e2a2dc04dedf6904c9094a04be1c080492ca4d0483256b04821b210476529f04521d3f041f742603ffbeee03db577103db0a1203bef7e603ba6efb0399ee080379ea0b0359c8b4035693c60312bfae03021d0c02e5392502e1fd3e02d1ae2c02cb1b6f029883c402928075028e61540289a0490289905702815d30026eb4a00250574a024fe93b024e9e440210327d0206dcc201d24ae501c04ac4018247ba01822ffa0172648b013551010122d05000ba40c200b1c9cf00a9329f00a5407c0076ab32006d829700692889003d12880037949700354fdc00352aeb002b7f61001cfcf80018b6ec0018b099
  | 7, 1 => 0xbe6d8b00bbae1cd0bb852450b5d487b0b45fbdf0b3563670b1441cb0af45a580aebf6070adda5ec0ad1b05b0abc20360ab8cd570ab77bdd0ab1ba440a90380f0a7fcf2e0a7edcc20a6d905b0a2338b60a106ae209ea152209d4d34709c391d609bce2bc09a1ebf0099bcba7098144cc0939c1000924cda009222002091a6140091279ca0908f6aa08f1948608e1926608d6c9c7089dcefe089344dd08822e42087e321308350b0d08311694082410a6081d403e08169f0607f0b7d107c9c30707bbcde407b080cd07aed75507a171d1079cd601079724630796e8cd078ddb9a077bfb8d073a043606f4273006f0b1cb06d67de006d22dd9068e6ca705e79fff
  | 7, 2 => 0x11facb3f11f0503211cab7b6119b5eb311445c25112ca205112bf137111fbd7c111a848f10e29b1b10d53d8110b06202109d8706108f54381048d81810321ddb0fa0521f0f958b780f8c1e080f807edc0f60ca710f5681d50f4aa93a0f3ec8f40f2ecd5f0ee265060eb33d480ea7daaf0e932f9e0e87735f0e856c040e71e48f0e67f3140e59de9a0e1866ea0e13ff7e0e06cfa60dfacd7d0ddcb45b0dc77d720dbfd4160dbf22910d9391a70d6c9f8c0d68bb470d6291890d3b3d430d3a43000d3a29250d149c370cfe3c890ce2a6790ccbeb6c0cc2a0790cbeeaa00c9ba5050c75a1470c62d37d0c246fbb0bfbabed0bf85a650bf157730bf01aaa0beb83f1
  | 7, 3 => 0x19e891f219c90de1199c18041915a8061910777818dc9ac318ab0c991888d635187e58cf185f980b18492d7e183f351618116f9917fb0a6c17ec47fa17ddefdc17c4fc4717bc9d9b177bb7f41729199016fd6d7916f390cb16d6ef7a16c7717c16658a89164bb0d21648b1b3162e4596162d1ed3161aa18d1568abc815565bb71540d2fb14d852b114d0852814b91bc714a9ac311497965e145b9e261457344d1454b022144b47fc14186a7a1409642313fcf83813d53e3f139ab5db137583b31359abdb1354b7bd132ee56413192b0b130d210e12fa983e12ef5c8c12dad16612d727e912cbaa4d12b4693212ac0e6612a49be6124ae6b9123fd9ef123dccb8
  | 7, 4 => 0x234d807c2331f46e2327d52a231d827922e9e8e122b0948722aef98622ad81822297e4e4228b12f42251c126224b8d9222117d5d21f5630f21b6d1f021591329213f522f213559cc211a5e2320cb530c20c2090e2070198f206afde720548299204b4d0b202f652720240b89201c187f1fe1ffe41f7aa74d1f6f7d9f1f2840f11ee349e81e857b961e4f261d1dfb3e521dd8d6cd1dba154b1d61d8c61ca819231c93234a1c92e60a1c7500dd1c6614691c5520231c107da31bdc2a461bd78e5e1bbbd4871b963fe41b7cdb571b532dd81b1dd70d1ad395491ac2d02e1ab2ac1b1a8b5d9f1a6d335f1a4886731a3d0cf51a22d58d1a1156ed19fc30e919f5aa4f
  | 7, 5 => 0x2dbe8e8f2d62573d2ce4ec492ccebd372cb8050e2c9db8852c8c40182c6628232c4cfc582c3d5ab92bead9f22bba01312bb4f6172ba31bcc2b8ce9c12b73aa482b5ff0042b27b6e92b019b1b2acd28b42ac8f5312a4888e82a1438aa29d74dc129cec54c29b902ab2951b71b293257f528bf9f012869847a284a363e28374e1327e71dc2270c1706270bdc8e2704b77327026c9526fb16df26b0c3912679e801261a197425da71fa25b7c98f2578ac1d256b6a74253e8e1e25084a6524fdff9524db928a24d3abbc24b15278246fb425242c7d402413bdfc240a0d262406641823f6b37223a46f72239a520c2389000b2381383f2369ed552350b70e23500a43
  | 7, 6 => 0x3b0236753ac5af1e3a8638383a8202833a18cb2139f5ae2839de97f639bf470839b2660d39a9e8893979f2f738f4b11438b341ec3885df353733bcd73709517e3707041f36d3393f36cc2df3367ae8293662b2883655356235f9c90335db813c35d4f7fd3581f1b034cb33d33464ce2e344acd3d3433c5f63417b56134083aa5338ca73c337fb783337f73fc3379d0413372160a333f7abe32ddb05532bffb4032a1e9ea329ce554328a5f6332763767324383e5323d196f321d9e2631d35ebb312a586c3116ee4e30c9d105306745153046f52c2fd6ff792fbd11262f4e6ca02f2a52e72f1ffe9a2ef649602e883a7d2e3ec9882e2099fb2ded155f2ddb71af
  | 7, 7 => 0x4a188c624937b04c4927280648ffc65e48adfd744733eeca46be71344674f02845fb889a45ebd0ec45b7862d45ac7e96459aa1cb4585c384456fae6e437d51d343757492431c51b5429c073a4280e10842655dbe4240b4b4421a311842198704419e3b6b41789b24416b9fd34116a22340c985da40bad02040b47b7740acc3e94046b807403f1827400dc25b3fd866943fb1157a3f7216343f5b734c3f4f9ef93f32112e3ef4ac333ee1babc3ed455383e580a143e5417643e39c7203e0c34393de0d5713dcaadf73d7f76093d5edd223d1615c53ca1ec973c7cb3ee3bd6bdb43bcef5e83b501cc03b42634e3b4104263b3a36273b2ced0d3b059b5c3b047be8
  | 7, 8 => 0x5f81ac735f2b2d6f5f0c2edd5ecbe1ab5de53e1d5cb384c45cb169075c7383a15c42499d5c0a00b25babbc025b7683ab5b5364b25b511dd75b2718f65afe87ee5a92eea95922351a5905787658b045a45832c5af582a76f35823e63a580b760658098c135803a14357e1544357b904735673acb05624733656038fff55902bd65588ceb1557fc5e4551182a054b025af54877547537964775369c8d9533369e952a23f3252630c26522dfa875226e0fa516bccb750657c4150560ced5014a3bb4f6f0cd54f3bfa6b4f3160194f04c00f4e54e9414e1734294dca90b24d69306b4ccb26c54c908f384bcd93aa4bbf08a74ad382c54a7ff1c04a77c03f4a746280
  | 7, 9 => 0x99a2289896e4aeeb92d2924a90dfdc0f90685af48ff8c5c68faa71b98f50b3d58ed44dc18e01b7738b63455089ff79f888ff1b4987b8ef6b87559ce785ea588285757f1184b7470b849981408443042b814f2c34813fc98a80fac6797f8d97547f40c1e97d1283627c6ec3d7775cfea8772cbe9075b3f9ca74c134ec7382905c73401a5d7078349c706adb127059038e6fe86c9d6fe62b0f6d1b77e26cafc9b16c94af7a6afafe046af901286a1417e569adb833696bdbc368e33748679789e566f7d17c6518c61264dc59c6641b41a363cd5a5063aa2b0d632d5e7e631f731e62dcbf7262af3216616f10d061534f1160fe62b960b283b4606f8655605d354f
  | 7, 10 => 0xd7767ee9d4071ffac86e3f2ac3e03a50bd733620ad6dc75ba62ce778a0e7a9bda0b63a239d218454
  | 8, 0 => 0x1d2ea8861ce7c06d1cc7c8931cb7aa7f1ca7f5501bbb2df219fc30e919830eaa192cf51118f457cc18f209d518ab0c9917bcfd9f17118b96165e408b15e91da414a726b8140e6aaa13fcf83813b666211344dcd812a49be6110b1ae310e5719d0fc5a7110f7464f40df7630e0d8ada2d0d745b590d68bb470d1549660bf6d1250be385c70bc218110b459c9b0a2338b60978307d0921466b08c87db008822e420880bea408169f0607f813f80741a022071abf1006f0f2dd06f0b1cb0656eec805dd151404f667ef04bdd36904958a0f041b378903ce6bac02946803029385fc01ae73400122d050011e530b0107e7ee00fcfdf700a5407c00a1347500806deb
  | 8, 1 => 0x42c026ab4046b8073ec7a5aa3d3b11083ca70e573c9c69263c3551483bd6bdb43bcef5e83b8fb4ae3b7419263a048e473a02fc0e3979f2f73964d12d3694571b367c160735230ddc34e0e0f3338c2cb8331ce0c73270933631442f523086ddfd304ef99b3012a4f72f2d898b2e7adc7c2e36cb5e2cd722012ca630a72ca4a3b62c2e18562c07dfb32ba31bcc2afd0c7d2a4888e82a24deb8291568b728b1319c285a025c285450cb283dd1f727ea46a2269e330324345b27242801fc23ee1a3923803b592342180122616a4a2253daa821ea6c4321b8e5a121625264206afde71fe3c9e11f45e4c11eb07c591e2dea741deee1881da034171d6c19eb1d588064
  | 8, 2 => 0xd7767ee9c3e03a50bf89c93eb98cbdc5b49be0cda0b63a239e38162b9aaabf399a8367a5987dc2d597af8da18e01b7738c6de37b8b6345507521a6b47272a32870ba0b8c6ff4d9fc68cbee9b677b869966f7d17c65fb573665cc231b647f303e62de285c62c57de862b19471614d84075f81ac735ef6eb295e7396e65cd7b7a95b66dde159763d3658e3bc3a5588ceb15422214152a23f3250560ced5039929b4fd72df04fd054d14f9164b24ec8a5d24b15f7bd4a77c03f497e5c3b4794f6c84687a0be467d952843b25867
  | 9, 0 => 0x68cbee9b62c57de83979f2f73012a4f719fc30e9
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x10540414c0c00a88804029950105303a8192069800010d42480f1aa0122600595008d30000200069018000810480182a021a6060020100202
  | 6, 0 => 0x1aa801000000e02880c00000802020023409200000aa601008000000000c00a201a404000000000100000000020000000000000488124040000000005000240710000000000000000000000200000000030021a0890180006424800000500440059500d1303001220490000000000004000400c404000000000000188629010004101880000000000040040101200000000308002540424c0c00000000020000000002
  | 6, 1 => 0x80051010011520080c0020804404000180e20000004049010011500880c004a80440000018c020100010011000014d0188000000000004005444020300000030818005530080c000301a40000154c020000000000028014c04480000a480c404000380d20100004089008008d0248080000000008000000000300000000008000000000800000142080041411203000000000080080008804000501c4040035440201
  | 6, 2 => 0x4689018010002880c00000000060000000000000000000200000000008004a00c404000200620000292201000004141480c0003080400000390020000000000020000801880000a88804000002806202000000000000000000014000301240000028062030008220100801141048080007082406000000000000080209008001102880c0000004200000000000100292031000000203880800000000020053011200
  | 6, 3 => 0xc081008014910080c00400124060010041200000240510100144304800002a004400004140e203000000000180000018410006a0124060021409202000000000000095400800004aa0040400018092020000408901801440348080000200204005404120200000000018000a01880000a888040200008102030012a801010010002880c000400c4040002806202000aa601010009530080c000000000a0052440200
  | 6, 4 => 0x1c801010000a008800000300440400024852020012a6010000000000010004001c404000381120100212049000000501080c004a880402005344020300004089008014d10080c000100c402005304120200000000008014c04480800a000c402000181220000024049018009410480c0020880404000390920000000000000000a044800002081440600038022000020a089008000010040c002081c4040052440202
  | 6, 5 => 0x820310100114104800000000000a0052041202002a22010180145244800006a80c402003449120100014031008014d10080800000000060003812200002880690080002048800000901c40200000000000000c04900000810488040000000004000200d202000280910180000000000008a01a402003550020200292201000000224480c00a2022400002440920000082201018000000000c000121a406005100d200
  | 6, 6 => 0xc8490180000000010000000000400000000020002c489018014c044800000100c40400008062000001c201008011401880c0009080404000081120100000000018001010480400070124020010440202000000000080000008400008a804402000000000200000000000010d04480c002a900406005300920100228209018000000000c002a98040600350112020029a201010000604880000a4880402000440e201
  | 6, 7 => 0x14089018004104880c008a980400000484120200000000000000000000800489a240600350412010011a0490000091038800000000000800000000030001c489008000203880000a20124060053041202001000490080011400800008a01a404003504120200082091008000000000c0000004200001040a20300082201018000800880800a800c402000181220200000000020000e0288000000004200001040a201
  | 6, 8 => 0x80151018808000918040600000c0103002804690000012038804004aa00400000000000100004031000000e01880c00042024040010041202000822010000006044800008482240200018112010029203100000021048000000000000001550020000000200800000a00880000a201a406001044020300004031000000202880c000000420a000588d20000082011008000600880400a80824000000000003
  | 6, 9 => 0x2c42900000950088080006a1a40600018d1203000000000000151100804000000c20a0005406202002a0209008000e42480000a688040000044022020008202100000540348000003012404004500620100228031008000201880c0000000006001550020200080209010000224480c000000000000250062030000003081800411008040000000002000480920000080209000015132480c00090124000052005203
  | 6, 10 => 0x14489008014c044808000900c4000000905203002982090180014028800004a88040000000000040001c64900000553008080001012400000181220000000000010000624480c0001082404002500620200000000000011403480000a880c406000080a201002a2201018000204880c00a880c402000380a203000000000280000000004004a9804060045402201a61220498180041100800000490040200254c0202
  | 6, 11 => 0x100c400000000000000082031000000641480c000008020000018022000022a201000000e02880000a88804060053041203002808290180148104804000302240400000000000000c4890180002100804008a9004060045480203000822010000149100800002080c40200104022020012a201018015100880c00489a24060052440200
  | 7, 0 => 0x100000000004000000c20000028062030029a201018000010440400000000000000841202000000000080000124400000001a206000000000400212869018000000000c000521a402000001210300000000008000004440c000000c20000000401030000003080800000000040003022404000000610100000000000001200880400000000020000006103000000000100000000008000021a2020001811201
  | 7, 1 => 0x80000434400000000c206000000a1030000000002800000000000000000000000004d1010000005080800000084000000180200000000a10200288069018000001840400050a24060000002100002a020900800000084080000000006000000910300000000010000e018808000500c406000080d20300000050808000001840c000020a206000004d10100000070818000002840c00000822000001909202
  | 7, 2 => 0x2a0069000000041440c00000122020000000005002922010000000000010000000c2060000000003002a2201010000032440800070044020000000000000040910000000000000000b122400000080a20200000200810000a018800000000c2040000091102000006488000000000004000000000000000061000000000001000003044000000004200000000000200000000008004010480c000000c2000000012103
  | 7, 3 => 0x1c091000000031440c000000000a000004d101000000308180012028804000901c4060000012102000142010100012018804000900440400000c010200000000018000010040000001a22060000009100000000308180000344404000000c206000000210100000000018000001840c0000000008000001110300024031010000003440400070044000000002101000000888000002038800000000c2000000049101
  | 7, 4 => 0x29201100000000384080000004200000000e103000000208180000000000000000c2040013406203000000000080000000004000000000000000021030000003081800000284040000212200001004120000000820810000003440c00a88804000002802200000000708100000048408000502440600000911030000000001800000084000000000008000380220300000050800000000000800000000060000040103
  | 7, 5 => 0x24051010000002440800000000060000000001000008008100000018400000010a20000000000030000001080800000000080000004204005200d2030000084881000000484040000192202005244020100000030818000000841400002002040000006103000040310100000000004000000000600154022030000007081000000084040000024200000000000200000000008000032440c00000000000000004103
  | 7, 6 => 0x400000a220400000061000000000001000000000140009004402005240220200000648808000041440c000020a2020000011102000000000000000104400000000c200000000000100000070800000e10080400070144020000000003000240310000000144404000000000600028062010001c031008000001840c0000000002000000810200000030810000000000c000000000a0000002102
  | 7, 7 => 0x10818000023440000000000020000100100000000000180000044404000000c206000000e101000242490100000008400000500c40200000401030001408901000000000080000004204000000000400000400808000a0448040000004204000000000100000688818000002440c000000c200000000e10300000200808000002840c0000000000005444020100000090800000001840800000000000000000003
  | 7, 8 => 0x10000001040400a480c40200534492000029a201000000001040000a68804000000000003000000908100000008400000000000800000061000001c011008000212480c000000000400000000000000001081800000384000001092400000000a1000001c0510100000018404000000c206002448d200000000000180000100408000001420000000021010002406901001494348000000000000000000e105
  | 7, 9 => 0x20880000004244000009004400000000d10200000050818001201880c00000000040000000002000000000000151100800000000c20800000000010000005081800000484040000082202000008510300000088800000000000000488124000000051100000002008000000314400000000000000544402020000082080000000000000000000004005440620300000600810000012440400a60824020000006101
  | 7, 10 => 0x4688100000000008000100c406000280220200000288810000010440000000822020000012100000000308180000410400000002220200000000020001426901800000084040000000006000000610200000000008000032440000000242040000002102000000108180000018404000000000200000401030000001081800000000000000004204000480620300024011010000002840400200824000000002102
  | 7, 11 => 0x50810000012440000000000040000051101000802090080000000000000001c200000010510300000000028000001840c0000000006000000000100000070818000000840400000222060000006100000004888000000014404000000000a00000000020000064880000000284000000080204000000e10200000010800000002840c0000000002000000000500000000010000001840c000900c4000000002105
  | 7, 12 => 0x42010000000000000000000c206000000d10300000000010000000000c000000c20400000000000000003081800020288000000000006000385120200000200810000000000c0000012200000000210000000088818000034440c0000004206000000e103000008488000000018410000000420400000121010000024881000000000000000082200000004110200000200818000001840c000001c2020000105103
  | 7, 13 => 0x10818000000000400050a24000000005102000002008100000028410000000c200000004910200000000010000004440c0000000002000000d103000000708000002018800000100c40200000000000000068880000001004040000014202000001210300000000010000001840c000019220600048022010000000001000000084080000000004000000000000000068810000000840000002122060000000001
  | 7, 14 => 0x108100000000004000000c2060053402202002a22010100000018404000001c2000000000004000002488180002018800000000c2040000091102000000908100000000014000001c206000000210100082031000000000000800a012240000018d120200000030818000002840800000042000000006103000000108100000028408000000c200005344020000000010800000a04880c00000822000003849202
  | 7, 15 => 0x2a2201008000010440800208a240600000121000000007080800120088080000004202000000210200000030818000002840000a8880406000488d201000242690180000008408000901240200000021000000020880800000404040000000004000380a20300288069008000004840c00000802060000006100000000000000105044804000008220400000000050000001081800000244080000024202000000a100
  | 7, 16 => 0x68880000000000040001122406000480e20200000010818000000000c000000c20200000121030000007080000021248000000000000000000210100000048810000000840c000000000600000000020000000001800001004000001022406000540620100000268810000a018800000000420000038092010000009081000000000040000000004000000210300000010810000001040800000242040000049103
  | 7, 17 => 0x10810000004440c00000042040000000005000000000100000028408002480c400000000000300000070810004010480c0000000002000090d20000000208818001634480c0005082404000480620100000090800000031040c000001a2000000006102000000108000000008404000002220600000000010000003081800020188040000212200000000210300000488808000000000800200824040004806201
  | 7, 18 => 0x1081800000084040000004208000480220000000000028000a10480c000020a206000088d20200000000018000032440c0000192200000000000100000050810000001841400a88804060000091103000000000000148104804000001420000000000030000007081000120288080000000000000000210100292201010000010440800000042040000009102000002008180000000004000000c2060000009100
  | 7, 19 => 0x180000028404000000420800500d1203000002008000000000008000000000a000000a10400000000000000000000000000000000000000000000000688080000010404000100c406000480a200000000308000000024400000000c20400050062010000403101000401048000000010204000000e100000000308080149008800000000c2000000010101000040310180012104800002000c4000000041100
  | 7, 20 => 0x420600000061040000020081800000000000000004206000000000400000208818005400880c000000c2040000006100
  | 8, 0 => 0x248818000002440800000000040000002101000002008000000000000000000420200000000030000000001000000000000000000000000004010200000468818000000000000000000040000000001000002488100000000008000011a200000000000300000000020000000000c000000c20600000000020000009080000000000040000122204000001110000000050808000001840400000922060000000002
  | 8, 1 => 0x6880000000000000000000006000000d100000000000180000000004000000000000000000030000026880800000084080000022206000000610300000000008000000000c00000a2206000009110300000000018000001840000000000000000041101000000908100000018408000009a204000000a10200000248800000000000c0000000000000005110000000288810000001840c00001222020000011102
  | 8, 2 => 0x50800000000000c00000042020000009102000000508100000018400000000000400000000000000020881000000000000000000004000000000300000200810000004440c0000000008000000000000000000018000000000800001a22000000000000000006888000000324408000008020600000000000000000000800000000080000000002000001110200000000000000000000c00000042040000000002
  | 8, 3 => 0x28881800000084080000000000000000000100000010810000014440c000000000a0000006103000000108100000000004000000000200000000000000046880000000000040000000006000000000500000000008000000000000000000040000006101000002088080000000008000000000600001091000000005081800000000000000000000000000000000000248818000000000c00000000020000040103
  | 8, 4 => 0x46881800000000000000000002000000210000000000008000001840c00000000040000000002000000000000000008408000001220000000d110000000030810000000000c00000000080000000005000000000180000000000000001420600000000030000000000800002344000000080206000000000000000000018000000000c0000024204000000000000000208810000004440c00002122000000012101
  | 8, 5 => 0x840c0000000000000004110300000000028000000840c000000c204000000a100000000000000000024408000000000a000000910300000000000000003440c0000000000000000000000000000020000010440000000922000000000003
  | 9, 0 => 0x300000000010000000000400000000000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_117 roots_117 8 s ws hint
  | 1 => checkCutEntry dom_61 roots_61 8 s ws hint
  | 2 => checkCutEntry dom_109 roots_109 8 s ws hint
  | 3 => checkCutEntry dom_93 roots_93 8 s ws hint
  | 4 => checkCutEntry dom_29 roots_29 6 s ws hint
  | 5 => checkCutEntry dom_101 roots_101 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 41 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_109 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_93 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_101 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)]]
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
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 41 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 41 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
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
private theorem z6_368 : ∀ i, 368 ≤ i → i < 378 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 368 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 378 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176)))) (range_split (range_split (range_split z6_192 (range_split z6_208 z6_224)) (range_split z6_240 (range_split z6_256 z6_272))) (range_split (range_split z6_288 (range_split z6_304 z6_320)) (range_split z6_336 (range_split z6_352 z6_368)))))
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
private theorem z7 : ∀ i, 0 ≤ i → i < 528 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 z7_240)))) (range_split (range_split (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304)) (range_split (range_split z7_320 z7_336) (range_split z7_352 z7_368))) (range_split (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432)) (range_split (range_split z7_448 z7_464) (range_split z7_480 (range_split z7_496 z7_512))))))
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
private theorem z8_128 : ∀ i, 128 ≤ i → i < 142 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 14 128 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 142 → Z 8 i = true := (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 (range_split z8_112 z8_128))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 12 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 12 0 = true)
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
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 11 := by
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

theorem low_125 : Lower dom_125 roots_125 goal_125 11 := S_125.noCircuit

def isoMv_126 : List (Nat × Nat) := [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_126 : Lower dom_126 roots_126 goal_126 11 :=
  lower_iso isoMv_126 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125

theorem low_127 : Lower dom_127 roots_127 goal_127 12 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 4, 5)] (by decide +kernel) (by decide +kernel) low_126

def target (x : Fin 7 → Bool) : Bool := (1334440654611334209123612332502618399 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [2, 13]⟩, ⟨.or, [1, 14]⟩, ⟨.or, [0, 15]⟩, ⟨.and, [10, 16]⟩, ⟨.not, [17]⟩], 18⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 target 12 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 128, dom_127.testBit r.val = true →
    roots_127.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_127.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 target t → 12 ≤ t := by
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
  show 12 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_97258__k12_aux

theorem PEqualNP.Outside.V_meta_97258__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (1334440654611334209123612332502618399 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (1334440654611334209123612332502618399 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_97258__k12_aux.upper, PEqualNP.Outside.V_meta_97258__k12_aux.lower⟩
