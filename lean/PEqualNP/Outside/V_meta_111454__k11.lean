import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_111454__k11_aux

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

def dom_116 : Nat := 0x110011001100110011001100110011
def goal_116 : Nat := 0xfffffffff0f00000f0f0000000000000fffffffff0f00000f0f0000000000000
def roots_116 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_120 : Nat := 0x1010101010101010101010101010101
def goal_120 : Nat := 0xffffffffff00ff00ff00000000000000ffffffffff00ff00ff00000000000000
def roots_120 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xff88000088000000ff88000088000000ff88000088000000ff88000088000000
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_91 : Nat := 0xf0f0f0f000000000f0f0f0f
def goal_91 : Nat := 0xff88ff00ff88ff008800000088000000ff88ff00ff88ff008800000088000000
def roots_91 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfffffffffff0ff00fff0000000000000fffffffffff0ff00fff0000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_115 : Nat := 0xf000f000f000f000f000f000f000f
def goal_115 : Nat := 0xffffffff888800008888000000000000ffffffff888800008888000000000000
def roots_115 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xfff8000088000000fff8000088000000fff8000088000000fff8000088000000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xfff8ff00fff8ff008800000088000000fff8ff00fff8ff008800000088000000
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xfffffffff8f80000f8f8000000000000fffffffff8f80000f8f8000000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffffffff88ff00ff88000088000000ffffffffff88ff00ff88000088000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffffff8ff00fff8000088000000fffffffffff8ff00fff8000088000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_116
def pairsG : List (Nat × Nat) := [(20, 52), (20, 84), (32, 96), (36, 52), (36, 100), (48, 52), (48, 112), (64, 96), (68, 84), (68, 100), (80, 84), (80, 112)]
def r1sG : List Nat := [20, 20, 32, 36, 36, 48, 48, 64, 68, 68, 80, 80]
def r2sG : List Nat := [52, 84, 96, 52, 100, 52, 112, 96, 84, 100, 84, 112]
def mpG : Nat := 0xfff
def pool6G : List Nat := [74921750574176]
def xsM : List Nat := roots_116.map (· &&& dom_116)
def goalM : Nat := goal_116 &&& dom_116
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x7a7e36cf
  | 4, 0 => 0xaa8f48d2
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x110000001100000011000000110000800080008000800080008000800084400440000000000440044000000020000000200000002000000020000110011001100110000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x5184
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 117 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc6331b07c003f80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd6b73bafd52bfd6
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_116 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_116 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_116 == dom_116) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_116 goalM u ys) : RunD dom_116 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_116 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_116 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_116 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_116 roots_116 goal_116 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_116 goal_116 := by
    have h0 : isConstB dom_116 goal_116 = false := by decide +kernel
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

end S_116

theorem low_116 : Lower dom_116 roots_116 goal_116 5 := S_116.noCircuit

namespace S_120
def pairsG : List (Nat × Nat) := [(8, 72), (24, 56), (24, 88), (32, 96), (40, 56), (40, 104), (48, 56), (48, 112), (64, 72), (64, 96), (80, 88), (80, 112)]
def r1sG : List Nat := [8, 24, 24, 32, 40, 40, 48, 48, 64, 64, 80, 80]
def r2sG : List Nat := [72, 56, 88, 96, 56, 104, 56, 112, 72, 96, 88, 112]
def mpG : Nat := 0xfff
def pool6G : List Nat := [88064818438216, 88133135255648]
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
  | 0, 0 => 0xf8cc6037f00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xafacd6577fad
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

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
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

namespace S_59
def pairsG : List (Nat × Nat) := [(11, 27), (19, 27), (19, 51), (24, 56), (25, 27), (25, 57), (26, 27), (26, 58), (35, 51), (40, 56), (41, 57), (42, 58), (43, 59), (48, 56), (49, 51), (49, 57), (50, 51), (50, 58)]
def r1sG : List Nat := [11, 19, 19, 24, 25, 25, 26, 26, 35, 40, 41, 42, 43, 48, 49, 49, 50, 50]
def r2sG : List Nat := [27, 27, 51, 56, 27, 57, 27, 58, 51, 56, 57, 58, 59, 56, 51, 57, 51, 58]
def mpG : Nat := 0x3ffff
def pool6G : List Nat := [53983766059832]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xeddca6c6
  | 5, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c0c0c0c0ca0a0a0a0a0a0a0af0f0f0f00000000f0f00000f0f0000f000f000f000f00808080808080808
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x346c5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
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
  | 0, 0 => 0xc671cd537ffc03e0fe07be41107
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd675dd577ffeb3ffffafbed5157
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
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

namespace S_91
def pairsG : List (Nat × Nat) := [(8, 72), (9, 73), (10, 74), (11, 27), (11, 75), (19, 27), (19, 83), (24, 88), (25, 27), (25, 89), (26, 27), (26, 90), (64, 72), (65, 73), (66, 74), (67, 75), (67, 83), (80, 88), (81, 83), (81, 89), (82, 83), (82, 90)]
def r1sG : List Nat := [8, 9, 10, 11, 11, 19, 19, 24, 25, 25, 26, 26, 64, 65, 66, 67, 67, 80, 81, 81, 82, 82]
def r2sG : List Nat := [72, 73, 74, 27, 75, 27, 83, 88, 27, 89, 27, 90, 72, 73, 74, 75, 83, 88, 83, 89, 83, 90]
def mpG : Nat := 0x3fffff
def pool6G : List Nat := [73714847914824]
def xsM : List Nat := roots_91.map (· &&& dom_91)
def goalM : Nat := goal_91 &&& dom_91
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd863fc56
  | 4, 0 => 0x79b325cd
  | 5, 0 => 0x7083f37a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0000000000000f0f0000a0a0a0a000000000a0a0a0ac0c0c0c000000000c0c0c0ca0a0000000000000a0a0000f000f00000000000f000f0080800000000000008080000f0f0f0f0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x5184
  | 5, 0, 0 => 0x65285
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 92 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3e0fe0368deb1cc7c300d8000f9f000183ff000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3f0fe8769deb5cd7c741da2affbf5415a3ffad7
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 22 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 22 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_91 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_91 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_91 == dom_91) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_91 goalM u ys) : RunD dom_91 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_91 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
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
  scr dom_91 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_91 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_91 roots_91 goal_91 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_91 goal_91 := by
    have h0 : isConstB dom_91 goal_91 = false := by decide +kernel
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

end S_91

theorem low_91 : Lower dom_91 roots_91 goal_91 6 := S_91.noCircuit

namespace S_124
def pairsG : List (Nat × Nat) := [(8, 72), (12, 76), (20, 52), (20, 84), (24, 56), (24, 88), (28, 60), (28, 92), (32, 96), (36, 52), (36, 100), (40, 56), (40, 104), (44, 60), (44, 108), (48, 52), (48, 56), (48, 112), (64, 72), (64, 96), (68, 76), (68, 84), (68, 100), (80, 84), (80, 88), (80, 112)]
def r1sG : List Nat := [8, 12, 20, 20, 24, 24, 28, 28, 32, 36, 36, 40, 40, 44, 44, 48, 48, 48, 64, 64, 68, 68, 68, 80, 80, 80]
def r2sG : List Nat := [72, 76, 52, 84, 56, 88, 60, 92, 96, 52, 100, 56, 104, 60, 108, 52, 56, 112, 72, 96, 76, 84, 100, 84, 88, 112]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [88064818438216, 74887791396948, 74956581910600, 74956244530272]
def xsM : List Nat := roots_124.map (· &&& dom_124)
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
  | 5 => 3
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x966cf63a965ff8fb883076ed
  | 6, 0 => 0xdb77178
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x88888888000000008888888800044440000444400004444000044462222222222222220000000000000000000000000000000111111111111111188888888000000008888888800000004444000044440000444400004444000220022002200220022002200220022010101010101010101010101010101010
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x88f5591aac6885
  | 6, 0, 0 => 0x34455
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 125 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff003fc7c7f03ff0000003ffff00ffc038380fc001e3cc7066ce
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6d002ac5c5503ff956ac01aa5492ffd53a3aafc455e3ccf0e6ce
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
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
  | 5 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xdda2075ab29681246946ba645075020d0db77178
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x19
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_116 roots_116 5 s ws hint
  | 1 => checkCutEntry dom_120 roots_120 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_116 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_124 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_124 goalM u ys) : RunD dom_124 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_124 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_124 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_124 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_124 roots_124 goal_124 7 := by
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

theorem low_124 : Lower dom_124 roots_124 goal_124 7 := S_124.noCircuit

def isoMv_115 : List (Nat × Nat) := [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]
theorem low_115 : Lower dom_115 roots_115 goal_115 6 :=
  lower_iso isoMv_115 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_91

theorem low_63 : Lower dom_63 roots_63 goal_63 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0f0f0f0f0f0f0, 48, 52)] (by decide +kernel) (by decide +kernel) low_59

namespace S_95
def pairsG : List (Nat × Nat) := [(8, 72), (9, 73), (10, 74), (11, 27), (11, 75), (12, 76), (13, 77), (14, 78), (15, 31), (15, 79), (19, 27), (19, 83), (20, 84), (21, 85), (22, 86), (23, 31), (23, 87), (24, 88), (25, 27), (25, 89), (26, 27), (26, 90), (28, 92), (29, 31), (29, 93), (30, 31), (30, 94), (64, 72), (65, 73), (66, 74), (67, 75), (67, 83), (68, 76), (68, 84), (69, 77), (69, 85), (70, 78), (70, 86), (71, 79), (71, 87), (80, 84), (80, 88), (81, 83), (81, 85), (81, 89), (82, 83), (82, 86), (82, 90)]
def r1sG : List Nat := [8, 9, 10, 11, 11, 12, 13, 14, 15, 15, 19, 19, 20, 21, 22, 23, 23, 24, 25, 25, 26, 26, 28, 29, 29, 30, 30, 64, 65, 66, 67, 67, 68, 68, 69, 69, 70, 70, 71, 71, 80, 80, 81, 81, 81, 82, 82, 82]
def r2sG : List Nat := [72, 73, 74, 27, 75, 76, 77, 78, 31, 79, 27, 83, 84, 85, 86, 31, 87, 88, 27, 89, 27, 90, 92, 31, 93, 31, 94, 72, 73, 74, 75, 83, 76, 84, 77, 85, 78, 86, 79, 87, 84, 88, 83, 85, 89, 83, 86, 90]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [78130137748552, 31985985865755, 78190133069908, 89159714427987, 25354388654107, 73714911630408, 77095054285640]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 4 => 1
  | 5 => 7
  | 6 => 8
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd2cdf33
  | 5, 0 => 0xa48eddf088637f43718ccd8c63157a3062bc3ece3882918b2ccbcb18
  | 6, 0 => 0xc9b9266ab6d73b30981c673a83d52acc755dd7706e68de923f1428582e5a3822
  | 7, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000f0f0f0f0888800000000000088880000ffff000000000000ffff0000fff0fff000000000fff0fff0ff00ff0000000000ff00ff00f8f8000000000000f8f80000888888880000000088888888ffffffff0000000000000000
  | 0, 1 => 0xcccccccc00000000cccccccccccc000000000000cccc0000aaaaaaaa00000000aaaaaaaa0000ffff000000000000fffff8f8f8f800000000f8f8f8f80000000000000000ffffffff00ff00ff0000000000ff00ff777777770000000077777777
  | 0, 2 => 0x555555550000000055555555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x188204
  | 5, 0, 0 => 0xce16014a35840aa28ce1529c290294674014a33980a520c205
  | 6, 0, 0 => 0x14670814677b580628cef80194519ded629ded4818a33bc2062906f6818a33b9a06
  | 7, 0, 0 => 0xa33bda06
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 34
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 96 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff07c1f3e0000000018c00ff0007fffc0000ff07fff3ff000007fe03ff000007c1fc0000c0c0018f18fffff8000000
  | 0, 1 => 0xe0f0e631cf9ce0000631cc001cccd18daf5a00fff80003ff00ffc7c1fff8000007fffffffffff801fc00ff3f3ffe70e7
  | 0, 2 => 0xe3332e7250a5
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x49ff07c1f3e0248082958d08ffaa87fffd08dbff7ffff7ff92557ffe87ff6daa87d5fd0824c0c2958f18fffffd6b7af7
  | 0, 1 => 0xe4f0e6b5cf9ce4a086b5cd083cccd39daf5a0055780002f76dffc7d5fff80000029485086daa80017800db3f3d6a70e7
  | 0, 2 => 0xc3332c6250a5
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 17 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 17 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 17 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 17 then wireAt i else 0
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
  | 5 => 4
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x40b755b9
  | 5, 0 => 0xda7f40175dfb6a28368efc500dfda176
  | 6, 0 => 0xecc79d57dc0183aa7043c7682045feb6
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xc4100001004035040200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x59
  | 6, 0 => 0xff
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_91 roots_91 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_95 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_91 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_95 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_95 == dom_95) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_95 goalM u ys) : RunD dom_95 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_95 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 0 = true)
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
  scr dom_95 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_95 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_95 roots_95 goal_95 8 := by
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

theorem low_95 : Lower dom_95 roots_95 goal_95 8 := S_95.noCircuit

theorem low_119 : Lower dom_119 roots_119 goal_119 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa00aa00aa00aa00aa00aa00aa, 50, 51), (0xcc00cc00cc00cc00cc00cc00cc00cc, 49, 51)] (by decide +kernel) (by decide +kernel) low_116

namespace S_123
def pairsG : List (Nat × Nat) := [(8, 72), (9, 73), (10, 74), (11, 27), (11, 75), (19, 27), (19, 51), (19, 83), (24, 56), (24, 88), (25, 27), (25, 57), (25, 89), (26, 27), (26, 58), (26, 90), (32, 96), (33, 97), (34, 98), (35, 51), (35, 99), (40, 56), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (48, 56), (48, 112), (49, 51), (49, 57), (49, 113), (50, 51), (50, 58), (50, 114), (64, 72), (64, 96), (65, 73), (65, 97), (66, 74), (66, 98), (67, 75), (67, 83), (67, 99), (80, 88), (80, 112), (81, 83), (81, 89), (81, 113), (82, 83), (82, 90), (82, 114)]
def r1sG : List Nat := [8, 9, 10, 11, 11, 19, 19, 19, 24, 24, 25, 25, 25, 26, 26, 26, 32, 33, 34, 35, 35, 40, 40, 41, 41, 42, 42, 43, 43, 48, 48, 49, 49, 49, 50, 50, 50, 64, 64, 65, 65, 66, 66, 67, 67, 67, 80, 80, 81, 81, 81, 82, 82, 82]
def r2sG : List Nat := [72, 73, 74, 27, 75, 27, 51, 83, 56, 88, 27, 57, 89, 27, 58, 90, 96, 97, 98, 51, 99, 56, 104, 57, 105, 58, 106, 59, 107, 56, 112, 51, 57, 113, 51, 58, 114, 72, 96, 73, 97, 74, 98, 75, 83, 99, 88, 112, 83, 89, 113, 83, 90, 114]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [53983766059832, 73749608548435, 73852385773664, 89142467446867, 73852788432968, 90271946840904]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 4 => 1
  | 5 => 21
  | 6 => 37
  | 7 => 16
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb2aebd2e
  | 5, 0 => 0xf15ec343e07615eddc6c4f7ed6784a8ad26e841bbcf92b7ab8d01aeda0037c196aa4414567a16c4f5bf089b750b44dd14e0303214b432db9440986fe440537be350b4bec2dea5b6f22f331d81f80de30032acd24
  | 6, 0 => 0xfb5c8ea6f8c67807f15ec343ed00d003d7c05a15cd1a0691c14e80b3b82792ccb4b63be1ae29c769a932992ba500a0ada49ebce09662dc618c6510fe89d1859f8519e59a6a336ce16629a672634c08955b96ae2058d4d9484e91b691435caf9d38bbc30437abcd053623bdfa3415f89131d1d4e531b494ef2c25f2972a2729951f046dd31bab1f501506a2700c076f2d012ff42d
  | 7, 0 => 0xd717d1f4cd1a0691c8bc1351a8c1c4c790717f2f8519e59a60d528e8530637b941e4e9c03f074be334901c962a4cf9df202033550d8d18330d6fd83d05e26ce3
  | 8, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f00000a0a00000f0f00000a0a0000f0f0f0f000000000f0f0f0f00000000f0f0000080800000f0f0000080800008080808080808080808080808080808f0f0f0f000000000f0f000000000000f000f000f000f000f000f000f000f008080000080800000808000008080000f0f0f0f0f0f0f0f0000000000000000
  | 0, 1 => 0x70707070707070707070707070707070000f0f00000f0f00000f0f00000f0ff000f000f000f000f0000000f000000c0c00000c0c00000c0c00000c0c0000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0af0f0f0f0f000f000f0f0f0f0f000f00f0f00000f0f00000f0f00000f0f0000f0f0f0f0f0f0f0f0f000f000f000f00
  | 0, 2 => 0x30303030303030303030303030303037070000070700000707000007070000f0f0f0f0f0f0f0f0f0f00000f0f000000000000f0f0f0f000000000f0f0f0f8080f0f08080f0f08080f0f08080f0f0000000000000000f0f0f0f0f0f0f0f00f000f000f000f000f000f000f000f8080c0c08080c0c08080c0c08080c0c
  | 0, 3 => 0xf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c5050000050500000505000005050000a0a0f0f0a0a0f0f0a0a0f0f0a0a0f0ff0f0f000f0f0f000f0f0f000f0f0f00f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0af0f0f0f0f0f0f0f0808080808080808f0c00000f0c00000f0c00000f0c0000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
  | 0, 4 => 0xf0f08080f0f08080f0f08080f0f0808f0f0f0f0f0f0f0f0f0f0f0f00000000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0af080f080f080f080f080f080f080f08
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc20404
  | 5, 0, 0 => 0x6093380500624f44050062425805006542040501218210e500911150050062424c0501218908f50062414405006090380500608f38050090c2100500634c2c0528624810060061c210050061421005
  | 5, 0, 1 => 0x608438050121890815012189111500608138050061113805
  | 6, 0, 0 => 0x624210e0180286242100601218260b3980189098740600960b4540180486242604600624b111018019c24210060062480840180182604380600625b084018048624230b6006242684018018230b380600664260b01801892d74406
  | 6, 0, 1 => 0x60982ce018a8890982c0701218960b45801a1242100600660b44e018019508c2c0600609874e0180189802100601218908b5d801822d7380600624c2d101800062421005000189081014000624444050062427c401801890987806
  | 6, 0, 2 => 0x1218908450068c90840180006084380500654908401800062423c05
  | 7, 0, 0 => 0x121890982d8018260b380619524260b01c018908c2c061a124260b01c0006242100500624260b018018908b10060062582d101862427d82c071890982ce01ca1890982c070062422d701867090982c0718920260b01c625b0982c07
  | 8, 0, 0 => 0x1890982c06
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 40
  | 6 => 46
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1c007f800073800001fffff000000007f8000038003800181800f800007f80000000000001fe0ff1f00000000000383fffe000000000
  | 0, 1 => 0xff1fff9f9ffc1c03fe01fff001f0000000003fc038001c0000e0e01ce60e666873e80001fffffff1fff007f8003ff83fffe01fe0ff1f
  | 0, 2 => 0x1f078f878c7c0ffc01fe000ff00ffffff8003ff83fffe00000ffff00ff807ffc03fc0001fffffffffffffff807c038003e001e1c00fc
  | 0, 3 => 0xfffff0787383f38c01c6000e3001cff8e7ffc73fffc01fffe0ffff1ce60e7febfffffffe0181800f8e000700003ff8383e1c1e1ce0fc
  | 0, 4 => 0xffe07fe063ffe3fffffffff0000ffe67fe66bffe8038001ff8ffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xbe407faaa1f7a24a55fffff4940b6407faaa1b7a093804981824f892957ffffd250124aa93fe0ff3f244012202093a3ffff255579297
  | 0, 1 => 0xdb1fed9f9f6c1c02fe015570017492aa4ff83fcff9101c8a08e4e83ce61e6668f3eb6efffffffff7fff407faaa3ffa3ffffb7ff7ffbf
  | 0, 2 => 0x1b078d878c6c0f6c01b62a0db00fffffffffffffdb5aa00000b6bf24ff92757c93fc0000daaa86d68b6d55b007c030093e049c1c24fc
  | 0, 3 => 0xfffffb7d7fdbff0c0186220c3003cff9e777cf3fffdabfffe8ffff7deebeffebffffffff6dd5fb6ffed4076aaa3ffa393e1c9e1ce4fc
  | 0, 4 => 0xffe07feae3ffe3fffffffffdbd7ffe67feeebffe9b7aadbff8ffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 36 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 36 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 36 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 36 then wireAt i else 0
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
  | 5 => 17
  | 6 => 43
  | 7 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfb5c8ea6d7c05a15b27282c3a8e3264f8519e59a7669e9496a78415c6a336ce16629a67260bc174f58708e15443c178f2db964ca07ed7cb305df482b031ef3d7018d5258
  | 6, 0 => 0xfa492156f6b30a33dd4895a6d717d1f4b37edee2a8c1c4c7972bab068e2dc61189a71b8f849e699d7a82c5b972e191b671a78fe46fdde88f60d528e85e51d3065891e3b85618ea9d530637b94c0ce7964b8d001c4819b5bd439962c141e4e9c03cf7e42b3b465c8e381fbf00361dd12f33d004ec2628d3da25f99cd321b5bff2202033551ff75add1af4975a1812509a12878969124ab3c510c68f3a07cdb0cd06d6224f06381e0504b8983a
  | 7, 0 => 0x8dcd670d8048d79660128e284e9cd5044b992bdd3a0d1654344d270631d42deb2748436a17019fdc11d9147d01e41728
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xc00000020001040c0084102000000075040201001004080040101000000000040103
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x1331141310212110
  | 6, 0 => 0x31180031039181312175115131651111
  | 6, 1 => 0x11991118181
  | 7, 0 => 0x111819988859
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 1 => checkCutEntry dom_91 roots_91 6 s ws hint
  | 2 => checkCutEntry dom_115 roots_115 6 s ws hint
  | 3 => checkCutEntry dom_59 roots_59 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_91 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_123 == dom_123) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_123 goalM u ys) : RunD dom_123 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_123 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z5_16 : ∀ i, 16 ≤ i → i < 21 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 21 → Z 5 i = true := (range_split z5_0 z5_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 37 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 32 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 37 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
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
  scr dom_123 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_123 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_123 roots_123 goal_123 9 := by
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

theorem low_123 : Lower dom_123 roots_123 goal_123 9 := S_123.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(8, 72), (9, 73), (10, 74), (11, 27), (11, 75), (12, 76), (13, 77), (14, 78), (15, 31), (15, 79), (19, 27), (19, 51), (19, 83), (20, 52), (20, 84), (21, 53), (21, 85), (22, 54), (22, 86), (23, 31), (23, 55), (23, 87), (24, 56), (24, 88), (25, 27), (25, 57), (25, 89), (26, 27), (26, 58), (26, 90), (28, 60), (28, 92), (29, 31), (29, 61), (29, 93), (30, 31), (30, 62), (30, 94), (32, 96), (33, 97), (34, 98), (35, 51), (35, 99), (36, 52), (36, 100), (37, 53), (37, 101), (38, 54), (38, 102), (39, 55), (39, 103), (40, 56), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 52), (48, 56), (48, 112), (49, 51), (49, 53), (49, 57), (49, 113), (50, 51), (50, 54), (50, 58), (50, 114), (64, 72), (64, 96), (65, 73), (65, 97), (66, 74), (66, 98), (67, 75), (67, 83), (67, 99), (68, 76), (68, 84), (68, 100), (69, 77), (69, 85), (69, 101), (70, 78), (70, 86), (70, 102), (71, 79), (71, 87), (71, 103), (80, 84), (80, 88), (80, 112), (81, 83), (81, 85), (81, 89), (81, 113), (82, 83), (82, 86), (82, 90), (82, 114)]
def r1sG : List Nat := [8, 9, 10, 11, 11, 12, 13, 14, 15, 15, 19, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 23, 24, 24, 25, 25, 25, 26, 26, 26, 28, 28, 29, 29, 29, 30, 30, 30, 32, 33, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 48, 49, 49, 49, 49, 50, 50, 50, 50, 64, 64, 65, 65, 66, 66, 67, 67, 67, 68, 68, 68, 69, 69, 69, 70, 70, 70, 71, 71, 71, 80, 80, 80, 81, 81, 81, 81, 82, 82, 82, 82]
def r2sG : List Nat := [72, 73, 74, 27, 75, 76, 77, 78, 31, 79, 27, 51, 83, 52, 84, 53, 85, 54, 86, 31, 55, 87, 56, 88, 27, 57, 89, 27, 58, 90, 60, 92, 31, 61, 93, 31, 62, 94, 96, 97, 98, 51, 99, 52, 100, 53, 101, 54, 102, 55, 103, 56, 104, 57, 105, 58, 106, 59, 107, 60, 108, 61, 109, 62, 110, 63, 111, 52, 56, 112, 51, 53, 57, 113, 51, 54, 58, 114, 72, 96, 73, 97, 74, 98, 75, 83, 99, 76, 84, 100, 77, 85, 101, 78, 86, 102, 79, 87, 103, 84, 88, 112, 83, 85, 89, 113, 83, 86, 90, 114]
def mpG : Nat := 0x3fffffffffffffffffffffffffff
def pool6G : List Nat := [89185821417556, 42980934443060, 31985446893595, 77095054285640, 77163872471392, 25491827607579, 78190671579220, 73852788432968, 53983831864376, 53975342330931, 31985985871899, 77129414030176, 78164902037588, 78267580429408, 89159714427987, 31985985865755, 54001414124600, 77095453280596, 89263502018617, 32011184523336, 54181403833440, 25491828659252, 89159714424915, 78267679262816, 49603774993204, 77164208283976]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 3 => 1
  | 4 => 3
  | 5 => 24
  | 6 => 269
  | 7 => 454
  | 8 => 233
  | 9 => 25
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xbf8a586a
  | 4, 0 => 0xa4b5b352445f23f0399c031e
  | 5, 0 => 0xf63aca7af43ab329eacb4298e4aee9fae36add35dd2933a9bf39a3cfbe70cea4b548ce82ac91ebddaa76e1e9856ecc39812de6ae6f3732d6654be5e164e84b735bb8a0833f73054837a813e0364dae83269fbbf81ec75e0615771d060755150f
  | 6, 0 => 0x3ac3b1033a1f96d03a0f6fdd38ea755438e29705383d48e83793dbf93771aafa376ea6163701c3713566a0b63437de2f341be7a4325099d931618fdb3140cd7330f29b8b308549d8304d4b51303fd4f92fbc74ad2d1355b72ae4b44e2ae4568f2aa2ddd8299df24527741eba271df395263aca152635ac4124fe15e92403fdb3234dedda22c915b521e8f3bf20ddcb4d20b60ce51dfab0351bf8e1431abfaebe19f6d99318b51c3017d1616816ce050016b54cbf1688b7dd1681c59216341b3015f9858f1533346e151f193411d3f5e1108faf45107011270fa3583a0e1df67c0cabaa1f0be2d4f40784584a05a3d0b80389e6e001b316ea01093b9500d28fc7
  | 6, 1 => 0x7e2599e27dc087247d34dc717be375b17b71bdaa78b437ba7675891a76107cc875fbcd0e75e8ab927554f92d748c2402723b50c2714dc27170485b8b6fb463a36f81a6776e4c5ddd6bf8ddb86b990dfb6b43c1ec6b0e289b6b055b9667314f1e66f36dfb65287eb2648ef694641ace3e6133e92c5ee228985d5ddca45c16e8a15b8c5ba55a4e89895a02e3c3597504fa58d0eac758754dda5833980a573ade5d5285f1e5518d376050bcc9b54efe9f484da72b164d4789c14ca6c8184c6604114c5cd4a44b74d9024b6e4e12484f463c48495b5946514d874488ee6f43af69e0434b0b3042572a8141c148913f8f1f443f7ae3663db236bf3cac042c3c4582bc
  | 6, 2 => 0xb5a0022fb423b6aab307b491b15c3f72b1282e62b0c88d0db05f5937af089259acef0ddbac2254eeaabddad5aa876bd9aa49193fa9b4e1d3a99c2992a95ea5e9a92aa6d3a66f0dbaa58a32f4a36d02ada0e697f6a06e3d3e9ed866b49ebe33289e4b23749e44b44f9d8838499d4219779cac30cc9a6b351d969a40e3966703ce94c1d0bf94bd44a5939513f693650bb99319327992fa778b9276da6b917646bf91213bdc9110e4738f8602248e65b79a8d9ce26f8d935dac8d57e99b8cde85718c066cde8bd617e28abe40b989fcdc3389cb510c8945765f890e09fe883cb75a8813441986f0eff786d8defd852db0c081b2c84081429d0e80c526b180854f67
  | 6, 3 => 0xf1bebd30f11460f8efeacd93ef571b2eedfa5628eda71801eb7d9bfceb3ebd0fe9c60cdde8a4789ee7ca8037e704dad0e4ce42f0e43f3ff7e2f50741e08c6b4ae02e6694dfcbe82edf3ae472defdd892dcb9cd2bdc59a045dc0e1bf8dbd0a798d9e70f7ed97cd05ad92b00e0d8c4bb5cd790669bd5394a46d329e408d2630d01d2189e28d1fe55abd1e59d6ad055aad5cf74b7c9cf3800c1cf08a7d6ccc4d28fc8c3f40dc80ff9e0c6a8ea19c6a1b901c68e2827c64880dec4b4ec78c2c2f4d1bf97ebedbeae3ddabdcf8cd5bce36795bc8cd10cbc38ba91bbb49b56bb3d7f28bacb7c63b9f75663b96108cfb9051a83b7fb5487b73eab72b70907a9b63ec09e
  | 6, 4 => 0xfe7d3c25fdec3869fd9e1b01fd49a299fc0e5ac7fb2e98a5fac748b2faae9071f992d947f9840542f67b7ad7f55268cbf25c1b3d
  | 7, 0 => 0x1708e20c16e73744169dd27e163044fe1562840b15209faf14a2592b148ced4a13db80c4132087721251779b123adc0e12365c3b122b430411474bc310b36e18106c29870fb3c6fe0f83abb90f4c529b0f3ac4c10e977a600e83382e0e5da48e0dc590c80dbf61cd0d1cb5990c7b214e0c451f2e0c33e2950bb9d1b30bb16cc90b4e86960b3ce6620b228f270a452a260a40b73009cc3908098f4acd0907853308ff05a508a013600894db8b0891d3ec0801da0407dca6b807d7ed97074491e006e6a5af06c6ce2805d6871105b0d54a0556c1a505566afd05494b4d04e02bd404c9fb7103d7999b034829b8029c587201c0909e016eee09010679b400d83764
  | 7, 1 => 0x3758f71e36ed0eab369e7bc036806cdb35dcab9934c0a980348371cc342bb3033395ed033315346132cd0813328181fc31d1db69319fb393310eafd730c187482ff1f5472f4bbf872ef71b042ea802ca2e25c9652ca67cb02b179ad82acc7b582abb391d2a994cca2a6230c029ffda8d29f043fa29ee3a59299df24529521610282aaa3b282802a9278b7ca52772c464275d7f38274327e326aee31a2579621824fdaf6d24e5ae9b2436d8662279929c226c1c442203a0be21f97daf2071e4951ffd1ace1fe4628d1efb0e661e65ae7a1db78e311caf01861c5f45831c1b4f211c0c404f1ae6525d1ab7357b1861f38c1841cfef183a5e92181ff8bd17219a4d
  | 7, 2 => 0x57060b9056c36d0a5682705156769f8f559e62a255831d6d54e2d8f75462dc16541c01f053b74a9a539e92595342b96e526fa3845189497850e5c09e4f9e9e3c4df359a94de2262c4dc50b7b4d9b1f0e4ca79cec4c4ac2b94c37c6724b915ac249c8eecf49ab2f4b486b8572485aadf048471d16472ea18146dbfe3246aa1297466de167464c9b204590dffd43928895430dda22430ab454412ae69340ee195740a2844f4080d437406732c9403605e3400ed1ea3fce218d3ef8de9c3e45c5fb3e1afbef3df1af803d6d90453d1288743cf674173b8dcaae3b4132bd3aff4f423af7f12a3aa8be9439b449763878e26b381ed01c37f7b58d37c176d2377d031b
  | 7, 3 => 0x7c49dd877bc2d33b7b71bdaa7b3cfa3179314a9d78b02f9c77e99dbd7747599876f2570576d1e14e75b75f8775a999bc757066d7753408137434716474198ff67377b21f733aa88572cd55e772b196b270ec57cc6f9c2aad6e6c0d696cf7b1fe6c959c486c8b00e06bb7b24f6b8d1dea6b7f01cc6b58f0e36b0aceaf6ae46a7c6a5d6d8d6a49116d69ddd47969b55df06983752668a1d0656889182466ab5bb865f834e6640ea77363a7c146638aa69563355dcf62642b2a622ef63a622276fa616814b85eadbe545e3de3f75e0501665dc555465daa32935d92546e5d31a2e15d117f445ba0046d5b6d81d35a3f1ea559b7fcc0595823af57dd6767572a3662
  | 7, 4 => 0xa72b462fa6d67604a401d783a2d4b0bba26f01d4a1d567b1a0e4305ca0b1051ba0ab460e9ffc2c029f65e3899f1b55269e27d3049e23c3359da098de9cac65689b464ee49a37395a9886f9ef986e41ae9841accc9820668597f5022497b27a7e9764ab6296ec295d969492c595e59d6494c42b2494a76d7193a79cad9305cfac926ace63925cc7d19248a43492290616922748519200bdaa90610a17904a57058f1653088e4d7ea48d32f1478c977c688c53999c8c0fcc978bf362358b549fa48a915bbd8a4cadd0893d4d398866b1e7881334fb875cc5a78550838c822116b68105020d8022da197f0297887de201937d4034927cef37ee7ce78d947c61ad37
  | 7, 5 => 0xcd2dcdf1cd2c7f80cd274301ccd6373aca83fb01ca025048c9d3eb7ec7e4482dc77d6521c728c492c6c83384c67ed741c65fef67c58ef2b9c537b917c4101f70c2dce1e9c2c02331c1882f08c18604b2c0fd2d41c057b4e0bf9eaa8ebf70ee5cbf6b2baebde9e6a2bd837349bcf0e149bcd926fbbcd53f5bbcb7c169bbd88bbfbaf03b58ba9b8bf4ba1c1d8eb94cd0e8b9279b05b9000e94b89a4bd5b71f95a5b6c11026b6ad8faab4445ac6b4098ec8b36633f8b3383c24b2ab907ab25f9167b1c80ab8b0a79bf3af5c0aa0af125e0eae4988e3ac9d4b7eac5bd2c7abd6af28ab7b0b0da92d13a9a92a37cda877709ba86b07e9a85a55eaa7eea130a7e5240c
  | 7, 6 => 0xf9b8ef71f9b09f95f82e7e09f7d763e6f7289ff9f686d2f8f6417bb9f61c3aa2f5bdfdcdf49dc54cf306b760f2ba635bf21d5f56f0187fb4ef75e9e4ef362a14eed712c4edf7eeb4edb1d2a7ed5202eaecbe5085ec26442ce9ece863e7e72bfae711d468e6e173a1e647eb83e5d3c32de5b9d450e4e71ac0e44aa5d0e3eb047be2ecde1bdf16d193dde397fcdde3940cdda9e347dd455094dd1f1f72dd0bf033dc8dce9edc57c43cdbbbd8b2db691560dab492efdaa3fcd7da89dfb6d9ec8cf9d8f3d34cd8acaa62d8774c02d7d57f01d76f8758d74b9fccd6f6f7a6d60d5617d5031ffbd39f22dad275bea4d1b441cdd17fd5aad1672bbdcf007eb0cd3fe4c5
  | 7, 7 => 0xffa3d970fd9c6aa0fc70c121fb32714efa6d2ca9fa292f47
  | 8, 0 => 0x35becfe0351f28e733fa8a6f3380ffa732624d2e326090e2321af5982ecb0af82d8fa4172adb030f2a8c93c12a4b17672a23fcd82a134ad929a94a66299e18fb28e43b1e28d33cda28cac30b27fb74ab2629e4ba23d4433c233af72222643afd21fceae321b11340211ed87820d44a151fe0c7f31f598dcd1bfa5e071bf02e491bcad3701b5611741a30c29a19adf713191da05119056fde18d249fc184d87b4182316f1146bfc3013e03d4013b9b299139e092c127e084312034bf410cf47f7100673930e8b8cce0dac57240b907baf0aefa66c0a7c280e0a6e173a0a1fa6d6096b8646072f7f9a03c5ab7202dfb56302c61e3b02bdf6fc021425eb01dbcf08
  | 8, 1 => 0x712eded3709007b36def1a866ddf391b6c64739d69a020e968cac95767c3833566a00faf6660b8af65a3f96a6388f31c6035215e5f9c88fb5ed814615ec4e5225e46c38d5e10b92b5d85382e5d220a4f5d10b1c75c6d87de5a659f5159287c4758afec955759a0dd56cab36255802c59555817c9551bf51d53af9a6d53945c03536d36bc50da059f4f3dc68f4f2eb7bd4ef8d9b44e8f2c294ba98a764b846afa4a09aeb24881287347af64b847aa86504747e7a84495d6d843b590c3423aaae84210a9cf41579f7d4129e34b401c24793fa2db913f565a033f3c68383ed3e4373ea9d6383e921bea3e70b6583ccdfadc3bef7fd43878e26b386684993740a3f8
  | 8, 2 => 0xbecb7d63bc61b383bb892955b917cd8fb8a6039ab85770afb63c66bbb5092934b1aaea36b0b00ff3b011af5caf056e46aee54aa9ae5f719fac857047aba938e9aba72f48a9167427a8d9d6f5a6b6a45ca69ea38aa5efcd55a22ad984a01ea3699f7083209e7b68519e183a729c702a6a9a1ae87b98a02c33971b78fa93ef512a92251e76913ca0a890f3b9b090ccaa0190541a4f9016997d8cf5db518b46ae338a59084f8a4cadd089bacef388c0da10887fc317878f7c0084554d618379858d80bf2f297e29b6107ceb663d7be224367b71e4607b69948479eed83c799058d577fa70a87718055975a33844744d5e0173f2d57473d65445739aba4d73314958
  | 8, 3 => 0xfea82cddfe1aa226fd4ed672faea3f8cfa4b3c00fa2e214ff7705476f5d284e5effb9e69ee4e9137ec9d5f6beb6e52dfea420d13e7b46f4be5439b84e4ee52bee3db6be9e32109a7e234d57cdff6d8e6df7e4a35df632782deea97d0db11189ed9965c56d8bf007fd87c61f9d7575791d7244ef1d4289873cf7e006acd75390ecb64243aca247a61c749d4ecc54b7d84c4c3a943c25b793ec1c7c6d9c16ff612c0b1d38b
  | 9, 0 => 0xf4ea3e47e227e5b4dec9a6b6d54d50f2cd3d5fe9cbc2a3a1b777c4cfaa83b7faa11191f49983301d90a7af9c904481bd7be7163e71b493584328eb013dd5d1c13d421e4436c21e2331caa44b30be63352efa42272a92cbe412859ef0120d0f3e0a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfff8fff8fff8fff8fff8fff888888888ffffffff88888888ffffffff88888888fff80000fff80000fff80000fff80000ffffffff00000000ffffffff00000000ff00ff00ff00ff00ff00ff00ff00ff00ffffffffff00ff00ffffffffff00ff00fff80000fff80000fff8000088880000ffffffffffffffff0000000000000000
  | 0, 1 => 0xffff0000ffff0000ffff000088880000f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8ffffffff00000000ffff000000000000ff00ff00ff00ff00ff000000ff000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f088888888888888888888888888888888ffff0000ffff00000000000000000000ffff0000ffff0000ffff0000ffff0000
  | 0, 2 => 0x7ffff0007ffff0007ffff0007ffffff0000ffff0000ffff0000ffff0000fffff00000fff00000fff00000fff00000888800008888000088880000888800000000000000000000ffffffffffffffffff00ff00ff00ff0000ff00ff00ff00fffff8fff8fff8fff8fff8fff8fff8fff8f8f80000f8f80000f8f80000f8f80000
  | 0, 3 => 0xffffffffffffffff8888888888888888ffffffffffffffffffffffff00000000ffffffffffffffffff000000ff00000000000000ffffffff00000000ffffffffffff0000ffff00000000ffff0000fffffff0fff0fff0fff0fff0fff0fff0fff0ffff0000ffff0000ffff000000000000ffff000088880000ffff000088880000
  | 0, 4 => 0xffffffffffffffffffff0000ffff0000888888888888000088888888888800000000ffff0000ffff0000ffff0000ffffcccc0000cccc0000cccc0000cccc0000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffff8888ffff888888888888888888888888ffff8888ffff8888ffff8888fffffff0fff0fff0fff0fff0fff000000000
  | 0, 5 => 0x8888aaaa8888aaaa8888888888888888ff00ffffff00ffff0000ffff0000ffff07070707070707070707070707070707f0f0f0f0f0f0fffff0f0f0f0f0f0ffff00ff00ff00ff00ff00ff00ff00ff00ff8888aaaa8888aaaa8888aaaa8888aaaa8888dddd8888dddd8888dddd8888ddddf0f0f0fff0f0f0fff0f0f0fff0f0f0ff
  | 0, 6 => 0xccccccccccccccccccccccccccccccccaaaa0000aaaa0000aaaa0000aaaa00007777000077770000777700007777000088888800888888008888880088888800888888ff888888ff888888ff888888fffff0ccc0fff0ccc0fff0ccc0fff0ccc0f0f0fffff0f0fffff0f0fffff0f0ffffffffffff00000000ffff888800000000
  | 0, 7 => 0x8888cccc8888cccc8888cccc8888ccccfff08880fff08880fff08880fff08880ff000000ff000000ff000000ff000000000000ff000000ff000000ff000000ff8888aa888888aa888888aa888888aa88fff0fff0fff0fff0fff00000fff0000077777777777777777777777777777777fffa0000fffa0000fffa0000fffa0000
  | 0, 8 => 0xfff0fff0fff0fff0f0f0f0f0f0f0f0f0ffffffff00000000ffffcccc00000000000f0000000f0000000f0000000f0000ff00ff00ff00ff00ff00ffffff00ffff000000ff000000ff0000ffff0000ffffff88ff88ff88ff88ff88ff88ff88ff88ffff0000ffff000088880000888800000000000000ff00ff00000000ffffffff
  | 0, 9 => 0xffffffffffffff00ffff0000ffff000000ff00ff00ff00ff00ff000000ff0000aa88aa88aa88aa888888888888888888f0f0f0f0f0f0f0f0f0f0f0f0ffffffff8888ff888888ff888888ff888888ff88f8f8fffff8f8fffff8f8fffff8f8fffff0f0fffff0f0fffff0f0f0f0f0f0f0f0000f000f000f000f000f000f000f000f
  | 0, 10 => 0x700070007000700070007000700078888ffff8888ffff888888888888888877777777777700007777777777770000ffffff00ffffff00ff00ff00ff00ff0000000000000000000000ffff0000fffff0f0f0f0f0f0f0f0f0f0fffff0f0ffffffffff00ffffff00ffffff00ffffff00ffffffffffffff000000000000000000
  | 0, 11 => 0xf0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3ffffffffffffffff0000ffff0000ffff0000ffff0000ffff00000000000000008888888888888888888800008888000000000000000000007777777777777777fff0f0f0fff0f0f0fff0f0f0fff0f0f0ffff0000f8f80000ffff0000f8f8000077777700777777007777770077777700
  | 0, 12 => 0xf0f0fff0f0f0fff0f0f0fff0f0f0fff0ffffffff0000ff00ffffffff0000ff0007070000070700000707000007070000fff0fffffff0fffffff0fffffff0ffffffffffffffffffffff00ff00ff00ff00ff00ff00ff00ff000000000000000000ffffffff00000000ffffffff0000ffffffffffff888888880000000000000000
  | 0, 13 => 0xffffffffffff0000ffffffff00000000000000000000000000ff00ff00ff00fffffffffffff0fff0f0f0f0f0f0f0f0f0ffffffff00000000ffffff0000000000888888888888ffff888888888888ffffffffffffffff000000000000000000000000000000ff00ff0000000000ff00ffffffffffff00ff000000000000000000
  | 0, 14 => 0xffffffffff00ff00ffffffff0000000000000000777777770000000077777777fff0fff0fff00000fff0fff0fff00000f0f0f7f7f0f0f7f7f0f0f7f7f0f0f7f7ffff0000ffff0000ffff0000aaaa0000fff8ff00fff8ff00fff8ff00fff8ff0000000000ffffffff00000000ffff0000ffffffffffffffffffffffff88888888
  | 0, 15 => 0xff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00f0f0f0f0f0f0f0f0fff0fff0fff0fff088888888888888888888ffff8888ffffff88ff88ff88ff888888888888888888ffffffffff88ff888888888888888888fffffffff8f8f8f8f0f0f0f0f0f0f0f077777777777777777777000077770000
  | 1, 0 => 0xccccffffccccffffccccffffccccffffffffffffffffffffffffccccffffccccaaaaffffaaaaffffaaaaffffaaaaffffffffffffffffffffccccccccccccccccfff88888fff88888fff88888fff88888ffffff00ffffff00ffff0000ffff0000ffffff00ffffff000000000000000000ffff0000ffff0000ffff0000ff000000
  | 1, 1 => 0xffffccccffffccccffffccccffffcccc33333333333300003333333333330000aaaaaaaaaaaaaaaaaaaa0000aaaa000055555555555555555555555555555555ffffffffffff0000ffffffffffff0000ccccffccccccffccccccffccccccffcc0000000000000000ff00ff00ff00ff00ffffffffffffffffffffffffaaaaaaaa
  | 1, 2 => 0xff00ff00ff00ff0000000000000000ffffffffaaaaaaaaffffffffaaaaaaaa3333333333333333333333333333333300005555000055550000555500005555f0f0f5f5f0f0f5f5f0f0f5f5f0f0f5f555550000555500005555000055550000cccccc00cccccc00cccccc00cccccc00ffff0000aaaa0000ffff0000aaaa0000
  | 1, 3 => 0xcccccccccccc0000cccccccccccc0000fffffffffffffffff8f8f8f8f8f8f8f8ffccffccffccffccccccccccccccccccffffffff0000ffffffffffff0000ffffffffffffffffffffaaaaaaaaaaaaaaaaffffffffffffffffffccffccffccffccffffaaaaffffaaaaffffaaaaffffaaaaffffffffffffff00ffffffffffffff00
  | 1, 4 => 0xff000000ff000000ff000000ff0000ffff8888ffff8888ffff8888ffff8888ffff0000ffff0000aaaa0000aaaa0000fffffff0fffffff0fffffff0fffffff0ddddccccddddccccddddccccddddccccffccffccffccffccffccffccffccffcc33330000333300003333000033330000ccccccccddddddddccccccccdddddddd
  | 1, 5 => 0xffffff88ffffff88ffffff88ffffff88fffffffffffffffffff0fff0fff0fff033333300333333003333330033333300ffffffffccccccccffffffffccccccccccccffffccccffffcccccccccccccccc0000000000000000ffff0000ffff0000ffffffffffffffffffffffffffff0000ccccccccccccccccccccffffccccffff
  | 1, 6 => 0xfffffffff8f8f8f8fffffffff8f8f8f833333333333333333333000033330000fffafffafffafffafffafffafffafffaffffffffffffffffffffff00ffffff00ffffffffff88ff88ffffffffff88ff88ccccccffccccccffccccccffccccccfffffc0000fffc0000fffc0000fffc0000ffffffffcccccccc0000000000000000
  | 1, 7 => 0x555555550000000055555555ffffffffffffffffffff8888ffff888800000000000000005555555555555555ffffffccffffffccffffffccffffffcccccccccccccccccccccc0000cccc0000ffff8888ffff8888000000000000000000007777000077770000777700007777ffffaaaaffffaaaaaaaaaaaaaaaaaaaa
  | 1, 8 => 0xffff0000ffff0000ff000000ff000000000000000000000000000000ffffffffffff0000ff000000ffff0000ff000000ffffccccffffcccc0000000000000000ccccccccccccccccddddddddddddddddccccddddccccddddccccddddccccddddaaaaaaaaaaaa0000aaaaaaaaaaaa0000ffffffffff000000ffffffffff000000
  | 1, 9 => 0xffffffffffffaaaaffffffffffffaaaaffffffffffff8888ffffffffffff8888fffff8f8fffff8f8fffff8f8fffff8f8ffffffffffffffffffffffffff00ff00fffffffffff0fff0fffffffffff0fff0000000000000ffff000000000000ffffaaaaaaaaaaaaffffaaaaaaaaaaaaffffffffffffffccffccffffffffffccffcc
  | 1, 10 => 0xffffccccffffccccccccccccccccccccffaaffaaffaaffaaaaaaaaaaaaaaaaaafffcfffcfffcfffcfffcfffcfffcfffcffaaffaaffaaffaaffaaffaaffaaffaaffff0000ffff0000cccc0000cccc000000003333000033330000333300003333ffffffffffffffffff88ff88ff88ff88ff00ff00ff00ff00ff00ff0000000000
  | 1, 11 => 0xffffffffffffffffffaaffaaffaaffaaffff0000cccc0000ffff0000cccc0000ffffffffffffffffffffaaaaffffaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x201003
  | 4, 0, 0 => 0x20807004020605004040103004
  | 5, 0, 0 => 0x4030b0a1b504191a03140060219030b14006000418031000500130415031450004030a170050004160b0a005000204151400500130405030a5000204050a0050004080b0a125000206081100500040c100a005000408070300500040f030e005000d0c0b0a095
  | 5, 0, 1 => 0x4031021005000208200a005000405031f005001503141c005000d03100a005021e081d0b0a60005030a1c0050006040503005
  | 6, 0, 0 => 0x4030b0a2e006001304080c0b0a60004080a2d2b006001304030e0a256000408032c0a00600081a0a2b1c0060008030b2a1c006000408030b29006000803100a1c0060006040803100060013041a030a25600040803280a00600042703100a0060004030b262500600150324231c006000408030e22006
  | 6, 0, 1 => 0x4381a030a00600040818030e0060219030b37360070004030b35250060204081d0b0a0070004030b3425006000408030b3300600080e0a2b1c006000604080e2b00600040832030a006000004150314005000d030b0a25006000415030a25006000803310a1c006003008030b0a0060004030b2f25006
  | 6, 0, 2 => 0x8030b0a40006001308030e0a1c600041a03142500600041a033f250060013060408030e60004083e030a00600130408030a2d600043d0b0a3c0060027030b0a1c0960004030b21250060004270c0b0a0960004030b3b250060004083a030a0060013081a030a1c600040b392b2500604191a033736007
  | 6, 0, 3 => 0x1304030b39256000403470a25006004608030b0a006000403313925006000408030a4500600040803101f006000408440b0a00600041a0321250060004030b0a430060004030b37231b6000815030a1c00600020608420b006000408030e4100600080d0c0b0a00600020408110a006001304080b142b6
  | 6, 0, 4 => 0x4030b4d25006000408034c0a0060004310a2b250060008030b211c006000204080a480060004080e1f2b00600040b2a2b2500600080b392b1c0060004030b4b25006021e081a030a0070004030e21250060008030b351c006000408034a0a006000403490a250060008030b341c006000408033948006
  | 6, 0, 5 => 0x40803520a006001304030b2a25600040c0b0a25006001308030b391c6000803470a1c006000403312a25006001304513d0b0a61e0408031d0b0a7000408030b0a50600044f030b0a0060004080b0a4e00600081a03141c0060013040811030a60013040b0a2b256021e08030e0a00700040f030b0a006
  | 6, 0, 6 => 0x408030b5800600040820030a0060013080b0a2b1c60004271a030a096000408030a570060008030b4d1c006001a030a251c0060004030b5625006000408030b550060004081a540a00600130408030a4860004030b0a5309600130403310a256021e081d0b37237021e083d0b0a00700130408030e1f6
  | 6, 0, 7 => 0x204081a39006000408035f0a00600040b212b250060004030b0a5e5d6000408030b2100600080c0b0a1c00600080d1a030a00600040b142b2500600130408030b5c6000427030e0a09600030e0a251c006000604030e25006000408030e5b006000204085a0a006000459030e0a0060004030a2d25006
  | 6, 0, 8 => 0x66030b0a25006001304030b14256000408033139006000403311425006000408030a650060004081a0321006000d0c0b3723096000427030b5c096000464030a250060004034a21250060004630b0a25626006108030b0a006000408030b1f60600020415242300600080d030e0a0060004081a0335006
  | 6, 0, 9 => 0x80b142b1c00600041105030a006000408030e21006000408100a2b00600080d030b5c006001304030b21256000411030a25006001e08030b0a686000403312125006000206081a0a00600040803490a0060008030a2d1c00600060408032d006001304085a030a6000408031448006000403670a25006
  | 6, 0, 10 => 0x13040803100a600130204081a0a60008630b0a1c626000408036d0a0060004030e1f250060004051a030a006000427030b39096000419030b14006006c08030b0a00600030b39251c006001304150324236000408310a2b006000408030b6b006001304081a03396000427030b0a6a60004081a0a69006
  | 6, 0, 11 => 0x20408150a006026f08030b0a0070013040803310a60004270b0a2b096000811030a1c006000b0a2b251c0060006040811030060004080b0a6e626001304081a0a2b600130408030b2a6000405030e0a006001308030b141c600040803312a00600080d030b390060004081503390060004030a4825006
  | 6, 0, 12 => 0x8030e1f1c0060008030b0a7100600030b2a251c00600130408030b26600021e081a0a00600080d0b0a2b00600513d0b0a1c0060419033d0b0a0070004030b5c25006000408031f2d0060004080b3723126000408030b560060204081a0a00097001304080e0a2b600700408030e0066f04081a030a007
  | 6, 0, 13 => 0x20608030e0060013080d030b0a60013040815030a6000408030e7600600040875030a006000204081a140060004080b212b00600040803740a0061e04081a03140070008030a481c006021e08030b14007000473030b0a0060013030b0a251c60004080b352b0060003310a251c00600040872030a006
  | 6, 0, 14 => 0x1304080b392b60004030b7b2500600041a033925006000408030b7a00600040811031f00600040803790a00600130408030b35600040803311400600040864030a0060008030b5c1c00600130408030b346000408034a21006000408030b7800600040805030a0060077030b0a2500600045a030a25006
  | 6, 0, 15 => 0x41a0a2b2500600085a030a1c006000427030b1409600030b14251c006000403100a250060004034a0a25006001304081a031460002041a0a25006000480030b0a00600047f0b0a7e006001304087d030a60004160b372300600130408030b21600270d030b0a096000408033121006000408030b7c006
  | 6, 1, 0 => 0x8030b7b1c00600081a03391c006000408630b0a6860408191a030a00700040e0a2b25006020819030b0a00700080d030b1400600040815031400600040883030a0060082030b0a1c00600030b21251c006000427030b0a81600000405030a005
  | 7, 0, 0 => 0x6108030b37230070013040803890b0a700880408030b0a00700130408030b37857000408030b142500700030b8723251c007000408030b3f2500700048608030b0a0070004080337364800700040803313785007001304030b37362570000080b0a2b1c006000463030b0a25007000403313736250070004080331230a0070004080b840a2b007
  | 7, 0, 1 => 0x4030b9123250070004030b0a2500097000604081a030a00700040890030b0a00700048f030b0a2500700046403372325007000408030b238e00700020608030b0a007000427030b378d097000204080b0a2b0070004080331378c0070004630b372325627008b04081a030a0070004030b8a2325007001304081a0324237000408030b0a76007
  | 7, 0, 2 => 0x4080b0a2b00977009604080b0a2b00700048208030b0a007001304085a03372370027080d030b0a00700040367372325007000204081a2395007000408030b0a69007000408030b0a940070066030b37232500700040803933723007000408030b2125007000427030b242309700080b37362b1c0070004081a03379200700030b2423251c007
  | 7, 0, 3 => 0x40815032423007009908030b0a1c00700130408030b840a7000419030b373600700980408030b0a007000427030b230a09700040803370a4800700030b230a251c00700080d030b378d007001304030b370a257008b0408030e0a0070004030b853f250070013045108030b0a7000408030b873600700040331370a25007001304081a03230a7
  | 7, 0, 4 => 0x80d030b230a0070004081503230a0070004083137232b0070013020408030b0a70008030b9b0a1c007000427030b378c097001304081a030a00700030b378c251c00700080b370a2b1c00700042708030b140070004030b0a25005d700001308030b0a1c6001304081a03378c70004089a030b0a0070004081a37236900700080d030b2423007
  | 7, 0, 5 => 0x4030b9d232500700130204081a3723700080d030b378c0070004081503378c007009c04030b0a250070008630b37231c62700130408030e0a0070013960408030b0a700007708030b0a00600130408030b0a2b7000004085a030a006000004030b1425006000004030b3f25006000408030b870a007001308030b37361c7000863030b0a1c007
  | 7, 0, 6 => 0x20408030b0a0009800020408420b0a0070004a4081a030a007001304081a37232b7000408030ba39200700000482030b0a0060004033723482500700130408a2030b0a70004080b23a12b007000408030ba0230070004030b9f23250070008030b91231c007000408030b0a6e0070008030b0a1c00097000004030b2125006000408039e0e0a007
  | 7, 0, 7 => 0x20408153723007000427030b0a25007001e04081a030a00700045108030b34007026f08030b37230080013040803313723700021e08030b0a00700000415032423006000408030ba50a0070004270b37232b097000408030b2321007000b37232b251c007001308030b370a1c700000408030b7b006000004081a03390060004080b37236e627
  | 7, 0, 8 => 0x21e08030b373600800080d0b37232b00700513d0b37231c00700000204081a0a0060419033d0b37230080004030b378d25007008b0408030b3900700045108030b14007000408030ba8230070004080b0a2ba70070204081a3723000980004030b8723250070004a6081a030a0076f04081a033723008000408030b220a0070004081a031f0a007
  | 7, 0, 9 => 0x3313723251c00700041a038723250070004030b0a5e25007000004081a0a2b0060004030b37212500700a90408030b0a007000008030b141c006001e0408030e0a00700042708030b0a09700130408030b23a170008030b3723710071e04081a0337360080008030b0a251c0070000040803100a0060004033d0b0a2500700021e081a3723007
  | 7, 0, 10 => 0x21e08030b370a008000004080e0a2b006008b04080b0a2b007001304080b24232b700041a03242325007000408030b0a006070004030bab23250070013040842030b0a70008033723481c0070000040803310a006000408aa030b0a007000473030b37230070013030b3723251c700020408030b140070008030b9d231c007000204081a3736007
  | 7, 0, 11 => 0x451030b0a25007000408ae1a030a007000204081a370a007001304080b230a2b7002708030b0a1c00700041a03230a250070077030b372325007000408030b23ad00700045a033723250070013080d030b372370013040815033723700040803313736007000427080c0b0a00700ac04081a030a007000604080b0a2b00700130408030b39007
  | 7, 0, 12 => 0x4081a63030a0070004081a039b0a0070004030b0a2500627001304080b378c2b700000427030b0a0960008033d0b0a1c0070004af08030b0a0070000030b0a251c00600041a03378c25007000408640337230070004030b840a250070008030b378d1c00700040818030b0a00700001304081a030a6000499081a030a0070008030b87231c007
  | 7, 0, 13 => 0x47f0b37237e007009604030b0a25007001e0408030b390070004030b0a2b25007001304087d03372370000080d030b0a0060000040815030a0060013060408030b0a700270d030b3723097000408030b853f0070000130408030e0a600138b0408030b0a7000204030b0a250070004b11a033723007000408030b0a00b07001304080b0a2b007
  | 7, 0, 14 => 0x41a37232b2500700b30408030b0a00700085a0337231c00700000408030b350060004030b8785250070004a2030b0a25007000408030bb2230070002041a37232500700045127030b0a007000408030b0a005d700040863030e0a007008b0408030b26007000480030b372300700081a0324231c007000408030b0a410070004081a030a00097
  | 7, 0, 15 => 0x408030bb80a00700081a03378c1c00700000408030b210060082030b37231c007009c0408030b0a0070004030b210a2500700b70408030e0a0070004030b248525007000408030b23b6007000004080b392b006005108030b0a1c0070004030b878c25007000408b51a030a007000408030e0a0009700081a03230a1c0070004b408030b0a007
  | 7, 1, 0 => 0x408030b0a00ba7000408030b87230070013041a0337232570008030b0a2b1c007000408030b0ab9007000408032837230070004030b23a125007000004081a03140060004081a030a250070004030b850a250070408191a0337230080004a6080b0a2b0070004080b1f0a2b0070008030b0a1c00627020819030b3723008001e04080b0a2b007
  | 7, 1, 1 => 0x40b24232b25007000408111a030a007000408032c372300700081a37232b1c00700131e0408030b0a7000408030b0abd007000442030b0a250070004bc08030b0a007000408030b0a530070008a2030b0a1c00700130408030bbb2370000130408030b396008b0408030b1400700040b87232b250070000040803470a006000408030e0a25007
  | 7, 1, 2 => 0x40b230a2b250071e040863030b0a008000d030b372325007000415033723250070008033137231c0070004081a038723007000408030b0abf0070004030b37232e007000408030b0a5e007001304080c0b37237000427081a030a007000408030b0a006a70004be08030b0a00700040863030b39007001304a608030b0a700130408030b1f0a7
  | 7, 1, 3 => 0x408630b0a2b00700130408030b37c170008030b23a11c00700040b378c2b250070204081d0b3723008001304030b872325700042708030e0a00700130408030b1400700020408630b0a0070004033187232500700c00408030b0a00700001304080b0a2b60000041a030a25006000408030b3900097000499080b0a2b00700040811030e0a007
  | 7, 1, 4 => 0x130408aa030b0a70004080b0a2b00097000408030bc223007000842030b0a1c0070006040842030b00700043d0b37233c0070027030b37231c097000004080c0b0a006000604030b0a250070004270c0b3723097000408030b0a5b007000004030e0a25006006f0408030b0a007008b04030b0a250070013081a0337231c700047f030b0a25007
  | 7, 1, 5 => 0x1e0408030b140070004080337234500700040803378c48007000408440b37230070004030b372343007000408030b0a00c47001304030b378c2570008150337231c00700040331378c25007000451081a030a007000408030b392500700080d0c0b37230070013049908030b0a700042708030b5c0070008030b372340007000408030bc323007
  | 7, 1, 6 => 0x204081a030a007000408030b878500700000408030a2d00600080b378c2b1c00700045108030e0a00700c80408030b0a00700040803c70b0a007000408030b0ac600700040349372325007008b0427030b0a007000408c5030b0a0070013040863030b0a70000081a030a1c006000408030b0a00977001304030b0a2500700040347372325007
  | 7, 1, 7 => 0x408034c372300700020408030e0a00700043137232b2500700cb04081a030a007000408030b210a0070002040837234800700042708030b39007000004080b142b006000408030b878c007000008030e0a1c0060004080b0a2b2500700130408030b912370000060408030e006000408030b0aca007000408030b37c9007021e081a033723008
  | 7, 1, 8 => 0x1e0408031d0b3723800000408630b0a6260004a6030b0a250070004030b1f0a250071e0408033d0b0a008001308030b378c1c7001e04030b0a2500700ce0408030b0a007000408030b0a00687000408031d0b0a0070004080b37234e007000451083d0b0a0070004cd08030e0a007000004030b39250060013040b37232b25700cc0408030b0a007
  | 7, 1, 9 => 0x130403313723257021e083d0b37230080004080b87232b007000204083d0b0a0070000130408030b1460004080352372300700040854030b0a00700cf0408030b0a00700130408030b0a257000427080b0a2b00700040c0b372325007001308030b0a1c00700040803310a2500700040842030b1f0070008034737231c007001304513d0b37237
  | 7, 1, 10 => 0x4513d0b0a00600700408030b0a0070013080b37232b1c70004271a033723097001a033723251c00700770408030b0a00700045108030b390070004030b0a257e007000408030b0aa70070004081a543723007001304080337234870004030b37235309700040863030b14007000408030b0a3c0070000040811030a0060000040b0a2b25006
  | 7, 1, 11 => 0x4087f030b0a00700001304030b0a25600080d1a03372300700000403310a2500600a608030b0a1c0070008030b1f0a1c0071e040803d00b0a00800020408030b3900700060408030b1f007000408030b0a00817000204085a372300700000408030e1f0060013042708030b0a7000008030b391c00600040819030b0a007000408030b1400097
  | 7, 1, 12 => 0x408d1030b0a0070004030b37235e5d7000451080b0a2b00700000408030a4800600080c0b37231c00700130408033d0b0a7
  | 8, 0, 0 => 0x8a2030b37231c0080000130408030b0a0070000040803473723007000408030b24230009800040863030b230a008000408030b37d3230080000130408030b378c70008030b37232b1c008000004081a03370a007000004080b23952b007008b0408030b37360080000130408030b230a7000408030b3723d20080004081a0337232500800040863030b24230080004030b37852325008
  | 8, 0, 1 => 0x408030b37d6007000408030b872325008000408d51a033723008000408030b3723bf008000408030b37235e00800ac04080b37232b0080004d4030b372325008000427081a03372300800130408030b3736008000408030b230a0009800131e0408030b37238000408030b3723bd008008b0408030b370a00800040863030b378c0080004bc08030b3723008000408030b372353008
  | 8, 0, 2 => 0x408630b37232b008000408030bd7372300800001e0408030b0a00700130408030b370a0080004080b379b232b00800045108030b91230080000000408030b3900600020408630b3723008000408d4030b379b008000408030b24232500800c00408030b372300800001304080b37232b70000041a03372325007000499080b37232b008000408030b378c000981e040863030b3723009
  | 8, 0, 3 => 0x4080b0a2b0060013049908030b3723800042708030b378d00800130408aa030b37238001e0408030b37360080004080b37232b00098000408030b378c250080013ac0408030b37238000004080c0b37230070004d808030b3723008000408030b230a25008000004a608030b0a007006f0408030b3723008008b04030b37232500800000408030b1f0a00700047f030b372325008
  | 8, 0, 4 => 0xc80408030b372300800040803c70b3723008000408030b3723c600800042708030b230a008008b0427030b3723008000004080b37362b007000408c5030b3723008000004030b2423250070013040863030b372380000081a0337231c007001304030b3723250080004081a0384372300800130408030b379b238000004030b872325007000451081a03372300800042708030b2423008
  | 8, 0, 5 => 0x451083d0b372300800000408030b9b0a007000004030b378c25007000004080b370a2b00700cc0408030b372300800cb04081a033723008009604081a033723008000000130408030b0a60000049908030b0a0070004080b37232b25008000004030b230a2500700042708030b378c008000408030b3723ca008000204081a0337230080000ac0408030b0a007001e0408030b370a008
  | 8, 0, 6 => 0x130408030b3723258000427080b37232b008000008030b24231c007001308030b37231c00800000408030b0a00097000408033137232500800000408630b37236271e0408033d0b3723009001e04030b37232500800045108030b2423008000408d9030b3723008008b0408030b37c1008000408031d0b37230080000130408030b37367000408030b3785230080000040863030b0a007
  | 8, 0, 7 => 0x40819030b3723008000004513d0b3723007000008030b378c1c00700770408030b372300800020408030b230a0080004030b3723257e008000408030b3723a700800045108030b378c008000408030b37233c008000008030b230a1c0070000040b37232b2500700020408030b242300800045108030b230a008000204083d0b372300800040854030b372300800cf0408030b3723008
  | 8, 0, 8 => 0x4030b379b2325008000451080b37232b008000004080337234800700130408033d0b372380004087f030b372300800001304030b3723257000499030b37232500800000403313723250071e040803d00b372300900ac0408030b8423008000408da030b37230080000000408030b1400600020408030b378c0080013042708030b3723800ac04030b37232500800000408030b0a25007
  | 8, 0, 9 => 0x4080b37232b0097800048208030b37230080027080d030b372300800000408033d0b0a00700000004030b0a25006000408030b3723690080004030b3723250009800ac0408a2030b23008000204080b37232b00800000408030b8723007008b04081a0337230080000042708030b0a0070013040803890b3723800880408030b37230080000080b37232b1c007000463030b372325008
  | 8, 0, 10 => 0x8030b37231c00098009c04030b3723250080000045108030b0a00700007708030b372300700130408030b37232b8000004085a033723007000863030b37231c0080013020408030b372380008030b379b231c008000004081a032423007001304081a0337230080004030b372325005d800001308030b37231c7009908030b37231c00800980408030b37230080013045108030b37238
  | 8, 0, 11 => 0x204081a37230070004080b37232ba700800000408030b0a2b007008b0408030b378c008000427030b372325008001e04081a03372300800021e08030b37230080000020408030b0a007020408030b3723000990004a4081a03372300800000408030b0a0062700000008030b0a1c006000004081a03378c00700000482030b372300700130408a2030b37238000408030b37236e008
  | 8, 0, 12 => 0x451030b372325008000408ae1a033723008002708030b37231c00800000408030b23a1007000427080c0b3723008008b04080b37232b00800130408030b378c0080000040803313723007000408aa030b37230080004030b37235e25008000004081a37232b00700a90408030b372300800042708030b37230980008030b3723251c00800000408a2030b0a0070004033d0b372325008
  | 8, 0, 13 => 0x45127030b37230080004081a033723000980004030b37232b250080000040815033723007001e0408030b378c00800138b0408030b37238000204030b372325008001304080b37232b0080004081a630337230080000040842030b0a0070004030b3723250062800000427030b37230970008033d0b37231c0080000030b3723251c00700001304081a0337237000499081a033723008
  | 8, 0, 14 => 0x8030b37231c00628001e04080b37232b0080000060408030b0a007009c0408030b37230080000000408030e0a00600008b0408030b0a007005108030b37231c0080004b408030b372300800000004081a030a006
  | 9, 0, 0 => 0x408030b230a007000408030b2423007130408030b37230088b0408030b37230080004081a0337230070408a2030b3723008960408030b37230080408030b37232b008020408030b37230080408030b3723006280008030b37231c0070408030b843723008045108030b37230080408033d0b37230080004030b372325007042708030b3723008
  | 9, 0, 1 => 0x408030b37232500800000408030b0a0060408030b372300098040863030b372300800130408030b37237049908030b37230080004080b37232b0071e0408030b3723008000408030b378c007
  | 10, 0, 0 => 0x408030b3723007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 28
  | 4 => 36
  | 5 => 52
  | 6 => 60
  | 7 => 68
  | 8 => 76
  | 9 => 68
  | 10 => 60
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1fffc0001ffffff80000e07c6000700703fffffffffc000381f18000000000000000000fffffff00000000003fffffffffc00000000000000000001fffe000ffff000ffc00000003fffffffffffffc003ff0000000000000000000000e07003fffffffc0000000000000000000
  | 0, 1 => 0xffe00000ffe00000000000e07000007fff00007fe07fe3fc03ffff800000000ffe00000000000000000000000000000000003fffc00000001ffe00001fe01fe0ff00ff8f80007007000060606060000381f18ffe0000000000000000000000003ff800003ff80000003ffffffc00
  | 0, 2 => 0xffffffffffffffffff0000000ffc007ffffc0000007ffffffc00000000000000000000000ffffff8000000000000000000000000381c0000000000fffffffffffffffffffc00000003ff80007ffc0003ffc00001fffc0001ffffff8fffffffffc000000000000000003fc03ffc00
  | 0, 3 => 0xffffffff00181818180000e07c63fffffffffffffffffc000000000ffffffff0000000000ffff000003fffffffc0000000003fffffffffffe00000001fffffff0000000ffc007ff800007fffff83fffffe3ffffe00000ffe0000000000000000000000003ff80000000000381c00
  | 0, 4 => 0xffffffffffe0000000fffffff000000000000060606060000381c00001fffff001fffffff0000000fffc0000003c0000000038383e1c000f1c71cc0f1999999a1c1ce67d6bfff007000060606060000381f18001fffff001fffffff0000e07ffc007ff800007fffff80000000000
  | 0, 5 => 0x1c71cc00181818180000e07c60007ffffc007ffffffc0000003ffffe0003fffe007e00700ff00001c007ffffc007f807f83fc03fe3ffffffffffffe0001fff0000fff0000071c7300066666668000381f5a001f8ff3001e7e7e7d0000e07ef4007ffffc007f807ffffc03fe3e0
  | 0, 6 => 0xf01f81f0f01e1e1e1ce0e0f87e703c0000003c00000000707399c00ffe00000ffe0000000ffff1f8000000000000060600000000381f18001fffff0018181fff0000e07c60007e00000078787803fffffe39c001fffff001fffffffff00ff8ffc00000003ffe0606060000000000
  | 0, 7 => 0x1f81f0001e1e1e1c0000e07e70007000000060606003fffffe318000000000000000000ffff000000007ffffc0000007ffc000000000001c01c000199998180000e07d68007ff8000000000003fffffe000ffe3fe3fffe7e7e7e7ffff1f839c3c0000003c00000003ffffffc00
  | 0, 8 => 0x1ffe00001fe01fe0ff00ff8f8000000003fff8787870000000000ffe00000ffe0000000000000700000000000007ffffffffffc003ff001fffff001fffffff0000000ffc00700700007fffe063ffff81fffffe0000000000000000000e07003fffffffc0000000003fffffffff
  | 0, 9 => 0xffe00000ffe0000000fffffff003ffffffffff800000000003ffc00001c01c000181818180000e07c60007ff800007f807f83fffffffff001c01c0001ffff8180000e07ffc007ffffc007ffffffffc03fffff001fffff001fe01fe0ff00ff8f83ff8007ffff8000007c000001c00
  | 0, 10 => 0xffe0003fffe00000070000000000007ffffc0060606060000381f18ffe00000ffe7e7e7e7ffff1f8003ff800000007fff8003fffc003ff00000000001fffffff0000000ffc007ff800007ffffffffc03fe3ffffe00000ffffffe000ffffffffffff8000000000000000000000000
  | 0, 11 => 0x1ffe0f001fe1ffe3ff00ff8f8ffffffffc007ffffffc0000003ff001fffff00000000000000000000007007000000000000000381c0000000000ffe7e7e7e7ffff1f839c007ff800007f807f83fffffe3e000000000ffe0000000ff00fff003ff800003ff9f9f8003fffc7e0e7
  | 0, 12 => 0x1ffe00001fffffe0ff00ff8ffc00000003fffffffffc0000003ffffe00000ffe000000000ff000000007ffffc007ffffffffffffe3ffffffffff001fffe000ffff000ffc00000000000000000000000000000000000ffffffffff0000000ffc007007000000000000000000000
  | 0, 13 => 0xffe00000ffffffffff000000000000000003ff80007ffc0003ffc00001ffe00001fe01fe0ff00ff8f8000000003ffffff8000000000000001fffff00181818180000e07fffff8000000000000000000000000ffffffff00000000000000fff000000000000000000000000000000
  | 0, 14 => 0xffffffffff0000000003ff8ff8fc0000000003fffc7e0e700000000001fffffe0ffffff8000007ff8fc007f9fff9ffc03fe3e7ffe00000ffe00000001c1ce6700000000000007fff8003fffffffffffffffff0000000000fffffff003fffffffffffffffffc000381f18
  | 0, 15 => 0x1fffff001fffffffffff000ffc00000000007fff80000000003ff001ffe00001fffffe0ffffff8ffc00700700007ffffffc000381fff001c01c000181818180000e07c60007007000060606060000381f18001fffc0001fe01fe0ff00ff8f83ff8ff8ffff80000003fffc7e000
  | 1, 0 => 0xf01ffffff01fffffffe0e0f87ffffffffffffff8787873fffffff9c0f1fffff0f1fffffff1c1ce67fffffffffffc0787878738383e1f9c001c01c00018181818fffffffc63ff800003ff80000003ffffffc00ffe0000000000000000000000003ff800003ff80000003fffc00000
  | 1, 1 => 0xffff81f0fffe1e1e1cfffffffe703f8000003f8787878c7c7c1e0000f1c71cc0f000000001c1ce67003c38e38cfc3999999978f8c660a5ffe00000fffffffffffffffff003c07e07c3c07ffff8738383e1fff00000000001fffe000ffff000ffffffffffffffffffffc707399f5a
  | 1, 2 => 0xffffffff000000000000000000003c71c733fffffffffc707399f5a0fe07e0f0fe1e1e1e31f1f07818c000e38cc00199999940000000a5001ffe33001fe67fe5ff00ff8f97c3800003c3800000038f8c66000f0000000f01e1e0000e0e0f87e703c000003ff80000000707399c00
  | 1, 3 => 0xf0000000f01e1e1e1ce0e0f87003fffffffc007fe07fe3fc03ffff8f01f81f0f01e1e1e1ce0e0f87e70007ffffffffffffffc0000003ffffffffff0f1999999a1c1ce67d6bffffffffc07ffff873ffffe1ffffffc71ccfff999999afffffffd6bff800003fffffffffffffffffff
  | 1, 4 => 0xffe00000ffe00000000000fff003fff00703ffe0606063fffffff18ffe000000f000000001c1ce67003fffff803ffffffff83ffffffffff0ff81f0f0fe1e1e1ce3e3f9fe73c07e07c3c07ffff873ffffe1fff0fe000000fe00000001f1f078003c3fe3fcfc0787878738f8fe7fbd
  | 1, 5 => 0xfffc01c0fffffff818fffffffffffffffffc007fffff83fffffe3ff0fe000000fe1e1e0001f1f07818fc07e07c3ffffffffff8383e1f9cf01ffffff01e1e1e1ce0e0f87e7000000003ff80000003ffffffc00fffffffffffffffffffffffff003c07e07c3c07fffffff8383e1fff
  | 1, 6 => 0x1fffc0ffffffffffff00ffffe03f81f83c3f800000007c7c1e0000f1fffcc0f1ffffffaffffffffffffffffffffffff8003fffffffff001c01c0ffffffffffffffe07fffc07fffffc078787fff8383e1f9cf0000000f000000000fffffff003c07e07c00000000000000000000
  | 1, 7 => 0xf0e38e330000000000e3e3198297ffffffffffe0606063fffffff1800000000f0e6666665e3e3198297fffe07c3fffffff873ffffffffff01f81f0f000000000e0e0f87003fff0070000000000000000000000003fe3f0007e7e7e7000000039ffff1c7303c66666668707399f5a
  | 1, 8 => 0xffe000000000000000ffff000000000000000000000003fffffffff00000000ffe0000000ffff000003fffe07c00000000000000000000f01f81f0f0fe7e7e7de3e3f9fef7c07e3fcfc079f9f9f78383e1fbd0f0000000f1999999a1c1ce6700000000003fffffffffffffc00000
  | 1, 9 => 0xfffc71ccfffffffffffffffffd6bfff00703fffffffffffffffff18ffffffc0fffff81ff8ffffffffe3fffffffffffffffffffffc003ff001ffe00ffffffffffffffff8ffc007ffffc00000000000000003ff0f1fffff0f1999999a1c1ce67fffc07e07c3ffffffffffffffe1fff
  | 1, 10 => 0xffff81f0f01e1e1e1ce0e0f87e703c71c7303c66666668707399f5af01ffff0f01ffffffcfffffffffc3c71c7303c7fffe66bffff99fffffe00000f000000000e0e0f870000001f83c000787878c000000063ffffffff001ffff818ffffe07ffc00000000007fff8000000000000
  | 1, 11 => 0x3fffffffc3c7fffe66bffff99ffff0000000ffe0000000e0e0f87003ffffffffffe666666bfffffff5a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x777fffd5777ffffff8fffffffffe667927abfffffffffdb5b7abf1877692480776aaaaaa8fffffff422224924abfffffffffd25252a80044449255445fffe000ffff201fff335b6dfffffffffffffffdaafff77692480776aaaaaa8fffffff423fffffffe225555555e4a4a552f7
  | 0, 1 => 0xffe92480ffeaaaaaa8fffffff420ccffff00ccffe07fe3fc93ffff88892492affffffffff49494aa00111124955117fff8003fffc807ff223ffe00223fe01fe0ff00ff8f80447007004460606060909381f18ffe9248088800000009292954003ffa49203ffaaaaaaa3ffffffd08
  | 0, 2 => 0x8896db7f88955555570000000bdd114924a9112aaad55ffffc8050866692400666aaaaaa0ffffff9420442002004420202020909381d0800000000776aaaaaa86d6d6ab42111124954ccd5552aa24a492aaf7777fffd5777ffffff8fffffffffccca49200ccaaa02aa3fc93ffd08
  | 0, 3 => 0xffffffff999d5d5d5fb6b6f57fffffffffffffffffffff6f6f7faf7ffffffffccdffff557ffffb55ffdddb6db540000000002dadad57ffffe924808880000000929295400199fff95599ffffff83fffffe7ffffe92480ffeaaaaaa8dbdbdfe00266200203ffaaaaaaa1b5b7abd08
  | 0, 4 => 0xfffffffffffffffffffffffffffc446006004460606060909381d080016db7f00155555570000000bdfc4240203c4282828239393e1d081f1c71cc1f1999999a3c3ce67d6bfff497026660606062dadbd5f18111edbff111d5d5d5f2424e07ffd99fff95599ffffff836f6f7e2f7
  | 0, 5 => 0x111c51cc111919191a2424e07d69115b6dfc005555555e4a48002f7ccc0003fccc007e00700db00001c88fff95488ff807f83fc03fe3f7bbbb6daabba0001fff0000dfe000447147304464646468909381f5a111e8bf3111c5c5c5d2424e07ef488fffca888ff807fdffc03fe3e0
  | 0, 6 => 0xf11f81f0f11e1e1e1ce4e4f87e707c2082007c22222220f0f399d08eee12400eee2a2a2a0dbdb1f8000443003004460602020909381f18111e49ea1118181d5f2424e07c6199fe914199fafafa83fffffe79c223fff7f223ff55ff7ff00ff8fde224924abfffffffffd25252a800
  | 0, 7 => 0x111e81f0111c1c1c1c2424e07e7199f4910199eaeaea83fffffe71844400000444aaaa000ffff201420004924a8000000555c000000000111c11c411191918182424e07d6999fff95599ffffff83fffffe7ffeee3fe3feee7e7e7e7dbdb1f839dfda49201fdaaaaaaa3ffffffd08
  | 0, 8 => 0x667ffe55223ff55fe0ff92ff8fde224924abfffffffffd25252a800998000809980000008000000600111124955117fff8003fffc807ff0012492a0000001557000000000155724f55557fffe063ffff81fffffe924809988080808b6b6f57420cca4920000000000009092d5508
  | 0, 9 => 0xfffffffffffffffffffffffffffeeeedb6aaee80007ffc00037f800151c11c411191918183434e07d6888fff80088ff807f83fc93fe7e8111c93d5111d5d58182424e07ffcccfffffcccfff57ffffc93fffff223fff7f223ff55ff7ff00ff8fde660006aa660000007c000001800
  | 0, 10 => 0x8880002a88800000070000000000447b6ffc447575757c909381fffeee36c2aeee7e7e7e7dbdb1f8003ffb6db57337fff8003fffed57ff000000000000000000000000000088fff80088ff807f83fc03fe3e0ffedb6d5ffffffeaa8fffffffffffffffffe225555555e4a4a552f7
  | 0, 11 => 0x223ffe0f223fe15fe3ff00ff8f8ffffffffe225555555e4a4a552f70016db7f00155555570000000bdc447007004460606060909381f18000000006662a2a2a049490a800199fff80199ffaaff83fffffe7e8bba92480ffeaaaaaa8ff6dfff423bb86d857bb9f9f8a836f6c7e0e7
  | 0, 12 => 0x223ffe55223ff55fe0ff00ff8fde225b6dfffffffffffd25252aaf7ccc00000ccc002a00000db00000199fffdfd99ffffffdffffffe7ffffffffffccdffff557ffffb55ffd1112495400555500024a48002f78892492affffffffff49494aa002667927aa225555555c000201210
  | 0, 13 => 0xfffb6daaffffffffffdbdbdfe00000000000cc80002aa000012a800eeffff7faabff55ff7ff92ff8fde224924abfffffffffd25252a800111c93d511181818182424e07fffffedb6aa225555555e4a4a550003329248000000000000000954003335b6dfe225555555e4a48002f7
  | 0, 14 => 0xccd6db7fffffffffffdbdb4aabdd9986d85400000000024a48540e7667b6c00667fffffe0ffffff942088fff8fc88ff957f9ffc03fe3e7ffe92480ffeaaaaaa8fffffff421ddb6db55ddffffaaa3fffffffff776db6d50000000000b6b6b55ffffffffffffffffffffffffffffff
  | 0, 15 => 0x4456db7f445ffff557ffff201ffc0012495400555500000000002f7223ffe00667feabfe0ff6dff9fa0447007004460606060909381f18555c93d5111d5d5818b6b6e07fff777b6ffe667575757edadb81fffbbbfffeaaabff55ff7ff00ffcfc3bb8ff8ffbb9f9f9f9f6f6c7e0e7
  | 1, 0 => 0xf11fdbfff11f5f5f5fe4e4f87ffffffffffffffffffffffffffffff1f1efbff1f1ddddddf3c3ce67fffffffffffe67d7d7d7fdbdbf5fff777d25c0777ababab8fffffffc63ffb6db57ffffffaaa3fffffffffffedb6d588955540009292954bdfffa49203ffaaaaaaa3ffffffd08
  | 1, 1 => 0xffffa5f0fffebebebcfffffffe703b81b0283b8787878c6c6c1e0001f1c71cc1f1999999a3c3ce67d6b838e38cf83999999970f0c660a5fffb6daafffffffffffffffff423c47e4fd7c47d7d78739393e1fff00000000444aaaa0006d6d201423fffffffffffffffffffffffffff
  | 1, 2 => 0xbbbb6daa888000155700009540027e79e7bbfffffffffdf5f7bbf5a0ee07e0f0ee1e1e1e31b1b07818c000a28cc00111111140000000a5223ffe33223fe45fe5ff00ff8f978384100383888888830f0c66000f10d80d0f11e1e0a08e4e4f87e727e208203ffaaaaaaa1f5f7bbd08
  | 1, 3 => 0xf11b01a0f11e1e1e1ce4e4f87423fffffffeeefff57ffffedbffffff55f93f5f11f5f5e1cf6f6f87ffe225b6dfffffffffffd25252aaf7ffffffff9f9ddddddfbebef77ffffffffffff77ffffd7ffffff5ffffffd75ccfffbbbbbbafffffffd6bfffffffffffffffffffffffffff
  | 1, 4 => 0xbba92480bba0000aa80000dfe003fff49703ffeaeaeae3fffffff18ffe924809f88888888bebef77423fffffb57ffffffffa3ffffffffff1ff85f0f1fe3e3e3ce7e7f9fe73d57e4fd7d57ffff873ffffe1fff0ee024000ee0a0a0a01b1b078003c5fe1fc7c4787878739b9be5fbd
  | 1, 5 => 0xfffdb7d5fffffffab8ffffffffffffffffffbbffffffdfffffff7ff0ee036050ee1e1e0a01b1b07818fe67f27ebffffffffffb7b7ebf9cf11fdbfff11f5f5f5fe4e4f87ffc00000001ddaaaaaaa1b5b5aad08ffffffffffffffffffffffffffffc47e07c3c4787878739393e1f9c
  | 1, 6 => 0xbbbfffeaffffffffffff6dffffe03b81f83c3b8787878c6c6c1e0637f7fffdd7f7ffffffafffffffffffffffffffffffffffffffffffffdddedbffffffffffffffffeaffffc47f27ebc478787d7f9393e1f9cf7692480f76aaaaaa8fffffff423e67f27ea225555555e020241294
  | 1, 7 => 0x6061861100000000008282110297fffffffffffffffffffffffffff0000000060622222204141088003fffedfd7fffffffaf3ffffffffff11f81f0f11e1e1e1ce4e4f87e73fff4970222404040424a4a552100002da3f0005454547000000039ffff5d7327e6666666afafbddf5a
  | 1, 8 => 0xffe92480cccaaaa000ffffb55420000000000000000000909080508ccc00000ffeaaaaaa8ffff6ab423fffe97c222505050524a4a55294f11f81f0f17e3e3e3ce5e5f8fe73c47e2fcfc4797979779393e1fbd1f1861881f1999999a3c3ce67423334924abfffffffffffffdaad08
  | 1, 9 => 0xffff7deefffffffffffffffffd6bfffdb7abfffffffffffffffff18ffffffc0fffffabff8ffffffffe3fffffffffffffffffffffffffffeeffff7fffffffffffffffffbffc0012495400000000000000002f71f1cf3dd1f1999999a3c3ce67ffff77f6fffffffffffffffffebfff
  | 1, 10 => 0xffffa5f0f99e1e1e1cf6f6fd7e717d73cf747c7777666afafb99ffff77ffff5f77ffffffcfffffffffd7d73cf757d7fffe66bffff99fffffe92480f98a0a0a08f6f6fd74200001683c000505050c000000063ffffffffdddffffd5ffffff57ffd11124955117fff80036f6c002f7
  | 1, 11 => 0x3ffffffff7f7ffff77fffffddffff9890080ffeaaaaaa8ededfaf423fffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 110 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 110 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 219 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 219 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 219 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 219 then wireAt i else 0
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
  | 4 => 1
  | 5 => 22
  | 6 => 410
  | 7 => 916
  | 8 => 514
  | 9 => 25
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x753c329b
  | 5, 0 => 0xf25c1b3ddc5b9efbd8d1e092b30fefa2a8db228b969a31988481938a78be2d3371e416e46b684b94672abd2e55a3eed154dd1c0345f3056936442db1336f2cab1565b008152f2fa914400287112ea4350a409be408c030a0
  | 6, 0 => 0x233af722232ee498232b415e22f884d1227b31492279929c226c1c44219ba09420f66c7a209eaf1420492d1520057fac1f42f7941eae43741e18da821c2190891c06cef51b82741b1b22acf81a73007d19bfbbd0192e1c881914a95f189c37bf183e7928180ab39d174c02fd151b2a3a12e3c1e411550a9f113e44d5113491f91112e6ab10abdc4c109fcc47108ea3720f53e3df0f4c184b0e7293bc0e5ede980d3a9a2a0d3126cc0c3225bc0b95b6d109f011060968de12083bd600077fe6a606fa691006366b8c05a2b9270543008504e00136049c226804301b03041c5fc202f5acd302d69ca502bf9df5029b407602451883022b65bd00aba5310081f9bc
  | 6, 1 => 0x481d8b4047f8064d478c6b6c46af353e44c9d2fc4357c375432195e042efe5f142c5cfa842177ff241652ac64161d8f4412c854041052d7540d3a6a4402998723fa90b443f736c483dfc27753d2105b93d0a24ad3d020ece3bca9f273ab10e5a3a9ce8e83a7a35653a5e3bc639f5535b3915264c38f47fb237e18ffc37c5fd56377e66b0375b7e3f36bc079435becfe0358cf3ae354ddd2b350892ae34258c2e340dfc6033fcd54f33ebe16032d16822319fb3933141494530e60576300955902fef98cc2fea24322e0414422d2a4ad72cebfc372cdf750e2ca67cb02824784126d6821825b0080b25667d96255db73e24fdaf6d24fa8df224c29e1423e2d3f0
  | 6, 2 => 0x715c6a5470555e737035669c6fb8bd7f6fb074a96efa08886db98e1e6d4504996cb6bfa66c9e3d336c99b38f6baa389b6b0be2706ad222af6aacb7c66a6167356a0d61d96889182466e39ebf6610c0db6549e9d46514ecda64d52f01646d39ee63b5edad62ccc5a2628e1a0a6267220f615a9b04603631f45f84fa9b5f84ec165db18dde599ed12b594e3cdf58b7713957b2a234578bc708570b41055663375c5580e7885447c6bf5447c56e53ada7555366987a52dd85d4529e7f4c51e35d0f519aac365099885d4ff9c79b4ec95b7a4dd81a454d9d95db4d5713c14d4401ca4c8e87384c5dda5c4c5497134b846afa4b0090b84a8b5bb649ab2f4b48ce72b3
  | 6, 3 => 0x910baaba90541a4f8fab71608f775abc8efee7dc8ef5379a8e61c8a08e5a34b38cb6adc68c5c1ac18b59d8c689ae7b0488e4c75787f1d1e687c29d2f87bce2e386fbe46d86340822861af98d85fb01b685369dbf84a59a0384357b73841e1487838682f883555c0e8328ba31829cfeb9827826e3825f4ea9821d47c4820460e881f6f289811dc0a880fc8b1180e132fb803d66dc8007adf87fb729ae7dc42f077da2344f7c7da8aa7c1f694e7b8c41ed7b8bb6e97aa083e37a90628e79d8420379cc444578949999784624e777cdc29276f112ac76701e1d760cf4d175f3a81874d14671744d5e0174381e6b72d4cf8e72d3c39772b196b271fe406c71d6a3af
  | 6, 4 => 0xbd136b2ebd01093fbcfdbc7ebc200250bc0a4837bc084776b9aa67ddb7a47ee3b7485bb4b72327bab7193a06b6a8fa66b65c50b3b57fa0cdb3719227b100be66b0c50516af056e46aedd112eaec3f4bdaebfae0baeae2e57ad9645f8abd6af28ab0d6eb8aaf19070a95f926da82a5386a71dcc7ba670e93da65ba58da5142437a4fdea4ea4bad2b4a4315785a221b5dba1995e9fa182c09aa0bc88af9ecdf5019eaa62719dcadcf79c7582fe9c4681539b9dc2959b1f59e59afc38d999cbd1b299631a89988995fa983da39997783c509755427b9748290a965cb9d4960301f695a67ac89534e1bf952bf556942ec9cb93c0829e933d77f99213b11f9185178e
  | 6, 5 => 0xece9c096eb3994abe9fed6ade99bfcd9e98a8209e7671960e6b8e1a7e6806317e64a82fee63e5c35e5e59d31e5cc0cf3e37a11c6e227e5b4e048b3d8e0114ebbe0079e79df8a4c61df0d4539ddab81f4dbdc6d50da10c9d9d96cafafd89a2457d7ce6e3ed64e113cd5b800e2d537dd35d51792f6d50148a7d444fa0ad330482ed2a08810d20f088bd1f399dad1865d1bd182334fcf57f8c3cd6ec5b3cd0673a3cca798d9cc6e9580cbed6154caeaa8e2cacab10bca30c330c9e8389ac82480c8c76308c5c72efdfec6bb3ad2c5e38369c4e5c8b8c4a765b6c3fa0574c36565c6c1edf31ec0d309d2c05bf142bf4ad309bf055a16becbf4fdbe7f5ef0bd75692e
  | 6, 6 => 0xfcaacb79fc7dfc51fc5a6f71fc2f2677fc180b09fc03f74ffbb8cd59fa4b3c00f9748282f960d99df7d763e6f7bc0bd4f706be6af6e341f8f6554624f5cd3993f54fe77bf31827e4f1969ac3f0d000aef052c3e7f037b112effb9e69efdfa4caefc13fc5ef908d68
  | 7, 0 => 0xae22cb80a91bd830a61ec200a35e04f0a1ce84e0988679109784a480975d7d20908571508b20ca80878cb860854b33408537b520846faa107f001d107b3f6a507afd5bb07a21f26076496840747347a071e27ca0703f3cf06b7d867069ee059061fa53005f64e740581c80d054720d7053f77e7053d709504bc7839048598db046c56c704311bd20414915903e62a9203d63cb303bd55d703afe77803a89988035079860320e637032038d30313334202f837d302d6e57702d6b5970298add0029867730285c8da02830780027c34d502204c8d01f65bcb01f2ab5901dd0ad401c0a2e7017cc7dc01701e9d011076be00ddacaa00b0dc93008ee984008d077d
  | 7, 1 => 0x1abab82519f69888196e34a2193bb1251931313f1902c96319011df918b6bc6618883557185e48ea185335d2182d10ee17bbf6e5179a8b2e16f68584169b3a25168592cf166030cc165ad6cc1652a29715fc2c4415e7beba15af6d491598aa301585e0cc1579778d15722cbe153fddbe1506e03e14550642143d221313ecef1313cca60e1381756b137d159a132f3bae130fd46b13029028124f981e12344f22122fbca712244500120d0f3e11f60a9d1164664f112ebfc410fe772e10967d6510931955101329a20ed1cef50e8b8cce0e6fa2b50e150fb00dc3bf030d65691d0d12cdb50ce5a85b0cd582ae0ccac0af0c9f47c80beeb3c30b742e510b26de10
  | 7, 2 => 0x28a985ec28a59e022891e9e22823bbeb28149a7c2763609f2729c60326c4124826b6df3d269b937e267f74732659fd8526360693260f2fa525fb628a25e1be8e259602d1258c27212520698c245a37a023f4142323daaaca235a28802347e6ea233bb58922f2224e22e8322522776461226f8be6225f800221ea6370216f51192139c96b2123624f20e5525020cc771a20a9d5a32086e9f020796914200418631f83d1e61f6981191f39f1401f2bbca01e2708db1dff76421dad68741ce3c2e41cbe74471cb242451c9e7c701c7cdbcc1c402d061be5404a1be0f1111bcad3701bc4decf1bbca6341bbbfe191ba8ea7a1ba25f9e1b86d9071b56186d1b030baf
  | 7, 3 => 0x397c611f395d73d2393dc047390150a338c530953861ef55375c31ee3734ec33367e9fd2366f70bd363e06d3363a718b360e644d35cbbfa8358ad629356a0d5f354ddd2b352f1c33347febe2345a96e7335a973e32e5db5532bdc416327dfa0531ee417431b6299731aa24b631a1089d3131f056311bb38730be63353096061d306723463000c3ad2fca65242f4f3ae72f357e062f014c3f2e9539902e2d424b2e2d2bb72dce62892d8fa4172cf1b2a32ce5a0d62ccc94c92cc663a72cbc209e2c3a01072c31cb812bbaa56b2b9b32122b18875c2aacedf72a9d14172a9aa2492a4ad19a2a45bae329ecfe6d29e34875299e8c2528ecd37628d669cb28c82b42
  | 7, 4 => 0x469ebda746605aa5464c77314616648d4596d49d449cab7f446036eb43f2dd6543f2c6d1434eac9e42c5cfa8428bfec1426e6db3425cbab84248d2cd423727a941ded95a41cca0b241950b2a4128b85840be4f054062af31404c565040106cb43fe87d793f66c5853f2e5e1d3f2abd0b3f1b959e3ed3e4373ecc601d3eb9fe2e3eb6b16d3ea6761b3e6d974a3e663c503e61e7e03e5784fc3dea273b3dd8f73f3da6c0433da1925e3d55953f3d4b42323cca105d3c7353db3be97a793bdc04213b70ac343b635ccc3b5e4d6e3b3278ee3b1f020e3aee77d83a732c1d3a6769953a486f223a382cfe3a333ad63a24e77839e493de39db5d6439baf75f399419c3
  | 7, 5 => 0x56d087e556ba3d9656156b0c55cf124055b2637e558beff5558bea725493695a5418e3e853b5266e53956e5f5386e24f533f520a527c85de5235187251b27c0b514aed3b5136474e512eb990512dacb851133db94f7c41694f794c924f475a144f27baa24f12f35b4eec97a34e7a79d24e608dc84e42551f4e278a6f4debd66e4daea1a24da656434d7307324d5727714d2bcbe84d2a12b84cf7e9674cca61154cc975b84cbfb1264c83a5fa4c44d0584be9b81f4ba12d894b4da9734af5abfc4add0e754a7e97b449dd75b7494ae35748f4b38e48efb45548eba98648e36a4a48d1af4748b5d9e748a52b6f48a02b944843f1aa48035e6e4724d71346d50fe2
  | 7, 6 => 0x669afce2660978c065f2120965e9496f6528c44e64e5f84864c7305b648df3186400dcad63fa3f9b63e0daa3634159c76338a24c6331f9916312103a62862a77622d04fe620fa4cb61b372396147bfd9614341506141f9fe6107235260fa26c460b4ef9f5ffb23d25fd2bb045fc647715e99d1705e8bbe055e7703d75e2372055df80f3a5dbf7c615d7a3f7a5d2df83f5d1790475d0270725c6a0cde5bd8e70f5bb1851f5bb0e8485b5bdba75b2251ec5a9ace705a5679105a5319465a25d20559e3cce559dd2bdd59c09adf5969f0b4596290f25923411158f9c3195882c5a25815251d57ca3f46578360915776848c57105f8756f25c6756e763b256d2f673
  | 7, 7 => 0x780e3b1377f6f1ec7777657a776d562d775bb929770b5dba7708dc6a76684738762e030575b65fd37592a6a674f8af7d74a16c39748879d9745a4dc9744efcae73d0fb947331495872bd88f7724d347971f0a60171ee700b71b49358719899b9718bcff3711f1ab26fd663b86fce7b9a6f9f68d36f61bd9c6f57ddfd6f3419a76f124c5b6e295eb96e0444cf6d9deb9a6d97da976cf2899a6cb4bfe26c1d2efc6bea76b46b828e3b6b71051d6b5e28d56af60ab06ae874c46ac05b686abc5bd469e10c5869de7f0269d17f0b68fd5beb6863c2ba685990c268395806681506ba67f7f0c367d40c3f67ad94e7679e9220679cae2267672dde67536c9b669e58b3
  | 7, 8 => 0x87ef607b877d3a36875bae16874c44de872c744a8698f6258622a2d9852758b684e01c0984c8a23184baccb7848f9194848b61e284890f1c847892e48425e5d08401bbba83fe0d72832c12cc82f6cf8d82649a2082524c14823aeeab81fec16481e6b1c681e2ca1680b1f0ea8064c63080637ef58020ed2e7f9565377f570ff07f3f92967f1f50917f16c98d7ecb9a337e840efb7e6e4f727e63c0687e36f1407dd0fff87d7330017d5410fd7c049b887bdf4c367b6ac5cf7b642a4e7b4e4f277b4e07a07b3c6fc47b2e5d217b2d3ed67b19ce8c7b0a1fc87a9d79747a8ccb7579ff3a5579fecb8879e9eea079d3a5e379c677c7799058d578d1f4b478bfb359
  | 7, 9 => 0x9bad4b489ba5f0399b42c6ed9a6e111f9a552cae9a53094c99ffa31e99eff33c99c3a88c9983301d9904f7ec98b01f7f9815cd32979656a29791fc0b96333b3d960e62e59605f6a395faf2c5958b308f95052db094d624d29433ea8c9411040592f8cca792f739c492a772099267466c9258c13692479861921ce18291ed170d918b5d60915dadb19113a2ba9110daea90f2d9f090a7af9c903d23ea9007f4cb8f744ebf8f42a3bd8ef38f198eea1bbb8e5159518dafcf868d86b0a18d55c31e8d31ab898cafb00e8c9f99b78c70b44d8c492e8e8ba905f58b1cc0208abe4a978aa5ebc28a8070e08a708ac58a6c67b3894d144288c28cba88c2762688510a06
  | 7, 10 => 0xb29efa65b27b28f8b25138d4b1c24a7fb1a88dbbb10de5aeb0bc721ab0b93c27b04398e2af9e9e62af3fb279af26be09aeae2e57ae9869fdae5f719fadc0bf04ac295b86abb50135aae116caaa9bbfeca9b5e602a9a8db96a944934fa93de178a8f0004da8a6c1d8a7f3bf04a7e5a264a773e0b1a71f7285a71aee18a6b6a45ca5f3fb4ba5bfecb8a4e4364da44afd1ea43f90d3a2d128c4a2af6169a29f3795a2991fa6a2754b28a2100302a2022204a1f056e7a1be749ba11191f4a0ef45df9f9001939f1c46409ef5815a9ea062b69e937c8b9e5494c79e30a0099dbfc3e49d6a48e29d56dcac9d3b690a9d1992669d0d0ebd9cb58dde9bf0e3339bb3cc36
  | 7, 11 => 0xc70ba9e1c6f269eac6b2796bc6a43e67c66d370dc66641c7c5e41ea5c5bb06c0c56fedb6c510b864c4a78efcc49d066ac47541b2c4567e38c39891ccc391be6cc3613a05c277d0b9c242df56c1e28d61c184400ec1620033c15af653c14785d5c0f18e98c035f744bf5c7acabf027e85bee0b8f1bebb03bdbde56811bda6d551bd22ef2dbcfcdd93bcdce5bcbc708fb4bc332a54bc1730b5bbcec2b3bb8d5eefbb892955bb24627ebace1b3bb95c7f5eb9375b9fb8a4789eb874fc83b79fac04b796c3c5b777c4cfb745e89db7411473b6fca314b6a8fa66b5f12616b5a5288fb5a4d64fb4c678f3b4b74a9ab48a5d11b4523142b3bc974bb2df2d80b2de4f3d
  | 7, 12 => 0xdba9b9bfdb8828b0db82f1a4db57c61adb20dfa7db142462da706628d9e33d5dd99360abd9575986d944bbf7d9335404d90399e1d8ec1a34d739dc77d7244ef1d720df28d600ba5dd5c28945d4a27a0dd4967ac3d43ee6d4d3b0f850d3ac7fa1d39c51fed364b2f3d3633d3cd353a125d2db9cb3d2bc2dadd28a48fcd21a60acd1dfbb6fd14d1923d13bd951d133540dd0a0df07d0825069cf97fa6ccf910f34cf8df9eccf43aec7cefcf6b9ce6bc364ce442986ce1f6b34ce1955c1ce16cf4bcd5f824ecd3d5fe9ccb985a7cc77db55cc6645b8cbac56eacbac0d68cb64243acade76e0ca2c5f04c9c4ed31c95ce20ac945605bc861f688c83505a8c733eafd
  | 7, 13 => 0xf7b4edd8f74ad84df662c999f5a84b9df5a6ed2ef578bfcdf4ad077ef48dc47df4574d34f3f58140f2e77915f1ee5b8bf124c0caf0b2fd77f0088e31f00552ccef6b6f41eefdf988ee573222ee3f4de3ee2a3fbaee208f78ee092ebfedc4ae98eda63b9dece67a42ec1a5c24ebb72cc2eb9028f0eb28e637eb12ade9ea420d13ea0c19c1e9e99897e8e4a77be74cfcefe68e23f0e56ee29ce563cd62e485ba91e47acfcce463942de4579598e42016fee3e77c84e3e75bade3d0f1e1e3c547c2e32084a6e243d4c0e227e5b4e1d37476e13de105e0e9f8b1e0dfee4be09d2e7fe02b5e22dfb324b3df8a884bde2fe626de0dcec1dd50f1c0dc450630dc2f26ff
  | 7, 14 => 0xff897d3bfe9d0574fdd85e3dfd957a82fd44abd8fc9c3ac3fc5978d2fc160b9cfc057249fbac068bfa904658fa582bc8fa4d8e88fa195623f9968cfbf986b781f8bae7d6f8aa079bf82fe125f7eb3a93
  | 8, 0 => 0x168f19c115ecdf7b15c9f8f41526407d1416aabb13d5d67113bb23dd13a62290136fccfe1344524f13172ba71316a2a011f56dd811aa665d1134d98b1130462f10fb98ac1069f2810fd78a7a0fc3b1df0f3fa5900f0eb80d0dc84fe20c773f860c61d3620c5d09e50c3965cf0c0d30c80bfe0a830b0609310ab35a530a944c7d0a7b81a90a39349c0a1983df09362f25090539cd08f35af2083550080833f08107db97c807d6e69c07c4f17b075bdb93069910f8068a022605dedabf05bab0a9053879fc0430c5bf03b7b653039fa6b50335e21d030b9f2e029f3d03025d084f0164f91b0149a9e5011ae94c00e34df10081f9bc0079ee1b0028e6e600274461
  | 8, 1 => 0x30f8a76830dfb2f8306723462fa0f73f2efd20052ee480802e4d59812de250752dbc729b2d894d6e2d8692982d0125432c54b4db2c15bd4a2ba8a86a2b6edaf12b61d0852afd883e2ad765462aa02e0c2a709c152a4383fa29c1469029a87ee2292cd5a028d3e307281f543527b71d7427acf03a279654aa2770017727561ea92603f20d254a64ef24ebbc0224adcced24582c8423d66c0123c8f7f123a94bd62337f35b22a83ace224ab5592161c5512148f68220d53b2f209f6777205957a51f233dd11e7a9e281da0ad9c1d6cc1251cca14431c4f9d401afe2ed51a69146e19f1e19919cec221194af0fa18f69717188644d017beeb92179e925316bebe4f
  | 8, 2 => 0x47e83f484795521e4732c7a146a00c7e46710d20462e36a1460f7327455186bb454ab35b44618ebc44474d2343baff44437784f04319324343007ac4429c681a4273a13c41f4466341ce8a6741a5e610413f3aa640bb7374404f1c0b404bf199403c12c63f9e5d003f4c73e93eb9d19d3e95daab3e8e344a3d79f0be3d5b38783d4653de3d421e443caadeff3b860e3b3b833cf43b772aa23ae53f653ac240543ab903833a5d6d8d3958a0f3394fb8b43918c5e238e1339038b598033861ef55378e462f375e1d7e375cae6736b8da2f36703f8936650291360b263135758c3a3517af45346eef69340a2dc333c660013209bee431f62cad31e4c1ee31579351
  | 8, 3 => 0x5faa0f485f09e6af5f0070025e9179445e6fdd7c5dfdfb1f5d2578a05d2251fb5cd9d4965ccd19515c2fe5c95b9c324c5b75e7395b104e755abc8ed05aaf22835aa50f235a85d80d5a718fc258d9d417586cdc5d581bad715709eed657071c3856bc14ea551c322b54e7127f549491a2547a381d52f4ce4052d9dbb35259d3f651e4efb55146eedb50fca3b65024b8534fd860234fb656414f7b8cff4f47666b4f402cf04f23b3f54f18773d4ee79c974ddd2f934d654bd94d54562f4d4d1ae64d1f0d0a4c976bcf4beff0934b7de2204b77e89b4b4f885c4b15d6f94ad6c4c94982a83a491ea3b24917934748ecdfec48c49ed0485d33564827f46a48262bfc
  | 8, 4 => 0x775fe21d770394487656ba3b762e03057610422375ae762f758352767506df3b74a06e04744b2fc67433b9e7742490e173f5bfea72e473be724d347971df654071246430709f29e06ffad4406ff842d26fefbffa6fe334a96efb5b9c6e9f6f316ddf9bf86d9071996d7021b16d5aa46c6ce1db266ccba2d86c3fb0cc6bdfc9916bc50eb06ba28d866aad1ab56a08f33d696c7d4d6905f1de676cf9c5670c27f9664095126633c4bb661c891c65ac0cb865a07173658d4dec6589e6d0657e3cb1653f8376650d018564bf7039649c97a1645167ba63e0daa3632cf89862fdb38362e4a8246256236e6182ff0961437d3a611f4c9560e2837260800df65fe8db15
  | 8, 5 => 0x976cea5a973ed5bb96bfd52d96598bf095f6170295a5e4029575775e941c9e32936e5d7d93676f2d92e0a5cc91bc48de913f15cc904481bd903a07b58e6174548dbb17a38d0644538c1c3a878bd5dd3d8b313f378af104c38abc432d8a98fbfa8a31c075873abcfc85618e7785096e75848e733984515c62838f11738389f4fc8335bccb832de1568269d1828245fc6c81a96b4a8166b8128065600a8059a2527fd0a08c7f4e6f717f3218677ee8f9c37dcf008b7dbe67387d64fb7a7d0011627cd1c3137c493b477bf5a68f7b4f81ea7b0410d47abae5c17a7d51517a73dcc57a72d5957a5260d5796de2c778bbf1df789c2ad6781bbe8877cf2def7761408c
  | 8, 6 => 0xc397ce49c35f9b58c35c2706c2838668c2054b3fc1a17268c0c6d0afc01f313fbf6ba5fcbe2c48cabd29a123bceb6dddbca76cc7bbec2fc5bb73ec4ebaf6b536ba7e2584b91526ddb7f3667ab6e81122b6d8d75bb3a73663b3873d9eb36f1e86b359fd8cb2eae545b1b9b89cb1835a13b0ee72f5b0ba412eafe6373aae9e95c5adeac070acf61d51ac539738ac0707d9aa8f5ebaa7451c10a707e295a6c36e48a6132c8fa5131d6fa2dc573ea2856c09a1227608a0c06308a0486adb9fdffdca9f665d639e937c8b9e6b37349e57715f9d7dd3be9d74f3089d5b548d9b2729919af4a6149a89a54c9a412a4699901fe59953801d98542f1498204296980b9786
  | 8, 7 => 0xfb8c9ad2f8213c27f7e6f7f4f6b1a46cf65a6128f589f083f4ea3e47f3a764faf2d80fa1f0cb414af0c94cbfef56e089ee43f5cfecdca221eb9773f1ea5ac554ea1cb7a9e9c11186e98d012ee7d9c208e7ab06f8e7a23e5ee7484ecae5b3348ae4fa4eb6e4cb0529e1b418c1e02ff8c6dfdc66f4df333469ded08536dcdb46dbdb9cc1d4db9620ccda3bba91d9ce1a0cd92f797bd8a058a1d6d9413cd64c5e49d5d1d8d7d58cc4afd303e22ad2ef6187d2ef3c3dd2e7ae7fd0cbe84ad0a58c92cfa4cb5dcee4c0d7ceb0de56cdfdc547ccaea0ebcbe734e6cbd296edcacc134fcaa8a944c8ddcc02c8056c20c74fc98cc5b466f5c5abd254c5a4c6f9c401c7bc
  | 8, 8 => 0xfd23babefbb7c077
  | 9, 0 => 0xf7e6f7f4f1b3c92fc2f82f95be137c31b2f317faac905a35a31aba409222e770823aeeab7b9511f56992b6f763e0daa35c4f4d0e586cdc5d4d8b8bdc475dbbe82eaf1240227957f719d9378515d5932113753dcd11f2fca40ebf39420c51f0e90542e9eb
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x4c88040a00470d5100c1000e620a02182001c01640e3040003c2002460800760d5100c1000001aa20101000c9320403040038a6480860800000c9100808006a8806a1820004003812304000000008020a0000119100810000013220101000000000a101000002001c4040000040048808000003420102000400280e304000000001c202000000010041c0000080071020011d65440304000004a0804060000055200806406a9b0202020000000000001000006c88040400000000000000000128209008000000040100
  | 1 => 0x2c6a8806080037040028c10008c8804a182000dc1000e304000806c0146080046440350c10006e93220182000d91009430400000000242020035440028c10000b080091820001606840304001baca88060800058d9100c100000080051020000000041101001aa0d0806080076440038c100000034201010004002812304000008c080404000000010040c000b080051820001e1000a304001b80d0806080000000000018000f080071820000005840202001ba200146080005840038c10000000003080800c110012304
  | 2 => 0x2c6488060800474c9100c10000b1b020182000164544030400000ca8804080000040350808004a8804a182000003504020200382868806080032440028c10000000000001800dd1000e30400000001082060045440028c10008e8aa0218200000450402020002c6280860800000c81008100064834201820000036040204001b820024608004541a100c10000000040080800d5360403040018a0201460800720d5100c100000000010808010945440304002386a988608000010c10080800ec8804a182001c535404304
  | 3 => 0x628084080000099100810008e92a201820010d1000e3040019220024608000004004881000000800b1010000065040202001ba4a880608000019510080800869b020182000c91000e3040022a2001c608007610d100c10008492a20182001cc4544030400000848804080047099100c08000b21a20182000c936040304003b0648806080035440048c1000628080718200115360403040023a6c8806080043440028c10000022a201010011d35440304003988c8806080035440038c10006e880091820010d06840304
  | 4 => 0xb188408000000204881000001b005102000003540e20400000000042040000002028810000001c091020000000004102000000b192408000000a038810000002c021020000043402204000006c8804080000000400408000000c07102000000004010200000000000080000016454810000018220102000002044020400000620244080000040350810000021a201020000002812204000000000000e00000161008100000000648810000000104102000004a92840800000c40288100000000000028000000000002
  | 5 => 0xb014408000000020040c0000192021020000006494204000000b21a4080000000028410000022a02102000001640e204000006a82440800000d5100810000002c60902000003140e204000000001c20800001883548100000192601020000010094204000000001c2040000040450808000002c011020000000012102000000201c408000011530081000000080910100000610d5204000000b01c408000010d02881000000b24a1020000032440204000008a88040800000d800881000001820510200000324c8204
  | 6 => 0xc021a40800000d50088100000308649020000063105204000006a9a840800000d8018810000021a071020000046440202000006a98840800000c90488100000182201010000005440204000000101c4080000085010810000020220102000003100e204000000a880404000010d30081000001b24a1020000015404204000008280840800000c9038810000018a091020000046494204000008a81c40800000951008100000008091020000043440202000000b02440800000c003881000002124a9020000000016102
  | 7 => 0xc204000000041441000000006288200000001011040000000128208000000045441000000002a88200000000c910400000002122080000000304410000000001082000000010d1040000000188208000000004841000000000b08200000000151040000000102208000000021441000000006a88200000000c010400000000082080000000100410000019205102000004540a204000008c1aa40800000003204100000202201010000032402204000008a8044080000109454810000002c6a902000003540a204
  | 8 => 0x1841000000006a0820000000095104
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x2010081002030080410070101c0c00028040404018080200
  | 6, 0 => 0xf00c141d01870361a0c8602e000b03416100105428010984822100103c1c0d0602c1409
  | 6, 1 => 0xd884262d080402011160ac54291404004030104c4e02010984a24118882c211007c1804
  | 6, 2 => 0x1b0406a2c010106826020cc2613010042618160086421130c404130b0101230010bc082e
  | 6, 3 => 0x10b85202010f460370e0045602058dc783b0104c0402010e808390804c700d050dc041b
  | 6, 4 => 0x2500816132482402480991c8c4508910860a210088231098c0803f088a804351c0b4123e
  | 6, 5 => 0x8f8a427081100451089401e0404008601e27938020201008184d0b03c9816010089615
  | 6, 6 => 0x2d16404490984cb010010082a370a0384c250804cae132b0c090551812c04242a010a602
  | 6, 7 => 0x13850040230084160a2f830620210810a65e0f010ba5c09808080216010045b098905416
  | 6, 8 => 0x10dc20220119808021b99416131580c142e0e06c266402060040a1698c50021d844c461
  | 6, 9 => 0xb1c0de2a009b8040e368084c31011b0ca6b35050d268338248c13160d0120f0102c5449
  | 6, 10 => 0x10b89874150c07a02270a4543c399182c0e088384c07008a80402010d42072388085029
  | 6, 11 => 0x11e4084b080c056133c0f8ee76080104c751084c1637131048a2a0800804041c0586804
  | 6, 12 => 0x267d130c0f85d131e80831048a0b204010dc1465010085a7b3d0e04a37
  | 7, 0 => 0x43a0408862aa150013188106084408110682020100802262040802408910004021fcfc31
  | 7, 1 => 0x224820914302d208f1b8410c0b158086e8e0b0091a8c10a001a0b10a2d148944084087f
  | 7, 2 => 0x4e0c136874926902040223d327e4096c42044c21cf4864ba58049547835289302240620d
  | 7, 3 => 0x5a04143147a41400244a7d0e0b43a40422a02278208605a045630052740804010102604
  | 7, 4 => 0x43290080a10a042080400c4084c04a04de37260254604510dc6e813d0412012048414237
  | 7, 5 => 0x5601042ab2a82c0837408dc6e30550115204541e8080e47a9d4804530093010529302c21
  | 7, 6 => 0x59828cab21821804311080902b143011103708ac06004478115e2a108ac04af408355cad
  | 7, 7 => 0x182b09cbb04ae826371b8dc04b65c80860300221820044793170b74803804025b2d532b4
  | 7, 8 => 0x47a040409020dc04550102d7c8c5e8c4201018a0408094809004020802c26bc010080480
  | 7, 9 => 0x9541c026201042861b80808c3023082002480101a0b60b001437080117e0b260410a8f
  | 7, 10 => 0x11541e044c0092004400418e90592140486010c15830053186e211b825264c0996d46c5
  | 7, 11 => 0x66a1408046632c089018a6008046500956045221814550204808c9640581211478117e89
  | 7, 12 => 0x26210ded03d0099e04020c0420905808aa373d04c0821088c016b0021319c7a010c062b8
  | 7, 13 => 0x48025128a4124c62d1188c51ea31200862260232c200a40810080b08008201205810265a
  | 7, 14 => 0x4526c627a69b000821068081604010340404692180404468c102900104c1e8f461e82612
  | 7, 15 => 0x40b6004020221d0e903d2013421098b4080404825ae0d6b3191e8f0822498046aa0408d4
  | 7, 16 => 0x108100804058c5028f6c890081045a28601010810602147810fe86260244c7a432cc0883
  | 7, 17 => 0x6d83d3219012058c8708010f4af021f958b60b258080d438b51ed1480dc040b108c1b487
  | 7, 18 => 0x48586e021ba2c16020224100a00881008100220856044f21408373f2d80804070242085
  | 7, 19 => 0x88c16c55600101630539e90a7a0480862030202408311b83d0c022da5898d743b712004
  | 7, 20 => 0xb04902240237910890227c2655182fd3c7f18218201302374088101009029a48084200a
  | 7, 21 => 0x408dc14a044034040208809204e04ae902020501008240982854df012e0aa5b3d2cd6c81
  | 7, 22 => 0x2131460440b340804188110e9370331860248221022d430c4203040a00f481430115a9b
  | 7, 23 => 0x48098200a05008420218321262d273514831020101c8f0220460b010808126f0223c260b
  | 7, 24 => 0x10354630482e8088108009c2b00228c1a553d30d9a04021081ab304a401e135fa6c04a4
  | 7, 25 => 0x1bb8c08810703d023102219662d0484d020407ac8200b7121c0802438acde8009a4d0e5b
  | 7, 26 => 0x5202408e54b21416af4804c04855b008621301390f40d6dae0ec314808448313d1bc2604
  | 7, 27 => 0x3d0410c90098dc26c018a1826e80138804550723d000b448c41a0408091ce0f010c404e6
  | 7, 28 => 0x98c1b6904c8095816632402604408110c81273a44c0a
  | 8, 0 => 0x59811d880400100804478100885080851e85023ad1e80438080804023ac16047501136ba
  | 8, 1 => 0x57bc50e044820008f0022cdde85020850eea403a8080402041d837763b9da0405ab10004
  | 8, 2 => 0x6002c08847a01102300223c0804183c4428140bcdd687020dc08f275acd7404022cd0e04
  | 8, 3 => 0x4039966f6423d408877aa41300460010088143955d4eb400115804793b40804428106eea
  | 8, 4 => 0x22e808f302011200443a3d028079bd5e2ba020c0089b790dde2044dbb10e04420100481
  | 8, 5 => 0x40ba8088402399e08f5d3a9d604020111e044dba80880483dd66040220404f347a1c088f
  | 8, 6 => 0x7504004fb7d00920ba79bd5e40402201f20457acdeaaf0201102927a81008f84021c0487
  | 8, 7 => 0x7abdde402022040804402bdf8ba79bc566984081008af7aba9360443bdc088110be90280
  | 8, 8 => 0x7c2cdfa0210a000421182010204478117481023c408047523c0804602e9dcc00801008ba
  | 8, 9 => 0x40bf10e905d3c4088140811ecf3020080804563fdd40b0223c04c07f0115e045d00820f5
  | 8, 10 => 0x603a91eba40a48080405a006efc42c0100ea1ba0500f178011008f013cde4801bbc53080
  | 8, 11 => 0x221c04f3408110204013ac08044c3c5d480023a808f14002deaea78c05028f7a811d890
  | 8, 12 => 0x7dba8ab02403c808f55623df0875d3a808b3478111e8f7920166875d3a9e8044015520f1
  | 8, 13 => 0x4001008044384060b37aae974b34020502e659a05daf10220008ac40bb50e80183c574f1
  | 8, 14 => 0x79205f604792e9ea805d011f00478a1d0ab347a010080478c1d404803e95880023c5d410
  | 8, 15 => 0x79201e42140acd67007a23c08f243bb1e2807b3d502ea7a40408ba7d23d0281403dde4b3
  | 8, 16 => 0x202b3
  | 9, 0 => 0x8047a000804478111e8f4023d1e8f0223d1e8f47a00080447a3d1e80
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_116 roots_116 5 s ws hint
  | 1 => checkCutEntry dom_124 roots_124 7 s ws hint
  | 2 => checkCutEntry dom_95 roots_95 8 s ws hint
  | 3 => checkCutEntry dom_115 roots_115 6 s ws hint
  | 4 => checkCutEntry dom_123 roots_123 9 s ws hint
  | 5 => checkCutEntry dom_119 roots_119 7 s ws hint
  | 6 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 7 => checkCutEntry dom_63 roots_63 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_116 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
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
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_256 : ∀ i, 256 ≤ i → i < 269 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 256 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 269 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 (range_split z6_240 z6_256)))))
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
private theorem z7_448 : ∀ i, 448 ≤ i → i < 454 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 448 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 454 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split z7_112 (range_split z7_128 z7_144)) (range_split (range_split z7_160 z7_176) (range_split z7_192 z7_208)))) (range_split (range_split (range_split z7_224 (range_split z7_240 z7_256)) (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320))) (range_split (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384)) (range_split (range_split z7_400 z7_416) (range_split z7_432 z7_448)))))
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
private theorem z8_224 : ∀ i, 224 ≤ i → i < 233 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 9 224 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 233 → Z 8 i = true := (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split (range_split z8_112 z8_128) (range_split z8_144 z8_160)) (range_split (range_split z8_176 z8_192) (range_split z8_208 z8_224))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 25 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 9 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 25 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 7 → Bool) : Bool := (340282366920929996278715314434077622272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.and, [7, 0]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [8, 6]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [3, 12]⟩, ⟨.and, [14, 9]⟩, ⟨.and, [4, 15]⟩, ⟨.or, [13, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_111454__k11_aux

theorem PEqualNP.Outside.V_meta_111454__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920929996278715314434077622272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920929996278715314434077622272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_111454__k11_aux.upper, PEqualNP.Outside.V_meta_111454__k11_aux.lower⟩
