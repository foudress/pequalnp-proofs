import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_102230__k11_aux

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

def dom_94 : Nat := 0x555555550000000055555555
def goal_94 : Nat := 0xfcf00000fcf00000f0000000f0000000fcf00000fcf00000f0000000f0000000
def roots_94 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffffcc00cc000000cc00cc0000000000ffffcc00cc000000cc00cc0000000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffeeaacc000000cc00cc0000000000ffffeeaacc000000cc00cc0000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffaaaaf0f00000f0000000f0000000ffffaaaaf0f00000f0000000f0000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffcc00fcf00000fc00cc00f0000000ffffcc00fcf00000fc00cc00f0000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffeeaafcf00000fc00cc00f0000000ffffeeaafcf00000fc00cc00f0000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_94
def pairsG : List (Nat × Nat) := [(12, 28), (14, 30), (20, 28), (20, 84), (22, 30), (22, 86), (24, 28), (26, 30), (26, 90), (68, 84), (70, 86), (74, 90), (76, 92), (78, 94), (80, 84), (82, 86), (82, 90), (88, 90), (88, 92)]
def r1sG : List Nat := [12, 14, 20, 20, 22, 22, 24, 26, 26, 68, 70, 74, 76, 78, 80, 82, 82, 88, 88]
def r2sG : List Nat := [28, 30, 28, 84, 30, 86, 28, 30, 90, 84, 86, 90, 92, 94, 84, 86, 90, 90, 92]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [28683173254172, 90254884871252]
def xsM : List Nat := roots_94.map (· &&& dom_94)
def goalM : Nat := goal_94 &&& dom_94
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x7b1311cf
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x555500000000000055550000aa00aa0000000000aa00aa0141414140000000014141414222222220000000022222222555555550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0x7c1fcc73860d8fcd6d97fe00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7ffffe73af3dbfdd6d97ff28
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_94 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_94 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_94 == dom_94) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_94 goalM u ys) : RunD dom_94 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_94 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

namespace S_122
def pairsG : List (Nat × Nat) := [(10, 42), (26, 58), (26, 90), (34, 42), (40, 42), (48, 112), (50, 58), (50, 114), (56, 58), (56, 120), (74, 90), (74, 106), (80, 112), (82, 90), (82, 114), (88, 90), (88, 120), (96, 112), (98, 106), (98, 114), (104, 106), (104, 120)]
def r1sG : List Nat := [10, 26, 26, 34, 40, 48, 50, 50, 56, 56, 74, 74, 80, 82, 82, 88, 88, 96, 98, 98, 104, 104]
def r2sG : List Nat := [42, 58, 90, 42, 42, 112, 58, 114, 58, 120, 90, 106, 112, 90, 114, 90, 120, 112, 106, 114, 106, 120]
def mpG : Nat := 0x3fffff
def pool6G : List Nat := [55088632197162, 61685802627114]
def xsM : List Nat := roots_122.map (· &&& dom_122)
def goalM : Nat := goal_122 &&& dom_122
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x64e093fe
  | 4, 0 => 0x4d7b0e5f
  | 5, 0 => 0x53eefe43
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x140014001400140014001400140014020202020202020202020202020202025050000050500000505000005050000a0a0a0a0a0a0a0a000000000000000141414140000000014141414000000020002000200020002000200020002005050000050500000000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x50b4
  | 5, 0, 0 => 0x29ab5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 123 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x318f1731b33c1f3e6fff003e03f800301c1f000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x35af5f73b77ebf7e6fffa93f5bfb52b57ebf6a4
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_122 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_122 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xcccccccccccccccc0000000000000000cccccccccccccccc, 62)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_122 == dom_122) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_122 goalM u ys) : RunD dom_122 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_122 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_122 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_122 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_122 roots_122 goal_122 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_122 goal_122 := by
    have h0 : isConstB dom_122 goal_122 = false := by decide +kernel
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

end S_122

theorem low_122 : Lower dom_122 roots_122 goal_122 6 := S_122.noCircuit

namespace S_123
def pairsG : List (Nat × Nat) := [(10, 42), (11, 43), (26, 58), (26, 90), (27, 59), (27, 91), (33, 97), (34, 42), (35, 43), (35, 99), (40, 42), (41, 43), (41, 105), (48, 112), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (56, 58), (56, 120), (57, 59), (57, 121), (65, 97), (67, 99), (73, 105), (74, 90), (74, 106), (75, 91), (75, 107), (80, 112), (81, 113), (82, 90), (82, 114), (83, 91), (83, 115), (88, 90), (88, 120), (89, 91), (89, 121), (96, 97), (96, 112), (98, 99), (98, 106), (98, 114), (104, 105), (104, 106), (104, 120)]
def r1sG : List Nat := [10, 11, 26, 26, 27, 27, 33, 34, 35, 35, 40, 41, 41, 48, 49, 50, 50, 51, 51, 56, 56, 57, 57, 65, 67, 73, 74, 74, 75, 75, 80, 81, 82, 82, 83, 83, 88, 88, 89, 89, 96, 96, 98, 98, 98, 104, 104, 104]
def r2sG : List Nat := [42, 43, 58, 90, 59, 91, 97, 42, 43, 99, 42, 43, 105, 112, 113, 58, 114, 59, 115, 58, 120, 59, 121, 97, 99, 105, 90, 106, 91, 107, 112, 113, 90, 114, 91, 115, 90, 120, 91, 121, 97, 112, 99, 106, 114, 105, 106, 120]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [62789625999402, 91583239170650, 82682874309217, 108109886022000, 91376291228250, 55088649036074]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 4 => 1
  | 5 => 8
  | 6 => 8
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x8ca1cc0a
  | 5, 0 => 0xffd2f59bfb5223f6f5d52a38eb4050b7c1566d027f572fd463e6a8633c240a4d
  | 6, 0 => 0xd717d1f4d297004fcd1a0691c2852d1089904c8f61c9809d569c0c2d20203355
  | 7, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f000f000f000f000f000f000f00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ce0a0e0a0e0a0e0a0e0a0e0a0e0a0e0af0f0f0f0f0f0f0f0000000000000000f0f0f0f000000000f0f0f0f00000000f0f00000f0f00000f0f00000f0f0000c000c000c000c000c000c000c000c00f0f0a0a0f0f0a0a0000000000000000
  | 0, 1 => 0x30303030303030303030303030303030000000000000000f0f0f0f0f0f0f0ff0f00000f0f000000000000000000000000f0f00000f0f00000f0f00000f0ff0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a30f030f030f030f030f030f030f030fa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a00000000f0f0f0f000000000f0f0f0f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0xe321953194d5319c453b2145329a45219845327605325145
  | 6, 0, 0 => 0xe32769637694d63769c463b276460321945327194627698463279f46
  | 7, 0, 0 => 0x3276946
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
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
  | 0, 0 => 0xe0f03e781c3f1c0f3d0783bf00ccbfe65b7fffffff800000ff00007fffc000ffc07fe03c00003c00003f00fff3800000
  | 0, 1 => 0xe3f0c2f87c400000007fffff00ffc0000000ff003f801fc300fff3fffb7effffc3ffffc000ccb3e65b7200ffff80003f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe8f53e7a9dbf5c5f3d2f8fbf6dddbfeedfffffffffd57268ffaaebffffd792ffd47fe03c48553c2a8dbfb7fff7d57268
  | 0, 1 => 0xa3a0c2d070400000002a8d9792ffd45560286d002b801fc3b7fff7fffb7eb7aac3d5724025ccb3e65b72005514000028
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 16 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 16 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 16 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 16 then wireAt i else 0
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
  | 4 => 1
  | 5 => 4
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x1c4dabd3
  | 5, 0 => 0xf392882ca667fd65293b41e607c1297e
  | 6, 0 => 0xdf0605d77dacd9be60d528e800801e3f
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x24040200
  | 5, 0 => 0x2404000040100001004000040100
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_122 roots_122 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 30 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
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

namespace S_125
def pairsG : List (Nat × Nat) := [(12, 28), (13, 29), (20, 28), (20, 84), (21, 29), (21, 85), (24, 28), (25, 29), (33, 97), (37, 101), (41, 105), (44, 60), (45, 61), (45, 109), (48, 112), (49, 113), (52, 60), (52, 116), (53, 61), (53, 117), (56, 60), (56, 120), (57, 61), (57, 121), (65, 97), (68, 84), (69, 85), (69, 101), (73, 105), (76, 92), (77, 93), (77, 109), (80, 84), (80, 112), (81, 85), (81, 113), (88, 92), (88, 120), (89, 93), (89, 121), (96, 97), (96, 112), (100, 101), (100, 116), (104, 105), (104, 120), (108, 109), (108, 124)]
def r1sG : List Nat := [12, 13, 20, 20, 21, 21, 24, 25, 33, 37, 41, 44, 45, 45, 48, 49, 52, 52, 53, 53, 56, 56, 57, 57, 65, 68, 69, 69, 73, 76, 77, 77, 80, 80, 81, 81, 88, 88, 89, 89, 96, 96, 100, 100, 104, 104, 108, 108]
def r2sG : List Nat := [28, 29, 28, 84, 29, 85, 28, 29, 97, 101, 105, 60, 61, 109, 112, 113, 60, 116, 61, 117, 60, 120, 61, 121, 97, 84, 85, 101, 105, 92, 93, 109, 84, 112, 85, 113, 92, 120, 93, 121, 97, 112, 101, 116, 105, 120, 109, 124]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [98085131787348, 119130806099056]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc00000000cccccccc000000033330000333300003333000033330000cc00cc00cc00cc00cc00cc00cc00cc0303030303030303030303030303030308888888888888888888888888888888b3333333333333330000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xff0000ffff0000ff00ffc0fcf0f0f0f03cc3cc00ee0f3a3f00ccddccb7b2ffffff000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffaa99ffff00aaff66ffd8fff0f0f0f53cd7cc55ee5f3aff55ccddccb7b2ffffffaae728
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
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
def pairsG : List (Nat × Nat) := [(10, 42), (12, 28), (14, 30), (14, 46), (20, 28), (20, 84), (22, 30), (22, 86), (24, 28), (26, 30), (26, 58), (26, 90), (34, 42), (38, 46), (40, 42), (44, 46), (44, 60), (48, 112), (50, 58), (50, 114), (52, 60), (52, 116), (54, 62), (54, 118), (56, 58), (56, 60), (56, 120), (68, 84), (70, 86), (74, 90), (74, 106), (76, 92), (78, 94), (78, 110), (80, 84), (80, 112), (82, 86), (82, 90), (82, 114), (88, 90), (88, 92), (88, 120), (96, 112), (98, 106), (98, 114), (100, 116), (102, 110), (102, 118), (104, 106), (104, 120), (108, 110), (108, 124)]
def r1sG : List Nat := [10, 12, 14, 14, 20, 20, 22, 22, 24, 26, 26, 26, 34, 38, 40, 44, 44, 48, 50, 50, 52, 52, 54, 54, 56, 56, 56, 68, 70, 74, 74, 76, 78, 78, 80, 80, 82, 82, 82, 88, 88, 88, 96, 98, 98, 100, 102, 102, 104, 104, 108, 108]
def r2sG : List Nat := [42, 28, 30, 46, 28, 84, 30, 86, 28, 30, 58, 90, 42, 46, 42, 46, 60, 112, 58, 114, 60, 116, 62, 118, 58, 60, 120, 84, 86, 90, 106, 92, 94, 110, 84, 112, 86, 90, 114, 90, 92, 120, 112, 106, 114, 116, 110, 118, 106, 120, 110, 124]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [119083745570858, 90392323824724, 85995551992348, 90272534109274, 90392828582996, 90599351524464, 97093845392474]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 9
  | 6 => 76
  | 7 => 35
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xc467f04eb83e664fa0ca2ecf5b732a054a18aba93b79283220cca89213eb902d1025b319
  | 6, 0 => 0xde441b76dc3bbb75d7f9581cd7dcbb9cd53f521ed3864eabd37497c9d2f2f7e6d10fe7d7ccbbaca8b9965a73b8114d91b566f74fb07a5041affe837badb1ba19abe7c392a7c69533a6b7ee4ca419e3219d1a1e1598960e25920d8f358eac80a88870eb7685e4053683f0f7ea8091dd527ebd19ab78a8109f72d8795172d33075721a0e6b6a12ba94672c3e166397739c5e2e1a3a5de9309559c88df7572f81a6556cd20e555765885204903b4900c2cb47d0e34d38ed4b97365b989031349e7b2f2285752cc3c1982c0bc92f2918c8ec28dd5a3c233de51b22fd046f20b6c2f517bcb80911d0d48810878fbf0b71c0cb091ec71907abe1c70794ed70045555b7
  | 6, 1 => 0xfdfd1678fd3a26bffb8257c8fb022fcef1baf8f2f0da0ac0ef1d8f74e6d7f8b1e42f692ee40e2048e1912f14e0379701
  | 7, 0 => 0xfb022fceef1d8f74dd5a9d66d37497c9ce5d6c26c9dcc0d1c4b9451abe7047f6a6db65159f0900429eb586be9ea5623e989b57019629d1cc8ed5037683f0f7ea77c76deb743552236b3ea21163fab46e635d6ed160b05f564900c2cb45cf79b544996c48407e18383b20f4e134e3af232faee1db2cdfff6122fd046f183a16db17d70c3014e06d24112cbf77
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a00000a0a00000a0a00000a0a0000044444444444444444444444444444446aaa80002aaa8000000000000000000055555555000000005555555500000000aaaa0000aaaa0000aa000000aa00000141414141414141414141414141414142200220022002200220022002200220055555555555555550000000000000000
  | 0, 1 => 0xaa000000aa000000aa000000aa0000000001555400015555555555555555555682828282828282828280000282800004444444444444444444444444444444400aa00aa00aa00aa00aa00aa00aa00ab55540001555400015554000155540002828282828282828280028002800280055005500550055005500550055005500
  | 0, 2 => 0xaa008800aa008800aa008800aa00880045544554455445544554455445544556aaa80002aaa80002828000028280000505055555050555550505555505055550000aaaa0000aaaa0000aaaa0000aaaa00000000000000015555555555555556aaaaa802aaaaa80000000000000000000000000555555550000000055555555
  | 0, 3 => 0x8888000088880000888800008888000155115511551155115511551155115512aaaaaaaaaaaaaaaaa802a802a802a80550055005500550000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0b11011101110111011101110111011102222222222220000222222222222000055555555555555555555000055550000
  | 0, 4 => 0xaaaaa0a0aaaaa0a0000000000000000111111111111111111001100110011002aaaaaaaaaaa8000000000000000000044444444444444444444444400000000aaaaaaaaaaaaaaaa0000aaaa0000aaab55555401555554015555540155555402222222222002200222222222200220055554444555544445555444455554444
  | 0, 5 => 0xaaaaaaaaaaaaaaaa888888888888888911111111111111100000000000000002a002a002a002a002a002a002a002a00445544554455445544554455445544558888880088888800888888008888880000000000000000015554000155540002a802a802a8000002a802a802a80000005050000050500000505000005050000
  | 0, 6 => 0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa155554141555541415555414155554142a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a55555555444444445555555544444444aaaaaaaaaaaaaaaaaaaaaaaa0000000155555555555555554141414141414142aaaa2222aaaa222000000000000000011001100110011001100110011001100
  | 0, 7 => 0x155555555555400015555555555540002aaaaaaaaa802a802aaaaaaaaa802a8055555555505050505555555550505050
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x4207045520731015443c20455384207314420d305510730b154428904051081c615440c20405
  | 6, 0, 0 => 0x48428230b628831b400610a202680638428808c610a2026406484202313610a2023056118202305610a5c2300610a2025806108095300610850c4c0610a08c2c5610a2070406484288086610a2023116
  | 6, 0, 1 => 0x1223c2300610a0812c0610a20284061083c230561080814c0628230b40061202027c0610a207180610a78204060042073055202313400648428808c610a74231c610a2016c06288086400610a2143006
  | 6, 0, 2 => 0x48a202310610a20ca00610a207305610831b4c0610a202327610a202323610a202045610a202980610a2066c0628808c405610a202040610a202325610a1cc2c0610a20290061081cc4c0610808c8d36
  | 6, 0, 3 => 0x10ab42300610a742040610a20c6c5610a0ac2c0610230b4c0610a202ac0610a20218061080c230061081cc00564842881cc610a0862c06484288081610aa8808c610aa42300610a31b2c061080864c06
  | 6, 0, 4 => 0x48428831b610808c4c562881cc400610a08c2c0610a202b00610a202331610808c4c06288081400610a202c00610a3c2040610a202185610a202bee6
  | 7, 0, 0 => 0x11828808c01c488a202300710a20230601c048428808c613628808c01c4288d42300710a20231301f410a2023007cc428808c01c428808c02e710a20230b01c010a202305610a78808c01c4288c82300700428808c018428808c0407
  | 7, 0, 1 => 0x428808601842880af300700428831b019210a202300710a20231f01c42883c2300710a74808c01c428808c0057e4428808c01c010a2073006e0428808c01c480a2023007004288081018028808c400610adc808c01c428808c01c7
  | 7, 0, 2 => 0x10a08c2c0600420231301ba10a2023007
  | 8, 0, 0 => 0x10a2023006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 34
  | 6 => 40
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
  | 0, 0 => 0xf000f0f278c8f33c132003fc00000000ffc0007fff000003fc07000f00ce00398f1a0fe0000360000e0dffffff8000000
  | 0, 1 => 0x38007000f00ffc03ffffffffce00398f000f00d87370cc3ecd0fc7c18fe30f0003fc07fe0ff0ce0039801800ef0383e701cf0f
  | 0, 2 => 0x38367000f0dffffc9ffff1f2003fc00f000f0ffc03f8f1f0ffffc03f801f00f0000007fffffff03ffe0000000003fff8000fff
  | 0, 3 => 0x7000cc0ec0fdbf3f7cdffcffffffff01cf0ff0383e000000031ffc670e5f010c00370c02ecd0d87000cc3ec0ffffffffe0ff0
  | 0, 4 => 0xce3ff980000000d87370000e0dffffc000000000d87370cc3000ffffff801f00ff03ffe7ffcfff0d80360cc3e0d0dbff77fe3ffd
  | 0, 5 => 0xffffff8cc3ecd0d87370000000c0003e0018e0f0fc7f78fe3efd0007360cc0ecd0000007fe0ff0f03800701cf00003fc070e0f00
  | 0, 6 => 0xfe383fff1efffce3ff9fffaffecf873f8fdbeffffc7377fffecdffffffffff000ffffff8f1a0fe0dbff70000000f03808701c102
  | 0, 7 => 0xffffc07fffff0fff83e7ffff0fffc039ffff0fe
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x8a1159af103f6a270c8e330132ab7fdbcaa08a0ffe4a47fff409ab7fdbfff0ff6ce1179af1a3fe548a36144fe4dffffffcaa08a0
  | 0, 1 => 0xa03a1a7550f56548024355f75fce1179af103f65d8f371ccfecd0b45c18aa00a0ab7fdbfff0ff6ce1179af1a3fef4ba3e755ff5f
  | 0, 2 => 0xf4ba3e755ff5fab75c9ebb01b2ab7fdbefb0bf6de917daf1f3ff548024000f009000000355f75fffffffcaa08a0001b5b8000bf6
  | 0, 3 => 0x90f131cc0ec4fdbf3f7ddffdfffffffffffffff4ba3e400080031ee8650e5c015c8b371c4fecd5d8f371ccfecdfffffffff0ff6
  | 0, 4 => 0xef7ffbcaa08a05d8f371ccfecdffffffcaa08a05d8f371ccfc89ffffffcaaf8a9fffffffffffff5d8e361ccfe4dfffffffffffff
  | 0, 5 => 0xffffffdeefeed5d8f370880880d49a3e355ff5f5fcff79eefeed5d8f371ccfecd0000003550756f4ba3e755ff5f216e8250e0c00
  | 0, 6 => 0xfebb7fff5ffffef7ffbfffaffedf9f7fbfdffffffefb77fffecdffffffffffca9ffffffefbabfeffffffcaa08a0a030086110112
  | 0, 7 => 0xffffffffffffffffebe7ffff5ffff5fdffff7ff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 59 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 59 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 59 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 59 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 6
  | 6 => 27
  | 7 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xcf747f2ec7ba0354be9cb9b9b85d2de266d554cc55576588
  | 6, 0 => 0xfba11f5be399ed5fcf097fc5cbfa0de6c9dcc0d1c0e5ddb8b71210b9b6213bcdae5a0ed7aa194645a44baa91990ca5d2989b57018d5c9d228b1f14d08329b9df7829dace77c76deb74da41bc66e4770a64bac1cc3238b51c1f376cbd14e06d2401e0ab32017a20cc0114de3f
  | 7, 0 => 0xffa47019ce630649caad8994afb03a38a95904f991edaff88a8e20287d9312505f4485972ebb9d3527880699
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x901009010090100901009010090100
  | 6, 0 => 0x1000010000100001000000000000001000000000090100000000000000001000010000040100000000000000000000000000100001
  | 7, 0 => 0x10000100001000010000000000000000000100000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 1 => checkCutEntry dom_94 roots_94 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 9 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 0 = true)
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 76 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 76 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 35 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 3 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 35 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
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
def pairsG : List (Nat × Nat) := [(10, 42), (11, 43), (12, 28), (13, 29), (14, 30), (14, 46), (15, 31), (15, 47), (20, 28), (20, 84), (21, 29), (21, 85), (22, 30), (22, 86), (23, 31), (23, 87), (24, 28), (25, 29), (26, 30), (26, 58), (26, 90), (27, 31), (27, 59), (27, 91), (33, 97), (34, 42), (35, 43), (35, 99), (37, 101), (38, 46), (39, 47), (39, 103), (40, 42), (41, 43), (41, 105), (44, 46), (44, 60), (45, 47), (45, 61), (45, 109), (48, 112), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (52, 60), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 58), (56, 60), (56, 120), (57, 59), (57, 61), (57, 121), (65, 97), (67, 99), (68, 84), (69, 85), (69, 101), (70, 86), (71, 87), (71, 103), (73, 105), (74, 90), (74, 106), (75, 91), (75, 107), (76, 92), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (80, 84), (80, 112), (81, 85), (81, 113), (82, 86), (82, 90), (82, 114), (83, 87), (83, 91), (83, 115), (88, 90), (88, 92), (88, 120), (89, 91), (89, 93), (89, 121), (96, 97), (96, 112), (98, 99), (98, 106), (98, 114), (100, 101), (100, 116), (102, 103), (102, 110), (102, 118), (104, 105), (104, 106), (104, 120), (108, 109), (108, 110), (108, 124)]
def r1sG : List Nat := [10, 11, 12, 13, 14, 14, 15, 15, 20, 20, 21, 21, 22, 22, 23, 23, 24, 25, 26, 26, 26, 27, 27, 27, 33, 34, 35, 35, 37, 38, 39, 39, 40, 41, 41, 44, 44, 45, 45, 45, 48, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 56, 57, 57, 57, 65, 67, 68, 69, 69, 70, 71, 71, 73, 74, 74, 75, 75, 76, 77, 77, 78, 78, 79, 79, 80, 80, 81, 81, 82, 82, 82, 83, 83, 83, 88, 88, 88, 89, 89, 89, 96, 96, 98, 98, 98, 100, 100, 102, 102, 102, 104, 104, 104, 108, 108, 108]
def r2sG : List Nat := [42, 43, 28, 29, 30, 46, 31, 47, 28, 84, 29, 85, 30, 86, 31, 87, 28, 29, 30, 58, 90, 31, 59, 91, 97, 42, 43, 99, 101, 46, 47, 103, 42, 43, 105, 46, 60, 47, 61, 109, 112, 113, 58, 114, 59, 115, 60, 116, 61, 117, 62, 118, 63, 119, 58, 60, 120, 59, 61, 121, 97, 99, 84, 85, 101, 86, 87, 103, 105, 90, 106, 91, 107, 92, 93, 109, 94, 110, 95, 111, 84, 112, 85, 113, 86, 90, 114, 87, 91, 115, 90, 92, 120, 91, 93, 121, 97, 112, 99, 106, 114, 101, 116, 103, 110, 118, 105, 106, 120, 109, 110, 124]
def mpG : Nat := 0xffffffffffffffffffffffffffff
def pool6G : List Nat := [91496147197012, 49818824765482, 107869502071082, 87098403134548, 61797387949852, 98196595022938, 112507999627888, 97973260331610, 91600486148698, 49817784560225, 119083762409770, 58469106723356, 91496650972244, 112508000083056, 98084627029588, 85995551992348, 112507999234672, 98094156502044, 91376357481562, 29786996626460, 90392340667732]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 9
  | 6 => 171
  | 7 => 834
  | 8 => 560
  | 9 => 39
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xfee0d8fefd880a08f5be1af6e5462e71ae32cfa0ade7e8e73e5419371e07dc5e1dd446e1
  | 6, 0 => 0x501591da4e856d204dcc672c4bf46f674bb5e2354a722e714945f1d647ed22e047b12b48473c678346f2d3d246eba7dc450bfd8d43dbdd86409ad413402333ce3f50df383f34e5bf3e0533503dde15e73bf33e943844fd3338140f33380dcb7f3701c37135c6311a33f6a3d832b28e1e318589f7304cfc812fab47492f1b13352ee96ce22ecbc4e12e957a75295ff4e028b482ba27a3e16a2382cb8b209f8b411f6697321d8560fa19f6e21c18ed15cc17f6bf5a17b4c2dd1464375713c775f00f1f2dc00dc4ad130be9dad90b3ffe5f0b34832c0aff458c0abeaf0408c80483074053eb06fa4a6e03eb20ac03875c5b02d73438021bf88701b1e65201473400
  | 6, 1 => 0xc343b7b8c22b1171c20b2509c18e893ebb884394b96108cfb8775904b539dcfab423e9acb1c02771aea896d2adf6c941acc5f042ac0d71feab210395a9c94972a7fe0acba48026daa440311ea33609c69f8b59939f48f2a29a50589a997bfcfb98bf7341971a0d2596888903935909129139ed198f9cb5398dd883318cdb9e19899e4532897eaa898865cc26834b9a9a81777e2a7d984ec97d35ad147cc5a4227acc7811789afcba7845aabd76bb3dac733e1b5672b5eaa17274e1ce6d987fa46d50e5576c90fb7469b4782f68fed83368ced8fa68395fb9659cfbd363f959da60f35e2e60207f935c7a3dcb5b7ed7c459602d5b58beaea8547897df5476762e
  | 6, 2 => 0xffa8507cffa5467bfabe1c90f8f93a7ff5d78a13f4155b45f1fa15b8f152a4f4ea76b31ee88b373fe704dad0e69783bde5d60b1ce4cd3238e28af75fe25761e2e1b43b4de09eb70edfb1be92df4548b4dcafa99fdc0cc899da6c9583d9e2579cd98766b1d6b16d70d485c8c6d1d368a1cedd1da1cdbe9439cbc55f27cbc1d730cab14746ca42a068ca024060c9439cb4c7e62fc6c60a40d2c50810aec50315ecc49bd631c405e489c3f35242
  | 7, 0 => 0x115dfbf911523d8b113ef7131129b4bb10f75cf310d0e74110a51db710856c4710820ec2106f59aa1038fd360f682ec40f00ef090e9ae28d0e977a600e6fa2b50e64937e0e586b1a0e3a65150e150fb00dcd9cad0da8d0900d37c6c30c902a490c703de10c18f2de0bfe21200bfa5d7b0b840eb90b4e86960b4507a70b37ca880aec1de60a35e04f0a2be9900a15f3e709e8b8d7098f4acd089a90f10891d3ec06eb86ba06e51c2a06cb4f90066f95b706477c680605157705936841054191a1052a474c051def14045ad592042d1db203ab2eb503688d6502d6b59702c3a51a02a5da07029cf2ff02884e5101d9bbc601c0a2e701626240014b17eb01092b88
  | 7, 1 => 0x2604191425ba81a2258993a2251ff9a024d1ae5b24c9a9bf24a7126b24115f1d23ec7f8923daaaca236a0c92233bb58922ee679722c9928a22bed4602277646121af3d442192358f2174f91121168648210f932220cf6a4720ae55402086e9f01f5c86281efd96b61efb0e661eeae19e1e89ccb61d992a8c1d63285b1cbc460c1c9097a41c8d0fad1bd7173a1bd03fd31b1bdf051b072cbb1aefe2661ae187861ad32a771a8af6b419f6988819edad7f19b9fb2b19011df9188ddd571823ad11179f56e016d5794f165ad6cc163d2d17162a77ff1626f00815ce4e6915c963171588fb1315670eae13cca60e1385109f12d65d86124bebdf124b489e12432199
  | 7, 2 => 0x347ab70e3449c64133a2557d339b81943352c396334720653329e3083315346132f05017328181fc327dfa05325632be31ac721c30fc9c9530c187483096061d307cf70f3065364c2f3605002f324b102edc79862ea2529b2de093fe2cd3970b2cc663a72cbc7aba2c9b14692c1954252bf013192bbf38c12bba257a2bb31bf82b8feb6f2b895bc02b775dd72b57f9062b03cfe62ae907422adb17f52aaf75172a71b0ff2a6230c02a5c92ff2a529f2e2a16d76a29ffda8d29e3487529c0dace297d8cc32919955229018c1128f4c9af28e7344628c747de28a985ec2879f2b527daf61927805611277ca5ed274327e32671e171266ebc602634f4c4263428a3
  | 7, 3 => 0x49dd75b7498c6bec496638ed494dc8ea491384b748471d16483e998a472b46ac466de16746401453463433174611317c45f90d0d4598f8e74523356843f6006e43eedd41434e2aa4431e5fe6428bfec1424f6c814234e402421ddd7141c1df4a417fc0944128b858404389863f710af23f66c3a93f2e5e1d3e7a741d3dbcd7213d6d90453d45f12b3d2edc593d0b30453cd70c963c766e513c763adf3c5f2e903c018eec3bb7bdcc3b801cbc3b6eb6af3b4f2ebc3b41eb9b3b3596cf3a04e4963969f3d6395d73d239566fbc39023eba390150a3386169bc380135dd373c43c536b1bf2b3633f712357a787a34dbcbf634c0a98034b1ebf234b07cb83489fd6b
  | 7, 4 => 0x5e84028c5e7a70745e21f32a5e085db15d65e84b5d2a089a5cf5910d5c6f06355c2afb815bffbba95bf9ce315be9bf4c5bca7e095bc1c96e5b0ba4045ac05dc05a1bbdbb5a04736659e6eac6593190ac58b6388d585f81d55829c5eb57d52eec57c407de57b392b156cf2e8f56b3e7e055eca32755999c0455645e6454ff352254eb3cb65497707f5462dc165428944e5410e65d53e2c529536a91e253489516533f520a530a146a515f6346510786b550458296503e1d665025c54b4f52bb704f475a144f2f8ef04e04f6154dec75334deb8f024daf738d4cafc42b4ca055284c76356f4c1cf3cc4be803844bd606374b6671c54b526d134aa167104a77870c
  | 7, 5 => 0x79a807f879802c0d78fa934d78bfb35978a704ad782e74fb781462617713c9a1767826f9758df98c74e09eff743ee0ce73c50db8736600f473631c9173199b9272f184877279e442727356a671f0a601716ac3be709b34bc708c04e0705a60a2703d20ac6fcc1afd6f0d31046e93a4626e6c0d696e6463096ddd75e16cfe579d6cf2899a6cec92016b7f01cc6b64cf8e6b644fa86b12ba756b04a4196a9942516a5d6d8d6a0a68cd69fe468069d17f0b68d99ab1689745af687ffb5a67ea79d266e9484066deb58465019c15637b8abd63522ea4630a18df6236c44d6219dbb5620cfb826201f7bd606b45c56036b9165fd6dc105fbf91bb5fa9889b5ec9502f
  | 7, 6 => 0x8973e9a488dc4f8288856b3a880cee8687ef607b87c5dd0987bd0df2875cc5a7875bae1686e9adc286d2dcde8698f62586916997867a5c8e866b0c848658576c85fcbcd3857af38a84a63bd9848f9194847892e4841b1ca483fe0d7283b3d10983a310fb837f849f82aa160b8279280b82649a208250c274821844638215a080819bc429816145a2815f16448159c9f08119be0180eede9a80b0623380945194804fcc11802b49f2801ede117ffa9d427ebd748f7eaf71887e938a6b7e8f65687e5bbcb07dd0fff87cfc958b7cd4847c7c5a822b7bfef9227beaa2cf7b7c66037b7562417b4e07a07b205a2c7ad042277ab94d377a94adbc7a43d35479f31e18
  | 7, 7 => 0x9b08f7629a90102d9a8db0ae9a5ec6779a552cae9a3e723999ed0e1c99c3a88c99a96ef698f6b6c898d7655998bf734198a7d2229841accc9831800497ec0a0896dfc8f2966ae86f965f42d89659883f961afb0d95d7360a95c25cfc95738f3a951ba7e494750ca2946084ed93ff3e4593e5cbe992a543ce9248a4349247986191eef7d391c014fc91a1805b91976bd291945fd9913fc5b2913362cd9113a2ba90fc68cc90b431a1901c17b59004c8ca8ffa59268f9cb5398f7116658f4736618f0fd9888eea1bbb8e441ff08e112fb38dc931fe8d5a4e2c8d38fc838cd964bb8cbe77118bd8affb8bd3b9018bbf66068a55d22689ce26c389b5f810898c180c
  | 7, 8 => 0xb0b93c27b0040d53afa095e0aee0abfdae996afaae322b3fadf88a58ad89a750ad0468fbacabc3d2ac9d4b7eac942925ac5bd2c7ac564c50aba17a17ab63763cab392a54ab1e6490aa85986baa32c403aa1d5a1ca9f31830a98b533fa94a50bea9301e27a92d2baba90c9d16a82e5aaba6b712faa668c145a638dc61a541e7aea500c3e0a4d55030a4711767a44f2b4aa3c54633a3638401a323c780a2c6791ca2af6169a284122ba0c97d86a0c6f477a0b123dca02cd5ed9f473ef19f0120089eddb0b79ed032089e5494c79e4b06549e1e2fe69dede79d9d8b78239d1299bd9ce383e09cbc98229ca0039b9c8253ef9c1df2869c0c158e9b680f909b0e5f31
  | 7, 9 => 0xc7d6f5bac7adb006c72e71cbc67ed741c56630fac5464492c537b917c4e64adfc42598aac4198dc8c3ec82f8c398714fc3246cf4c31dbbbfc2aac395c244f79fc1a7f180c17e92afc0b3447cc05b6139c047c27ebf7ad17dbf6b2baebf16cc31bf127549be4ea189be4758f3be3fb74cbdd1ba64bdc5b450bda3342ebcb499b3bbc3745abba7e2a8bb884394bb3418a8bace1b3bba97ccefb9a207dcb9375b9fb874fc83b85cbcd7b84bc6d0b8328c42b7c8b347b7b5fe2fb754e947b6f6144cb60de1c1b5a4d64fb55bb435b5582c3eb54488cab50cda0bb49bca52b48a66c7b3b074f7b3acf199b363f10bb2b0923cb2789a5bb22f5b1eb2115aa0b1c24a7f
  | 7, 10 => 0xdca588b8dc198727dbef145fdbb49797dbb380bfdb9f05f1db57c61adae8fa02daa84752da551fa4da1725a7da094ce3d9ec8cf9d969bdaed944bbf7d83d9c09d7c0e84fd79fc674d750733bd6b70195d633f60ad600bbaed43ee6d4d40d082cd4035e0ad39c51fed34d1e49d240b5b8d2218c4dd1a91410d16d7dc2d15ac8aad144a0a0d140a754d13329efd130158dd12d17d1d0f9b3c2d045cd86d02833bad024ef3bd004bb7dcfed7128cfcce651cf27579bcf007eb0cefcf6b9ce860bb7ce143b7dcde4a846cd7b9949cd274301cc9ce5a2cc669e25cbdc9702cb214f4fcb159846cacd0a4aca3efc4ec94813a0c945605bc84a9a33c83e3575c7fd67a1
  | 7, 11 => 0xed784389ed0e748aecb0f16cec18f9fbec0b206bebea2dceebdb1f48ebc656c8ea4dbb54e9f0726be9d2a346e9ae0b7ae8d0a798e85c5468e7f9ecdfe7e545a2e7cad107e7962871e753c180e7241447e619fd63e5f06855e5d3c32de5abbc3ae592816be5661d35e4d7559fe4b57172e485ba91e47c4251e46b6022e3e115d3e3d9d697e3aa4360e31ab5a9e2ecde1be2a5312be25b2778e2279065e2087bfbe2052596e1db0a1ce1a2321ce17f25fde13de105e0eda1dbe0a04c60e02fe6a6e02ea024e0277a65e01c9ac7e0103df9df6f9a27df565032dea7fa4ede6cf44bde50faa1de495e59dda7b50cdd5f9754dd455094dccb7daedcc2863adcc11cff
  | 7, 12 => 0xff7515cefec191f0fe890284fdd85e3dfdac0e7dfd9c6aa0fd942647fd82303efd44abd8fd0d391ffd0886c5fc792c06fc5978d2fafe024efaa06856fa72eb9af9dc8960f9573119f8d54773f8c94348f8aa079bf874c9fbf7f60feef7bb82e7f7481018f67d4f56f6728ad6f665e77af59feb74f5353541f4f61812f4d3bca8f4cad83af4a67251f4a23e7bf4959a9af494a606f48dc47df4328f65f42e624af4216b0bf417d57ff3667e36f2f00546f26323a3f2437fedf234ecb7f1d41850f19ff405f0e7b5d2f09c7637f07dab7ef05a6807f008d9a9efd50b66ef3ef130ef2bee39ef189e53ee9f484bee587d50edb1d2a7edaa811fed9e5d65ed8889f2
  | 7, 13 => 0xff9ef5d2ff797c13
  | 8, 0 => 0x28c93b4a27b71d742603f20d25050bbd247c3e7f24582c8423d4433c23c8f7f1239cfdf3237cdf75211ed87820d53b2f20d44a15209f67772073dbac1fdf7d941f233dd11d6cc1251d29cf891cf51ab41ac0a6871a69146e1a468bb519cec221198c7073194af0fa191da05119056fde17e236e6179e9253168f19c116410bfc15c9f8f41526407d14e4c63813e03d4013d5d67113741cbf13525e141344524f12afea6012034bf411a74fbc1134d98b10fb98ac10cf47f7100673930f4b63b70dadfa5a0c5d09e50c3965cf0bfe0a830b0609310a944c7d0a7c280e0a1fa6d609c00ece072f7f9a066f95b704782a16039fa6b502c61e3b02211b0c011ae94c
  | 8, 1 => 0x416b83fa41579f7d4129e34b40cb005240bb7374404bf1994005044c3fb6052e3f3c68383f236fb03ea9d6383e8e344a3e70b6583cd658e83b6409d33ab9038339a40a083969f3d6394fb8b4392c4c5d39278ce538b5980338334b8d379bce513758d8c1367039433665029135d682b234ee810e342ef2dd3415ef493380ffa732d3b47832c16d40326090e23242a89b322fe9df31e4095e316461b03157935130f8a76830ef0df930dfb2f8306723462ecb0af82e8161812e1d54c32de250752dc2dfc42d85324f2c6d94d32c54b4db2c07c3d52b6edaf12b61d0852b1fd4852b18875c2a23fcd82a134ad929cf964b299e18fb28e43b1e28d3e30728d33cda
  | 8, 2 => 0x5d7a95f95d2251fb5d220a4f5d17cb925cf92bd15ccd19515c84385a5c6d87de5c09abb45be9bf4c5b9c324c5b104e755b0a368f5ab1743c5a9e160e5a659f515a3189ca58d9d41758afec955843cc1456cab36256bc14ea555817c9551c322b54faa4b65497707f536d36bc52f4ce4052d9dbb352c74340529774c25288adbf5287781551e8ca4851b693ab5024b8534fd860234f18773d4ef8d9b44d54562f4d1f0d0a4bb054c54b7de22048ecdfec48c49ed048812873485d335648262bfc479eb2bf4747e7a847311ff74729fcca46a7880d467d24f3462e36a1454ab35b451c491b44a1f91243a7e3b5431145a44291700b4210a9cf41dca50e41bedf38
  | 8, 3 => 0x75f5044775ae762f757993917546e97a749a9120744b2fc673effae773e2a59b73d65445739aba4d737eae2a737e3fee736600f472f0848b712eded371246430709f29e0709007b36e9f6f316e6463096ddf9bf86ddf391b6d7021b16ce1db266ccba2d86c9dac1a6c9c95426c7230226bc50eb06ba28d866b6945db6aad1ab569a020e96990f25068cac9576810f87c67fe436466a00faf6633c4bb661c891c65a9e55465a3f96a6589e6d0657e3cb1641f140362e4a8246256236e623d59bb61c4ca0961aab76f6182ff096170563461437d3a60de9ed75fe8db155ee1b02f5ed814615e7a70745e76f40d5e46c38d5e10b92b5dfdfb1f5df314645dd1ec85
  | 8, 4 => 0x913ca0a89016997d8f50254b8e53f6198d0962348cf9d90f8cf5db518c39ef2c8bf9ac1f8bd8affb8b313f378ad60a1f8a80765f8a59084f8a31c075887fc3178836d17687d44ae6873abcfc873a7812869920c38679d8ee863e8dca85d3cf8785618e7784a4eb0984554d618429fe238379858d8335bccb82912c5381825f1680f8674380761e007fdacc907eb1fcf27e439ce07e29b6107dc3de7e7dbe67387d8efbe07caee35a7cacc4a47c5b23ec7c35fc257be224367b71e4607b6994847b560a617b4f81ea7b34b1e67a915ed17a7d51517a4dbe1a7a4a86af79e4cdcf799058d5789c2ad67845acd6781bbe887761408c775fe21d76f5200b7656ba3b
  | 8, 5 => 0xaed3962eae9e95c5ae42d19aadeac070adb40031ac857047abd6dc81aba938e9aba72f48ab8343f3ab5143c1aaab0016aa913bfaaa0ea173a9167427a8a06769a87d0737a86d7689a7b45779a69ea38aa6132c8fa5979a20a570bcdca54897d8a53e5d47a4dddfcfa3bc95ada2dc573ea2856c09a23a47c4a22ad984a1f93924a1227608a0cdf1f5a0580e3aa01ea3699fdffdca9e7fde839d99e6009d5b548d9d4346a79c702a6a9b2729919a6fb1559a412a469a1ae87b99f3538199e605dd99563c299953801d9856c76d973ed5bb971b78fa96bfd52d95f6170295b644f094ba15be943c37c093ef512a936e5d7d92e0a5cc92b76c1d924c0e4492251e76
  | 8, 6 => 0xd134612bd0c5d5bfcfe6e6c3cf7e006acb9ed109cb64243acb53f772caa8a944ca5fb61aca247a61ca024060c9723d2ac93813c2c8f9ad78c8df9adec8ddcc02c871ab81c8056c20c749d4ecc5abd77cc57e8c6bc4fea445c4c3a943c397ce49c33e8f23c30c1d85c2938dd3c2797b39c25b793ec24a4dcbc2054b3fc1c7c6d9c1905420c1666d39c0b1d38bc01f313fbf45b7d7bf344d4bbe9151c1bdadf2e6bceb6dddbcd86f7ebc61b383bc2f8825bbec2fc5bb73ec4ebb004d94baf6b536bac7e909ba7e2584b91526ddb8a6039ab7f3667ab6e81122b5c96880b36f1e86b359fd8cb3491b5db3294770b2eae545b1b9b89cb1aaa775b1935d20af262ccd
  | 8, 7 => 0xe7a23e5ee7919837e7489cb8e6666fb2e60659a2e5e6e061e5d309aae5b3348ae548998ee5439b84e4ee52bee4c3df4fe3e7eb29e3db6be9e3c899bae39c45fae2699555e25122e0e1b418c1e17f6a1ee152439de144e1cae11b01c6e02ff8c6dffc3c88dff6d8e6df80c0bcdf7e4a35df632782df333469df3041e7deea97d0ded08536dd2676c2dcae7700dbfc84aadb9cc1d4db6181a4db22e5a3db194a79db1011a3da3bba91d980a4dad92f797bd909a4cbd8bf007fd8233b4ed76b586dd7575791d744e4e4d64c5e49d5d1d8d7d5a17579d56e1b5dd4950c5cd46d5c29d3e96be5d303e22ad2e7ae7fd2239776d1f2a976d1bae1c4d18f0176d170931f
  | 8, 8 => 0xff42f187fea82cddfe1aa226fe120a71fdae81a5fd23babefcfd74c7fc566e63fc53be82fc278b8cfbd7cab9fbb7c077faea3f8cfa551912fa3b72c5fa15893bf9305a69f7705476f6ba45b7f65a6128f5d284e5f50052a3f4eb2b32f4e5aef1f42ebc7ef3af6996f3a764faf2d80fa1f29d48ebf1551f9cf0ca0198f09436ceefa70086ef463ff4ee43f5cfedc89cd9edaebc5ded529dd5ed4cb68ceb9a0147eb9773f1eb6e52dfeb629153e9b0e5b2e98d012ee8b74285e7ab06f8e7ab016f
  | 9, 0 => 0xf98822def7e6f7f4f4ea3e47f1b3c92fdec9a6b6ddcd7784d54d50f2cd3d5fe9cd087d4bc56e85b2c2f82f95b777c4cfb398956eaa83b7faaa179779904481bd85e9baae823aeeab7be7163e4d8b8bdc4328eb013f2081f13d421e4436c21e23343d60ba31caa44b30be63352efa42272a92cbe41acd78dd19d937851467593812859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00ff000000ff00ff00ff000000ccccccccccccccccccccccccccccccccffffffffffffffff0000000000000000ffffffff00000000ffffffff00000000ff00ff00ff00ff00ff00ff00ff00ff00f0f00000f0f00000f0f00000f0f00000cccccccccccc0000cccccccccccc0000ffffaaaaffffaaaa0000000000000000
  | 0, 1 => 0xffff0000ffff0000ff000000ff000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ff000000ff000000ff000000ff000000ffffaaaaffff00000000000000000000ffff0000ffff0000ffff0000ffff0000f0f0f0a0f0f0f0a0f000f000f000f000cc00cc00cc00cc00cc00cc00cc00cc00ffffaaaa00000000ffffaaaa00000000
  | 0, 2 => 0xcc33cc33cc33cc33cc33cc33cc33cc33ffffeeee00000000ffffeeee000000000000000000000000ffffffffffffffffffff000000000000ffff000000000000ffffffffffff00000000000000000000f0f00000f0f00000f0000000f0000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf0f0f0f0f0f0f0f0f000f000f000f000
  | 0, 3 => 0x555500005555ffffffffffffffff33333333333333333333333333333333f0f0f000f0f0f000f0f0f000f0f0f000fffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f05555f0f05555f0f05555f0f05555eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaffffffaa00000000ff00ff0000000000cccccc88cccccc88cccccc88cccccc88
  | 0, 4 => 0xff00aa00ff00aa00ff00aa00ff00aa00ff00ff0000ff00ffff00ff0000ff00ffffffffff00000000cccccccc00000000cccccccccccccccccccccccc000000000000ffff0000ffff00ffffff00ffffff00ff00ff00ff00ff00ff00ff00ff00fffff00000fff00000fff00000fff00000ffffaaaaf0f0a0a0f0f0a0a0f0f0a0a0
  | 0, 5 => 0xffffffaa00000000ffffffaa00000000f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0cccccccccccc8888cccccccc000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0000ffff0000ffff0000ffff0000fffff0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0ffffffffffff0000ffffffffffff0000f0f0f0f0f0f0f0f0f0000000f0000000
  | 0, 6 => 0xff00ff00ff00aa00ff00ff00ff00aa00fffffafaf0f0f0f0f0f0f0f0f0f0f0f0f0f0fffff0f0fffff0f0fffff0f0ffffcccccc88cccccc88cc00cc00cc00cc00ffffaaaaffffaaaaffffaaaaffffaaaaffffeeaaffffeeaa0000000000000000ffffeeeeccccccccccccccccccccccccffffccccffff0000ffffccccffff0000
  | 0, 7 => 0xffffffff00000000ffffffffffffffffccccccccffffffffccccccccfcfcccccf0f00000fcfcccccf0f00000fffffffff0f00000f0f00000f0f00000ffff0000ffff0000000000000000000033ff33ff33ff33ff33ff33ff33ff33ffffff0000ffff00000000ffff0000fffff0f0f0f0f0f00000f0f0f0f0f0f00000
  | 0, 8 => 0xffffaaaaffffaaaaffaaaaaaffaaaaaaccffccffccffccffccffccffccffccffcccc0000cccc0000cccc0000cccc000000ff00ff00ff00ffff00ff00ff00ff00ffffffaaffffffaaff00ff00ff00ff00ff00aa00ff00aa000000000000000000cccccccccccccccccc00cc00cc00cc00ffffffaaff00ff00ff00ff00ff00ff00
  | 0, 9 => 0xfc00cc00fc00cc00fc00cc00fc00cc00ffff0000ffff0000f0f00000f0f00000fffffffff0f0f0f00000000000000000f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0ffffffffffffffffff000000ff0000000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0acccccccccc00cc00cccccccccc00cc00ffffffffffff0000ffff0000ffff0000
  | 0, 10 => 0xffffaaaa000000000000000000000000ffffeeee00000000cccccccc00000000cccc3333cccc3333cccc3333cccc3333f0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0f0f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5ffffffff00000000ff00ff0000000000ffffffffffffffffff00ff00ff00ff00cccccccccccc8888cccccccccccc8888
  | 0, 11 => 0xf0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a00f0f00000f0f00000f0f00000f0f0000ffffccccffffccccffffccccffffccccffff00000000ffffffff00000000ffffccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ffffaaaaff00aa00ffffaaaaff00aa00ff00ff0000000000ff00ff0000000000ffffffffffffaaaaffffffff00000000
  | 0, 12 => 0xffffeeaa00000000ffffeeaa00000000ffffeeaaffffeeaacc00cc00cc00cc00fcfc0000fcfc0000fcfc0000fcfc0000fffffffff0f00000fcfcccccf0f00000ffffeeeeffffeeeecccccccccccccccccccc8888cccc88880000000000000000f0f0f000f0f0f000f000f000f000f000fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0
  | 0, 13 => 0xcccccccc33333333cccccccc33333333fc00fc00fc00fc00fc00fc00fc00fc00cccccc00cccccc00cccccc00cccccc00ff00ff00ff00ff000000000000000000ff00ff00ff00ff0000ff00ff00ff00ffffffaaaacccc8888ffffaaaacccc8888cccccccc00000000cccccccc00000000cccccccccccccccc3333333333333333
  | 0, 14 => 0xcccc8888cccc8888cccc8888cccc8888ffccffccffccffccffccffccffccffccff00cc00ff00cc00ff00cc00ff00cc00ffffff00ffffff00ffffff00ffffff00f0f0aaaaf0f0aaaaf0f0aaaaf0f0aaaaf0f0f0f0f0f0f0f0f0f00000f0f0000000ffff0000ffff0000ffff0000ffff00ffffaaaaffffaaaaff00aa00ff00aa00
  | 0, 15 => 0xffff0000ffffffff0000ffff0000f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e033003300330033003300330033003300ffffffffff00ff00ffffffffff00ff00f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0ff0000ffff0000ffff0000ffff0000ffff00ee00ff00ee00ff00ee00ff00ee00ffffffff0000000000000000ffffffff
  | 1, 0 => 0xffffeeaaffffeeaaffffeeaaffffeeaa000000000000ffffffffffffffffffffffffcc00ffffcc00ffffcc00ffffcc00ffffeeeeffffeeeeffffeeeeffffeeeeffaaaaaaffaaaaaaffaaaaaaffaaaaaaffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000ffff0000ffff0000ffcc0000ffcc0000
  | 1, 1 => 0xffffffff000000000000000000000000ffffffaaffffffaaffffffaaffffffaa0000000000000000ffffaaaaffffaaaa11115555111155551111555511115555ccccccccccccccccccccccccffffffffaaaaaaaaffaaffaaaaaaaaaaffaaffaa33333333333300003333333333330000aaaaaaaaafafafafaaaaaaaaafafafaf
  | 1, 2 => 0xffffffffffffffff000000000000fffffffffffffffffffff0f0f0f0f0f0f0f0ffffffffffffffffffffffff00000000aaaaaaaaffffffffaaaaaaaaffffffffffffaaaaaaaaaaaaffffaaaaaaaaaaaaf0f0fff0f0f0fff0f0f0fff0f0f0fff00000ffff0000ffffffffffffffffffffcc00cc00cc00cc00ff00ff00ff00ff00
  | 1, 3 => 0xffffff00ffffff00ffffff00ffffffccccffffccccffffccccffffccccffff0000cccc0000cccc0000cccc0000ccccffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffeeeeffffeeee0000000000000000eeaaeeaa00000000eeaaeeaa00000000eeaaeeaaeeaaeeaa0000000000000000f0f0fffff0f0fffff0f0f0f0f0f0f0f0
  | 1, 4 => 0xffffffff00000000cccccccceeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaffffffffcc00cc000000000000000000ff00ff00ff00ff00ff00cc00ff00cc00ffffaaaaffffaaaafafaaaaafafaaaaabbbbaaaabbbbaaaabbbbaaaabbbbaaaaffcc0000ffcc0000ffcc0000ffcc0000fffffffffffff0f00000000000000000
  | 1, 5 => 0xffff0000ffff0000fff00000fff00000f0f000f0f0f000f0f0f000f0f0f000f00000ffff0000ffff0000000000000000030303030f0f0f0f030303030f0f0f0f00005555000055550000555500005555ff33ff33ff33ff33ff00ff00ff00ff00ffeeaaaaffeeaaaaffeeaaaaffeeaaaaaaaaaaaaaaaaaaaaffffffffffffffff
  | 1, 6 => 0xffffffffffffaaaa0000000000000000fcfc0000f0f00000fcfc0000f0f00000aaffaaaaaaffaaaaaaffaaaaaaffaaaa000000000000000000ff00ff00ff00ffffffffffffffffffffff0000ffff000000ff00ff00ffffff00ff00ff00ffffffaaaaaaaa00000000ffffffff000000000f0f0f0f0f0f0f0f0f0f00000f0f0000
  | 1, 7 => 0xffff0000f0f00000ffff0000f0f00000ff00ff00ff00ffffff00ff00ff00ffff0f0f0f0f0f0f00000f0f0f0f0f0f00000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0cffffaaaaeeeeaaaaffffaaaaeeeeaaaa00005555000055555555555555555555fefeaaaafefeaaaafefeaaaafefeaaaa11551155115511551155115511551155
  | 1, 8 => 0xccccccccccffccffccccccccccffccffffff0000fff00000ffff0000fff00000ffff0000ffff0000cccc0000cccc0000aaaaaaaaaaaaaaaaaaffaaffaaffaaffafafaaaaafafaaaaafafaaaaafafaaaaffffffffffffffff0000555500005555000000000f0f0f0f0f0f0f0f0f0f0f0fffffaaaaffffaaaaffffffffffffffff
  | 1, 9 => 0xffffffffffffffffcccccccccccccccccccccccccccccccc0000000000000000aaaaaaaaaaaaaaaaffaaffaaffaaffaaffff0000ffff0000fcfc0000fcfc0000fffffffff0f0f0f0fffffffff0f0f0f0ccffccffccffccffccccccccccccccccffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000
  | 1, 10 => 0xfc00fc00fc00fc00fc00fc00fc00fcaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeeeff00ff00fc00fc00ff00ff00fc00fc000000000000000000ff00ff00ff00ff0000555555005555550055555500555555ffff0000ffff0000ffff0000f0f00000ff00ff00ff00f000ff00ff00ff00f00000003333000033330000333300003333
  | 1, 11 => 0xffffaaaaffffaaaaeeeeaaaaeeeeaaaa00000000000000003333333333333333ff00ffffff00ffffff00ffffff00ffffaaaaaaaaaaaaaaaaffffaaaaffffaaaaaaaaaaaabbbbbbbbaaaaaaaabbbbbbbbffffffffffff0000ffffffff00000000ffffffffffffffff00ff00ff00ff00ff33333300333333003333330033333300
  | 1, 12 => 0xffff0000ffff0000ffff0000ff000000ccccccccccccccccccffccffccffccff0000ff000000ff000000ff000000ff00ffff0000ffff0000ffffffffffffffffcc00cc00cc000000cc00cc00cc000000cc00cccccc00cccccc00cccccc00ccccffffaaaaf0f0a0a0ffffaaaaf0f0a0a0ffccccccffccccccffccccccffcccccc
  | 1, 13 => 0xffffffffff000000ffffffffff0000000f0f0f000f0f0f000f0f0f000f0f0f000f0f0f0f0f0f0f0f0f000f000f000f000000ffff0000ffff0000ff000000ff00aaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccffaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeee000000000000000000000000ffffffff
  | 1, 14 => 0xffffaaaafafaaaaaffffaaaafafaaaaaffffff00ffff0000ffffff00ffff0000ffffaaaaffffaaaaffffaaaaaaaaaaaafcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffff0000ff000000ffff0000ff00000033333333333333333300330033003300ff00ff00ff00ff00fc00fc00fc00fc00fff0fff0fff0fff0fff0fff0fff0fff0
  | 1, 15 => 0xffff0000ffff0000ffff00ffffff00fff0f0f0f0f0f0f0f0f0fff0fff0fff0ffffaaaaaaffaaaaaaaaaaaaaaaaaaaaaaf0f0f0fff0f0f0fff0f0f0fff0f0f0ff00ff00ff00ff00ffffffffffffffffffeeeeaaaaeeeeaaaa000000000000000000cc00cc00cc00cc00cc00cc00cc00cc0000000000000000ffff0000ffff0000
  | 2, 0 => 0xffffff00ffffff00ff00ff00ff00ff00ff00fc00ff00fc00ff00fc00ff00fc00aaaaaaaaaaaaaaaaffffffffaaaaaaaafffffafafffffafa0000000000000000ff00f000ff00f000ff00f000ff00f000ccffccccccffccccccffccccccffccccfffaaaaafffaaaaafffaaaaafffaaaaaffff0000ffff0000ffff0f0fffff0f0f
  | 2, 1 => 0xfffffffffff0fff00000000000000000ffffffffcccccccc0000000000000000f0f00000f0f00000f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffff0f0f0f0f0f0ffffffff0000cccc0000ffff0000cccc000000005555000055550000000000000000ffff0000fcfc0000ffff0000fcfc0000ffffffffffffffffffffaaaaffffaaaa
  | 2, 2 => 0xffff0000ffff0000f0f00000f0f0f0f0fffff0f0f0f0f0f0fffff0f0f0f0ccffccffccccccccccffccffccccccccffffaaaaffaaaaaaffffaaaaffaaaaaaaaaaaaaaffffaaaaaaaaaaaaffffaaaa0033003300330033003300330033003300000000ffffffff00000000ff00ff0033333333330033003333333333003300
  | 2, 3 => 0xffffffff00000000ffffffff00ff00ffffffffff00000000cc00cc0000000000ffffffaaffffffaa000000000000000000ff00ff00ff00ff0000000000000000ffffaaaaffffaaaaffffaaaa00000000fffff0f0fffff0f0fffff0f0fffff0f0ffff0000ffff0000ffff000000000000000000ff000000ff000000ff000000ff
  | 2, 4 => 0xaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbffaaeeaaffaaeeaaffaaeeaaffaaeeaacc00cc00cc00cc00ccccccccccccccccaaaaaaaaffffffff0000000000000000ffff0000f0f00000f0f00000f0f00000ffffaaaaffffaaaaf0f0a0a0f0f0a0a0ff00ff00ff00ff00ffffffffffffffffffffffffff00ff00ff00ff00ff00ff00
  | 2, 5 => 0xf0fff0fff0f0f0f0f0fff0fff0f0f0f0fffffffffcfcfcfc0000000000000000ffffffffffffffffffccffccffccffccaaaaaaaaaaaaffffaaaaaaaaaaaaffffffffffffffffaaaaffffffffffffaaaaaaaaaaaaffffffffaaaaaaaaaaaaaaaaff00ff33ff00ff33ff00ff33ff00ff33ffffaaaaffffaaaacccc8888cccc8888
  | 2, 6 => 0xaaaaaaaaaaaaaaaaaaaaaaaafffffffff0f0f0f0f0f0f0f0f0f0fffff0f0ffffff00ff00f000f000ff00ff00f000f00033333333333333333333333300000000ff00ff00ff00ff00ff00ff00ff00000000ff00ff00ff000000ff00ff00ff0000ffffffffffffff000000000000000000ccccccccccccffffccccccccccccffff
  | 2, 7 => 0xaaaaaaaaaaaaaaaaafafafafafafafaf0000000000ff00ff0000000000ff00ffff00ff00ff00ff00ff000000ff00000000ff00cc00ff00cc00ff00cc00ff00cc00000000333333330000000033333333ff00ff00ff00cc00ff00ff00ff00cc00ccccccccccccccccffffffffffffffff0000000000000000cccccccccccccccc
  | 2, 8 => 0xff33ff00ff33ff00ff33ff00ff33ff33303330333033303330333033303330ffffffff00000000ffffffff33333333ffffffffffffcccc0000000000000000ff00ff00ff00ff00f000f000f000f0000000ffff0000ffff0f0fffff0f0ffffffffffafafffffafaf0f0f0f0f0f0f0f000000000000000000000ffff0000ffff
  | 2, 9 => 0xf0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfccccfcccfcccfcccfcccfcccfcccfcccf03ff03ff03ff03ff03ff03ff03ff03fffffffafafffffafafffffafafffffafaffaaaaaaffaaaaaa0000000000000000ff00ff00ff00ff00ff00ff00f000f000ffffffff00ff00ffffffffff00ff00ff00ff00ff0000000000ff00ff00000000
  | 2, 10 => 0xffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000000000000000ffff000000000000ffffff00cc00ff000000ff00cc00ff000000aaaaaaaaaaffaaffaaaaaaaaaaffaafff0f0c000f0f0c000f0f0c000f0f0c000ff03ff03ff03ff03ff03ff03ff03ff030000000000000000ffffffffffff0000
  | 2, 11 => 0xffccffccffccffcc0000000000000000000000000f0f0f0f000000000f0f0f0fffffffccffffffccffffffccffffffccfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ffffffffffffffffcccccccc00000000fffcfffcfffcfffcfffcfffcfffcfffcf0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3ffffffffffffffff0000ffff0000ffff
  | 2, 12 => 0xff000000ff0000000000000000000000ffffccccccccccccffffccccccccccccffffccccffffccccccccccccccccccccf0f0f0f0f0f0f0f0ffffffffffffffffffffffffcccccccccccccccccccccccc000f000f000f000f000f000f000f000fffccffccff00ff00ffccffccff00ff00f0fff0fff0fff0fff0fff0fff0fff0ff
  | 2, 13 => 0xffff000000000000ffff0000fff0fff0f0f0f0f0fff0fff0f0f0f0f000000f0f00000f0f00000f0f00000f0f00000000000000000f0f0f0f0f0f0f0ffcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0ff00ff00ff00ff00ff00ff0000000000ffffffffccccccccffffffff00000000
  | 2, 14 => 0xffffccccffffccccffff0000ffff0000fff0f0f0fff0f0f0fff0f0f0fff0f0f0ffffffffffffffffffff000000000000ffffffffffccffccffffffffffccffccfffffffffff0fff0fffffffffff0fff033330000333300003333000033330000ffffffffcc00cc00ffffffffcc00cc00ffffccccffffcccc0000000000000000
  | 2, 15 => 0xff00ff00ff00ff00cc00cc00cc00cc00ffffffffffffccccffffffffffffcccc03030303030303030303030303030303ffffffffffffffffcc00cc00cc00cc00ffffffffff00ff000000000000000000ffffffffffffffffff00ff0000000000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00
  | 3, 0 => 0xfffffffffffffffffcfcfcfcfcfcfcfcffffff00ffffff00000000000000000033333333333333330000000000000000ffffffffffffffffcccc0000cccc000033333333000000003333333300000000ffffffffff00ff00ffffffff00000000fffffcfcfffffcfcfffffcfcfffffcfc00000000ffffffff0000000000000000
  | 3, 1 => 0xffccff00ffccff00ffccff00ffccff00fff0fff0fff0fff00000000000000000ff00ff00cc00cc00ff00ff00cc00cc00ffffffffffffff00ffffffffffffff00ffccffccffccffccccccccccccccccccffffff00ffffff00ffff0000ffff0000ffffffffffffffffffffccccffffccccffccffccffccffccff00ff00ff00ff00
  | 3, 2 => 0xfcfcfcfcfcfcfcfc0000000000000000fffffffffffffffffff0fff0fff0fff0ffffffffffffffffffffffffffff000000000000ff00ff0000000000ff00ff00fffffffffffffffffffff0f0fffff0f0ffffff00ff00ff00ffffff00ff00ff00fff0fff0fff0fff0f0f0f0f0f0f0f0f0fffffff0fffffff0fffffff0fffffff0
  | 3, 3 => 0xfffffffffffff0f0fffffffffffff0f0fffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0fffff0f00000000000000000ffccffccccccccccffccffccccccccccffffffffcccc0000ffffffffcccc0000fffffffffcfcfcfcfffffffffcfcfcfc00000000cccccccc00000000cccccccc
  | 3, 4 => 0xffffffffffffffffffffffffccccccccffffffffffffffffffffff00ffffff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x405840120050201c04060028101e0e048014080d0102400a04018080c0c50202c140900282006020081541007010180aa040180802005
  | 6, 0, 0 => 0x7c080b0701844c0002084060e03001800040580c400602b0003e040580c1c1e60001016030e81800c000202c061c03001800040580c360602b000080b08068120560002c06190701800c000202c060e0c00180004058382e1102b0002c0b018380c006000201603070040ac000a81016100484580014038380c1109b000080f0902422056
  | 6, 0, 1 => 0x1016030701864c000202c060e18801800041800c1c06003000080b0182458006000bc16030701800c000202c5c0908815800040580c1c2d0030000803030b0560060007c080b018a80cc001481006020300180004058a0121102b000080b13838120060002c4c0e030440ac000580c1c0612801800040580c1c24003000080e0484446056
  | 6, 0, 2 => 0x2c0606160fc00c001f02c063d08815800290400c040602b00008031e018223b60001016020308800c000202c060e1d001800040580c041e003000080f048445805600010060e0304472c000202c06380300180004058dc1c06003000080b018d80c0060001016031a81800c000202c060e1a0018000419834040902b00008030702456006
  | 6, 0, 3 => 0x101610088e80ac000211c1e0e048158000b01838123f003000080b018388c0060001006020311400c000202c880e03045800041982c200902b0000833038080c0560001016430701884c000202c060e208018000407838223a02b000081004844560560000c1c06158fc00c000202c800e03001800041980c040609b00008330783812056
  | 6, 0, 4 => 0x10160e0f08800c000202ca20e048018001f0200c1c0615b000080b01838a000600010164f070440ac00020cc0602008158000b08024223f02b0003e040580c0c2c600010064e030449ac000202c064c030018000f07024223f02b000084b07024223b60001016030312800c000202c060e24801800042400c1c06003000100b1b8380c056
  | 6, 0, 5 => 0x1016030716c00c000402c060e280158001f0580c1c061fb000b40b2c8380c05600010162a0308800c000202c062a0f001800580580c1c062bb000080b018280c0060002c060e0315800c000200c1c5508815800040580ca806003000165208024220560001016032981800c000202c060e030318001f0202c060e04b000a40f0702422056
  | 6, 0, 6 => 0x2c06520701800c000202c060e319898000405984121102b0005e0b138380c05600010160e2308800c000202c060204801800040580cc006003000080b0197c0c006000101610048440ac0014850060e0300180004018080c2b003000080f08024220560001016030317800c000203c1c0908815800042e80c1c45003000b8030701822056
  | 6, 0, 7 => 0x101603071b400c000202c061e16001800040581c1c06003000a40f07018226c60007c080b018380cc000202c1c06089ad8006a0580c1c6902b0001603010187e00600010060d0101800c000202c060e089a1800670580c1c0902b000080f01024220560202c060e330240ae000200cca0e030018000b019900c1102b000080b0683812006
  | 6, 0, 8 => 0x1016430702400c000200ce60615815800040580c2006003000080e03088560060001016033901800c00059482006089b18080b01838cc09003800080b018380c006000101c06089c40ac000200c1c1e1580180004058185822003000080b380381205600010060e2701800c000200c1e0e030018000b01838de1102b000080b370380c006
  | 6, 0, 9 => 0x2c060e0f0fc00c000202c060e048c9800040580c5409003000100b038380c0560001016030700400c000202cf20e030018003e0580c1c6900300008031a818560060002c060e03044f0c000b02c060e3b81580004018a80c2b003000080b3b038120060007c080b018080cc000202cea0e03001800043a0341c06003000080b0702444006
  | 6, 0, 10 => 0x22001c09088158000407838340902b0001603150187e00600054080f0702422c00021fc060e03045800040580cfc06003000080b01838fa006001f016590701800c00058380c221f801800040580cf606003000087a0701822056
  | 7, 0, 0 => 0x2c1c06128444405700010660b018380c13700010160703044580570001016030111822057000110a0d070182205700010d40b018380c05700010165103044586c700010060e030445613700011080b01838ee0570001016830183812057000a4100b018380c05700010160e120444405700011040e030450205700010100b018383c0570002c060e128443c05700010a20f0702422057
  | 7, 0, 1 => 0x10660b288380c6c70001006110f0b0560570001016510802422057000100e0e03044560570002c060e032287e0570001016030704512057000101603070191005700010a20e03044566c700010060f0304458057000110e0b018380c05700218080b018380c11700010165107024220570002c1c46088887e0570002c0602048447e057000101603368445805700010100b0701844057
  | 7, 0, 2 => 0x2440803010182205700010660b370380c05700054080b018700c117000100c11160885605700054080b480380c11700010660b01838da057000100602030451e3b700010660b018785805700010660b038380c057000111c0b138380c05700010dc0e030445605700010668d0580c1c067000101603070242213700010060e368445605700010160307019180570001016030722c22057
  | 7, 0, 3 => 0x101603070180a99700010165107024226c70001016034c01822057000101603070182297700010160301124220570001016034b018224d700254080b018380c0070002c1a0e048447e057000101603032505805700010660b030b044057000101603070188a007000106603071380c057000106603078380c0570005408930580c1c067000100692030445605700054080b018740c117
  | 7, 0, 4 => 0x54080b0183848117000101609088b04405700010060e4f0453a05700010060e032505605700010660e030885605700010660b019c80c05700010060e2702422057000100610030445605700010100b018a80c05700010060f070242205700010067203044560570002c060e032707e057000101607070242205700010660b018380c9b700010660307078560570001016030726812057
  | 7, 0, 5 => 0x101c090888856057000101603390242205700010167503044580570001006a3071380c0570001016031a8443c0570005408080580c1c067000541603070184a11700010160307019440570001016a107024220570001016030701822a0700010e80e030453e057001f01659071242205700000080b018383c00600010e80d03044580570002d0603070187e05700010660b018400c057
  | 7, 0, 6 => 0xa42803070182213700010ea0e03044560570002c060e030447e13700010e833068380c0570202c060e048440aa58000101603518380c05700254160307090228f70001016a407018220570001016031c0443c0570001016030702528057000101635030444405700010660b0702444057000101603080242205700000080b0701844006000108e03078380c0570001016760484458057
  | 7, 0, 7 => 0x2541603070443c8f700010160e088e8440570001016020887844057002a02a040580c0c2c700010660b3b03812057000101651010242205700010160300844580570002c060e030454e05700010660b3a8380c05700054080303044582b70007c08330580c1c0670001016380304444057000f816033484458057000101647018380c057000101603530185805700010ec0e0484456057
  | 7, 0, 8 => 0x11080b018380c007000101614018380c007000a42807070182205700010160303045580570002c06110f0b07e0570002c0e0e030447e057000f8060e348445605700010060e5301856057000101603070795605700010160e0d0184405700010e80d07024220570002ca20e030447e6c700010660315018560570001016aa070443c0570005408330580c0c2c70001016a9018380c057
  | 7, 0, 9 => 0xf8080b018380c007000101603030456005700010168306838120570000c1e0e030447e057000f8660b01838d2057000115e030701822057002a02a04018380c2b70002cdc0e030447e0570001016ae030444405700010060e008445605700010064b07018223b700010167507024220570001066031a818560570002c060e368447e05700254160e03044448f7000100602030440aad7
  | 7, 0, 10 => 0x100635048445605700010160e2302422057000116603070443c3b700010660b018a81205700010b40b018380c0570000c1c110f0ac7e05700000080b018a80c00600010160e03045640570002c0c11160887e05700010660b018380205700054080b01824222c700010660b3c8380c057000540833018380c2b70000c1c4e030447e05700010160e03089560570005408b10580c1c067
  | 7, 0, 11 => 0x2c0610030447e057000101603089f458057001f016590304458057002a02a040580c1c097000101603070196a0570001016030d02458057000101603070183c00700011660e03044443b700010660b019ec0c057000380c11110ac7e0570002c0672030447e05700054080307024222b7002a0080b018080c057000cc1603070787e05700010160e03045686c700010067b0304456057
  | 7, 0, 12 => 0x10160e2304444057001f0b20e03044560570001016033d8242205700010060e0d0245605700054080b018e00c1170002ca25207018226c70001016035c8380c05700010ba750711422057000101603070197005700010660b018380cb77000101603030b00a007000cc160e030887e05700054080b018d40c11700010160e20844440570005408330580c1c0970001016035b01822057
  | 7, 0, 13 => 0x1d01a0e030447e05700054080b01838340670001016030304578057000101603070191405700011760b018380c05700010160307019740570000ca40f070182205700010660b01838fa0570001016031501956057001f0660b2c8380c05700054080b01838223a7000101651018380c00700054080b01808221e70002c1c09088887e05700010060e030ac0a00700010060e089f456057
  | 7, 0, 14 => 0x10ba0b018380c00700010160307019880570001016030330cbc05700054160303044583f70001016030701984ab70001016030304582057001f01659070242205700300080b018380c05700054080b018380cab70002cec0e048447e0570002cea0e030447e057000a57e0307018220570001016be070182205700054080b010182222700010660b019f80c057000101603030457a057
  | 7, 0, 15 => 0x324060e0304590057002a02a0b018380c3f70001016030731c22057000a4280307004220570002c060e008447e05700054060e03044563f7000118c0307018220570002c060e530187e0570000c6a06088ac7e05700010ba033d9142205700010160e248444405700010ba03011142205700010060203314220570002c06520801822057000cc1603150187e057000101603070240a007
  | 7, 1, 0 => 0x2c067b030447e05700054080b018388c11700011a403070182205700058660b018380c0570001016d1070182205700011260b018185805700010060e22845a005700010160707018221370032c080327018220570001016030133c22ce70001016cd018380c0570001006cc07018220570032c080b370182205700010160e650444405700054660b018380c3f700054080b0183882117
  | 7, 1, 1 => 0x10160e04845b2057000101603070182213700010160307045b005700010160e03045ae05700054080b01839ac0670001016d5070182205700011260307018560570002c0602032507e05700010061d030445605700010061c030445605700010660b018383005700054160307024223f70001016d4070242205700010660b018080c00700010160307019a6057000a428030101822057
  | 7, 1, 2 => 0x10100b01818580570002c060612844580570002c060e030fc0a0070005408dc0580c1c0670002c060e089f47e05700010e883068380c057000106621018380c0570032c080b018380c00700010160223044440570002c060e0d0247e05700010160307019b6057000101603120445805700368160307018228f700010660b018740c05700010660b018700c05700010a20f07018226c7
  | 7, 1, 3 => 0x11c20b018380c05700010060f070182205700010165108018226c7000101603070187e0070202c060e030240a0080001016e007024220570001016030737c0c05700010060e120445605700011260b01838120570001016030e8242205700054080b018389211700010160707018220570001016030e0242205700010160307045bcce7000101603070185600700011ba0e0484456057
  | 7, 1, 4 => 0x2a0080b0701844057003902a04018080c11700010160301019380570001016070738c2205700010660b1383812057002a0080b018383c05700010060f0801822057000cc1603070184a05700010060e710445605700010160d010242205700010160349018220570002c0652010182205700010100307018560570000c1c06128445605700010160307018d200700010660b0183848057
  | 7, 1, 5 => 0x2c060e03045d08f7000101603070042213700011ce03070182205700160080b018380c0070001016032c8380c0070001016030739822057000106603030b056057000101603072883c05700011ba0e03045ca057000101683018080c057000100602088780a3b700010e80d071b4220570001016031e0182205700010100b01838120570002c060e1282422057000a40833018080c057
  | 7, 1, 6 => 0x101603010182213700010160f070242205700000080b01818580060002c061d030447e057000100609088b05605700011660b018380c00700054080b070443c22700010160303045dc05700010160303045da05700054080b288381211700010060e03045d805700010160307019d6057000101603073a82205700010160e0484444057000100406088880a3b70002c060e033a47e057
  | 7, 1, 7 => 0x1016f107018220570001066030702456057000106033018380c05700010165101018226c7000101603068380c00700000080307018560060001016f0018380c00700010160e2d844440570001016510706812057003bc165907018220570001016034b0380c007000101607070042205700010660b018245805700010167507018220570002c060e128440ace7000bc660b018380c057
  | 7, 1, 8 => 0x10660b1b8380c057000100638030445605700011ea0b018380c05700010060f01018220570001016030d018580570001016757a0382205700010660b018d40c057000101603011b4220570002c060e6789422ce700010ba0e22844440570002c060e120447e05700010160308878bc05700011e6030101822057000101603088e858057000101607010182205700010160307045e4057
  | 7, 1, 9 => 0x10660b018383c00700011ec0d0701822057000101603298195605700010160e6784444ce70202c060e030449a3b800000080b0183812006000a42803070443c057000101603030b15605700010060e088e85605700010660b018e00c0570001006020887856057000101603070191e00700254160303044588f7000101606089784405700010660b018380cc270007c080b018380c057
  | 7, 1, 10 => 0x10160d071b42205700010660b07018440070002c060e4a0787e057000a4280e030444405700254060e03044568f7000101603070180afa7000100406088885605700010160e23045f205700054080301018223b7000101603070180057700010660b018387405700010660b018083c0570039008f8018380c1170001016031a8242205700011ee0b018380c05700010060e0d01856057
  | 7, 1, 11 => 0x120003070182205700011fe0307018220570002c1c064a0887e0570001016037f0182205700011660303044583b7000101660030444405700010160307019fa0570001016037e018220570000c0c11160ac7e05700010160e032d44405700254660b018380c8f7003ec080b288380c1170001016031c0242205700010164b0702422057000101603010192805700010660b0101844057
  | 7, 1, 12 => 0x101603070255605700010e80d010182205700010160323044580570001017060701822057000560a040580c1c06700010660b018380d04700254160307024228f700054080b01838b6117000101602048444405700010160307044fa05700010170307024220570001016030740822057000101701018380c0570001016030718c0c007000cc1603030b07e0570001016032084458057
  | 7, 1, 13 => 0x1016753d81822057000101675010182205700010660b0183882057000111c0b018380c0070002c0652070443c057000101603070180b0a7000121203070182205700054085d018388a11700012100b018380c00700010e80b018380c0070002c0609088b07e0570001066b3018380c3b7000101707070242205700000080f0702422056000cc060e030ac7e05700010060e2084456057
  | 7, 1, 14 => 0x1603070187e00600011660307024223b7000101603072703c05700010660b018388c057000106603010188a0570000c1c09088ac7e05700010660b018a80c0070002ca40e03044440570001016030733c0c00700054080b01818225e700054080b01c340c11700010060e2304456057000101603380380c057000101676010242205700010160386018220570001216030101822057
  | 7, 1, 15 => 0x2a02a040580c04067000101603010042205700010160307046200570001016030701812007000545214018380c11700010160e032704405700010160e048450205700054080301018222b700010160307018230f70002c060e348440b0e7000f81603011a42205700000080b0802422056000101603012980c0570002c0635030447e057000cc1603070247e05700010160307018006c7
  | 7, 2, 0 => 0x106648018380c0570002c0602088787e0570001016030e9b42205700054160307019283f70002c060e0344c7e05700010160e048462405700054080b019800c1170002c060e120440a8f7001f0080b018380c007000a428031c018220570002c060e03046220570002c0638030447e0570005408330580c040670007c080b018380c007000101683018383c0570001016032484458057
  | 7, 2, 1 => 0x2c060e032ac7e057000120e0d07018220570001016900701822057000101603070443c13700010660b0181894057000101603070184400700010660b018389205700054080b07118222270002c0406088887e05700054080b018081211700010060e24844560570002c060e0d0187e057000101643018380c007000101675071142205700010168307018440570002c060e088e87e057
  | 7, 2, 2 => 0x541603290380c117003002a040580c1c06700010660b019300c05700010160301044fa057000101651070443c6c70001007160304456057001f016590101822057000101676018380c007000101603010681205700010160e8a84444057000101e0e030242205700010160e030444413700012280b018380c05700010ba03328382205700010900307018223b70001016030701800ce7
  | 7, 2, 3 => 0x10160e368444405700054080b018380c9c70001016110f0b044057000101651048445805700010060e270443c05700010060f070443c0570002c060e208447e05700010166e070443c05700054080b06838121170001232030101822057000101a0e03046300570001016dd0702422057002cc060e030447e3b700010060e030462e057000101607070443c057000101603010180a007
  | 7, 2, 4 => 0x10660b018380d1d700010160e03045b31c7000101c110f08856057000101603390443c05700054080b6680c1c06700054080b4180c1c06700010a20e048445605700012360b018380c05700010160d070681205700012340b018380c00700010660b01838a00570002c060e230447e057000101c4e03044440570001016100302422057000101e0e030444405700010e80d0e81822057
  | 7, 2, 5 => 0x2a0080b018185805700010160e0325044057000003e040580c1c066000101610030444405700484080b6a0380c117000110a0d070242205700054080b6a03812117000101672030444405700054160301018223f700010172007024220570047c160307018220570002c060e04c7822057000101603072503c05700010660b0707844057000101603080443c05700010660b2883812057
  | 7, 2, 6 => 0x101726018380c057002a00803070185605700054080b0183a4a1170001016031c0182213700010e80d070443c0570002c060e248447e05700010069803044560570002c065207104220570002c060e030fc0b24700010ba0b370382205700010160391818220570001016031e81822057000110e0b0183812057000101651070447405700010660b0194c0c057000101603074880c057
  | 7, 2, 7 => 0x540803078380c1170001016071c0182205700054080b370380c11700054080b01838da11700054080b018443c2c700054080b038380c1170001016030701a58057004ac080b018380c0070002c060e034a87e05700010172907018220570001016030701a5005700011260b018080c0570001016030701a4e057000101675070443c05700010660b019500c05700011660307019383b7
  | 7, 2, 8 => 0xf8160e348444405700010160e53018440570005408330580c1c1e7000106a0608888560570001016030109022057002a02a040580c1c1e700010660b1501844057000540803070443c2b700010172d0702422057000106603010180a3b7002a0080b0183812057000100635088785605700054080b0304458227000101603070240a997000540803071380c11700010660b018a83c057
  | 7, 2, 9 => 0x10172f03044440570001016030701a26057000100602048440a3b700010160307018232e70001017263a8380c05700054080b018400c117002a02a04058380c22700010ba03228445805700010060f090182205700010100b018080c0570002c0602030942205700010160e008444405700010100b018380c00700054080e03044442b700054080b019c80c1170001100030701822057
  | 7, 2, 10 => 0x54080b070242222700010165107104226c700010160307018004270001016aa07018220570001016036784458ce700010167b030444405700010160307018233170002c1c110f0887e05700010660b01838b60570024408b3018380c1170002ca20e048447e057000101603074c0220570001016033d8443c05700010060e2d8445605700054080b018380c947000540833058380c227
  | 7, 2, 11 => 0x1017350702422057000101603070466805700010060e6784456ce700010060f0710422057000101a0e048440a3b700010660b01818bc0570001017330701822057001f01659070443c05700010160e030466405700010660b018185800700010160307018ee00700010166e071a422057000540874068380c117000a428030304458057000100606089785605700010ba33018388a057
  | 7, 2, 12 => 0x2c060e348467605700010173a0701822057004e4080b0183a70117000106603070185600700010160e089f44405700010160e8104444057000101603070180062700010160e0d024440570001016030701a6e05700010660b018399ece700054080b3b038121170002c06064a0b07e0570001016039b0182205700010160e048456805700054080b3a8380c117000101603070780a007
  | 7, 2, 13 => 0x547c0b01838d211700054080b018394c0670000c1c064a0ac7e0570005408031a818222b700010060e0304446057000100660030445605700010160e0304678057000a4080b018380c00700010160304844bc057000101646088b0440570005408330580c54067000a46614018380c05700011660339018223b7000106603010185605700010160e030880a007002a01603070187e057
  | 7, 2, 14 => 0x101603138380c007000101c46088885605700010060204844560570000c0406088fc0a3b700010060e0304684057000101603a08380c00700010060e03046803b70001016030701a7e05700054080b0183802117004ac100b018380c057000101603081042205700010660b019800c0570002cb20e030467c05700010173d07024220570002ca252070242205700010660b0197c0c057
  | 7, 2, 15 => 0x5141603070182205700010160e048453e057000101603070182344700010160d04844580570001016037a0380c00700010160ea1824220570002c060e04a507e05700054080b019ec0c1170002c0652030445805700010660b0711844057000541603070443c3f700010660b018081205700010660b018381200700000080b018080c0060001016031c00422057000a428030702422057
  | 7, 3, 0 => 0x1016030753822057000101603150180a00700010160e030469a05700010160301044740570002c060e2d8447e0570000ca40e030445605700011b80b018380c05700012980b018380c007000101603070180b4b7000101603032705805700010174a070182205700524160e030469005700054160e03044443f700010160e030468e0570001016030702570057000101603070468c057
  | 7, 3, 1 => 0x1016030e8443c05700254160301018228f7000101603a9024220570001016030e0443c05700174060e228447e05700054f80b2c8380c11700054080b018383409700010660b06838120570001016830181858057000101751070182205700540080b018380c11700010074f0304456057000cc1603290380c057000101603010680c057000101603070180b247000101a0e0484456057
  | 7, 3, 2 => 0x11060307018560570001016030701aa605700011260b07018440570002c0652070242205700010161d030444405700010161c03044440570002c0606089787e05700010160307328220570001016030701a540570001016030101956057000106603328380c05700054080b018380c007000101603070195600700054080b01838227d700011260b018383c05700010060e0327056057
  | 7, 3, 3 => 0x1016030110422057000cc1603070187e007000106603068080c05700011660301018223b7000100672030440a3b700010060e03046b0ad7000101603070253805700390080301018220570000c0406088ac7e057000100602032700a3b700010160303044581370055eac0b018380c11700050060e03046aa05700010160d07044740570002c060e678447ece70001017540701822057
  | 7, 3, 4 => 0xcc1603010187e057000101603ac81822057
  | 8, 0, 0 => 0x1016030701ab61102c000080bad00c1c0608816000045982c0672030440b0000580c1c06088fc0ace800010060e0304456c802c000085d0580c1c4508816000040580c1c06628440b0000580c1c06088887e058000100696071380c1102c000000405838221e11015c00000202ca20e048440ae000246816030702422058001f0160307018223f02c000080b018380c1168016000040580de80e348440b0000580c1c06048447e058
  | 8, 0, 1 => 0x101603070182205afc0007c040580c1c110f016000040580c1c0608d780b0000aa54080b018380c118000a41614018380c1102c0002a040580c1c062284600000540101603070180ae000202c0602030445605800010161401838221e02c000095d0580c1c0608816000040580eb80e030440b0009c81016030701822058001f016032c8380c1102c000080b018380c11a00160000b3b00c1c06088fc0b00095810660b018380c058
  | 8, 0, 2 => 0x1016036a0380c1102c000080b288380c11029b2000040580c1c0608d880b00000054080b01838221e7000101761018380c1102c002340b018380c111f816000000200c04060881476e000200c6a0e03044560580001066080580c1c0602c000080b01d801c0608816000040580c1c0608d600b0001f010160e030444405800010160301018d21102c000080b018380c110284e00004058501c06088880b0000202c0602030447e058
  | 8, 0, 3 => 0x101603328380c1102c00000042e80c1c4508815c001502558160307018230000202ca203070443c05800010660b018380c7702c00052040580c0c1116016000043a02c060e368440b0000202c060e03045b20580001016032c8080c1102c00000040580c1c5b08815c00ef0202c060e030440b000b201016030701822058000002a04058380c11113800080b07018221e11016000040580c1d63030440b0000202ca20e0302422058
  | 8, 0, 4 => 0x80b018399e11673800085d0580c1c110f01600029020cc1603070180b0000a8101614018380c1180001016e0018380c1102c000080b018380c1102d9e000e40a810160307018230000202c060e030467605800000080b01818225e02b801b4040580c1c0608816000290200c1c06088ac0b000025981603070182205800011ba0307018222b02c000080b288380c1111016000045982c0602030440b0000202c060eb281822058
  | 8, 0, 5 => 0xa4080b01838121102c00000041982c060203015c0004058380c1111014770000202c076a070242205800010660b0189c1c0602c00000041982c060e03001c00042e82c1c06088880b0000202c07690701822058000005214018380c1102b802d0040580c1c0608816000040580c1a02030440b0000001006020304456057000547c040580c1c0608c000080b01838221e028ee00004059641a0e030440b000ab81016030701822058
  | 8, 0, 6 => 0x1298330580c1c0602c0000004058388c1111015c000b018380c111fdbc0b0000202edc03070182205800000080b01808121102b8002a040580c0c1116016000040580c0406088151f0000202c060e03046da05800010160307018236c02c00008330580de80e03016000150202c060e030443d0000202c076b070182205800000160307019283f02b80000040580cc00608815c000401bd01c06088ac0b0000a81016f8018380c118
  | 8, 0, 7 => 0x32c080b01838221e02c000080b0183c1c0608816000040580c1c0608ba00b0000a810660b018380c058005cc080b018380c1102c000080b01838221eb9016000041982c060e032ac0b00054054080b018380c0580001016f3018380c1102c002e2040580c1c0908816000150202ca20307018230000202c060e030440b1c800054080307018222b02c000080b01bd01c0908816000047b02c060e030440b0000202c060e030440b708
  | 8, 0, 8 => 0x101603070443c3f02c000080b018380c11aa816000150202c060e048440b0000a810ba0b018380c11800000080b018380c9c02b80009770580c1c06088160000405dd8060e030440b00065810160e03044440580001016030e0380c1102c000080b01838221e15816000000202c1a0e048440ae000202eea030701822058000a5960b018380c1102c002e8040580c1c0608816000000580ca40e030440ae000202c060e2701822058
  | 8, 0, 9 => 0x10165101838821102c0000803072780c1115816000040580ef40e030440b0000202c0602030440a6c8005e4080b018380c1102c000000b018080c111f815c01780202c060e030440b0000202c0602678182205800010160e031a4222202c000000405a0c060e03015c0004058380c11110fc0b000021d016030101822058000a4160307018223f02c000080b07018222215816001210202c060e030440b0000a810160307018223b8
  | 8, 0, 10 => 0x11660b01838221e02c000080b2c8380c1111016000950200c1c06088ac0b0000200c1c06228445605800010170b018380c1102c000080b018380c1102dee000040580c960e030440b0003e010160301018220580001016032c838221e02c00000040580c1c060884dc00043a02c1a0e030440b0004a8101603030445805800010160e23018222202c00016037a0380c111f816000040580c0406048440b0000202c06062284458058
  | 8, 0, 11 => 0x10160301018220567400000040580c1c6d08815c00150580c1c06088fc0b0000202c1a0e03024220580001016030701822de02c000080b070182222a4016000040580c1d7c048440b0000202c0635030445605800000080b018443c2c02b80000040581c1c0608815c00040580c0406088880b0000ab2c080b018380c1180025408330580c1c0602c000080b01c0c1c0608816000041982c060e031140b00000010165107018226c7
  | 8, 0, 12 => 0x803070443c2b02b800080b7800c1c110f01600004059d80602030440b0004a8101603070242205800054080b018380c111fc002fc040580c1c0608816000000202c0c11160880ae0000010060e2701822057000101707018380c1102c00000040183c1c0608815c00040580d2c0e088780b0000a810160307018222b800011660b07018222202c001f6040580c1c0608816000040580c1c0608df40b00000010166e0701822057
  | 8, 0, 13 => 0x10060e0304456e502c000080b01838221e02a3e000040580c1c0608a040b0000001016030701928057000000833058380c2202b800080b018380c118c0160000b018380c111f817010000202c1a0e03044440580001016030701afe1102c000000407018222215815c000405bc01c06088880b00002208160307018220580000008330580c1c1e02b8002a040580c1c06348460000405a581c06088880b0000202c060d070443c058
  | 8, 0, 14 => 0x101603070443d8302c00000043a0341c0608815c00150202c0659070182300000010160e0484444057000f8080b01818222c02c00304040580c1c060881600004058380c11110151f0000202ec00e030444405800010160307018231202c00052040580c1c060884e196040580c1c0608814772000202c060e03046de05800010e80b018740c1102c000080b018d41c060881600004058500606088b00b0000260416030701822058
  | 8, 0, 15 => 0xf808330580c1c0602c00000150202c0606088b1c00040580c0c110f0b00b0000202c060e030440b858000110a0b01838121102c0000004059d81c0908815c00290202c0e0e030440b00002210660b018380c0580005408b30580c1c0608c0007c04018380c1115816000041982c2803070180b0006581016037a0182205800000080b3a8380c1102b800080b018380d84088160000405c64060e030440b00002050060e0304456058
  | 8, 1, 0 => 0x101603b50380c1102c0002a0405bc0060e0304600004018380c110f0ac0b0009c854080b018380c118000007c0b01838d21102b80000040580c1ca603015c00043a02c060e088780b0000202c280307024220580000008031a818222b02b8002a040580c1c069c04600000020cc1603150180ae000a81016034b0380c11800254160307018223f02c000080b0701822d9110160000b018380c45088fc0b0000202c060e030440b868
  | 8, 1, 1 => 0x10060e03044569d02c000000b01838221e1f815c000405bd0dc0e030440b0000202c060e678443c058000101603c38380c1102c0000874058380c1111016000000a810660b018380ce000202ca203030445805800010660b018380c1e02c00000a80a810160307019c000b018399e06128440b0001f0101603070242205800000080b01838021102b8002a040580c1a0e030460000405b74060e030440b00000054080307018222b7
  | 8, 1, 2 => 0x5c4080b018380c1102c000080b07018121111016000040580c0c1116014770000202e4003070182205800013120b018380c1102c000f8040580c1c110f016000042e82c0606088b00b000020cc1651018380c05800010160e030444405364000080bc400c1c060881600000058380c11110fc0ae0000054080b018381211700010a20307018222b02c0002a040580c1c0608a3e00004058399e06088880b0000202c060e088780a6c8
  | 8, 1, 3 => 0x13140b018380c1102c000080b018380c119f016000041982c060e030147700002174660b018380c05800000080b018380c05003800080b01838221e1101600004018380c1115814770000202ca203070242205800010ba0307018222b02c00000040580c1c113e815c00003e02cb20e030440ae000001016030706812057000101621018380c1102c000f804058380c1111016001640a810160307018230000a81016036a0380c118
  | 8, 1, 4 => 0x101603070182205c040012a0b018380c1102a3e000150202c060e6781823000ab854080b018380c11800630080b018380c1102c000080b3b0380c1111016001490202c060e030440b0000202c060e048440a3b800010ba0b01838121102c00052040580c1c010881600015021d0160307018230000202c060ec58182205800010167601838221e02c000080b07018222202b3a0003e0580c1c06088fc0b0000202c1c06088880b1c8
  | 8, 1, 5 => 0x12340b07018222202c000080bc780c1c0608816000040580c0c11160fc0b0000a9f0080b018380c1180032c080307018222b02c000080b018380c1102e3a000150202c060e03024230000202c0606088b05605800012340b01838221e02c000080307018222b02ab6000150202c060e03044d90000202c078d0701822058000a4080b018080c1102c00000150580c1c06088fdc000405cb4060e030440b0000580c1c06088787e058
  | 8, 1, 6 => 0x54080b018380c1167400008330580c1c061f81600004018380c69088ac0b0000a8101603070182222800010060e03044563f02c000080b018380d7c08816000041982c060e030ac0b0000202c060e03044fa0580000008930580c1c0602b80000040580c380608815c00040580c1c9e030440b00002640160307018220580001166030701822051dc00196041982c060e030160000b2880c1c06088fc0b0000202c06063484458058
  | 8, 1, 7 => 0x10160307024223f02c0002a040580c040608816000000202c060e120440ae000202c079107018220580001016032c818222c02c0002a04059d8060e03046000040580c1c09088ac0b0000202c060e03045680580002c060e030447e051dc000080b01cd41c0608816000041802c060e030440b0002e82c060e030447e05800010060d0701822051dc00008330580c1c0634816000c90200c1c06088ac0b0006581016030702422058
  | 8, 1, 8 => 0x1016030750c0c1102c000000401818222c15815c00044102c1c06088880b000022cc060e030445605800013260b018380c1102c0002a048d02c060e03046000041982c0659070180b0000200cb20e03044560580001016039e8380c1102c0001651019481c060881600004c902c060e030440b000022cc16030304458058004842a040580c1c0608c00000040402c060e03015c00000580c1c06128440ae040580c1c06048440a3b9
  | 8, 1, 9 => 0x1016030701938051dc00008b30580c1c090881600004018341c06088ac0b000023c0060e030445605800010660b01a581c0602c000080b018388c1111016000cb0580c1c06088fc0b000022141603070182205800010069607018222b02c00000041982c060616015c0004058380c11112040b0000202c0659070242205800010160307018229f02c000080b018380c11728160000419acc1603070180b0000202c060d0304458058
  | 8, 1, 10 => 0x101603010188a1102c000080307018222b02a3e00004018380c11ac0ac0b0000202c06960702422058001f0080b01838921102c000080b01838221e02e16001950202c060e030440b0000580c1c06088ff2805800000080b01824222c02b80008330580c1a0e0301600000020cc060e030ac0ae00020cc16f0018380c05800011660b018380c111dc000080b01818222c02a3e000e40202c060e030440b0000580c1c06088ac7e058
  | 8, 1, 11 => 0x10900b018380c1102c000080b01838121102a3e000042880c1e0e030440b00014810160e0304444058000a4080b01838221e02c00000040580c6a0608815c0000020cc1603070240ae000202f2c03070182205800010660b018380c0547c000080b7c00c1c0608816000000001016030701800c000202c060d070242205800010160307018220526c000000401838121115815c000405bc0060e048440b0004a81016030101822058
  | 8, 1, 12 => 0x2cc160307018223f02c00332040580c1c0608816000004a82c060e030451ee0000010160203044440570001016037a038221e02c000160307018223fcc016000040580c1c06088172f0000202c0660070182205800000080b01838340602b80008740580c0c1116016000910202c060e030440b000000101603070447405700000080b01808221e02b800080b018380c11478ee0000405bc0060e2d8440b0000202d7e030701822058
  | 8, 1, 13 => 0x2de00307018223f02c00008030733c0c1115816000040580c0c09088b00b00002238660b018380c0580002c069607018223f02c00009081982c060e0301600004058380c11113e40b000021d0660b018380c05800668080b018380c1102c000080b01818222c029b20000405bd01c06088880b0000002c0606088b07e057000101651018400c1102c0000874018380c1115816000000202c060e032ac0ae000202c06cf0304458058
  | 8, 1, 14 => 0x10060e03024222b02c00008330580c1c06029b2000040580c0e0e030440b000021d016030702422058000101614018080c1102c00000330580c1c061f815c00000202c060e208440ae000202ca20307018226c800054080b01838221e02c000080307018222b029b2000041982c060e678180b00000011660307018223b70002c060d07018223f02c000f8040580c0c11160160000405e6c060e030440b0000000c1c06088ac7e057
  | 8, 1, 15 => 0x101603cf0380c1102c000080b01818222c02b3a0007c020cc1603070180b0000217416037a03822058000133a0b018380c1102c000080b018399e0908816000000202c060e230440ae000202c0606088b044058000101603070182205ce40002a290202c060e030460007c0200c1c06088ac0b000020cc160307018120580001016030701822058740002a04058380c11110160003e0202c0602030440b0000202c066e0701822058
  | 8, 2, 0 => 0x10660b018380c056740002a040580de80e03046000040580c1c06088155b000020cc16030701844058001f0080b01838121102c000085d059d41c060881600004018380c11158159d0000202cec030304458058000002a040580c040608b800080307018222215816000040580c0406088780b0000202d4203070182205800524080b07018222202c000080b018381211029b2000290202c0638030440b0000002c060e048447e057
  | 8, 2, 1 => 0x1016033a8380c1102c000e80b018380c111f816000040580c1c0608e500b000021d0060d070182205800013400b018380c1102c000080b01838221e3e816000041982c060e03014010004a8101603070902205800010160307024222202c0000833059d8060e0301600004059440602030440b000cf8101603070182205800000080b01838921102b8000876018380c1115816000040580c1ccf088159d0000202c060e03046e4058
  | 8, 2, 2 => 0x101603071180c1102c000160307018223f029b2000950202c1c06088880b00002468660b018380c05800010160e03114222202c000080b018080c11028ee001a10202c060e030440b0000217416033d818220580032c080b01a580c1102c000085d0580c0406088160000b018399e06088fc0b00002468060e030445605800324080b018380c1102c000080b4180c1a0e03016000950202c060e088780b0000202cec030702422058
  | 9, 0, 0 => 0x3e010160307018220580202c060e03024220580202c060e030440a6c80002c060e030447e0570202c060e6781822058021d01603070182205800010160307024220570202c060e030440a8f800010660b018380c0570202c060d070182205800010060e03044560570202de00307018220580202c069607018220580001016030304458057022cc160307018220580202c06590701822058
  | 9, 0, 1 => 0x54080b018380c1170202c060e030443c0581f010160307018220580202c2803070182205800010160e0304444057000101603070443c0574a810160307018220580202c060e03114220580a810160307018220580202c06f407018220580001016030101822057148101603070182205802468160307018220580202cec0307018220580202c060e030440ace80202c060e0304444058
  | 9, 0, 2 => 0x202c060e031a4220580202c060e030447e0580202c060e030445605865810160307018220580202c060e030440a3b802174160307018220580202ca2030701822058
  | 10, 0, 0 => 0x1016030701822057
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
  | 0, 0 => 0xfc00fc0000000fc000ff00ff0000039c03f0f1ee203c3c00eefcf0f3fffffffffffff000000000000000ffff000000000fffffffff000000fc00fc00fff00fc000ff00ff00ff000000000000003fc0000000ff00039c03f00000003c3c00eefcf0000000ffffcd9db000000000000000
  | 0, 1 => 0xffff00000fc0000000ff0000e3e00000fe0fc03fc0f8f000fffc0000fc0000000fc0000000ff00000000ffff000000000000000000000000ffff00000fffff0000ffff00e0000000fe0d800000f8000000fc00000000f1e00000000000fc00f30000000000000fffffe6dd000000
  | 0, 2 => 0x63000ff1e1d003c30011fc0ff3039c000000000fffffe6ff0000000000000000000fffffffffffffff0000000000000fffff0000000000ffffffff0000000000000000000000000000000000000000000000000000e38ccd9dbe3332e6dde2cccae3e00000fe0fc00000f8000000fc
  | 0, 3 => 0xffff000032624ffffffffffffffffc63fc0f0e11dfc3c3ff11030f0ce0000000fe00003fc0f80000fffcffff0000fe0fc03fc0f8f000fffcffff00003262403fc0192200ff350000e38cfdfdbe3332e6ddfeccfbfc00000000000fc000ff00000000000003f0f1ec203c3c00ccfcf0f3
  | 0, 4 => 0xfc00cd900fc000e600ff00cafc0003ff000fffc000ff0000ff00ffff00000000003c3c00ee000000039c03f0f1ee203c3c00ee000000ffff0000fffff03fffffff00ffff03ff03ff000ff03fff00ff00ff000000fc0000000fffc00000ffff0000000000cc0d803fc0e0d000ffc8
  | 0, 5 => 0xfc00000000000fffffffdd000000e3e00000fe0fc03c00f8e000f0fc039c03f0c18c203c3c00ee0000001c1fffff01f03fc03f070fff0003ffff0000fffff00000ffff0000ff00000000cc0d803fc0e0d000ffc8ffffffff00000fffffffffffff00e3e00000fe0fc000000000000000
  | 0, 6 => 0xfc00fc00cd900fc000ff00ff00cae3e00000fe0fc03fc0f8f000fffcffff0000fffff03fc0ffff00ffff000003f0f1ec2000000000fc00f30000ffffcd9dbfffffe6ddffffca0000fffffdfdb000000000000000039c03f0f1ee203c3c00eefcf0f3039cffff00000fffff00eeffff00
  | 0, 7 => 0xfffffffff000000000ffffffffff03f0f1ee2ffffffffffcf0f3039c00000000003ffc00ee00ff00ffff00000000003fc0000000ff000000ffff00000000000000000000ffffffff0e1fffffffffff03ff0c0000ffff0000000000ffff0000ffe3e000000000003fc0f8f000ff00
  | 0, 8 => 0xffffcd9dbff332e6ddffccca03ff03fff1eff03fff00fffcfff3000003f00000003c3c0000fcf00003ff03ff000fffc000ff00ff00fffc00fffffffdbfc000ff00ff00ff0000fc00cd900000000000000000039c03f0f1ee2000000000fc00f3fc00fc00fff00fc000ff00ff00ff
  | 0, 9 => 0xf1e00000000000fc00f30000ffff0000003fc0000000ff00ffff0000fe0fc000000000000000e3e00000cc0d803fc0f8f000ffc8ffffffffffffffc0000000ff00000000ffff01903fc03f060dff0002039c0000f1e0003c3c00eefc00f3ffffffff00000fffff0000ffff00
  | 0, 10 => 0x39c00000000003c3c00ee000000fc6303f00e11d03c3cff11fcf00ce3e00000fe0fc03fc0e0d000ffc8ffff0000fe6fc03fc0f9f200fffdffff000000000fc000ff00000000ffffffffffffffc000ff00ff00ff039c03f0c18c203c3c00eefcf0c2
  | 0, 11 => 0xe0000000fe0d803fc0f8d000fffc0000ffff00000fc03f0000ff0000039cfffff1ee2fffff00eefffff300000000ffffffffff00000000ff03800000f1ee003c0000e0fcf0f30000fc00cd900fffffe6ddff00cafc00000000000fc000ff00000000ffffffffcd9dbfffffffff000000
  | 0, 12 => 0xfffffe6dd0000000000fffffdfdb000000000fc00f3000003f00000003ffc0000fcff00ffff00000000003ffc00ee00ff00039cfffffdffb03c3c00eefcf0f3000003f0c18c2000000000000000e0000000fe00000000f8000000fce3fc0000fe0fc03ffcf8fe00fffc
  | 0, 13 => 0x39cfc0f0e11d03c3c00ee030f0ce0000000ffe0000000f800fc00ff000003f0f1e0003c3c0000fcf0f3fc00fc00fff00000000000000000fc00fc00fff0003fff00ff00ff00000003f0c18c2fffffe6ddfcf0c2039c00000000003c3c00ee000000039c03f0f1ee2fc3c3ff11030f0c
  | 0, 14 => 0x3f0c18c203c3c00ccfcf0c2ff9cfff0fffe2ffc3cffeefff0ff0000fc00f1e00fc0000000ff00f3fc00fffffff00fffffff00ffffff00000000cd9db03fc0e6dd00ffcae3e00000fe0fc03fc0000000ff00fc0003fffff0003fffff0000ffff0000ffffcd9dbfc000e600ff00ca
  | 0, 15 => 0xffff0000ffffffffff0000ffff0003800000fc0f803fc0e0f000fff8fc00fc000e100fc000ff0003000cfffffc00fff00fffffffffff00ff03800000f00e003fc000e000fff003fffc00000fffc00000ffff00000000fc00fdf00fc000e600ff00fbffff000000000000000000ffffff
  | 1, 0 => 0xfffffdfdbfffffe6ddfffffb00000000ffffffffffffffffffff0000fffff1e00fffff0000fffff3039cfffffdffbfffffe6fffffffb0000ff8ccd9dbff332e6ddffccca03ffffff000fffffff00ffffff00000003ff0000003fff000000ff000000ffff00000ffc3c0000fff000
  | 1, 1 => 0xffff000000000000000000000000fc00fffffffdbfffffffddffffff0000000000000fffffe6ddffffcaffff1c03326241c0c11922010335039c03f0f1ee203c3c00eeffffff0000ff8cfffdbe3332e6ddffccfffc63fc0f00000fc3c3ff11030f000000ffffcdfdbe3332e6ddffcccb
  | 1, 2 => 0xfffffffffffff0000000000000fffffffffffffff03fc0f8f000fffcffffffffffffffffffffff0000000000fffffffffe3332e6ddffffff0000e38ccd9dbfffffe6dde2cccaffe00000ffffc03fc0fff000ffffffff0000ffffffffffffffffffff00000000f1e00fc000ff00ff00ff
  | 1, 3 => 0xffff03fffffff03fffffff00ffffffff03f0fffff03c3cfffffcf0ff039c0000f1ee20000000ee0000f30000ffffcd9dbe3332e6dde2ccca039cfffffdffb0000000000000000000000000000e3332e6dd0000000000e38cfdfdb000000000000000ffff0000fffff03fc0f8f000fffc
  | 1, 4 => 0xfffffffff000000000fcf0f30000e3fccd9dbe3f3ee6ddfefccaffff0000f1e00000000000000000fc00fc00fff00fc0000000ff00f30000ffffcd9dbe3ff2e6dde2ffca0000ff8fcd9dbff3f3e6dde3cfca0000fff000000ffc3c0000fff000fffffffffe0fc000000000000000
  | 1, 5 => 0xffff00000fffc00000ffff0003e00000000fc03fc000f000ff00ffff0000fffff0000000000000001c03ffff01f03fc0030701ff0003ffff000032624000001922000035fc63fc0ffff1dfc000ff00ff00ff0000fffccd9dbfff3ee6ddfffcca0000e38ccd9dbfffffffffffffff
  | 1, 6 => 0xffffffffcd9db000000000000000000000000000003ffc000000ff000000e3ffcd9dbe3fffe6dde2ffca000000000000003fff00ff00ff00ffffffffffffffffff0000ffff0003ff03fffffff03fff00ff00ffff0000000000000fffffffff0000001c1fffff01f03fc03f0000ff0000
  | 1, 7 => 0xfffff000000ff00fc00fc00ffffffc000ff00ff00ff1c1fffff00000fc03f070fff0000001cffff01e02fc03f000eff00030000e3fccd9dbfffffe6ddfefccaffff0000326241cccd19221d33350000e3fccd9dbe3ffee6ddfeffcaffff1c73020241cccd1922013304
  | 1, 8 => 0x39c03fff1eff03c3c00eefcfff30000fc0000000fffff0000ffff000000ffff0000003c3c0000fcf0000000e38ccd9dbe3fffe6ffe2ffca0000ffffcd9dbff33fe6ddffcccafffffffffffff0000019220000350000ffff01f03fc03f070fff00030000ffffcd9dbfffffffffffffff
  | 1, 9 => 0xfffffffffffff03c3c00eefcf0f3039c03f0f1ee20000000000000000000e38ccd9dbff332ffddffccff0000ffff0000003ffc0000fcff00ffff0000fe0fcfffffffff00fffc03ff03fff1eff03c3c00eefcf0f3ffff0000ffffffffffffff0000ffffff00000000000000ffff000000
  | 1, 10 => 0x3fc03f0000fe03ffc00fe00ff000000e38ccd9dbe3f3ee6fffefcfbfc000000ffe00fc000ff00fc00ff0000000000000fc000ff00ff00ffffff00733262400ccd19220033350000ffff00000fffff000000ff00fc00fc00fe000fc000ff00ff00fcfc6300000e11d00000ff1100000c
  | 1, 11 => 0xffffcd9dbe3f3ee6ddfefcca0000000000000fc3c3ff11030f0cfffffc00ffffffc000ffffff00ff0000e38ccd9dbfffffe6ddffffca0000ff8fcf9dfe3332e6dde3cfceffffffff00000fffffffff000000fffffffffffff03fff00ff00ff00fc00fc0f0e100fc3c3ff00030f0c
  | 1, 12 => 0xffff00000fffff0000ff0000039c03f0f1ee203fff00fffcfff3fc000000fff0000000ff000000ff0000ffff00000fffffffffffffff0000000000000000000000fc0000039c0000f1ee20000000eefc00f300000000cc0d8fffffe6dd00ffc8039cfff0f1ee2ffc3c00eefff0f3
  | 1, 13 => 0xfffffc0000000fffffffffff00001c00ffff01f00fc03f0700ff00031c1fffff01f03fc0000700ff0003ffff0000fffff00000ff000000ff0000e38ccd9dbe3332ffffe2ccff03ff03f0f1eff03c3c00fffcf0f30000e3fcfdffbe3332e6ddfefcfb0000000000000000000000ffffff
  | 1, 14 => 0xe38ccd9dbfffffe6dde2ffcafc00ffff00000fffffff00ffff000000ffffcd9dbfffffe6dde2cccae3fc03f0ffefe03ffcf8fefcffff0000fc0000000fffff0000ff0000fc63fc0f0e11dfc000ff0003000cfc00fc00fff0000000f800fc00ffffe0fc00ffffcfffc0fff0ffffff
  | 1, 15 => 0xffff00000fffff00ffffff00e3e00000fe0fc03ffff8ff00fffc0000ff8ccd9dbe3332e6dde2cccae3ff0000fe0ff03fc0f8ff00fffc03ff03ff000fffffffffffffffff0000e3fccd9db000000000000000039c03f0000e203c3c00ee00f0000000000000000fffff0000ffff00
  | 2, 0 => 0xfc00fffffff00fc000ff00ff00ffe000fc00ffe00fc000f800ff00ff0000e38ccd9dbfffffffffe2cccae3e0ffffff9ff000000000000000e000fc00fe000fc000f800ff00fc039c03fff1ee203fff00eefcfff30000ff8ccd9dbffff2e6ddffffca0000ffff00000fffff070fffff03
  | 2, 1 => 0xfffffc00ffffc000000000000000ffff03f0f1ee2000000000000000000000000000003fc0f8f000fffce3e00000fffff03fc0f8f000ffff000003f000000fffff0000fcf000ffff000032624000000000000000000003f000000fffff0000fcff00ffffffffffffffffffe6ddffffca
  | 2, 2 => 0xffff0000fffff00000f8f00000fcffff0000fe0fc03fc0ffff00fffc03ff03f0f1ee203fff00fffcf0f30000ff8ccd9dbfffffe6ddffccca0000ffffcd9dbe3332e6ddffffca0063000f0001d003c30011000f000000fffffffff000000000ff00fffc63fc000e100fc3c3ff1103000c
  | 2, 3 => 0xffff000000000fffffffff00ff00ffff000000000000000000000000fc00fffffffdb00000000000000003ff03ff000ff0000000000000000000ffffcd9dbfffffe6dd000000e3e0fffffe0fcffffff8f0fffffc0000ffff00000fffff000000000003ff0000000ff0000000ff000000
  | 2, 4 => 0xe38ccd9dbff3f3ffdde3cfce0000ff8cfdfdbff332e6ddffccfb00000000f1e0003c3c00eefcf0f30000fffffffff000000000000000000000000000003fc0000000ff000000ffffcd9db03fc0e0d000ffc8fc00fc00fff00ffffffffffffffffffffc00fff00fc000ff00ff00ff
  | 2, 5 => 0xe3ff0000fe0fc03ffff8ff00fffcffff03f0ffefe000000000000000fffffffffffffffc3cffeefff0ff0000e38cfffffe3332e6dde2ccffffffffffcd9dbfffffffffffffca0000fffffffffe3332e6dde2cccafc63fc00fff1dfc000ff11ff00ff0000ffffcd9db03c3c00ccfcf0c2
  | 2, 6 => 0xe38ccd9dbe3332e6ddffffffe3e00000fe0fc03fc0ffff00fffffc000000fe000fc000ff000000fcfc63fc0f0e11dfc3c3ff11000000fc00fc00fff00fc000ff00ff000003ff03ff0000003fff00ff00ff00fffffffffff00000000000000000039c03f0fffff03c3c00eefcf0ff
  | 2, 7 => 0xe38ccd9dbff33fe7dfffcccb000003ff000ff00000000000ff00fc00fc00fff00fc0000000ff0000039c03ff000e203fff00ee00ff000000fc0f0e11d000000000030f0cfc00fc00f1e00fc000ff00ff00f3039c03f0f1ee2fffffffffffffff000000000000003c3c00eefcf0f3
  | 2, 8 => 0xffff03ff0e1ff03fffffff00ff0cfc60fc000e11cfc3c0ff10030f0cffff000000000fffffffff030f0cfffffffff1ee2000000000000000fc00fc00fff0000000f8000000fcffff0000ffffffc03fffffff00ffe3e0ffffff9ff03fc0f8f000fffc000000000000000000ffff0000ff
  | 2, 9 => 0xe3fc0000ffefe03fc0f8fe00ffff039f03fff1ee303c3f00effcf0f31fffffff001fffffff07ff03ff00e3e0ffffff9ffffffffefdfffffe0000ff8ccd9db000000000000000fc00fc00fff00fc000ff000000fcffff03ff000fffffffffff00ff0003ff00000000003fff00ff000000
  | 2, 10 => 0xffff000000000fffffffffffffff0000000000000fffffffff00000000000000fffff0000000000000ff0000fc0000000fc0000000ff00000000e3ffcd9ffe3332e6dde2ffca00000000f000003fc0000000fff0fc03fc0ffff01fc003ff01ff00ff0000000000000fffffffffffff00
  | 2, 11 => 0xff9cfff0fffe20000000000000000000ffff01f03000000000ff0003ff9cfffffffe2fffffffeeffffffe3fc03f0ffefe03fc0f8f000fffcfffffffffffff03c3c00ee000000fffcfff0ffffeffffcfffeffffffffe30000fe1fd03fc0fff100fffcfffffffffffff00000ffff0000ff
  | 2, 12 => 0xfc0000000000000000000000039c03f0f1ee2fffff00eefcf0f3039cfffff1ee203c3c00eefcf0f3e3e00000fe0fcfffffffffffffffffff03f0f1ee203c3c00eefcf0f3001f03ff000030003f000f000000ff9cfc00fff00ffc3cffeeff00ffe3ff03fffe0ff03ffff8ff00fffc
  | 2, 13 => 0xffff00000000000000ffff00ffe00000fe0fcfffc0fff000fffc1c1f000001f0300000070f0000030000000000000fc03f070fff0003e3e003f0fe0fc03ffcf8f0fcfffce3e00000ffefc03fc0f8f0fcfffffc00fc00fff00fc000ff00000000ffff03f0f1ee2fffffffff000000
  | 2, 14 => 0x39cfffff1ee2fffff0000ffff00e3e0fc00fe0fcfffc0f8f0fffffcffffffffffffffffff0000000000fffffff0fffe2ffffffffffff0fffffffc00ffffcfffffffffffffff0000fc0f00000fc3c30000030f00ffff0000f1e00ffffffffffc00f3039cfffff1ee2000000000000000
  | 2, 15 => 0xfc00fc00fff00000000000fc00f3fffffffff1ee2ffffffffffffff31c03fc0f00101fc0030701030000fffffffffffff000000000fc00f3fffffc00fff00000000000000000ffffffffffffffc000ff00000000ffffffffffffffffffffff00fffcffffffffffffffffffffffff00ff
  | 3, 0 => 0xfffffffffffff03ffcf8fefcfffffc00fffffff00000000000000000fc63fc0f0e11d000000000000000fffffffffffff03c3c0000fcf000fc63000000000fc3c3ff11000000fffffc00fff00fffffffff000000e3fcffffffefeffffff8feffffff0000fffffffff000000000000000
  | 3, 1 => 0xfc00fff0fff00ffc3cff00fff0ffffe0fc00ffffc000000000000000fc000000f1e00fc000ff00fc00f3fffffffffff00fffffffffffffffff9cfff0fffe203c3c00eefcf0f3fc00fffffff00fffff0000ffff00ffffffffffffffffff00eefffff3ff9cfff0fffe2fc000ff00ff00ff
  | 3, 2 => 0xe3fc03f0ffefe000000000000000ffffffffffffffffc0fff0ffffffffffffffffffffffffffffffff000000fc00fff00000000000ff00fffffffffffffffffffff8f0fffffcfc00fc00fff00fffffff00ff00ffffe0fc00ffffc03fc0f8f000fffcffe0ffffffffcffffffff0ffffff
  | 3, 3 => 0xfffffffffe0fcffffffffffffffce3e0fffffe0fc03fc0f8f000fffce3e00000fe0fcffffff8f000fffce3e0fffffe0fc000000000000000ff9c03f0f1ee2ffc3cffeefcf0f3ffff03f000000ffffffffffcf000ffff03f0ffefeffffffffffcffff000003f0f1ee2000000000fcf0f3
  | 3, 4 => 0xfffffffffffffffffffffffcf0f3ffffffffffffffffffff00ffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfd08fd20fff00fd554ff66ff55ff4b9c27f0f1ee227c3c2beefcf0f3fffffffffffff92aab849990aa00ffff924aa9593fffffffff4800a3fd08fd20fff00fd554ff66ff55ff824048955606c4bfc0500027ff5c4b9c27f0f1ee227c3c2beefcf0f3b6f7ffffdfbff92aab849990aa00
  | 0, 1 => 0x9252ffff56a6cfffff5000ffff5ce3e04895fe0fc4bfc0f8f027fffc9000fd2056a00fd5545000ff555cb6f7ffffdfbff92aab849990aa009252ffff56a6cfffff5000ffff5ce3e04895fe0fc4bfc0f8f027fffc49082520f1e00254142b66fc50f3b6f7924a89193ffffff6dd480082
  | 0, 2 => 0x496b252ff1e1d256972b77fc5af3ffff924aa9593fffffffff4800a300000000000006d5547b666f55ff9252924a00000fffff5000480000fffffffffffff92aab849990aa00824048955606c4bfc0500027ff5c24a5e38ccd9dbe3332e6dde2cccae3e04895fe0fc4bfc0f8f027fffc
  | 0, 3 => 0x49080000204006d5547b666f55ffb463d80f0e11dd83c3d411030f0ce3404895fe06c4bfc0f86027fffcffffdadfff5ffdbfebfcf927fffccb4848957646c4bfc0592227ff7d6dade7acfdfdbe7736effffedcfbffff924aa9593fffffffff4800a34b9c27f0f1ee227c3c2beefcf0f3
  | 0, 4 => 0xb400fd20dfb00fd554f644ff55defd089095a956cfd554ff6648aaa3ffff924aa9593b7ebfafff4800a34b9c27f0f1ee227c3c2beed8a0a36dad0000a959300000afff0000a302f702df000ff02aab009900aa009240fdb556a6cfffd45000ffff5cb6f7dadfdf1ffdbfebf4d927ffdc
  | 0, 5 => 0xffff924aa9593fffffffff4800a3e3e04895fe0fc4bfc0f8f027fffc4b9c27f0f1ee227c3c2beed8a0a31c1fb76a01f03b403f070fd800036dad0000a959300000afff0000a3a2e04895de0fc4bfc0f0d027ffdcffffffffffffffffffffffffffffe3e04895fe0fc4bfc0d09027ff5c
  | 0, 6 => 0xfd08fd20fff00fd554ff66ff55fff7f7dadfff1ffdbfebfcf927fffcefed4895ff5ff4bfc0ffff27ffff4b9c27f0f1ee227c3c2beefcf0f3b6f7ffffdfbffffffff6ddffffdefffffffffffff92aab849990aa00ffffb7faf9ff3b7ebfaffffcf0f3dbdefffff7eeefffff7beeffffff
  | 0, 7 => 0x6db556a6c000000000b7ff5cffffb7faf9ff3ffffffffffcf0f3cbdc4ad5f74ee6fffc7bee6fffffffffdadfff5ffdbfebd49927ff5c9252ffff56a6c92aab000090aa00b6f7dadf0e1ffdabebd49903af0c9252ffff56a6c92aab2b6690aaa3e3e04895fe0fc4bfc0f8f027fffc
  | 0, 8 => 0xb6f7ffffdfbffffffff6ddffffde4bff27fff1eff27ebf2bfffcfaf3021027f050a6027c3c0000fcf05002f702df000ff6ffff7bff6fffffffffffffffffffffffffffffffffb400fd20dfb009000084009000004b9c27f0f1ee227c3c2beefcf0f3ffffff6afff93fffffffffff55ff
  | 0, 9 => 0xc9086d20f7e006d5547b66ff55ff9252ffff56a6cdbfeb5000b7ff5cffffdadfff5ff92aab849900aa00e3e04895fe0fc4bfc0f8f027fffcffffffffffffffffffd499ffff5c1417b76a01b03b403f060dd800024b9c2760f1e8227c3c2beefc50f3ffffffffffffffffffd499ffff5c
  | 0, 10 => 0xb6f7924a8919392aab8499000000ffff924aa9593b7ebfafff4800a3263127f058b7127c3c8411fcf050e3e04895fe0fc4bfc0f0d027ffdcebe84895fe4fc4bfc0f9f227fffdffff924aa9593fffffffff4800a3ffffffffffffffffffffffffffff4b9c27f0f1ee227c3c2beefcf0f3
  | 0, 11 => 0xe3e04895fe0fc4bfc0f8f027fffc1012b76a00a00b403f0000d80000dbdefffff7eeefffff7beeffffff9252924a00000fffff50004800004b8825b0f1ee027c142be6fcf0f3b6f7ff6adfb93ffffff6ddff55defd089000a9500fd554ff664800a3ffffffffffffffffffffffd8aaa3
  | 0, 12 => 0xffff924aa9593fffffffff4800a3fffffffffffffb7ebfaffffcfaf382506ff556a6c6fffc5000ffff5cffffdadfff5fffffffffff6ffffffffffffffffffb7ebfaffffcfaf3029427f0d1ae202828008890a000e3404895fe06c4bfc0f86027fffcebfc4ad5ff4fe6fffcfbfe6fffff
  | 0, 13 => 0x4b9c4a45a748e27c3c2bee4b0fafe9086d20ffe006d554fb66ff55ff4b1827f0f1e6027c3c2b66fcf0f3fd08fd20fff00900008400900000fd08fd20fff00900008400900000b6f7b7fad9bf3ffffff6ddfcf0d24b9c0240a148227c3c2bee4800a34b9c27f0f1ee24a968508893a50c
  | 0, 14 => 0x29427f0d1ae227c3c22ccfcf0d2ff9cfff0fffe2ffd7cffeefff5ffd908fd20f7e00fd5547b66ff55ffff5afffffff6cfffffff66ffffffa6e54895df1ff4bfc0f6dd27ffdee3e04895fe0fc4bfc0d09027ff5c6f5a02dfa956c02aabaf6600aaa3b6f7ffffdfbffffffff6ddffffde
  | 0, 15 => 0x6dad0000a95936d554d4996f555ce3e04895fe0fc4bfc0f8f027fffcb400d8000e100d8140d40003050cffffff6afff93fffffffffff55ffc3c04895f60ec4bfc078e027fffc90a5fd2056a93fd5545099ff555cfd08fd20fff00fd554ff66ff55ffffff924aa959392aab849927555c
  | 1, 0 => 0xffffffffffffffffffffffffffff00000000000006d5547b666f55ffdb5afffff7e6cfffff7b66ffffffffffffffffffffffffffffffffffb4a5ffacdfbdbff776f6ddffddde92f7ffff56afffffff5099ffff5c025202df0006c02aab000000aa009252ffff56a6cfffff5000ffff5c
  | 1, 1 => 0xffff924aa959392aab8499000000ffffffffffffffffffffffffffff00000000000006d55472446f55ded94a180322404180c119220103254b9c27f0f1ee227c3c2beefff5ff24a5efacdfbdbe3332e6ddf7dddeb463d80f0e11dd83c3d411030f0c24a5e7accdbdbe3332e6ddf2ccca
  | 1, 2 => 0xfffffffffffff92aab849990aa00fffffffffffffdbfebfcf9b7fffcffffffffffffffffffffffd8aaa324a5efbddfbffe3332e6ddf7ffdeb6f7f3cecd9dbffffff6ddeacccaefe84895ff5fc4bfc0fff627ffff6dad0000a95936d554ffff6f55ff49082520f1e006d5547b66ff55ff
  | 1, 3 => 0x6fff02dfa95ff02aabafff00aaa36fbd27f0f9ff327c3caffffcf0f3498c0000a1482000002bee0000a3b6f7ffffdfbfff3bbbe6ddf2eecafffffffffffff92aab849990aa006dad8208a9593e7736efff4800a36dade7acfdfdb822228499908800efed4895ff5ff4bfc0fcf927fffc
  | 1, 4 => 0x6db556a6c000000000b4fa5026b5e7fcddbfbe7f3ee6ddfefcdaffffb76af9f9392aab8499900000fd08fd20fff00fd554ff66ff55ffb6f7ffffdfbfffbffbf6ddf7ffdeb4e7fb8fcf9dffb3f3f6dde3cfce9210fff056a60ffd7c5000fff55cfffffffffffff92aab849990aa00
  | 1, 5 => 0x9252ffff56a6cfffff5000ffff5c82e04895560fc4bfc0509027ff5c6dad0000a95930000084990000001403b52a00b019000304019000004908000020400000000922000021fd6bfd2ffff1dfd7d7ff77ff5fffb6b5fffcdfbfbfff7ef6ddfffdde24a5e38ccd9dbef776ffffefddff
  | 1, 6 => 0xfffffffffffff92aab849990aa0082504ad55606c6fffc50006fff5c26f7e3dfcd9ffe3bbbe6dde2eeca0000000000000000000000000000ffffffffffffffffffd499ffff5c02f702df000ff02aab009900aa0024a5820889193ef776ffff4800a31c1fb76a01f03b403f0409d80000
  | 1, 7 => 0x9252dadf5606cfffff50006fff5cfd08fd20fff00fd554ff66ff55ff1c1fb76a01f03b403f070fd80003181eb76a01e02b403f030ed80003b6f7f7feddbfbffffff6ddfefcda49080000204000c44419220d1135a6f5effddfbffefffef6ddffffde9252185302024188c91000012304
  | 1, 8 => 0x4b9c27f5f1eee27c3c2beefcfaf39252ffff56a6cfffff5000ffff5c9252ffff56a6cb7ebf0000fcfa5024a5e38ccd9dbe3332e6dde2ccca34b7f7eecdbdbf733fe6ddfacccafffffffffffff92aab8dbb90aa210000252000a00240140306d80003b6f7ffffdfbfffffffffffffffff
  | 1, 9 => 0xfffffffffffffb7ebfaffffcfaf34b9c27f0f1ee202828008890a00024a5e38ccd9dbef776ffffefddff9252ffff56a6cfffff5000ffff5cffffdadfff5fffffffffff6fffff4bff27fff1eff27ebf2bfffcfaf3ffff924aa9593fffffffff4800a36dad0000a959300000afff0000a3
  | 1, 10 => 0x2f402d5000fe02aa8009800aa0024a5e38ccd9dbe7736efffeedcfbfd08fd20fff00fd554ff66ff55ff00000000000006d5547b666f55ff4b5a0053204240088909220022219252ffff56a6cfffff5000ffff5cfd08fd20fff00fd554ff66ff55ff2421000008111000008411000000
  | 1, 11 => 0xb6f7ffffdfbfff7fbfe6ddfefeda000000000000048140500003050cfdadfd20fff93fd554ffffff55ff24a5e38ccd9dbef776f6ddefddde24a5eb8dcf9dfe3332e6dde3cfceffffffffffffffffffffffd8aaa3fffffffffffff92aab849990aa00b442d80f0e10cd83c3d400030f0c
  | 1, 12 => 0x9252ffff56a6cfffff5000ffff5c4b9c27f0f1ee227c3c2beefcf0f36d080000a950000000af660000a39252ffff56a6cfffff7b66ffffff49082520f1e00254142b66fc50f3498c2520f1e82254142beefc50f3b6f7dadfdf1ffffffff6dd6fffdedb9cfff0f7ee2ffd7c7beefff5ff
  | 1, 13 => 0xffffff6afff93fffffffffff55ff1c1ab76a01f00b403f0706d800031c1fb76a01f03b403f070fd800036dad0000a959300000afff0000a324a5e38ccd9dbe3332efffe2cceb4bbd27f0f1ef327c3c2bfffcf0f324a5e7bcddbfbe3332e6ddf6fcda000000000000000000000027555c
  | 1, 14 => 0xb6f7fbdfdf9ffffffff6ddefffdeff5afffffff6cfffffff66ffffffb6f7ffffdfbffffffff6ddfaeecaebfc6ff5ffefe6fffcfbfeffffff9252ff6a56a00fffff5000ff555cb463d80f0e11dd83c3d411030f0cfd08fd20fff00fd554ff66ff55ffffe8fdb5ffffcfffd4fff6ffffff
  | 1, 15 => 0x9252ffff56a6cfffff5000ffff5ce3e04895fe0fc4bfc0f8f027fffcb4a5ffacdfbdbf3332e6ddf2cccae3e54895fe0ff4bfc0f8f927fffc02f702df000ff6ffff7bff6fffff26b5e7fcddbfb82a2a849990a800029402d0000e202828008800a00000000000000006d55450006f555c
  | 2, 0 => 0xff5afffffff6cfffffff66fffffff908fd20ffe00fd554fb66ff55ff24a5e38ccd9dbef776ffffeaccebf7f7ffffffbff92aab849990aa00f100fd20fea00fd554f860ff55fc4bde27fff1eee27ebf2beefcfaf3b6e5ffbddfbffffff6f6ddffffde9252ffff56a6cfffff5306ffff5f
  | 2, 1 => 0xfffffffffffff92aab849990aa00ffffb7faf9ff392aab849990a000824048955606c4bfc0786027fffce3e04895fe0fc4bfc0f8f027fffc9252b7fa50a60fffff5000fcf05049080000204000000000000000009252ffff56a6cfffff5000ffff5cfffffffffffffffffff6ddffffde
  | 2, 2 => 0x6dad0000a959300000acf90000a0efed4895ff5ff4bfc0ffff27ffff4bff27faf1ef327ebf2bfffcf0f3b6f7ffeedfbdbffffff6ddffddde24a5efbddfbffe3332e6ddf7ffde0063000f0001d002830011000a0000006db556a6c000000000b7ff5cb463d80a0e111d83c3d41103050c
  | 2, 3 => 0xffff924aa9593fffffffff4800a3ffff924aa9593b7ebfafff4800a3fffffffffffff92aab849990aa0002f702df000ff02aab009900aa00b6f7ffffdfbffffffff6ddd8aa82f3f2fffffeafcffffff8f0fffffc9252ffff56a6cfffff5000d8aa0000a5000000093000000099000000
  | 2, 4 => 0x24a5e38ccd9dbeb372f6dde3cdcefdadffacfffdbff776ffffffddff49082520f1e00254142b66fc50f324a5efbddfbff82222849990aa009252dadf5606cdbfeb500027ff5cb6f7ffffdfbffdbfebf4d9b7ffdcfd08fd20fff00fd554ff66ff55ffffffff6afff93fffffffffff55ff
  | 2, 5 => 0xe3f74adffe0ff4bfebf8f927fffcfffffffffffff92aab849990aa00ffffffffffffffffffffffffffff24a5e38ccd9dbe3332e6dde2cccaffffffffffffffffffffffffffff24a5efbddfbffe3332e6ddf2eecafd29fd20fff11fd554ff77ff55ffb6f7ffffdfbffb7ebfa6ddfcfad2
  | 2, 6 => 0x24a5e38ccd9dbe3332e6dde7dddee3e04895fe0fc4bfc0fbf627fffffd08d800ff500fd554ff666f55ffb463d80f0e11dd83c3d411000a00fd08fd20fff00fd554ff66ff55ff02f702df000ff02aab009900aa00fffffffffffff92aab849990aa004b9c27f0f1ee227c3c2beefcf0f3
  | 2, 7 => 0x24a5e38ccd9dbe7336e7dfeacccb000000950006c00000000000aa00fd08fd20fff00fd554d400ff555c02d602df000ee02aab008800aa00000048050600c000000000030f0cfd08fd20fff00fd554ff66ff55ff4b9c27f0f1ee26fd7c7beefff5ff0000000000000254142b666c50f3
  | 2, 8 => 0x26f702df081ff02aab849900aa00b460d8050e11cd83c0d410030f0cffff924aa9593fffffffff4b05affffffffffffff92aab849990aa00fd08fd20fff00d9540fc60b755fc6dad0000a959324014afff4800a3f7f7ffffffbffdbfebfcf9b7fffc0000000000000000002b660000a3
  | 2, 9 => 0xebec4895ff4fe4bfc0fbfe27ffff4b9f27faf1ee327c3f2beffcf0f316f792df001ff92aab049900aa00f7f7ffffffbffffffffefdfffffeb4a5ffacdfbdb922228499908800fd08fd20fff00fd554ff66ff55ffffff92dfa95fffffffffff48aaa302f7024a0009302aab0099000000
  | 2, 10 => 0xffff924aa9593fffffffff6f55ff00000000000006d5547b664800a30000000000000000000000000000d908fd20f7e00fd5547b66ff55ff24a5e39dcd9ffe3332e6dde2eecac3404895f606c4bfc0786027fffcfd0bfd2afff01fd557ff67ff55ff00000000000006d5547b666f55ff
  | 2, 11 => 0xff9cfff0fffe292828848890a0000000252000a00000000000900000ffdefffffffeefffffffeeffffffebfc6ff5ffefe4bfe8f8f8b7fffcfffffffffffffb7ebfafffd8aaa3fffcfff5ffffeffffcfffeffffffe7e14895fe1fd4bfc0fcf127fffcfffffffffffff92aabafff90aaa3
  | 2, 12 => 0x9000fd2056a00900000000900000dbdeb7faf1ee2fffff7beefcf0f3dbdefffff7eeeb7ebf2beefcfaf3e3e04895fe0fc6ffd4fbf66fffffffffb7faf9ff3b7ebfaffffcf0f30017024a000030002b0009000000ff9cff60fff82ffd7cffeeff55ffe3f74adffe0ff4bfebf8f927fffc
  | 2, 13 => 0x6db556a6c000000000b7ff5cffe8d895ff5fcfffd4fff66fffff0c0d00000150300000070f0000030000000000000240140306480003e3f06ff5feafc6fffcf8f0fffffcebe86db5ffefc6ffd4fbf6fffffffd08fd20fff00fd554ff66d800a3ffffb7faf9ff3fffffffffd8a0a3
  | 2, 14 => 0xdbdefffff7eeefffff5088ffff5cf3e0fdb5feafcfffd4f8f0fffffcffffffffffffffffffd499d8aa00fffffffaffff3ffffffffffff5ffffffffffffffffffffffffffffff9042d80f0600cd83c35000030f0cffffb76af9f93ffffffffffc50f3dbdefffff7eee92aab008890aa00
  | 2, 15 => 0xfd08fd20fff00b5414af66fc50f3ffffffffffffffffffffffffffff1403900a00101900030401000000fffffffffffffb7ebfaffffcfaf3ffffff6afff9392aab8499900000ffffffffffffffffffffffd8aaa3ffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 3, 0 => 0xffffffffffffffffffffffffffffff5afffffff6c92aab840090aa00b463d80f0e11d902838411000a00fffffffffffffb7ebf8499fcfa50b463900a08111d83c3d411000000ffffff6afff93fffffffffd800a3fbfeffffffefeffffffbfeffffff00006db556a6c00000000090aa00
  | 3, 1 => 0xff18fff0fff60ffd7cff66fff5ffffe8fdb5ffffc92a80849090aa00fd08b520f9f00fd554ff66fc50f3ffffffffffffffffffffffffffffff9cfff0fffe2b7c3cafeefcf0f3ff5afffffff6cfffffd400ffff5cffffffffffffffffffffffffffffff9cfff0fffe2ffd7cffeefff5ff
  | 3, 2 => 0xebfc6ff5ffefe02aa8809890aa00ffffffffffffffffffffffffffffffffffffffffffffffffffffffff00006d2056a00000000000b7555cfffffffffffffffffffcf9fffffcff5aff6afff00fffffff66ff55ffffe8fdb5ffffcdbfc0fcf0b7fffcfffaffffffffcffffffff6ffffff
  | 3, 3 => 0xfffffffffffffffffffffffffffff3f2fffffeafcdbfebf8f0b7fffcf3f2dadffe0fcffffff8f06ffffcf3f2fffffeafc92aab809090aa00ff9cb7f0f9fe2ffd7cffeefcf0f3ffffb7faf9ff3ffffffffffcf0f3ffffffffffffffffffffffffffff000025b050a60000000000b4f050
  | 3, 4 => 0xfffffffffffffffffffffffcfaf3ffffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 112 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 112 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 418 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 418 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 418 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 418 then wireAt i else 0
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
  | 6 => 48
  | 7 => 678
  | 8 => 549
  | 9 => 23
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xf918602af7bbf898eff5a222ef29d698e85c5468d77b4720d5f02a92d3eb1226cccd6c8aca2c70dec867bfcfc5f2bcc2bfd45b90ba71b891b4dffc9cabbd3e94a47f29c0a30f6cce9f303d6d96dfc8f290f88c028956d8cc87d5cdfa80eede9a80c025518067f172782e74fb727356a66425a81962eafb87625c8c435f20eae7581889a14f154ccb44dfdc1d43968a6b32de056a2a36ace920b0e9061d992a8c1cd9d73d1c560b3419b9fb2b119ec61610e577ac06ad9e2f066520dc015d3544
  | 7, 0 => 0x146ac20b14675938137d159a13525e141302902812e3be4f12b1bff2127fa47612373fbc12344f2212210860120d0f3e11ed677b110a82a01057d59a0f544ec70f2360c70ee8e4150ea00bde0e9bbe830dfd8ba00c7697f70c51f0e90bfbc44d0b20270b0aef37990a91bd830a61ec200a5779500a3ba75e0a3974680975d7d209657e6d08ff05a50894db8b0819a56c079798d60752c675072b8fbc06d3cd0b0693111506702c4b064302cb062a64c906287a7605f4b6be0536ccb80508f76c04c9cdcd04c274a204bc783904b784ae049854cd02e9ed8102af43b60285c8da0145ee08010c7b6f00e3454100ddacaa00d8554d009cca1d006f4674002483ea
  | 7, 1 => 0x28a03c0728727a44283e128926cf67d3265d76572657be7c25fbf88524dbb8c024d9ce6d24d2d63e24b64aa32490f636247d0fd323f4142323a126b023977c0c238c1e28237cdf752351a01d231f235d231151c22303c0fb22cbbd5722901f1221e05ff821aab8b820e5525020c57e8d208cfc25201b7f3d2014f6c6200418631ff036351f8615fe1e502afe1e4bb9171dd37b561caf01861cadccc41c71e4881c1b4f211bf5e1041bbca6341bb5f8361ad7126d1acd78dd1abab8251a7d1fc81a7a907b1931313f190d62d618fa936918780cfb1874ded017bf34b4175808f0174963751727759e16a045db166030cc160187df152e337514be8abf149189b6
  | 7, 2 => 0x41d6f37d41aedeaf4173eeaf3ff50f153fd7371e3fa462ac3f61959f3f4384b93e3769f53e2400eb3db5a0413d7fd1de3d459d153c1464d73be0fc763b8dcaae3a6dfa2b3a15bdcf398eef70398866643976a0a93927368d38fddc8d36ee02383652973f362ac5c035d2ac5935a094a83582d56734ee810e343e2e1c342ef2dd33476c9132c16d40327c845f32607e9c3255b1ab324b965f31a30c973160a5a6313a5c5430e893b330cc821c30be63353067234630166e862fce003c2fab20bf2eecde952e8bd2fe2e51cea52e30869a2e2d98992e0e63d32d3c4e342caedf972c680b9e2bbd11232ba14e5f2b18875c2b03ffa729529a612931c02928c82b42
  | 7, 3 => 0x5d2738d75d2251fb5cbea7345c35b7855c19f3645bd404c65b56835f5b53a92a5aa9b1995a3f1ea55a25d20559fde2ca5991b0c859775ad458ff5b215821f3d6580f9c8b57b36da4577743065756bf36571ac8f056b38935560b054655e5f96d55cf1240555b6abc54f0ea985476faa35442c4755422d80d53f4d42853877f1852ffcd5b52f635d4529eb81252286dc151fa356a51f84f4f508cb8124f7882a24e4f973e4d65dc454cdeec904cd089404bf060da4be2eb4c4bc24e1c4b0b215c4acb698b496804224803ee5847518ffe462bf693458e0e1045553f884543405244eb0c73446036eb444e344d43c02be143a04d084238d4a8422c28b841dca50e
  | 7, 4 => 0x719899b97188028c715faa2e6feafa706f4ed3d16eaed9536e7d7d3d6e295eb96de78ef06da50fba6d97da976c8448876c37439b6c0ef7276bfb4b7e6b9f19b56b72a6146b0f69a26af39715690244c168c920746889e0736880bd9d68493ead68195819681828b06810f87c680d38bc67ba188f679e9220679287cf67886c836770f194673ef01566c882a0669d7bca6604f7c46602d47964e7d4c564e4a61b6424383363e67dd563e0daa363d7187c63b3586e62d1bbfe62ccf2c461d1e1fc61b2090b6105ed176101f15c60ad96c66073d7435f57bf115f4ccf1d5ef28c9d5ee1b02f5e0501665dfd2e695dfc1d035ddd122b5dd1ec855d8b50955d448e25
  | 7, 5 => 0x8a6c67b38a02c0ee89a81592896d434e889abdb488100a5d880948ff864f6fe9842ce8478411c8bc83e6ada883e2b03383d5cc5e83bdb7d78395fa12836a57f883420aeb829bc4ac823aeeab812d36fe80d89b0680295af17ff077797f16c98d7f0d5c5f7e8830077e36f1407e0913087d7f39fa7d4e079d7d3bc4377caee35a7c8e66227c6316e47c35fc257c2c008d7bf5e21c7b2246947a9f789e7a9af9cf79f6d084799058d578af36c178975718771e8ecc769aab27768628ac7664c19b7658443676547652762e75cc760d81ac7567283f746f14e673a2ad45731dec597318b35072b66a12729972dc72562a0c72226be5721be5d971c9719671bb6861
  | 7, 6 => 0xa71f7285a6d67604a67bea5ba4dddfcfa46037bda400d09ea3120dc9a2d4b0bba27da279a17419bfa023587f9ef5815a9ef135449ee8402f9e5b78069d94ea5e9d693aad9d1992669d16f8909d09b6859c1267809bab27c59b8fb2109b3bcf879b02a3d69a53094c9a3a2cdd99d39a8b99c2e0bf998079ce993a6305991a769d979656a2964f252a955aa24e950e478c94d077fd9487dfc69254013c91c827d0919a97cf9110daea90faa97290c0102f901edd428fcb74758faa386b8f212ce38f0ac03a8e1bccad8deb1aab8dc0fb368d4c72af8d31ab898d0962348c5bedf68c492e8e8befe1b18bea85a18be421fe8b7174458b02c9b08afb01f28ad60a1f
  | 7, 7 => 0xbed35d5dbe2ad96ebda6d551bd816734bd7b3ee4bd67066dbd482c64bd343ab3bd0f724abc6cb3e9bc62989dbc42ac35bbc864ccbbacd4a2bb77a7e4babe8c3aba28122bb98de3f4b966b376b89c9b0fb89a4bd5b7ae08a2b7a1f54db777c4cfb7599c14b739b4d9b6c11026b62bb33ab5c72fceb4f05d68b3e0c6e7b3dc40a1b3a760c3b398956eb2df2d80b2b73e45b2ab3aa7b1aaa775b1935d20b17be717b14d27d4b096b845afeeef04af716426ae42d19aadc0bf04ada54cd5ad7f21a5ac65e7a8ac2c6002abbbaa1bab96218aab951a5aab933007ab88b128ab4a57d0a9cc75e1a9873909a9430d46a93de178a8e3c21ea84c7657a7b400a6a76b286f
  | 7, 8 => 0xd4f9c91cd4a41cafd3beedddd39d0fdcd3984e2ad2239776d1f036bad168923cd0e8f49ccfd9e847cfb91ec9cfb41cb4cf7aae8acf1008b0cebd4ff2ce85770ace1efd4ace0af198cd679067cd3d5fe9cc493475cbedf5bbcb64243acae83bddca5cb037ca2bc237ca0578e5ca024060c9f03592c92ddc4bc909674cc871f6cbc861f688c7e14d11c627700cc61e73d1c5fce653c57678aac55a2346c5321e52c4f0cb8fc47e3942c4552337c439c78cc3f6374ac39d3cfbc313fc70c25696b2c227d23ec21db6f2c1ef4465c18604b2c1816788c1609695c15ab574c158cb21c132c639c1275bc5c10ff2eac082a4b8c041c7fec03691f8bf3a9d18bf36b73b
  | 7, 9 => 0xee232b98ec319ce4eba62559eb7388ebeb5b6847eb502601eb1b9117eaf38a52ead661aceab87239e95de944e8d49d57e804970ae7e1bd1ee772088ce6d02b6de668c321e5fdd998e5eb0704e5d309aae56d3d5be4ae3a4ae482eb0ce453c108e3d08cb2e2269ec9e20e9720e11b01c6e0f8803fe0d92635e0cf0ae9dfe41a30dfc332e7de0c226bdd1950dedd191330dc9f5b07dc8ee90edc31a644dc2f9540dc1e7956dc185a64dbc2816ddba99926db126aabdab666a9d9e945bed9c529f5d9541a87d8c02ba6d7b762f6d786c149d74b9fccd72631afd723b091d7081d77d6ecf6dfd6dac6d3d670a0d3d66adc9dd621e117d6076318d58b596ad582a74b
  | 7, 10 => 0xffdf9f6aff6babe3ff68985bff56714eff10c409fed01455fea8ae78fd3b8b21fd1e2335fcef2995fc7bcbd9fc09642efb3400ebfaebec65fa73d564f93ef3d4f906bdb1f85763bff7aedcd5f72cb833f6be1b59f6819ca5f64e45d9f5aa601df53ae9b1f51d45bdf4eb92e3f4b52652f473714bf4668ef8f3c3f0e4f29d48ebf264f621f0efa983f0a226bdf007e2e5eed2b9b3eec41471
  | 8, 0 => 0x13fb9da313f182571398ef50133beb4813172ba71306919e127e08431212504611f56dd811aa665d11337061100ddd370fd78a7a0f597a970f5790440f3fa5900f3ad1d20f2555520f0eb80d0ebc67fb0e0815b50dd52f760dcb36fc0cf90b1c0c96cc030c773f860c0d30c80adca4e30abeb7b10ab35a530a7b81a90a7084620a6e173a0a4627ff0a39349c0a332f510a2c156509362f25090539cd089092cb0833f08107db97c8074f616d06f85203069910f8068a022605dedabf053879fc04d92638048b09aa0455b2390449746d030b9f2e02b2e7c002aad2c5029f3d0302364b0c0207384501dbcf0801203cb500e34df100ddf2a30028e6e600274461
  | 8, 1 => 0x3517af4534f2412834b61b21342fa729340a2dc333fa8a6f3281b02f321af59831cf51d531a90883304d10ac2efb36e42ee480802e5ad0f42d964cd22d616a342d194d4a2c76797b2b7606152adb030f2a709c152a4383fa2a03bd0c29c14690298a64c92946da27292cd5a028f77bf62770017727335ae8264ef7d72629e4ba25c7729b254a64ef24ebbc022406283b23511c7e2337f35b22cbe4a522a83ace224ab5592192b39b20e76f15207f55311f6c42e51f598dcd1dedaf2f1c4f9d401c4397801bfa5e071b7a5e6c1b23c1681afe2ed51aea0a4d1a19358c18f6971718d249fc1884162217d0b1b817beeb921795e897165c071915ecdf7b143b447a
  | 8, 2 => 0x5169f3c25146eedb4fb656414f47666b4f3dc68f4f23b3f54ddd2f934d654bd94c976bcf4c197ce34beff0934b8bd0864b68370a4982a83a493fdda9490f85aa48729a8747aa86504732c7a14719203d465f8381460f732745c4a49d455186bb4518904744bce07c43007ac44273a13c4231548841a5e6104127055141063c8740fbaa51404f1c0b3ff68f7c3f22939f3ef803273e95daab3e26646d3d79f0be3d5b38783d4653de3d421e443cecc7523ceb48163c82caf53bef7fd43b6203c23ac240543a909cad3a5d6d8d39b58883378e462f37839df3375cae6737599ab236b8da2f36703f89360b263135a63ddb357b370535758c3a353ad8eb351f28e7
  | 8, 3 => 0x6fc605806f18262b6efb5b9c6def1a866dc9ac696d9071996caaddd26c3fb0cc6c2af9786c21c35c6be59fe46ad2bbe869dfb634698745fb696c7d4d687be4eb686b79bd67c38335679d2e7c6718f764670c27f9668492776673a3f365a07173659bd6d4658d4dec650d0185640b0b2163e0daa3637cf86f632cf89861ea5a3f619d587e611f4c95610435b360e283725ffebdc45fd157055f0070025ec4e5225d9313835d16d8ca5cd9d4965c99a7b05c2fe5c95b642e405ad63cb15abc8ed05a07587a59e10fc759d44cdb583fe4dd57fe302e57fc45db57b36da45709eed657071c3856f6dacc55802c5955432b30547a381d53af9a6d5259d3f6520cb618
  | 8, 4 => 0x897f98c8891d8b73890870db89002969887d9a7e878f7c00878bfb7785096e75847d64f584515c6283f51b85835820f582af41db8269d1828245fc6c81c436db80bf2f29805cdfa18059a252800163fe7fd0a08c7f4e6f717f3218677e66cd0b7e22d36f7d7af2fe7cd1c3137c5139427bf5a68f7b2665c67b0410d47a74076c7a73dcc57a72d5957a32246e79eed83c79eac4a4796de2c779413ee278bbf1df78684b4e7703944876c6f065769239d8767fbeac7610422375a338447583527675001a6b74b531aa7433b9e77432ac4a74202eff73f2d57473c806ee72de8bd97265fc27724be98d723112c2716e180b7159e1636ffb47d66ff842d26fe334a9
  | 8, 5 => 0xac36fad4ac0707d9ac03c689abd1ae2faa8f5ebaa9dcb0daa9873909a854886da8249728a787170ba7451c10a7325707a5131d6fa445f1fca443ceb6a390573ea381d7eaa2bcd0bba2801d8da250b03a9f796eda9f7083209f665d639e6b37349d9b0b2d9d88b8ae9d7dd3be9d74f3089c8387569c2db8489b3bcf879af4a6149a24df7599ef25fd98cdf0cd98a02c33980b9786971b0b0c971576b395cf9faa95a5e4029575775e94964da393ed392e92239134916cbbed9117501e90bdf752904481bd8fd5b8278f532f108ed83cbc8dbb17a38d8d8c8c8d7050208d6196138ca08ee28c564a1f8bd5dd3d8b44b64e8af104c38aebb8cd8ac9c9408abc432d
  | 8, 6 => 0xcb0bf4d2cad798a1caada87dca61dc07c9d63b18c88e04d1c8200e9bc7b2b977c78ef939c74fc98cc6961c3bc665ab70c5abd254c57678aac541960cc401c7bcc3c94e1ec35c2706c31a71ffc28895cfc23db30dc1c961a3c1a17268c174ce48c0847af0bf932072bf6ba5fcbeaa9bedbe46a967be3cff8dbda79e73bd29a123bca76cc7bc493651bbe65413bb57e24fbb314856ba84f501ba6412eaba5dd02cba193071b94a71c2b91fb8a3b917cd8fb8d96746b87c35b6b7304f88b6b87180b5f3d32ab3a73663b29d1a79b270e6dfb1835a13b12b8a76b1209a82b0ba412eb074c118afe6373aafb0dd90af18598aaec60e88ae13f666ade478c5ac905a35
  | 8, 7 => 0xed407379ed235708ec49cb77ec02065ceb937f53ea1cb7a9e9ece1f0e955a311e90c618ae857eb01e7b46f4be7484ecae6c9add1e6b6c017e646e807e642a797e5b9d19ce59bb07ae4f1973be48b24f7e2b31bb3e293db94e1daa23be052c65fdfdc66f4df3590d5dd4e61d9dcdb46dbdc6d9039dc400327da67937eda3e4308d9ce1a0cd965f631d8a178c2d8a058a1d85ec19bd702bf77d6069045d4029aa7d3803890d3261dd9d2ffd68cd2ef3c3dd2cc32a8d220727dd14d2c02d12c9509d0a58c92d0a04b2ccfa4cb5dcf2bfc21cf1e1ca8cee4c0d7ce88a557cdfdc547cd8669b3cd75390ecd087d4bccf611f9ccc2315bccaea0ebcb56e80ccb4cccc0
  | 8, 8 => 0xff4ee851fe4a5a22fe02d276fdcbb131fd7c02acfc481500fc1715cdfb8c9ad2fb7f6cb6fa8ae9a3f9cf5244f8213c27f7e6f7f4f7e43a7df6b1a46cf60d202bf5fca222f589f083f4ea3e47f4d53b27f4c26ffbf4a87c20f412b20ef3481209f2d2750bf1f723e4f1c13b9ff16dda4df110d2ecf0ed0e96f0cb414af0c94cbff09d6ea6f02010b5ef86a911ef56e089ee7ae469
  | 9, 0 => 0xfbb07c3fd292fa8ecbc2a3a1c439c78cbe137c31b2f317faac905a35a31aba40a11191f49222e7707b9511f56aa615616992b6f763e0daa35c4f4d0e5c19f364586cdc5d475dbbe83dd5d1c12eaf1240227957f715d5932113753dcd
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x622286a1803500a310c0004621a860000048d4200c21004a98000194304805b04012a60000200d4200621aa6a180000d431080000071a840000018d4200e21aa6a180000c5210804008c1a840000650c120100328609008000000000800000000001a310d4300e21aa6a18000194304804000000000600028d42000032860900b1012350c0000011a840000430c4200401906a1800008425480500621a860000650c1201
  | 6, 1 => 0xc21004a98000000000009b04012a60000650c1201001a86210000194304807084012a60000650c12016c1004a98000194304804004212a40394210c13010032860900800d5350803084012a600d820095300
  | 7, 0 => 0x6a080800d5350800002c81c40000068d4200000000000200000350404002c81c40000310d420000212091000000001840400001082020003880200000000708080000038400002ca2840000000000040002a40100000000284040000000000004500a200000000b08080000350400000520a4000000000004000000000100000000008000000c2020000000000000048a10000000000010004000c4000003806200
  | 7, 1 => 0x508080000000000008aa28400000001610000014621000000e05880000ca18240200310d42000000007080800000000000000000000000380620000000000020005903880000421824020006880200000046210000000210404000710040000601152000001c4210080000000010000700c4000000006101000000000000000000008008621a400000640e2000002486900000d815480000001822020000000001
  | 7, 2 => 0x1806090000000038404000018220200600952000000000000000d5350800008a80440000000000020001c0910000000038404008081c40000600852000001c0310000080048800000a8244000005914200003286290000000000004000b0144000000000001000000000000105058800000a828400006011520000000000010001a21080400001082020004806200002020310000016008800000010820200000c1101
  | 7, 3 => 0x1c621000000625480000000000000000000000000000b08080000048404000a828400002001220000000090808000000001000001082020003812200002024010000000000004000000000800200062000022a8a10000000210404006c00c40000000d410100000070808001902880000000000040020095200000006088080000000000000000000000000d41010022a0510000000210404000002c2020000000002
  | 7, 4 => 0x6a08080000310400000d1004000000000004001886a10000002310800000c81440000200c42000000000002000000484040000000008000481620000000070808000000001000c021240000000000000000000000000000000000000000000006510d2000001c4a9000000000000800000000080021012201000b280100000590388000000000008000000000100000000008000e200800008621a4000031016200
  | 7, 5 => 0x420808000001840400c012a4000000084101001aa6a10000000000010008aa28400000381220000000090808000000001000000000020000000000000000000200000018404004019040000038d520000202091000011825480000001822020001812200000000000100195038800004212a40200200952000022a0b1000000a310800006a80c40000000c110100310869000000004840000000000000000000004
  | 7, 6 => 0x80180424800004a12a400000008410100000000008000e018800000000000800310d42000032a0710000000210404000912a400006510d200001880b1000000000001000001822020046095200000000000200000038404004002440000048c4200000320510000000028404000000000400354d4200000006a0800000202880000401aa4000000000004001004a9000000000000000000000080000000002
  | 7, 7 => 0x10000000000200000000000000000000000c4434800000000000400000161010000000002000d5048800000102c40000038022000022803100000002104040000000000000280620000212621000000003840000621a84000000000004001b02a900000d8254800004c08240000000121010030086900001803248000000000008000000000200004031000018843480000000000000000000004
  | 7, 8 => 0x200000304404004012a400002000a2000010082900000000000080060182400000000e101000006a0800000000001000000000000000000002000046a10000055028800000000000000650c1201000006088080109420800000000000200600852000001c401000000003840400072284000015402200000006a0808000a058800008c12a40000000841010001c051000000021040400000000080003905200
  | 7, 9 => 0x80000350404002ca0040000650c1200000b28a100000590388000042908402004310d2000002c0310000000210404000718840000204802000002a6210000195028800000000000800620c1200000000000200118054800000a82840000450d4200001926410000000000000000010820200360062000000009080800002104040000024200002011420000232071000000000000400051a8400000080a200
  | 7, 10 => 0x140910000016200800000000000800000841010020a091000011503880000621a8400003609520000000000020005903880000010244000015416200000000000100019028800004a12a4000003812200001006210000000210404008c01c40000038c42000022a0310000180434800000702c4000000000001000000708080101400800008c9004000000000002003280710000000000008002c81c4000000000002
  | 7, 11 => 0x350404000000000000424022000032860900800c03048000000000004000000e10000202801000009800880000000000080045480200003004290000184254800000002420200425082000023205100000000000100000000002000281620000100641000000000000800000000080000000004002304a900000000000080000000002000001210100000000010000205880000001a82020000016100
  | 7, 12 => 0x1284a9000000000000400000000040000000004003286090080059400800000b024400006510d200000000b0800000a434800000002420200038c4200000000000200000000004000000000000610d52000032860900800150508000000000002000000000400212051000000243480000001a8200000000000400024621000000000001000809884000000000002001b0031000000000000400000000000000080100
  | 7, 13 => 0x70808010d05880000c022a4000000000002000000000200080320800008482c400000380a200000006088080015028800000001c20200038022000032a4010000000000000006212a400000540220000000000000000a018800002ca284000000080100001b02a900000d8254800008c02a400000000000100130209000018032480000000000000045412200000320510000080310800000100c400006210d200
  | 7, 14 => 0x2048800000302c400000380620000000000020000043040000000000040020480200000000000000188304800000d10040000310122000000000002000c9320800000000000800650c1201000000000100000350404006a98840000210c820100100051000000002840400ca192400000380a200002300a900000000000000000000008006110d200000004208080000000010000000c2020003802200
  | 7, 15 => 0x1b04a900000981048000001024400000000610100300649000005503880000808044000000000000000000000000006350800000100c400006210d200000000000100000000000004000c400002509520000000000000000000000000c021a40000000121000001c0b1000010140080000000142020002812200000000000000015058800002c81c400002100a20100000000020019443480000000000080000000002
  | 7, 16 => 0x212841000000e310800002a90040000000000020001c05100000000584000000000004000000000200000050808000000000800001a82020000000000000000000000059038800000000000400000000020001c6a1000000e00880000000142020002812200000000000000000028404004002c40000000161010001c4010000101028800000702c400001640e200000140310000000000000006c0aa400001640e200
  | 7, 17 => 0x8120080000c41824000000000001000144a9000000000001000000000080004806200001926410000181210804000112a40000650c12010022862100000000000040040014400004551420000328609008000a310800000002c2020004816200000000908000000210404002c81c40000200d4200000344010000002310800000000000800000d4100000004208080084058804004c0044000060109200
  | 7, 18 => 0x1906a1000001902880000011aa400002640e20000000050808018043480000001082020000000004000000000000055048800000702c4000000000002000000000000000058404002c81c4000000016101003004a90000000018404006a9a8400006510d200000240b1000000005840400070244000000084101002020b100000000000040000000004000000000400000000000000605880000000000020000000002
  | 7, 19 => 0x200098008800000721a400006011520000000000000011531080000000000080000006101003008490000000000010000b12a400000000000100000000000010903880000000000080000000000000000000100000000010000321a400000640a20000000000000000a048800004002c40000000000040002c6210000109018800002ca284000000000004001aa051000001235080000010244000020012200
  | 7, 20 => 0x1004a90000180254800000701440000000000000032a071000001503880000000000040000000002000240b1000000e00880000c882c40000000000020001c0310000000000010000b1aa40000000000010002a0310000000000010000000000800000000010000042080800000000080000000000002010d200000000000100000000010000002c202000000000000212401000000035040400000142020046015200
  | 7, 21 => 0x2c200000000000000004051000018c05880000001082020000905200
  | 8, 0 => 0xb08000000038400000000420000001001000000042880000000000080000000004000000000400000000020000000000400000042000000055100000000708000000028400000000000200000000000000000002000000184000000000004000000000100000640800000035440000000042000000101100000000000200000000008000001c20000000000020000000000000000184000000218200000000a101
  | 8, 1 => 0x6a08000000008400000022a2000000080100000000308000000200400000012a20000001141000000000002000000284000000000008000000000100000808800000020040000001882000000000004000000000000000000004000001c20000000000040000000000800000000000000004200000000000100000848800000005840000000000080000115100000006408000000048400000001c20000000c0100
  | 8, 2 => 0x80880000000484000000000000000000610000000860800000000001000001922000000000001000000108000000200400000000000400000841010000009080000000284000000000002000001610000000000008000035040000000042000000000001000006088000000000000000018220200000151000000007080000003044040000014200000000e101000000000200000000004000002c2020000012101
  | 8, 3 => 0x908000000000004000000000200000c4100000000b080000003544000000100200000000e10000000620800000030040000000000020000109100000008288000000000004000002c2000000002100000000000080000200400000019220000000d51000000009080000000544000000128200000000e10000000000000000000000400000242000000012100000000b080000000544000000000008000000a100
  | 8, 4 => 0x80000038400000000000200000d41000000000000000000000040000182200000000000000000000008000000001000000142000000000004000008288000000000004000002c20000000811000000040880000000384000000000002000000000000000000020000004840000000000000000014100000008008000000048404000002c202000009510000000050800000000000000000000000000016100
  | 8, 5 => 0x800000384000000190200000000a1010000007080000002144000000000000000000000200000070808000010440000000aa20000000061000000003080800000184000000000008000008010000000090800000035440000000000080000000001000000a08000000154400000018a20000000000010000000000000000000000000000002000010810000000400800000000000800000000080000000000
  | 8, 6 => 0x100000038400000000000800000000000000000001000002104040000024200000010d1000000000000000003044040000000004000010c1000000062080000000184000000000004000000e10100000400800000040040000000000020000012100000004008000000000004000001c2000000114100000000108000000000004000021a200000000e10000000050800000003840000000000040000105100
  | 8, 7 => 0x420808000015440000001282000000012100000000000080000000000000000c200000000e100000000a88000000420400000000000200000d5100000004008000000000004000001420000000000000000000000800003244000000000002000011410000000050800000001840000000000000000000001000008408000000008400000002c202000000000100000000000000021040400000042000000000004
  | 8, 8 => 0x800000284000000228200000000e1000000084880000000484040000108202000000000200000000010000041440000001882000000000004000000000200000028404000012a2000000000000000004008000000000010000000c2000000000001000008688000000424400000000000200000c8100000000708000000214400000000c202000008010000000000008000000000800000242000000000001
  | 8, 9 => 0x4008000000314400000000000200000c4100000000b0800000045440000000000080000000001000000000000000000000000000000800000c41000000040080000000000040000014202000008010000000070800000000000800001022000000000000000000908000000000008000002c2000000006101000002088000000000004000002c2000000014100000000000100000200400000000c20000000c4100
  | 8, 10 => 0x8000031040000000000020000012100000000b08080000424400000000c202000000000000000000020000002840000001002000000000004000004a0800000002840000000242000000002100000000b08000000000008000002a200000000000400000000020000000840000000000040000000000000000000100000000000000002c2020000080100000000908000000324400000000000200000c5100
  | 8, 11 => 0x608808000000840000000142000000002100000000000100000038404000000000000000161000000001080000000000040000000004000001610000000000008000000001000000000020000000004000004088000000454400000000000800000c0100000000a0800000004840000000000020000000001000000508000000000010000002420200000000020000000000800000000100000000002000000a101
  | 8, 12 => 0x100000000004000000c200000000000400000860800000035040400000000020000002100000002a880000000184040000000002000010d10000000000008000000001000000000020000000001000000308000000000008000010820200000000020000000001000000000040000000000000001610100000000020000002840000000142000000000000000000000000000000004000018a2000000006100
  | 8, 13 => 0x8a08000000000000000002c20000000801000000000002000000484040000000008000000000400000000008000000000800000000000000000002000000b080000000584000000004200000000e10000000000008000030440000000822000000000001000000000200000058400000001c20000000c4100000000000200000000010000018820000000000000000003080000000284000000202200000000a101
  | 8, 14 => 0x2104040000000000000000a1010000000000800003504000000182200000001610000000000020000025040000001822020000016101000000000200000000008000018820000000000010000007080800000000040000000002000000a10000000808800000000000800000000040000000002000004a880000000584000000004200000000000000000400800000000000400001a82000000002100
  | 8, 15 => 0x2000000384000000024200000000e100000000000200000310400000020a2000000085100000000508000000000008000022a20000000c0100000000000100000000008000000c2000000041100000000508000000210404000002c2000000000001000000908000000310400000000420000000121000000000001000003044040000000008000000e10100000620800000043440000000000040000006100
  | 8, 16 => 0x3080800000000080000024202000001610000000000020000000001000000000040000012100000006088080000028400000000000800000000010000007080800000384000000000000000008010000000050800000000000800000000080000002100000000000080000400400000012a20000000000000000062080000000000040000004200000001610000000090800000000000400000242020000000004
  | 8, 17 => 0x4000004208080000350400000000c2020000108100
  | 9, 0 => 0x4000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000002000000000000000000008000000000400000000000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 1 => checkCutEntry dom_123 roots_123 8 s ws hint
  | 2 => checkCutEntry dom_94 roots_94 6 s ws hint
  | 3 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 4 => checkCutEntry dom_125 roots_125 7 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 9 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 0 = true)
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
private theorem z6_160 : ∀ i, 160 ≤ i → i < 171 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 160 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 171 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160))))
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
private theorem z7_832 : ∀ i, 832 ≤ i → i < 834 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 832 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 834 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)))) (range_split (range_split (range_split z7_208 (range_split z7_224 z7_240)) (range_split z7_256 (range_split z7_272 z7_288))) (range_split (range_split z7_304 (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 z7_400))))) (range_split (range_split (range_split (range_split z7_416 (range_split z7_432 z7_448)) (range_split z7_464 (range_split z7_480 z7_496))) (range_split (range_split z7_512 (range_split z7_528 z7_544)) (range_split (range_split z7_560 z7_576) (range_split z7_592 z7_608)))) (range_split (range_split (range_split z7_624 (range_split z7_640 z7_656)) (range_split (range_split z7_672 z7_688) (range_split z7_704 z7_720))) (range_split (range_split z7_736 (range_split z7_752 z7_768)) (range_split (range_split z7_784 z7_800) (range_split z7_816 z7_832))))))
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
private theorem z8 : ∀ i, 0 ≤ i → i < 560 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112))) (range_split (range_split (range_split z8_128 z8_144) (range_split z8_160 z8_176)) (range_split (range_split z8_192 z8_208) (range_split z8_224 (range_split z8_240 z8_256))))) (range_split (range_split (range_split (range_split z8_272 z8_288) (range_split z8_304 z8_320)) (range_split (range_split z8_336 z8_352) (range_split z8_368 (range_split z8_384 z8_400)))) (range_split (range_split (range_split z8_416 z8_432) (range_split z8_448 z8_464)) (range_split (range_split z8_480 z8_496) (range_split z8_512 (range_split z8_528 z8_544))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 39 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 7 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 39 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282015384633589848089573606247366656 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [6, 11]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [2, 13]⟩, ⟨.or, [12, 14]⟩, ⟨.and, [4, 15]⟩, ⟨.or, [10, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_102230__k11_aux

theorem PEqualNP.Outside.V_meta_102230__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282015384633589848089573606247366656 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282015384633589848089573606247366656 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_102230__k11_aux.upper, PEqualNP.Outside.V_meta_102230__k11_aux.lower⟩
