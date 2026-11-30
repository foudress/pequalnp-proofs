import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_110757__k11_aux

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

def dom_87 : Nat := 0xff00ff0000000000ff00ff
def goal_87 : Nat := 0xe8e8a8a8e8e8a8a80000000000000000e8e8a8a8e8e8a8a80000000000000000
def roots_87 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_118 : Nat := 0x550055005500550055005500550055
def goal_118 : Nat := 0xfcfcf0f0c0c00000fcfc000000000000fcfcf0f0c0c00000fcfc000000000000
def roots_118 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xffe8ffa8ffe8ffa80000000000000000ffe8ffa8ffe8ffa80000000000000000
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xfcfcf8f8e8e8a8a8fcfc000000000000fcfcf8f8e8e8a8a8fcfc000000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfff0fff0ffa0ffa0f0f0000000000000fff0fff0ffa0ffa0f0f0000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffcfff0ffc0ff00fcfc000000000000fffcfff0ffc0ff00fcfc000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffcfff8ffe8ffa8fcfc000000000000fffcfff8ffe8ffa8fcfc000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_87
def pairsG : List (Nat × Nat) := [(3, 67), (5, 69), (7, 71), (19, 83), (21, 85), (22, 86), (23, 87), (65, 67), (65, 69), (66, 67), (68, 69), (70, 71), (70, 86), (81, 83), (81, 85), (82, 83), (82, 86), (84, 85), (84, 86)]
def r1sG : List Nat := [3, 5, 7, 19, 21, 22, 23, 65, 65, 66, 68, 70, 70, 81, 81, 82, 82, 84, 84]
def r2sG : List Nat := [67, 69, 71, 83, 85, 86, 87, 67, 69, 67, 69, 71, 86, 83, 85, 83, 86, 85, 86]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [90509260768579, 89362470945605]
def xsM : List Nat := roots_87.map (· &&& dom_87)
def goalM : Nat := goal_87 &&& dom_87
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xa038f174
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000000000ff0000f000f00000000000f000f0cc00cc0000000000cc00ccaa00aa0000000000aa00aaff00ff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 88 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7e078c38ec669b430effff80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7f078ebaed6ebb577effffff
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_87 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_87 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_87 == dom_87) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_87 goalM u ys) : RunD dom_87 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_87 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_87 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_87 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_87 roots_87 goal_87 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_87 goal_87 := by
    have h0 : isConstB dom_87 goal_87 = false := by decide +kernel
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

end S_87

theorem low_87 : Lower dom_87 roots_87 goal_87 6 := S_87.noCircuit

namespace S_118
def pairsG : List (Nat × Nat) := [(18, 50), (20, 52), (22, 54), (22, 86), (34, 50), (36, 52), (36, 100), (38, 54), (38, 102), (48, 50), (48, 52), (68, 100), (70, 86), (70, 102), (82, 86), (82, 114), (84, 86), (84, 116), (96, 100), (98, 102), (98, 114), (112, 114), (112, 116)]
def r1sG : List Nat := [18, 20, 22, 22, 34, 36, 36, 38, 38, 48, 48, 68, 70, 70, 82, 82, 84, 84, 96, 98, 98, 112, 112]
def r2sG : List Nat := [50, 52, 54, 86, 50, 52, 100, 54, 102, 50, 52, 100, 86, 102, 86, 114, 86, 116, 100, 102, 114, 114, 116]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [123241206527026]
def xsM : List Nat := roots_118.map (· &&& dom_118)
def goalM : Nat := goal_118 &&& dom_118
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xa2c26e8c
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x550055000000000055005500000000aa000000aa000000aa000000aa000140014001400140014001400140014220022002200220022002200220022550055005500550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 119 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7c07f0c78c1e0ce7b8c78cefff800
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7eaff7e7ad7f3df7b9cf9cefff948
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 23 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 23 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_118 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_118 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xcccccccccccccccc0000000000000000cccccccccccccccc, 62)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_118 == dom_118) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_118 goalM u ys) : RunD dom_118 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_118 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_118 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_118 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_118 roots_118 goal_118 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_118 goal_118 := by
    have h0 : isConstB dom_118 goal_118 = false := by decide +kernel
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

end S_118

theorem low_118 : Lower dom_118 roots_118 goal_118 6 := S_118.noCircuit

theorem low_95 : Lower dom_95 roots_95 goal_95 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00ff0000000000ff00ff00, 64, 72)] (by decide +kernel) (by decide +kernel) low_87

namespace S_119
def pairsG : List (Nat × Nat) := [(3, 67), (5, 69), (7, 71), (18, 50), (19, 51), (19, 83), (20, 52), (21, 53), (21, 85), (22, 54), (22, 86), (23, 55), (23, 87), (34, 50), (35, 51), (35, 99), (36, 52), (36, 100), (37, 53), (37, 101), (38, 54), (38, 102), (39, 55), (39, 103), (48, 50), (48, 52), (49, 51), (49, 53), (65, 67), (65, 69), (66, 67), (68, 69), (68, 100), (70, 71), (70, 86), (70, 102), (81, 83), (81, 85), (82, 83), (82, 86), (82, 114), (84, 85), (84, 86), (84, 116), (96, 100), (97, 99), (97, 101), (98, 99), (98, 102), (98, 114), (112, 114), (112, 116), (113, 115), (113, 117)]
def r1sG : List Nat := [3, 5, 7, 18, 19, 19, 20, 21, 21, 22, 22, 23, 23, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 48, 48, 49, 49, 65, 65, 66, 68, 68, 70, 70, 70, 81, 81, 82, 82, 82, 84, 84, 84, 96, 97, 97, 98, 98, 98, 112, 112, 113, 113]
def r2sG : List Nat := [67, 69, 71, 50, 51, 83, 52, 53, 85, 54, 86, 55, 87, 50, 51, 99, 52, 100, 53, 101, 54, 102, 55, 103, 50, 52, 51, 53, 67, 69, 67, 69, 100, 71, 86, 102, 83, 85, 83, 86, 114, 85, 86, 116, 100, 99, 101, 99, 102, 114, 114, 116, 115, 117]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [108105506907186, 90646699722051, 77133707948644, 77065256907350, 124344979567156, 92713063297622, 77452526633797]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 6 => 45
  | 7 => 33
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xfee325e5fcb86c3df116c944eb787581e7adb4d4e422cd46df952a18da2b37cdd52f0985d3ddc970d2e2d68ad1b30fc8d01adeb4c9410d48c6ff8b21c466781dc077cac1b91d70d1b726baddb689c67eb4b96ccea37976129d85a95489b4105985c3903d7fd99f4e7af90c4c79e044d4797031356f50da296bfe2a8468a04e1864980b2962ffda155abe33c854e35e654edae85f4c026c3249d7b28a437697bb3b0fcc941a6e5212135bf4211001225c01d8b31b
  | 7, 0 => 0xfee325e5fe93ff06f8ad5c21f8739231eda32f29e1bfe3c0dcd4d7f1da8dfe87d3ddc970c5580fd0ae8b23179c3a8c3987baa2dc85e85c6379675eb67364ddb36fad8d066c19aef86ad3d4086981f9dd66c2c4d16502e0db64980b2963548af55fbc4a4a5b2202474c026c32292c55cc200bb9b71c990bba15eddc0214543f840c0f5fe5
  | 8, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc00cc00cc00cc00cc00cc00ccaa00aa00aa00aa00aa00aa00aa00aaff00ff0000000000ff00ff00000000ff000000ff000000ff000000ff0000f000f000f000f000f000f000f000f0330033003300330033003300330033ff00ff00ff00ff0000000000000000aa00aa00aa00aa0000000000000000
  | 0, 1 => 0x550055005500550055005500550055fc00fc00fc00fc0000000000000000ff00ff00ff00ff00f000f000f000f0f000f000f000f000000000000000000000ff000000ff000000ff000000ffff00ff00ff00ff00ff000000ff0000ff000000ff00000000000000000000f000f000f000f000f000f000000000
  | 0, 2 => 0xcc008800cc008800cc008800cc0088cc00cc00cc00cc00cc000000cc00000f000f000f000f000f000f000f000faa00aa00aa00aa00ff00ff00ff00ff00000000ff00ff0000000000ff00ffff00cc00ff00cc00ff00cc00ff00cccc000000cc000000cc000000cc00000000000000000000ff00ff00ff00ff
  | 0, 3 => 0xff000000ff000000ff000000000000fc00fc00fc00fc00fc00fc00fc00fcc000c000c000c000c000c000c000c0550055005500550000000000000000ff00f000ff00f000ff00f000ff00f0f0000000f0000000f0000000f00000fc000000fc000000fc000000fc0000f000f000f000f000f0000000f00000
  | 0, 4 => 0xff00ff00aa00aa00ff00ff00aa00aaff00ff00cc00cc00ff00ff00cc00ccff000000f0000000ff000000f00000ff000000cc000000ff000000cc0000ff00ff00ff00ff00cc00cc00cc00cccc00cc00cc00cc0000000000000000cc00cc00cc00cc00cc00cc00000000fa00fa00fa00fa0000000000000000
  | 0, 5 => 0xfa00fa00fa00fa00fa00fa00fa00faff00aa00ff00aa00ff00aa00ff00aaff00ff00ff00ff00aa00aa00aa00aaff00ff00ff00ff00ff00ff00000000ee00ee00ee00ee00ee00ee00ee00eeff00ff00ff000000ff00ff00ff0000ff00ff00f000f000ff00ff00f000f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x1440d6181640510719561031cf4c161431c62c165051031c164040c719361520d118164051031cf61440c608161431822c161440c718e614434718c61431cb040614a0c7189614420718161440c20406
  | 6, 0, 1 => 0x1440e118161440cf08161440c71a0615f0c71816405103182614479d18161440c705c61441d504061031d3040615b68718164051031c061071954c161590c7181614460718161441cf54161440d71816
  | 6, 0, 2 => 0x1441c654161471952c161440c730060c718b4c161650c7181614418254161431cf2c161640c718161440e31a264051031c661031824c164050c718b65101440c76
  | 7, 0, 0 => 0x1440ea1c605c54840c718171440c718b05c01440c718161440da1c605c01431c62c16a451031c605c51038c7181714a1031c605c01440c60816a051031c605c51031c654170051031c101851031c604c79c51031c605e61440c71817
  | 7, 0, 1 => 0x1440c718125c512e0c7181716d1031c605c01031c64c160051031cf058511e0c718171440c718189c04051031c6615b1031c605d01440c718171440c7b0605c510d0c718171440c774605c51031d11817ac51031c605c51031c60817
  | 7, 0, 2 => 0x1441c65416
  | 8, 0, 0 => 0x1440c71816
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 40
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 120 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe073903c3f8f7060303cccd9b7ffc0003fff8003c0ff00f001ff800383e03fc7f1bc7e31bf0f01c2ffffffc00000030603030000000
  | 0, 1 => 0x3e7f3f0ccc992038fcfc0000000ffffffc3fc7f1800e0f800000000fc03fc3ff801ffffffff001ff8f03fc00000000000e0f80ff0000
  | 0, 2 => 0x700030378f4381ce40001e38ffc7c1fc0380e7060303fffffff003fffc0007ffff8ffe4ff0fffd000700000078e0000000fffffff
  | 0, 3 => 0xf03fc03c00000038fcfc0ffffff00003803c07810f9fcfc0000000f03ffe3ffc7ff800e0000001fc0003f0000007fe000e0f80001fc0
  | 0, 4 => 0xffc0c0ffffe6dfff1ce4ffffe3df038003c007f03c01c00f001e38ffffffc3c3f8f4381ce400000000e073903c3800306e3fb0000000
  | 0, 5 => 0x306e3fbcffdff7f1bfc0ff337fffffffffcccd9b7ffffffffff80033e1fe7cfcffbfffffc03fffffe3ffe0f8fffffc6
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5e977957c3f8f70e272fcccd9b7ffe4243fffab63e0ff40f557ff8a57abeabfc7f1a85a21aa0f01c2ffffffc2aa549f0e272f0889127
  | 0, 1 => 0x3c76340ccc9923ffffff0aa9527ffffffebfe7f9e95eafa0aa150607c02fc2aa001fffffffffffffff83fd00000548295eafaaff1fc6
  | 0, 2 => 0x5a97595743f8f57a5de55f0fe3d5a8541540380e70e272ffddfbff001bdbc000549ffaffe5ff5fffd5817501541f8e0000000f556ad8
  | 0, 3 => 0xf83fd03d55ffe3fffffffffffff04123803c07810f1d8d00220400fd7ffebffdfffa80ea40a551fc0f83fd03d55ffe295eafaaff1fc6
  | 0, 4 => 0xffedefffffefffffddf5ffffefdf83e903d55ff63e0dd40f557ef8ffffffd7ebfcfd7a5de50a094255e977957c3f8f79fefff0aa9527
  | 0, 5 => 0x39fefffeffdff7fbbfdbff77ffffffffffceeddb7ffffffffffffff7e7fefdfcffbffffff43fffffe3fffafafffffde
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 47 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 47 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 47 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 47 then wireAt i else 0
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
  | 6 => 24
  | 7 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xfa3cc45cf610c9ebedbd8510eda32f29ec4a942ee1d11418e1bfe3c0d66fe95ad20785f6c1245bdeb73a2bf3b29fc0b0a7844403a26530749b19da838f4cbc8c84eb15407763797b66c2c4d15fce0b352fb2994c235584151d7f12381c990bba
  | 7, 0 => 0xfdf919b2e37a9bc3b99b7f08b81bd132b16773e6ab989b5c92f883ab8381e5777fb503087ec2570e0e7a6fca
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x10ca92
  | 7, 0 => 0x3d
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 1 => checkCutEntry dom_87 roots_87 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_87 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_119 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_119 goalM u ys) : RunD dom_119 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_119 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 45 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 32 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 45 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 33 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 33 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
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
  scr dom_119 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_119 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_119 roots_119 goal_119 9 := by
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

theorem low_119 : Lower dom_119 roots_119 goal_119 9 := S_119.noCircuit

namespace S_125
def pairsG : List (Nat × Nat) := [(5, 69), (8, 72), (9, 73), (12, 76), (13, 77), (20, 52), (21, 53), (21, 85), (24, 88), (25, 89), (28, 60), (28, 92), (29, 61), (29, 93), (36, 52), (36, 100), (37, 53), (37, 101), (40, 104), (41, 105), (44, 60), (44, 108), (45, 61), (45, 109), (48, 52), (49, 53), (56, 60), (56, 120), (57, 61), (57, 121), (64, 72), (65, 69), (65, 73), (68, 69), (68, 76), (68, 100), (80, 88), (81, 85), (81, 89), (84, 85), (84, 92), (84, 116), (96, 100), (96, 104), (97, 101), (97, 105), (112, 116), (112, 120), (113, 117), (113, 121)]
def r1sG : List Nat := [5, 8, 9, 12, 13, 20, 21, 21, 24, 25, 28, 28, 29, 29, 36, 36, 37, 37, 40, 41, 44, 44, 45, 45, 48, 49, 56, 56, 57, 57, 64, 65, 65, 68, 68, 68, 80, 81, 81, 84, 84, 84, 96, 96, 97, 97, 112, 112, 113, 113]
def r2sG : List Nat := [69, 72, 73, 76, 77, 52, 53, 85, 88, 89, 60, 92, 61, 93, 52, 100, 53, 101, 104, 105, 60, 108, 61, 109, 52, 53, 60, 120, 61, 121, 72, 69, 73, 69, 76, 100, 88, 85, 89, 85, 92, 116, 100, 104, 101, 105, 116, 120, 117, 121]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [92552740227172, 124370327717957, 92552741336164]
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
  | 0, 0 => 0xff000ffff0003c3f03f003fe000000f3f0fc78038e00f3fcf9cc186cb2ccb57ffffc0000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff820ffff5183c3f03f517fe0aa555f3f0fc7957ae97f3fcf9cc38ecb2ccb57ffffe8aeab9f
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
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
def pairsG : List (Nat × Nat) := [(8, 72), (10, 74), (12, 76), (14, 78), (18, 50), (20, 52), (22, 54), (22, 86), (24, 88), (26, 58), (26, 90), (28, 60), (28, 92), (30, 62), (30, 94), (34, 50), (36, 52), (36, 100), (38, 54), (38, 102), (40, 104), (42, 58), (42, 106), (44, 60), (44, 108), (46, 62), (46, 110), (48, 50), (48, 52), (56, 58), (56, 60), (56, 120), (64, 72), (66, 74), (68, 76), (68, 100), (70, 78), (70, 86), (70, 102), (80, 88), (82, 86), (82, 90), (82, 114), (84, 86), (84, 92), (84, 116), (96, 100), (96, 104), (98, 102), (98, 106), (98, 114), (112, 114), (112, 116), (112, 120)]
def r1sG : List Nat := [8, 10, 12, 14, 18, 20, 22, 22, 24, 26, 26, 28, 28, 30, 30, 34, 36, 36, 38, 38, 40, 42, 42, 44, 44, 46, 46, 48, 48, 56, 56, 56, 64, 66, 68, 68, 70, 70, 70, 80, 82, 82, 82, 84, 84, 84, 96, 96, 98, 98, 98, 112, 112, 112]
def r2sG : List Nat := [72, 74, 76, 78, 50, 52, 54, 86, 88, 58, 90, 60, 92, 62, 94, 50, 52, 100, 54, 102, 104, 58, 106, 60, 108, 62, 110, 50, 52, 58, 60, 120, 72, 74, 76, 100, 78, 86, 102, 88, 86, 90, 114, 86, 92, 116, 100, 104, 102, 106, 114, 114, 116, 120]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [123241206527026, 107950650968164, 77095441281622, 92712106996310, 41877111202866, 92488768571478, 77163889051748, 61702881554996]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 9
  | 6 => 74
  | 7 => 39
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xefd1510ae11e374cda2062cdc5867dea585027a34ba9ea914b9a88a53fab157116bc315a
  | 6, 0 => 0xd3864eabd37497c9cfcc128ccf097fc5cbfa0de6c9dcc0d1bd79160cbd6a906fb9965a73b6213bcdaffe837badb1ba19abe7c392a419e321a1ad70199cefd9f09c47d345995690ca941b813090e8d0e18e2ce43a8d5c9d228bcd310f8870eb768329b9df78a8109f7829dace77c76deb74da41bc718be26f6d8128256806fd8b66e4770a6554d6105e9aa0925de930955ce13a795a0c8e9359c88df755b4e5c352bfc12f5204903b4900c2cb427ffe9d365b9890313480692f2285752eee3eef2cc3c19829bc494728dd5a3c265af55b24ddc689233de51b20b6c2f51e7f40b41c041e2e194f897817564313139df4ce0bd32a630b71a2b90794ed700114de3f
  | 6, 1 => 0xfdfd1678f8bc6304f7f4fd23ef1d8f74ee5d262be6641d04e630d416e1b66dece0379701d53f521e
  | 7, 0 => 0xffa47019fb022fceef1d8f74dd5a9d66d37497c9ce630649ce5d6c26caad8994c9dcc0d1c4b9451abe7047f6afb03a389f0900429eb586be9ea5623e9629d1cc91edaff88ed503768a8e20287d93125077c76deb7435522363fab46e635d6ed160b05f565f4485974900c2cb45cf79b544996c48407e18383b20f4e13960d27e34e3af23313480692faee1db2ebb9d35183a16db17d70c3014e06d24
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa000000000000aaaa00000000000141414141414000014141414141400002222222222222222222222222222222255550000555500005555000055550000aa00aa00aa00aa00aa00aa00aa00aa0141414140000000014141414000000002222222220202020222222222020202055555555555555550000000000000000
  | 0, 1 => 0xa0a0a0a080808080a0a0a0a08080808111111110000000011111111000000002aaaaaaa800000002aaaaaaa80000000505050505050505050500000505000008888000088880000888800008888000155554140000000015555414000000002828000028280000282800002828000055550000505000005555000050500000
  | 0, 2 => 0x2222222222222222222222222222222355555555555555555555555400000002aaaaaaa80000000000000000000000055555555000000005555000000000000a8a8000088880000a8a800008888000141414141414141414141414141414142a2a2a2a000000002a2a2a2a0000000040404040404040404040404040404040
  | 0, 3 => 0xaaaa0000aaaa0000000000000000000111115555111155551111555511115556222222222222222222200002222000000550055005500550055005500550055aa00aa00aa00aa000000000000000001555400015554000155540000000000000002aaa80002aaa80002aaa80002aaa80000000000000005555555555555555
  | 0, 4 => 0xaa00aa00aa00aa00aaaaaaaaaaaaaaab5555111155551111555511115555111222220202222202022222020222220200505050505050505050505050505050500000000aaaaaaaa00000000aaaaaaab11111111111000011111111111100002828282828282828000000000000000055555555555555555555000055550000
  | 0, 5 => 0xa8a8a8a888888888a8a8a8a88888888844440000444400004444000044440002aaaaaaaa82828282aaaaaaaa828282844444444444444444444444400000000aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a155555555111111115555555511111112aaa8000222200002aaa80002222000050505050505050505050505000000000
  | 0, 6 => 0x888888888888888800000000000000011111100111111001111110011111100002a802a802a802a800000000000000055555555555555555050505050505050a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a951500001515000015150000151500002aaaaaaaaaaa80002aaaaaaaaaaa800055505550555055500000000000000000
  | 0, 7 => 0xaaaaaaaaaaaaaaaaaa00aa00aa00aa0155555555540154015555555554015402aa82aa82aa82aa82aa82aa82aa82aa855555500555555005555550055555500aa88aa88aa88aa88aa88aa88aa88aa8844455554444555544445555444455556aa82aa82a802a802aa82aa82a802a8055555555555555554444444444444444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x140d22c053434d201440d140051033ce014d0cc2c0528324501480c214051c318501440c20405
  | 6, 0, 0 => 0x40c592301803440d2040600d1034a201803444856e16004503485018060d0d2159600d8034857d803440d2780600d10349d01802840d2140600d1122dc018035215901b600d683485018034348b64060183440d25d805840d21556
  | 6, 0, 1 => 0xd103185018060d10348b600d203485018011215c8c0600d1c348b01809cd112140600d98348b018034448b01b60040d148501800d21598c060183440d215803440d294060040d25e301803440d22c0601834448571803600d22c06
  | 6, 0, 2 => 0x44858c06d803434892c060040d22e301803440d2b80602760d11215803440cc140600d1033c501803440d7900602d10308501803440d2b00600dac324501801034858c0602a10348e01803690d214060183444856d803440e81406
  | 6, 0, 3 => 0xd1034b601803440d25c0600d112140d5803440f4161600d103cd001803440c590063440c214085c0343c92140600d1125dc0180c470d2140600d10591c018034349764060181034858d80343164640600d103485c1803440ef4806
  | 6, 0, 4 => 0x183440c5918034349e640600d1125c06d80343485640600d1059006d803440d2e80600d1032e40180344e52140600d1034b8dd8035215c6406
  | 7, 0, 0 => 0x37c10348501cd1034855c073440d215001c060d103485636b10348501cd103cd214073440d215901ea3440d2140700d1121406d963440d2140700d10348b018d10348503773440d214e01cd13b0d214073440f448501c03440d21406
  | 7, 0, 1 => 0x3440d216301c03440c5900660d10348501cd1034852c073440d214055cd13f0d214073440d21407dfe3440d21407b4d10348501cd1070d2140736610348501cd10348214073440d214085c01034858c06344f4348501cd8040d21407
  | 7, 0, 2 => 0xd103485900700d11215c01803434856406c4d10348501c03440d25c063440d224501cd1034b81407
  | 8, 0, 0 => 0x3440d21406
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
  | 0, 0 => 0xe00003e000000003800078f78e01c1dc819b39b6b83f80f8007ff00000039fc1fc3c00000078f00001c01c019b38323fffff00000000
  | 0, 1 => 0x1c01e3d832070000066c8000ff0003fffe00000387c000078e0001c0000019b4380000ff8f000000e0000001e38383800f80078e0
  | 0, 2 => 0xe3e237e64c6497fffffffff8000ff000000000003fc000f8000000001c0000019b400387c078f78ec1c00001fbe000000070060c60c8
  | 0, 3 => 0xe0fe00000000007c77f07ffe6df1c1dc800019b43fffff180f80f00000000000000383f80f80000001f01fc1ffe003c00000ffffffff
  | 0, 4 => 0x3fffffffff3ff2fe6cfffa001dc018319b63fc783f870871300fffc0001fffc70700066ce6d000e1f000000003ffffff8007ff0
  | 0, 5 => 0x1c1dc81fbf9b6b83880f8001920ffe1f3ffffe3b070772066c8000e0fff3fe3dfff3fc772ffffe6dae01c03e0019b400387c078f0000
  | 0, 6 => 0x1c1dc80000000000700066066dafffffc00000003fffff078f78ec1cfdf81fbffbf803f0000007ef0fffe03ffffffc00387c00000000
  | 0, 7 => 0xffffff9fc1fc3ffc000ffffff0f00e1f39ffdffbf83f80fff07fff1c1dcb9ff3ff7fff8ffffff992f0000039ffdfc3ffffff066ce6da
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf09003ea96a9c117968578f78e03c3dc8b9b39b6bc3fa0faa5fff08a4a5f9fc1fc3d16048578f28603c35c0b9b38b63fffff855a558f
  | 0, 1 => 0x45a5e15e3da3a0f04402e6ca250ff9123fffea9c11797c578f78ec303c80a8939b43d6448ffafaa7040e4814a15e383c3d20faa5faf0
  | 0, 2 => 0xc3c237464c6497fffffffffffffff912215680003fe448ffffaa7070bc81ea97bbc11797c578f78ec7d9121ffbea9c010970060c60c8
  | 0, 3 => 0xf0fe8200015600fcf7f2f7ee6df3c3dc8b9b39b69d6d68180f80f08a4a5e1541543fc3fa0faa5fff00f017c1568003c000007aa5aa70
  | 0, 4 => 0x8a4a5fffd7fdfff3ff2feedfffa343dc0b8b39b62e8683a8708713006edc0001563cf0f602e6ce6d045e5f014294233fffffffffffff
  | 0, 5 => 0x7dbde9ffbfbbeb03080d0811920fff5f3ffffebf0f0f722e6ce6daf5fff3febffff3fef7affffeefaf0bc83ea97bbc11797c578f78ec
  | 0, 6 => 0x3c3dc811211228e0f322e64e6da75b5a000280203fffffd7df7def7dfdf9ffbffbf9c3f207aa5fef0ffffa3ffffffc33fbff855a558f
  | 0, 7 => 0xffffff9fe9fe3fff6dfffffff7fcfefffdffdffbfebfb7fff5ffffbe7fdfbff3ff7f3f0dfd5db192fcfcb7fdffdfdbffffffaf7ef7df
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 64 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 64 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 64 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 64 then wireAt i else 0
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
  | 6 => 17
  | 7 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xfb022fcef14685fae34dfcbfd066722dae5a0ed7ac59e2bf96a15373721a0e6b70e476ec6f918c67556cd20e47d0e34d3960d27e321fc6b11fd30ae51f376cbd14e06d24
  | 7, 0 => 0xa95904f9a6db65156b3ea2112cdfff6127880699112cbf77
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | 7, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_118 roots_118 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 74 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 74 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 39 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 39 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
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
def pairsG : List (Nat × Nat) := [(3, 67), (5, 69), (7, 71), (8, 72), (9, 73), (10, 74), (11, 75), (12, 76), (13, 77), (14, 78), (15, 79), (18, 50), (19, 51), (19, 83), (20, 52), (21, 53), (21, 85), (22, 54), (22, 86), (23, 55), (23, 87), (24, 88), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (34, 50), (35, 51), (35, 99), (36, 52), (36, 100), (37, 53), (37, 101), (38, 54), (38, 102), (39, 55), (39, 103), (40, 104), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 50), (48, 52), (49, 51), (49, 53), (56, 58), (56, 60), (56, 120), (57, 59), (57, 61), (57, 121), (64, 72), (65, 67), (65, 69), (65, 73), (66, 67), (66, 74), (68, 69), (68, 76), (68, 100), (70, 71), (70, 78), (70, 86), (70, 102), (80, 88), (81, 83), (81, 85), (81, 89), (82, 83), (82, 86), (82, 90), (82, 114), (84, 85), (84, 86), (84, 92), (84, 116), (96, 100), (96, 104), (97, 99), (97, 101), (97, 105), (98, 99), (98, 102), (98, 106), (98, 114), (112, 114), (112, 116), (112, 120), (113, 115), (113, 117), (113, 121)]
def r1sG : List Nat := [3, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 19, 20, 21, 21, 22, 22, 23, 23, 24, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 56, 56, 56, 57, 57, 57, 64, 65, 65, 65, 66, 66, 68, 68, 68, 70, 70, 70, 70, 80, 81, 81, 81, 82, 82, 82, 82, 84, 84, 84, 84, 96, 96, 97, 97, 97, 98, 98, 98, 98, 112, 112, 112, 113, 113, 113]
def r2sG : List Nat := [67, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 50, 51, 83, 52, 53, 85, 54, 86, 55, 87, 88, 89, 58, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 50, 51, 99, 52, 100, 53, 101, 54, 102, 55, 103, 104, 105, 58, 106, 59, 107, 60, 108, 61, 109, 62, 110, 63, 111, 50, 52, 51, 53, 58, 60, 120, 59, 61, 121, 72, 67, 69, 73, 67, 74, 69, 76, 100, 71, 78, 86, 102, 88, 83, 85, 89, 83, 86, 90, 114, 85, 86, 92, 116, 100, 104, 99, 101, 105, 99, 102, 106, 114, 114, 116, 120, 115, 117, 121]
def mpG : Nat := 0x3fffffffffffffffffffffffffff
def pool6G : List Nat := [77452795986757, 51811370558516, 124361737652291, 92605171249716, 106954690549059, 108114298155620, 77099749754966, 124447637129316, 77168200796262, 77452526633797, 89362504500547, 47396145223218, 90345817138226, 62875676979764]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 6 => 14
  | 7 => 276
  | 8 => 317
  | 9 => 30
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xfeda1a1ff5d78a13e508611ddf4548b4d12d4ba0c405e489b36cc8c7b1c02771adf4fb338cf978fa8cdb9e19789afcba4a219f003701c371
  | 7, 0 => 0x3a12801f39f0b0df381e1c9037235dc336c2c6103547af68327dfa0530e893b32fa440a72f3605002eeab5902ed47f692ea2529b2c6000622bbb2e692b895bc02adb17f528e7344628a985ec265d76572604191425f79ed7259602d1258e4f9925615580251ff9a024f4c5d323daaaca231151c222ee679722cbbd5721833ea120ae55402095c4821c5e9a9f1bf5e10419a372361931313f1815c0da179f56e0165ad6cc15ff762c15e1007b152fb4ee13cca60e132dedb512c994d3124a94ac12373fbc10c2f5050e9ae28d0d69f8b30cfb183d0b54e87e0b37ca880ae7b09c0a35e04f07bbcbb207b3f6a506e6a5af052e909a016e377300e3454100bd3370
  | 7, 1 => 0x7d2177ed7c867c877c674eb07ba719f27b205a2c7907e91676f257057473effc73ed845973b93c3b73a42ebe7318b35072045d52715367b170ff8aad70bf0e7c705096566eb8d1a76e93a4626de910696cf2899a6bc734426b34f9f16b03f02765f834e665a0717363d279b5630a18df5f57bf115c6f06355bcfa0de5bc1c96e5b2f385c593190ac57efe95c56b5173b56b3e7e056522feb55e5f96d5455a1155410e65d53b74a9a536a91e24fd735c54e04f6154db453214daf738d4cafc42b4c83a5fa4bd6063749dd75b7498c6bec492912ae48471d1646163cbf45ec0c414537fad1428bfec1424d1e5140cb0ceb406732c93e4b1ee13c1464d73af7f12a
  | 7, 2 => 0xc56630fac47e3942c3a53f24c3246cf4c17e92afc0c99b53bd816734bbe8989fbbc3745abb70eca8b94cd0e8b6595b28b5582c3eb32dd002b28597f4af489187af2f93d3ac5bd2c7ab5f7f49ab468195aa5056b2a852ecffa825fb50a454e127a20951b7a133486e9f73db939e57715f9b69b2ca9a552cae9a3f7dfe998905879886f9ef97047a5c95a3c70c937bc7e492cbdb9a928f374991d10b01913362cd9113a2ba90faa9729021a2cd8f7062738ebddac68e51afca8dc931fe8d32f1478a89fb0788177ad287ef607b875bae1684b001f2847892e4837e504a8266625e82649a2080b06233809ab383806c44227ebd748f7e1cc0b37e0913087d65569f
  | 7, 3 => 0xefd50b66eefdf988ee936416ee5d2287ee4424d3ee0f2c2aee0c8738ec1a5c24eb477ce2eaf91bcfea9f905bea2a57a9e9d2a346e8b96856e83f33b2e83190e8e5d3c32de5abbc3ae4d0d922e3fe676ce3d9d697e13de105e02fe6a6e02ea024e01c9ac7df358e02df0f2d53de6f68a2de50faa1de096a95dd4a099fdd455094dc198727dbef145fdb60e298da1b93c2d9c529f5d969bdaed9540efed8c02ba6d8b3a6c1d72631afd63fe40cd633f60ad460756dd39c51fed202a09cd0942b99d02833bacf1008b0cefcf6b9cec1974acd679067cd2dcdf1ccfe52ceccb0237dcc9c318dcc669e25cc478247cb214f4fc952a32ec8f9ff40c8c84686c671ebdf
  | 7, 4 => 0xfd9c6aa0fc792c06fc5978d2faa06856fa6b5027f905cab7f8cce7b9f87c35dcf7fd7f57f7ae3510f520219ff4f61812f494a606f4628877f3ff4328f264f621f2426102f1eb37aef0b3f493f05630cd
  | 8, 0 => 0x36703f8936650291360b263135d682b23415ef493380ffa730f8a76830ef0df930e2f8b82ecb0af82e8161812e5ad0f42de250752dc2dfc42d85324f2c54b4db2bef5f272b61d0852b1fd4852a23fcd82a134ad929cf964b2946da2728d33cda28c93b4a27b71d742651bd622617efd52603f20d24582c8423d66c0122a83ace20d53b2f2073dbac1dedaf2f1cf51ab41b23c1681a69146e19cec221191da05117beeb92179e925315ecdf7b1526407d14e4c63813e03d4013d5d67113741cbf13525e1412afea601203cd3d11a74fbc1134d98b10cf47f70e0815b50dadfa5a0c3965cf0bfe0a830b0609310a944c7d0a7c280e05dedabf0449746d02c61e3b
  | 8, 1 => 0x6aad1ab56990f250698745fb686b79bd67f4ec4c6633c4bb65a07173650d0185648b31c7640b0b2162e4a82461c4ca0961437d3a60de9ed75f42f66a5e76f40d5e46c38d5df314645d220a4f5cf92bd15c09abb45b104e755b03cc9f5abc8ed05a3189ca58afec955843cc1456cab36252f4ce4052c743405288adbf51e8ca485169f3c24fd860234c976bcf49d14abc48c49ed048262bfc47b97a1f479eb2bf4747e7a84729fcca4719203d467d24f345ec0c4145d30e8d451c491b44a1f912431145a441bedf38416b83fa4129e34b40fbaa51404bf1993fb6052e3e95daab3e70b6583b7a38d33ab903833a5d6d8d394fb8b438b59803379bce513758d8c1
  | 8, 2 => 0x9ac5a49b9a24df759a1ae87b99e605dd99563c299953801d988a940b9856c76d973ed5bb971576b3925f47ca924c0e4490f3b9b08e51afca8cf5db518bf9ac1f8bd5dd3d8a31c075890870db87eccaff873abcfc869920c3863e8dca85d2e5c48335bccb80f8674380761e007eb1fcf27e439ce07e29734e7caee35a7c6652a27b6994847b34b1e67a915ed17a7d5151796de2c7789c2ad6781bbe887761408c76f5200b75ae762f757c98e9757993917546e97a7432ac4a73ed845973d6544573c806ee739aba4d72f0848b723112c2712eded371246430709f29e06fe334a96ddf9bf86dd35ccc6dc9ac696c7230226c6fb5386be59fe46ba28d866b6945db
  | 8, 3 => 0xcb9ed109cb56f0a8caea6e3dca6f605dca247a61c95ae30ec93813c2c88e04d1c8056c20c78ef939c749d4ecc647bb61c5d12534c577fa23c4fea445c4c3a943c292d9e1c25b793ec24a4dcbc2054b3fc1c7c6d9c1162fb5bffa6377be9151c1bceb6dddba7e2584b94a71c2b8a6039ab7f3667ab7304f88b6e81122b2eae545b2b08fa7b12b8a76b0ba412eafc973cdaf22ab5cae42d19aae13f666acd12ef0aba72f48ab5143c1aaab0016a9dcb0daa9167427a87d0737a7b45779a787170ba6132c8fa53e5d47a4219285a3bc95ada2856c09a1f93924a0580e3a9fdffdca9eb37de09e6b37349e57715f9ddc40279d7dd3be9d5b548d9d4346a79c702a6a
  | 8, 4 => 0xff1600c5fdcbb131fcfd74c7fc481500fbd7cab9fbb7c077fba678c4faea3f8cfa3b72c5f5fca222f589f083f4e5aef1f43ab31cf2d80fa1f0cb414af0ca0198f09436ceefced22eef8f5aa1ef56e089ef463ff4eef680fbee936416ee43f5cfed4cb68ceb5d2db6ea5ac554e8509b6ce7a23e5ee7919837e60659a2e548998ee5439b84e5010fa0e4fa4eb6e3e7eb29dffc3c88df7e4a35deea97d0dd2676c2db9cc1d4db1011a3d92f797bd76b586dd7575791d744e4e4d64c5e49d5a17579d57b2f68d56e1b5dd4f48d21d4950c5cd46d5c29d2ef3c3dd2e7ae7fd170931fd134612bd0a58c92d0a04b2cce077de0ccaea0eb
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f4ea3e47f1b3c92fdec9a6b6ddcd7784cd3d5fe9cd087d4bc56e85b2c2f82f95b398956eac905a35aa83b7faaa179779904481bd85e9baae7be7163e6992b6f74d8b8bdc475dbbe83f2081f130be63352efa4227227957f719d93785120d0f3e0ebf39420c51f0e90a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f00f0f0f0ff0f0f0f00f0f0f0fffffffffffffffff0000000000000000ffffffff00000000ffffffff00000000ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ccccccccccccccccccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffff0000ffff00000000ffff0000ffff
  | 0, 1 => 0xcccccccc33333333cccccccc333333330f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0cccccccccccccccc3333333333333333c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3f0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffffcccc3333cccc3333cccc3333cccc3333ffff0000ffff0000ffff0000ffff0000
  | 0, 2 => 0xffff0000ffff0000ffff000000000000ffffffff000000000000000000000000ff00ff00ff00ff00ffffffffffffffffffaaffaaffaaffaa00000000000000000000ffff0000ffffffff0000ffff00000f0ff0f00f0ff0f00f0ff0f00f0ff0f0ffffffff0000000000000000fffffffff0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f
  | 0, 3 => 0xf0f0f0f0f0f0f0f0f0f0f0f000000000ffffffff00000000ffffffff0000fffffafafafaaaaaaaaa0000000000000000ffff0000cccc0000ffff000000000000fffffffffffffffff0f0f0f0f0f0f0f033333333333333333333333333333333f0f0f0f0f0f0f0f00000000000000000ffffffffffffffffffffffff00000000
  | 0, 4 => 0xccccccccccccccccccccccccffffffffffff0000f0f00000ffff0000f0f00000f0f0f0f000000000f0f0f0f0000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0000ffff0000ffff0000ffff0000fffffcfc0000fcfc0000fcfc0000fcfc0000cccccccccccccccc00000000000000000000000000000000ffffffffffffffff
  | 0, 5 => 0xfcfc0000cccc0000fcfc0000cccc000000000000ffffffff00000000fffffffffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ffffaaaaaaaaaaaaffffaaaaaaaaaaaa0f0f0f0f0f0f0f0fffffffffffffffffff00ff00ff00ff00ffccffccffccffcc0000ffff0000cccc0000ffff0000cccc
  | 0, 6 => 0xffff0000ffff00000000000000000000cccccccccccccccccccccccc00000000ccccffffccccffffccccffffccccffff0000cccc0000cccc0000cccc0000ccccfcfcfcfc00000000fcfcfcfc000000000f0f0f0f0f0f0f0f0f0f0f0f00000000fffff0f000000000fffff0f000000000f0f0f0f0f0f0f0f0f0f00000f0f00000
  | 0, 7 => 0xf0f00000f0f00000f0f00000f0f00000fffffffffffffffff0f00000f0f00000ffff0000cccc0000ffff0000cccc0000fffffffff0f0f0f0fffffffff0f0f0f0cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cf0f0f0f0f0f0f0f0f0f0f0f0f0f00000ffffffffffffffffffff000000000000
  | 0, 8 => 0xffff000000000000ffff000000000000f0f0f0f0f0f00000f0f0f0f0f0f00000f0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f0ffffffffccccccccffffffffcccccccccccccccc00000000cccccccc00000000ffffaaaaaaaaaaaa0000000000000000fffff0f0f0f0f0f0fffff0f0f0f0f0f0
  | 0, 9 => 0xf0f0f0f0f0f0f0f0f0f00000f0f0000f0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0ffff3333ffff3333ffff0000ffff0000cccccccccccccccccccc0000cccc000000000000fcfcfcfc00000000fcfcfcfcaaaaaaaaaaaaaaaafafafafafafafafaaaaaaaaaaaaaaaaaffffffffffffffff
  | 0, 10 => 0xffffffff00000000ffff000000000000ccccccccccccccccfcfcfcfcfcfcfcfcff00ff00ff00ff00fff0fff0fff0fff0fffff0f0fffff0f0ffff0000ffff0000cccc0c0ccccc0c0ccccc0c0ccccc0c0cffffffffffffffffffff0000ffff0000cccc0000cccc0000cccc0000cccc000005050505555555550505050555555555
  | 0, 11 => 0xffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000cccc0000cccc0000ffff0000ffff00000000fcfc0000fcfc0000fcfc0000fcfcffff0000ffff0f0fffff0000ffff0f0f00000000ffffffff00000000ffff000003030303030303030303030303030303ccccccccccccccccccccffffccccffff
  | 0, 12 => 0xccccfcfcccccfcfcccccfcfcccccfcfcfffff0f0fffff0f0fffff0f0fffff0f0ff00ff00ff00ff00ffffff00ffffff00aaaaaaaaaaaaaaaaeeeeeeeeeeeeeeeefffffffff0f00000fffffffff0f00000ffff0000ffff0000ffff0000f0f0000000003333000033330000333300003333ffff0000ffff0000fcfc0000fcfc0000
  | 0, 13 => 0xaaaaaaaaaaaaaaaaaaaaffffaaaaffff000000000000000000000000fffffffffffffffffffffffff0f0f0f000000000ffffffff03030303ffffffff030303030303ffff0303ffff0303ffff0303ffff00000000000000003333333333333333aaaaaaaaaaaaaaaaffffaaaaffffaaaaffff0000ffff0000ffff0000cccc0000
  | 0, 14 => 0xffff0000ffff3333ffff0000ffff33330000ffff0000f0f00000ffff0000f0f033333333333333333333000033330000ffffccccccccccccffffcccccccccccc00000f0f00000f0f00000f0f00000f0ffcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f00000ffff3333ffff0000ffff3333fffffffffffff0f0f0f0ffffffff00000000
  | 0, 15 => 0xf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0ffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000ffffffffffff0000ffffffffffff0000fff0fff0ff00ff00fff0fff0ff00ff00ffff0000c0c00000ffff0000c0c00000ff00ff00ff00ff00ff33ff33ff33ff33ffff0303ffff0303ffff0303ffff0303
  | 1, 0 => 0xf0f0f0f0f0f0f0f0f0f0f0fffffffffffff0000ffff0000ffff0000ffffffffffff0000fcfc0000ffff0000fcfc0000ffffccccffffccccffffccccffffcccc000000000f0f0f0f000000000f0f0f0fffffffffcccc0000ffffffffcccc0000aaaaaaaaaaaaaaaaffffffffaaaaaaaaffaaffaaffaaffaaffffffffffffffff
  | 1, 1 => 0xfcfcccccfcfcccccfcfcccccfcfcccccfcfcfcfcccccccccfcfcfcfcccccccccffff0f0fffff0f0fffff0f0fffff0f0f0f0f00000f0f00000f0f00000f0f00000f0fffff0f0fffff0f0fffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0ffffffafafafaaaaaaaaafafafafaaaaaaaaa0000ffff0000ffff0000ffffffffffff
  | 1, 2 => 0xff00ff00ff00ff00ff0fff0fff0fff0fffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f0f000000000f0f0f0f0000000000005555555555550000555555555555aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbff00ff00ff00ff00ff00ff00ffffffffbbbbbbbbaaaaaaaabbbbbbbbaaaaaaaaff00ff00ff00ff00ff00ffffff00ffff
  | 1, 3 => 0x3333333333333333333333330000000000000000000000000f0f0f0f0f0f0f0fffffffffffffffffcccccccccccccccc0000ffff0000fffffffffffffffffffff0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffff00000f0fffffffff00000f0fffffffffffff00000000000000000000
  | 1, 4 => 0xabababababababababababababababab00000000333333330000000033333333ccccccccccccccccffffffffffffffff0000000000000000ccccccccccccccccffffffffffff0000ffffffff00000000f0f0f0f0f0f0f0f0f0f0000000000000aaaaaaaaaaaaaaaaaaaaaaaafffffffff0f0f0f0f0f0f0f0f0f0fffff0f0ffff
  | 1, 5 => 0xf0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c00000ffff0000ffff0000ffff000000000000ffff0f0fffff0000ffff0f0ffffff0f0f0f0f0f0f0f0fcfcfcfcfcfcfcfc0303030333333333030303033333333300000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafafff00ff00ff00ff00ffffffffff00ff00
  | 1, 6 => 0xffffffff00000000000000000000ffff000000000000ffff00000000fffff0f000000000fffff0f0ffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0000000000000000cccccccccccccccc0c0c0c0c0c0c0c0cfcfc0000f0f00000fcfc0000f0f00000ffff0000f0f00000ffff000000000000
  | 1, 7 => 0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0ffffffffccccccccccccccccccccccccfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ffffffffffffffffcccccccc00000000ffff0000ffff0000cccc0000cccc0000ffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000000000000000ffffffff00000000ffffffffffffffff
  | 1, 8 => 0xffff0000ffff0000f0f00000f0f0000033330000333300003333000033330000ffffccccffffcccc0000000000000000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c000000000ffff000000000000ffff0000ffffffffccccccccffffffff00000000ffffccccffffccccccccccccccccccccffffffffffffffffc0c0c0c0c0c0c0c0
  | 1, 9 => 0x33333333000000003333333300000000fffffcfcfffffcfcfffffcfcfffffcfc00000000ffffffff0000000000000000fffff0f0ffff0000fffff0f0ffff0000ffffffffffffccccffffffffffffccccfffffffffffffffffffffffff0f0f0f0ffffccccffffccccffff0000ffff0000fffffffff0f0f0f0f0f0f0f0f0f0f0f0
  | 1, 10 => 0xffffccccffff0000ffffccccffff0000fcfcfcfcfcfcfcfccccccccccccccccc00000000f0f0f0f000000000f0f0f0f0ffffc0c0ffffc0c0ffffc0c0ffffc0c0ffffffffffffffffffffccccffffccccfffffffffffffffffcfcfcfcfcfcfcfc33333333333333330000000000000000ffffffffffffffffcccc0000cccc0000
  | 1, 11 => 0xcccccccc00000000ccccccccfcfcfcfcfcfcfcfc0000000000000000fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0ffffffffffff0000ffff0000ffff0000fffffffff0f0f0f00000000000000000ffffffffffffffffffffffffffff0000fffffffffffffffffffff0f0fffff0f030303030303030303030303030303030
  | 1, 12 => 0xffffffffffffffffffffffffccccccccfffffffffffff0f0fffffffffffff0f0f0f00000f0f000000000000000000000ffffffffc0c0c0c0ffffffffc0c0c0c0fffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0fffff0f00000000000000000ffffffffcccccccc0000000000000000fffffffffcfcfcfcfffffffffcfcfcfc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x150508030214605130403020160504020112066080403020111605080402011060804030f010660508040e0201605080403010d60508040c0106605040b02010660a04030201066050403090106608040702010660504030201006
  | 7, 0, 0 => 0x5042d2c0123067001808041f02011670020052b080403027002a0508041b0201700200508290302017000504030201280670005080403270106700260403250201067000504011a24230670005042203010621700200508041f02017001e0804030201067000508040302061d700051c04030201067000508041b011a19700181704030201167
  | 7, 0, 1 => 0x180804033601167000508043e020119700053d04020124067003c0425020123067000508043b013a067000508043902010670005380403020137700200508040336017000504033501340670008043303011a067000508040201320670031080403011a067000504300201230670005042f0302010670004220302012e0670015050803011a067
  | 7, 0, 2 => 0x482005040302237000804011a242e06700430403420123067004e0508044d020170018080403011a16700054c0403011a06700050804304b010670008040302014a06700050804490302067004820050804022470047040346020106700200504020124237000504450201440670043080442012406700050804030206417000540043f0201067
  | 7, 0, 3 => 0x8570403011a0670020050804560301700200508550302017000554043f020106700051704020124067000508045301240670008043002012e0670008042d2c012e067002008043303020170005520403011a3770547042d03510106800203108040302017000403011a232e06700050804030250067000804330201061970005080402014f067
  | 7, 0, 4 => 0x5041f02012306700050460030201067005f040302015e067004820080403022e700055d04030201067002004030201232e70005042d222c01067000504220302010670005040302015c067002008040201242e700055b04030201067003d040302012e0670008040302015a0670005260403011a067000508042c015906700050804035801067
  | 7, 0, 5 => 0x17040302012e06700200569080403027002005260403020170005680403020106700050804360124067000504036701230670066043f02012e06700200565080302017002005080403640270020085704030201700052b0403022306700634704030201067000562040302010670057040302510106700052b0804022406700050403510161067
  | 7, 0, 6 => 0x700804250201067000804330201240670005080403026f067003108040201240670008040302016e167000508046d02011970008041f02012e067001505080201240670052570403020137700050804300201067006c08040302010670048050804031a0670005041b020123197000504033601230670005040302016b0670005080403016a217
  | 7, 0, 7 => 0x17040302010616700053d042d030106700057704030201067001520050803011a70008040336012e06700050403020176067000508040301750670004330302012306700053d0403020106700057404035101067003104030201230670005043f02017306700154805080302067000504723f02010670005040302017106700150503020123067
  | 7, 0, 8 => 0x433d0403420106700080433030106217000552040201243770004020124232e0670080150508030206700180403020123167000508042d7f0106700570403020106377007e057d040302017007c470403011a0670005087b03011a06700057a0403020106700180804020124167000508790302010670008041b02012e19700057804030201067
  | 7, 0, 9 => 0x570403020123067000526040201240670005042203011a06700050403020188067000857040201240670005080402018706700058604030201067000585040302010670020058404035101700080425020183067008247040302010670015080302012e0670020050804490302700051704030201067002081050804030270020050804034b017
  | 7, 0, 10 => 0x200508048e030170052040302012e37700050422020106197000508048e010619700085704034b01067000433220302010670005080403670106700058d0402018c0670005660402018b067003104033f020106700055204034b01377000508041f02010670005080402018a06700207c47040302017002005087b03020170005080489031a067
  | 7, 0, 11 => 0x20050804011a2470005080403029406700053d0403011a067000508040302930670048050403022306700050892030201067003c080425011a0670005080403911a067004805080402240670026040302012e067000508900302010670005048f0351010670005080430011a067002005080489030270020055d04030201700200504220302017
  | 7, 0, 12 => 0x58404510124067000508049b0201067002005080430020170005085503020106700200508042d2c017000508049a0201067009908040302010670047040302010698700050897030201067004820050804031a7000508044b01240670020050403011a2370096080402019506700050430025101067000517041f02010670008042d332c01067
  | 7, 0, 13 => 0x5080403019f067000504039d012321700154820050803027001520050302012370005080402019e197007c47040201240670005087b020124067000566043f011a0670005170403360106700203c0804250201700054c04030201067000508049d012421700152005080201247009c0552040302017000504034b012306700050804560301067
  | 7, 0, 14 => 0x504030201aa377000508040302a90670020a805080302017000508040302a706700204308040342017000552043002013770048080403022e067000804034201a606700a505080403a401700a3470403020106700057b0302012306700050804a20201067000508040302a10670005170403011a0670020053d04030201700050804a00201067
  | 7, 0, 15 => 0x5690804030206700050804af02010670005260403020106700050422020124067000508048e0124067000508041f011a0670080152005080302700085704300201067000504030201ae06700056508030201067006631043f0201067000504030201ad0670020080403011a2e7000508041f36010670020050804ac02017000508040301ab067
  | 7, 1, 0 => 0x804030201b5067000508040201b4b37001520080302012e7003c260425020106700050489030223067002005170403020170005048e2f030106700052b0804031a0670084040351012e067000508040124b20670005048e03012306700200566043f0201700050804890224067000504b1030201067000804034b012e0670005b004030201067
  | 7, 1, 1 => 0x504030201bab9700b8b708040302017004704030201b6067000804039d012e217
  | 8, 0, 0 => 0x480508040302067000508470403011a068000508040201240619800050804bd03020106800a505080403020106800050804030201aa068003c080403250201068000508040302bc0106800055208043002010680008040302012e06218000504030201235e0680005840804035101068000508040302bb010680005080403300201068000508042d032c010680005080403020161068
  | 8, 0, 1 => 0x4e0508040302010680005080403be0201068009605080402012406800002005080403011a700050804037f0201068006608040302012e068000504450302012306800050804030201ba068000504030201230619800050804030201069880020050804030201248004305080403011a06800050804030201830680020180508040302018007c0847040302010680020050804030251018
  | 8, 0, 2 => 0x152005080302017007e20050804030201800050804030201a606800a3050804030201068007c050403020123068000574080403020106800056604033f02010680005080403c10201068000508042203020106800000584040351010670005470403025101068000508040302c001068002005b708040302018007c0508040201240680000050804034b010670005080403bf0201068
  | 8, 0, 3 => 0x8040302012e0619800200508040302011a80020050804034d0201800050804720302010680005042d03020123068002005087d04030201800007c470403020106700c2050804030201068000005087b03020106700204305080403020180005080403011a06378000508042d02012406800b80508040302010680000050804039d01217000584080403011a0680020050847040302018
  | 8, 0, 4 => 0x50838040302010680005080403c70201068003c05080403011a068000508040302016e068000508043b0201240680005080403011ac6068004820050804030206800050804031f02010680020050403020123068000508040302018b0680005080403020106c58000508040302c4010680008040302012ec306800200508040201240680005080403020173068000508040302019e068
  | 8, 0, 5 => 0x508041b03020119800ca05080403020106800050403020123440680000050804890302067007c08040302012e0680020050804030201378000508042d0301062180005080403011a2e06800050804030201b60680020058408040302018000508040201243a0680005c90804030201068000005042203020106700000508048e030106700050804c80302010680005080403011a23068
  | 8, 0, 6 => 0x200508040302012380005080403020159068002008040302012e068000508040302016a0680000050804011a2406700203c050804030201800054704030201063780005040302012423068000552080403011a068001805040302012306800050403025101230680005083d0403020106800180508040201240680008042d0302012e06800050804025101240680005040335020123068
  | 8, 0, 7 => 0x5ce08040302010680005080403011a061680005080402012406b3800058d08040201240680005042d220302010680008040302012e06cd80000050804300201067002005080403022c0180005cc080403020106800000508042d2c0106700200508040302420180000050403011a2306700200508040302012e800cb050804030201068000508048e030201068000508041b03011a068
  | 8, 0, 8 => 0x508040201248c0680043050403020123068000508040302d00106800050804033f011a068000508170403020106800054704030201230680005080403011acf06800050804034602010680043050804020124068000552040302510106800003c080425020106700050804030201c3068000508048f03020106800056608043f020106800050804450302010680005084704020124068
  | 8, 0, 9 => 0x2005040302012370005040302011a2306800a52005080403020180000430804034201067000804030201242e06800200508040302a401800200508041b0302018001808040302012e068000804030251012e068000020050804020124700960508040302010680005080402011a240680005080403020106d18000508041b0201061980000053d040302010670020055208040302018
  | 8, 0, 10 => 0x20050804033f02018004e20050804030201800000566043f0201067000508043f02010619800050804020124063780005d308040302010680005840804020124068000504033f025101068002005080403020116800050403020123340680000080403011a2e06700050804039d011a06800050804d203020106800050804033e02010680000482005080403027003c052604030201068
  | 8, 0, 11 => 0x63050804030201068003c05080402012406800002008040302012e70008040302011a2e0680005080403020106cd8001808040302010616800050804033b02010680020050804039d0201800b8200508040302018000508040325011a0680005d40804030201068004308040302012e0680052085704030201068000005170403020106700050403020123063780005840403020123068
  | 8, 0, 12 => 0x504030201232e0680000052b0804030206700050804022c0124068000508040335020106800055204030201063780005080402420124068000508040201242e068003c05040302012306800054704033f0201068000508040302014406800000508041f02010670005080403d602010680008040302012ed50680005080402012423068000566080403011a0680005040302012306b98
  | 8, 0, 13 => 0x508042d03510106800000508041b0201197002005080403250201805080403025101061990066310804030201068000005080403360106700050804030201d806800050804250201061980008040302012e063780005d70804030201068008408040302012e06800050403022c0123068005f05040302012306800200508040302012180005040302420123068000508040201b424068
  | 8, 0, 14 => 0x15050803020106700055208040302013780005080402012406168007e050804030201068000804030201232e0680005080403020106b3800058d0804030201068003c08040302012e0680005041b0302012306800000504020124230670005080403011a0619800055204030201230680005d90804030201068000508041b02012406800200566080403020180005520804020124068
  | 8, 0, 15 => 0x7c05080403011a068000508040302018c068000508043f0201240680005520804034b010680005087d0403020106800050804036d02010680005080403020106db800080403022c012e06800050403020123061680005080402012495068000504030201ba230680000080433030201067002a05080403020106800003108040302010670005080403011a06d1800da050804030201068
  | 8, 1, 0 => 0xe00508040302010680000180804030201167000508042d03011a0680043053d040302010680008040302012edf06800180517040302010680005080403020106de800050804dd0302010680020050804030201198009c05080403020106800050826040302010680005dc0804030201068000504033f02012306800050804030201d506800430508042d030106800050804034d0201068
  | 8, 1, 1 => 0x508040201240621800054008040302010680005080403020106e2800207c0508040302018050847042d03020106900180508041f02010680005080403020106e18002005080403011a0680000055204030201377000004030201232e067000504039d0201230680008041b0302012e0680082050804030201068000008040201242e067000508049d020124068005208040302012e068
  | 8, 1, 2 => 0xe60508040302010680005080403020106e5800050804039d010621800050804030201c6068000508042502012406800e4050804030201068000804033f02012e06800200508042d0302018001520050803020106800000526040302010670005080403020106b980005040302012306218000508042d02010619800000857040302010670008042d3303020106800050804e3030201068
  | 8, 1, 3 => 0x50804030201b40680005080403011ad806800e70508040302010680005080403011a24068000804039d02012e06800056604030201230680005540804030201068005f050804030201068001805080403011a0680005660804020124068000504032502012306800180508040336010680070050804030201068
  | 9, 0, 0 => 0x5080403025101068200508040302010680508042d0302010687c050804030201068050804030201061980566080403020106805080403250201068050804030201062180008040302012e067050804039d0201068050804033f020106805080403020106168000504030201230670508041b0302010680005080402012406705520804030201068
  | 9, 0, 1 => 0x5080403022c01068050804030242010680508040302012e068050804030201230683c0508040302010680508040302010637805840804030201068002005080403020170508040302011a06843050804030201068050847040302010680005080403011a0670508040302012406818050804030201068
  | 10, 0, 0 => 0x50804030201067
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 52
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
  | 0, 0 => 0x1fe03f003fc0ff001f80e1e7fffffffffc00000000000000000fffe000000ffffffffe0000000000000000003f0fffc007ffe007f80001e01fc0003fc0ff1fe07f1e180f007878c000f0f3c3f879e3e65e03801c00ee33332ccd99966d55ff007ff800000ffffff8000007ff
  | 0, 1 => 0x3c1e1e1cf003c3cf0e1e187066bfff87f80fc00ff03fc7f81fc78603c01e1e30ffc3c30f01e187066bf0f807f83ffff00fc07807e061c03ffe0003f00003f00ffe07f01e7f000007fffff0000000000007ff003e1e01cf0003c30f1e1e78e66bf007ff8003ff0000007fffff800
  | 0, 2 => 0xfc01ffe000ffc000000000000003fff8000000000000000000000000000000000ffffffffffffffffff80e00700380000000000000000003fe001fffffc000001fffffe003f0007fff03ffff03fc007e03f86fffe000000000000001ffffffffc0007807f03ff00fc03807e03879
  | 0, 3 => 0x1e01fc0003fc0ff0000000003fff8000003ffffffff8000007ffe03801c00e000000000000000003f000780003ff000000000000000ffffffffff003fc0ff1fe07f1e1bf0ff87873fff0f0c3c07861c19a0001e01fc0000000000000000003ffffffffffffffffff800000000
  | 0, 4 => 0x3c01e1e30003c3cf0fffffffffff007800003ff0000007f81fc0000000000000003fc0ff0000000003fff87f80ffff00fc03807e0387903fe001fff003fffffe000001ffc0007f80000000000007ff9ff80003c01e1e300000000000000000000000000003fffffffffffffffff
  | 0, 5 => 0x1e0000000000001e1e78e0000007fffffc000000007ffffffff03c1fe1ff0003ffcfffffe7fff9c000000780000f003c07801e0604fc3801c00efff332ccd99966d55ffff87f80fffffffffffffffffff0000000000fc3ffff0fffff8fff40ff80078c000ffffff800000665
  | 0, 6 => 0xfc01ffe0000000000000000000000f007878c000f0f3c380000000003fe1e1fff003ffffffe1e78fffc0f000078c000f0f3c380000066503c0000000003ffcffe000000003fff87f80ffff00fc03800000000fc00000000ffffc0ff00000000000007807f00000000007f81fc000
  | 0, 7 => 0x1e00000000000001fe07f0003fffffffffc000000007f81fc000fc001e0000ffc000001e1e78e003ffff807f03ffffffffff81fc786fffe1ffe3ffffc3ff0fe1ff8f9f40f007800c00000f0038078038610001e01fc0003fc0ff1fe07f0003ffffffffffff000000000000000
  | 0, 8 => 0xfc00000000ffc000000000000000000780000000ff03fc7f81fc00003ffe01fff003fffffffe07f1ffc0000007f0000ff03fc000000786fffe1e1e30fffffffffe1e78f9940f0000000000f0f3c3800000000fc3801c00e000000000000000003f007807f03ffff03fc7f81fc786
  | 0, 9 => 0xfffe1fe03fffc00000001f80e0000007807f03fffffffffffffffff0000000000003fc0ff1fe07f1e1bf0ffff873fff0000007fffff80003c01e1e30000000001e1e78e0000007f87fc0000000007ff9fffe7e03801c00ee33ff2ffdff97fdf5f80e007003bfffffffffffffffff
  | 0, 10 => 0xfffe000000ffc0000000000000000f007878c000fff3fffff9fffe70000000000fc3fffff1fffff1ffbf007ffff03ff0000007fffff80003c01e003000003c00fe1e78e187ffffffffffff0000007fffff80000001e0000000000001e1e78e0007f1ff8ffc473003400999a64aa8
  | 0, 11 => 0xfffe001fffffffffffe000001ffc0ff800000000ffffff80000000000001e0000ffc000001fffffe0000f00007fc000fff3ff8000007e7fc01ffe03fffc000001fffffe1e40007fffffc000000007fffff800fc3e01e00fffc0030000018000600f007878c000fffffff879e3fff
  | 0, 12 => 0x3c01e1ff0003ffcfffe1e78ff9ff007ffff03ffff03fc7ffffff860000000000ffffff001fffffffe380e007003b8cfcfbf3fe7dfbf77ffffe00000ffffffffffe07f0003f007ff8003ff0000007f81fc000003e0001cf0003c30f000000066bf007ff8000000000007ff9ff800
  | 0, 13 => 0xe03801c00ee33ffffff99966dffc0000000000000000007ffffffffffffffffff003fc0ff0000000003fff807803fffffffff800600018fffe01ffffffffffffe001801ffc0000000003ff0f0c3c07861c19ae03801c00efff332ccdffffff55ff007ff8003ff0000007879e3800
  | 0, 14 => 0xfc01ffe1cfffc000001fffffe6680ff8007f0000ffffff800000786fc3fe1e1cfffc0000001e1870003ff007878c3fff0f3c3f879e3e6503fe00003f00003f00e0000001e40007f87f0000ff03fc7ff9fff8603ffe1ffff003fffffe1e1871fffffff807f03ffffffff800000000
  | 0, 15 => 0x1e00003fc0ff1e00781813f007ff8003fffffffffffffffff0000000000ffc000001fffffe003ffffff8003ffffffffffffff8000000000000fc3fffff1fff801fe3f000000003ff0000007801e00000000000000ffffff0f1fff871febf0ffff803fff000c007fffff818
  | 1, 0 => 0xfffe1fe03fffc03f00fffffffffff007ff8003ff0000007fffffffffc01fe0000ffc000001ffe7fe003ff07fff8c3fff0f3c3ffffffe6500001fe03f00000000001f80e1e7fff8780003fffffffff879e3800e03801c00efffffffff99966d55f80e007003bfffffffffffffffff
  | 1, 1 => 0x3c1fe1e30003c3cf0fffe7ff9940f007878c000fff3fff879e3e65ffffffe03fffc03f00ffffffe1e7f0007f8003ff000000007e03800fffe1fffffffffffffe01f80fffffff87f80ffffffffff807e03fffe03801c00ee33ff2ffd99966d55c0ff8007ffc00fffffffffffffff
  | 1, 2 => 0xffffff00ffff80ffe7fff87f80ffffffffff807e03879fffe000000ffc03f00e0000000000f1ff8ffc4003334cc999a64aa8e03801c00efff3f3cfd9f9e7d77c0000000003f0fffc007fffffffffc3e01c00efff3f3cfd99966d55c0000000003f0fffffffffe007ff
  | 1, 3 => 0xfc3fe1e1cfffc3c30f00000000000000000003ff00fc03807e03879ffffffffff003c3cf0fe1e78f9940ff8007ffffffffffffffffffff0001e01fc0003c00f01fe07f18100007807f0000ff03fc7fffffffffffe00003fffffffffe0000001e7ffffff800000000000000000000
  | 1, 4 => 0xfc3e01e00ffff333ccd999e6d57c000787873c0000000007861c19a03c01e1e30fffffffffffffffffc000000000000f0f3c3f879e3e65ffffffe000ffffffffe0000000000007807f0000000000000000000e03801c00ee33332ccdffffffffc0007807f0000ffffffff81fc7ff
  | 1, 5 => 0x1e01fc0003fc0ff1e007818100ff8007ffc00ffffff80000000003fe1fffff003fffffe01f80fffc0007807f0000fff3fffff9fffe7fc3fe1e1cfffc0030001e1870668000000000000ffffff8000007ffe03801c00efff33fccf99fe6f5fc0000000003fffffffffffe007f8
  | 1, 6 => 0xffffffffe0000000000000007ffc000000000000007ff0001ffffc0000000001ffffffe1bffffffffffff00fc03807e03879fffe1fe03f0000000000000000000f007878c00000f0038078038610001e00000000000001fe07f0003f007800003ff000000000000000
  | 1, 7 => 0x1e01e00003c00f01fe07f1813fff87878c000f0f3c3f879e3e6503c1fe1ff0003fc0ff1fe07f1e1bfffffffffc00f0f3c3800000000fc01ffe000000000001e1e78e003fffffffffc00ffffff8000007ff03fe001fff000000000000000003fff8000003fffffffffffffffff
  | 1, 8 => 0xfc01ffe000000000001fe07f0003f007878003ff00000007861c000ffc1fffe300000000000000000000007807f0000f003c07801e06040001ffe000000000001fffffe003fff87878c3ffffffff800000000ffc1fffe30003c3cf0fe1e78f997fffffffffc00f003c07801e0604
  | 1, 9 => 0xfc3e000000ffc3c30f0000000003ff07ffffc3fffff3fffffffffe70001ffffff000000000000000003f007ff8003ffff03fc7fffff800fffffffe30fffffffffffffff997ffffffffffffffffffff81fc786ffc1fffe30ffc000001fffffe003ffff807f0000ff03fc7f81fc786
  | 1, 10 => 0xffc1ffe000fffc3cf0ffffffe0000f07f87fc000f0f3c3f879e3e650001e01fc0000000001fe07f1e1bf007fff803fff003c07fffffe04fffffffffffffc3cf0fffffff997fffffffffc00fff3fffff9fffe7fc3fe1e1cf000000000000000003fffffffffc000000007879e3800
  | 1, 11 => 0x1e1e30000000001e1e78f9940f07f87fc00000000000000000003c1e01fc0003ffcffffe07f1e1bffffff8003ff0000007fffff800ffffe01fc0000000000000000003ffffffffffffffffffffffff800ffffffffffffffc0ff1ffffffe180007800700000f003c07801c182
  | 1, 12 => 0xfffffffffffffffffffe1e78f997ffffffff03fffffffffffffff860001e00000000000000000000003fff8007803fffffffff801e0604fc01ffffc0003fc0ff1fe07f1e1bf007ffff0000000000000000000fffe1e1e30000000000000000003fffff87fc3fffffffffff9fffe7
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x48930b713b4abfc0ff0ab5ab81e7fffffffffe40aaaeaa5557527ffffff101100ffffffffeaaa2b600244922492a7f0fffc007ffe007f84893e49fc44abfc0ff1fe07f1e189f217978c895f0f3c3f879e3e65e07823c25ee33332ccd99966d55ff807ffa00240000000555752000
  | 0, 1 => 0x27c8b1b0cd257c3cf0eb4bac666addb06d80ef6a55ad562ad6ae07927c85e5e324aa968a594b4539996429114f82640f00fc07807e061c496de4883b4a956b559fe07f01e7f804401bffff555155aaa8adfff26365e49cd2556975a7e1e78e66bf807ffa003ff555155ffffff800
  | 0, 2 => 0xfe01ffe800ffd554557fffffe003fffc40440240aaaeaa00000000091248924a9ffffff557fffab7fe3c5f2af9bfe40aaae225557127ff01fe0017ff6fffffffeaaa2b7ffeda486ddf12d5aa52a9807e03f86ffff101100902aabaa8000000001224f927f1095aa52a9d52951f86
  | 0, 3 => 0x4893e49fc44abfc0ff1fe07f1e1bfffc404403ffffffffaaa8ad800e8fb23d35e802aa2aa911144955ff805792003ff555155faf9ef800ffffffffffdabfebff9ff5ff9fff60de8687376a0f0c3c07861c19a4893e49fc4002a80aa1540541e1bfffffffffffffffffffffffffff
  | 0, 4 => 0x27c85e5e32257c3cf0fe1e78f997f807d22003ff555155ffa9fd80048930011004abfc0ff0aa02b0002ddb06d80eed500fc03807e0387901fe0017ff002aabaa8000001ffdb807fb2001bf555155fff9ff80027c85e5e32002828a094145099940000000001bf555155aaa8ad800
  | 0, 5 => 0x6e015e48006fd554557ebe7be0000003bfbbfc000000005557527ff6fdbfedff66ffffcfffffe7fff9c020110780000f003c07801e0604fe7933c25efff776ddfbbb6ff55eddb06d80efff55fd57aafeaf87991248924a9fd7fff507fffa87fe007f8005cc800aaaeaa000000665
  | 0, 6 => 0xfe01ffe800900000001555d480009f217978c895f0f3c3f879e3e6527fe5e5fff257ebffafe1e78fffc07200058c800a0a2820000006656fdb1011006ffffcffeaaa2b6002ddb06d80eed500fc03807e03879fe93101100ffffd4ff6aaa2b6001224f927f112aff03fc7f81fc786
  | 0, 7 => 0x4801e488004a9540551fe07f0003ffffffffff6affaffe7fd7fe7fffe015e4800ffd554557ebe7be003ffffd27f13ffffffffffa9fdf86b7ec5f7e3bb57c3ff0fe1ff8f9f49d206900c89500f0038078038614893e49fc44abfc0ff1fe07f1e1bfffffffffffffffffffffffffff
  | 0, 8 => 0xfe01100000ffd554556aaa2b6001224f9264012aff03fc7f81fc00049ffe49fff4abfebff9fe07f1ffc0248005f1000aa02a8000000786ffff5e5f32fffffffffebe7bf9949f2040400095f0f3c3a828a1800fe7933c25e90222288911144955ffa4fd27f13ffff53fdffa9fdf86
  | 0, 9 => 0xb76c1b603bb5403f00e01f80e1e5224f927f11bfff53fdffa9fdf8600000000004a9540550aa02b0003f8dfffa737ff5f5d7dffffff99a27c85e5e32257c3cf0fe1e78f9940003bb3bd8000000005551527e7e07823c25eebb772dddbb96fd55f81e08f097bbfdddb77eeedbfd57
  | 0, 10 => 0xffff101100ffffffffeaaa2b60009f217978c9bff5f3d7faf9efe6591248924a9febfff551fffab1fe3fa4fffff13ffff53fdfffffff8627485e483225543c50fe1e78e187fffffffffffffffffffffffffff26005e4800255414507e1e78e0005c1370b28451003400911a40aa8
  | 0, 11 => 0xffff1017ffffffffffeaaa2b7ffc07f800440000aaaeaa00000000026005e48006fd554557ebe7be0000768005fd800aaa2aa0000007e7fe01ffe83bffd554557fffffe1e40003bfbbfc000000005557527ff90240120099000030000018000609f217978c895f0f3c3f879e3e65
  | 0, 12 => 0x27da5e5ff6257ebcfafe1e78ff9ffa4fffff13ffff53fdfffffff8691248924a9ffffff557fffab7fe381e08f097b9ddcdb73ee6dbbd57fffff49900ffffffffffea7f6003f807ffa003ff555155ffffff80000360001cd0002830a000000066bf807ffa003ff555155ffffff800
  | 0, 13 => 0xe07823c25ee33332ccd99966d55c000000000000000000000000000ffffffffffdabfebff9ff5ff9ffffffc44c427ffffffffaaaead81891fe0137ff902aabaa8001801ffc00000000012a05001402800c000e07823c25eeff776ddfbbb6ff55ff807ffa003ff555155ffffff800
  | 0, 14 => 0xfe01ffe8cdffd554557fffffe66807f8005f1000aaaeaa000000786d837a1a1cdda83c30f01e187066bff257978cbfff5f3d7faf9efe65016c00003b00002b0080000001e5ba4ffb7f11bfff53fdfff9fff8601fea1b7ff002aabaa8141841fffffffd27f13ffffffffffa9fdf86
  | 0, 15 => 0x4893441f004abfc0ff1ea07b1813f807ffa003ff555155ffffff80000000000006fd554556aaa2b6003ffffffe403ffffffffffffff800d9b78935a9febfffff1fffab1fe3f805502003ff555155faa9ed80091248924a9febfff051fff831fe3f897ffa027ff555d55ffffff818
  | 1, 0 => 0xb76c1b603bb5403f00e01f80e1e7f807ffa003ff555155ffffff800fe01fec800ffd554557ffe7fe003ff27fff8cbfff5f3d7ffffffe6500000b603b0000000000158081e7fffd796403fffffffffaf9ef800e07823c25eeff776ddfbbb6ff55fc5f2af9bffffffff77ffffbffff
  | 1, 1 => 0x6fc9fede326ffd7cf5fffe7ff995bf6d797cc9bffff3fffaf9efe65ff6dffe83bffd57f55ffffffe1e6d8006d8002d5005001807e03800b7fe1b77ffb56abfaae01f80fffeddb06d80eed500fc03807e03879e8fb23d35eebbff2ffdbb96fd55c07f8005ffc00aaaeaa0000007ff
  | 1, 2 => 0x91248924a9fd7fff007fff807fe3fffc6dc4efffffffffaafeaf879b76c100000b5403f00e00a006000061b30f684002224881112402a8e07823c25eebb372cdd9b967d55e44922492a7f0fffc007ffe007f8f87f23c35efbb3f3cfd9b967d55e44922492a7f0fffc007ffe007f8
  | 1, 3 => 0xd837a1a1cdda83c30f01e1870668000000000095005001802801800ffffffffffb57ebffaff5ffcfffc07f8005ffdbfffffffaaa8adfff4893e49fc44abfc0ff1fe07f1e19224f927f112aff03fc7f81fc786ffff10113bffffffffeaaa2b61e7ffffffe40240aaaeaa555752000
  | 1, 4 => 0xf07c23e25ff33333ccd999e6d57c00028683340000000005061019a27c85e5e326ffd7cf5febe7bf994000000000095505141a828a1800fffffff900ffffffffffffffe001224f927f112aff03fc7f81fc786e07823c25ee33332ccd99966d55d224f927f112aff03fc7f81fc786
  | 1, 5 => 0x4893e49fc44abfc0ff1fe07f1e1807f8005ffc00aaaeaa0000007ff01fe0b77ff002aabaa8015809ffd224f927f11bfff53fdffa9fdf869024a1a0cd900003000141840668000000000000000000000000000e07823c25ee77336ccf99b66f55e44922492a7fffffd55fffeadff8
  | 1, 6 => 0x6fd554556aaa2b60000000001bfc000000000000007ff0000efeec4000000001555d49e1bfffffffffed5aafeabd57f53fffb76c1b603b90002b0080158081e49f217978c895a0f283d07943e656e01f488006fd554557fea7f6003f807d22003ff555155ffa9fd800
  | 1, 7 => 0x4881e49e004abd40f51fe07f1813fffd797ccad5faffebf879e3e656fdbfedff64abfe8ff9ff47f9f9ffffffffffed5faffebfd7ff3ffffe01ffe800b55414507f5ffce003fffffffffe40aaaeaa5557527ff01fe0017ff002aabaa8000001ffffffc404403ffffffffaaa8ad800
  | 1, 8 => 0xfe01ffe800da9540551ff5ff800360068680036a05001407861c000ffc9fffe32902828a09555d49995224f927f1000fa03e87d01f07860000efe800000000001555d48003fffd797ccbfffffffffaf9efe65ffc9fffe32b57c3cf0ff5ffcf997fffffffffe40faafea7d57f27ff
  | 1, 9 => 0xd837000100da83c30f00a0030003ff6fffffdbfffff3fffffffffe70000efeeff000000001555d49ffffa4fffe403ffff53fdffffff800ffffffff32fffffffffffffff997fffffffffffffffffffffffffffffc9fffe32fffd7cf5fffffff997ffffd27f136affaffe7f81fc786
  | 1, 10 => 0xffc9fff800fffd7cf5ffffffe001bf6ffb7fd895faf3ebfd79f3fe70000e48ec4000000001540541e1bfa07fff803fff553d5ffffffe04fffffffffffffffffffffffffffffffffffffffffffffffffffffffd837a1a1cd9002830a014184066bfffffffffed5faffebfd7ff3fff
  | 1, 11 => 0x4e4e32000000001414509995bf6ffb7fd800aaa2aa5551527e76fdbf49fc46ffffcffffea7f7e1bffffffe403ffffffffffffff800fffff49fc4902aabaa9540541e1bffffffffffffffffffffffffffffffffffffffffffffffffffffffd204e8207112a0f003c07801c182
  | 1, 12 => 0xffffffffffffffffffffffffffffffffffff13fffffffffffffff864801e48800000000001540540003fffd507c03fffffffffaa9ede04fe93ffffc4dabfc0ff1ff5ff9e1bfa4fffff1240aa02a8555752786ffff5e5f32902aabaa9414509997fffffb7fdbfffffffffff9fffe7
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 110 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 110 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 232 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 232 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 232 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 232 then wireAt i else 0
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
  | 6 => 1
  | 7 => 385
  | 8 => 510
  | 9 => 30
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xbe67bfb3
  | 7, 0 => 0x270a08032650a4c825fe02b425fbf88525b64e9e242877e823d66c012220601b214ee9ae2086e9f01ff036351e6bce7c1df8bd821dd37b561d524b421caf01861cadccc41c9b82401c71e4881c1b4f211c0f84c21abab82519dea58d199cc2f1190ee44f17bf34b4175808f016aed34e166030cc15b1abb6155cd01c152e337514e9bf2214e1ea781451c20913db80c413d6764c137d159a13525e1412b0971f12a98643120d0f3e11ed677b0e672b940e657e930e150fb00d976a560c7697f70c51f0e90bc434c20b20270b09e815d908ff05a5076ca8b504c274a204bc7839039d8bc8037872b202df34f902a8b174029d95b701db182601d9bbc600957acb
  | 7, 1 => 0x5b71ce475a3f1ea55a25d20559fde2ca59b96e7759ad5abb5442c47553fe502253bfc4f653ba1c8253a6c742508cb81250833f634fdc9dd44fbbe0534d5727714c2d0a244bf172314abd1714493c112545d30e8d45553f88422a4e4242281bed40b9507d3f61959f3ea76fab3e4a5b243e2525023e0c274e3dfd546b3df1af803dab0aa53b8dcaae3acbca7e3a73dc3739c4b5a93927368d36b2d4493652973f35d2ac59352a8716341521d833153461328181fc327a358732607e9c31e4291430be63352f9746aa2f4f3ae72ee83a8a2e5488252cc663a72c0bc31d2bef5f272bc41b6729e348752931c029291c1179289969d0283e1289279dba68278b7ca5
  | 7, 2 => 0x8303c5de82483f678159c9f08141899c8090e31c806297bd803f58177e09bf007d475ee27d2cd0197caee35a7b87862a7b4e07a07b22469479f6d08479a807f87918179b78af36c178975718786ac26e78273e62776d562d77210dc975e24ff77567283f73a2ad4573405c5672b66a1272562a0c721be5d971b9222871483d0f708c04e06fd68da76f5f5f496f2616a76ed9ebf36e295eb96e13b0096de78ef06cb60a406c5f0b096c269d1a6bf5dc346af39715698741c9692016786889e07366e948406602c52a65148ae764e7d4c563e67dd563e0daa362ccf2c4621c3cdc610723525feac0205ef28c9d5dd98a345d2738d75c8581a55c4423e25c19f364
  | 7, 3 => 0xb298a124b12eba5eb11e3baab044a1abafa095e0ae42d19aadbfe1a6acbd1471ac65e7a8ac2a7b54ac004ad6ab739c09aafa63baaaa6637ba9e43a3ca9c19100a964a337a92d13a9a839ef4ba67bea5ba4291be7a2d128c4a1bba7cca13bc272a11e12299ffe549f9ef5815a9e5a14da9dbfc3e49d94ea5e9d6834e89a0a5e8b99d39a8b9982f66d9969f8b9993a630597acbdb196ec295d96908a209555fc96953cfee29254013c9217c6c491f0baef919a97cf9066cae38f5a87fa8f212ce38e0bc07a8e0b7c748df27ec08cd699228c5bedf68c1fe3e28afb01f28a6c67b38850a225876543ae868ac88b8645f255857a9b8084b54a5f848f9194831cc392
  | 7, 4 => 0xd5fe0f03d41b7416d40d082cd168923cd127e10ed045cd86cfe00e55cf007eb0ce85770ace2f878cce143b7dcd97494dcd7581b5cd3d5fe9cb82671bcad384d9c9e741a6c945605bc8d1b8ebc8958e33c8299403c7846e85c647bb61c639282cc61e73d1c577fa23c57678aac5321e52c5186684c4ce538dc444f3fac38904b7c35774aec29cc184c292d9e1c1609695c11c134cc03691f8be80d422bdcde662bdb112e4bda6d551bd67066dbd339cbebc0cf48cbbe8538dbbc864ccbacbf2a2b9375b9fb8c3dad5b89a4bd5b7ae08a2b7abe818b7a1f54db78e6097b739b4d9b5e91c9cb55bb435b50a61c8b4098ec8b398956eb374fb76b2df2d80b2b73e45
  | 7, 5 => 0xffc39132ffa51c9efdc0814afdacc1effcef2995fcd4e632fc09642efb48ea22fb44f4a7fa6d2ca9f94afaa9f8d54773f7aedcd5f766e720f72cb833f6be1b59f66241cdf64e45d9f5ef30d3f5aa601df1ee5b8bf0efa983ee9f484bee5c41c7edc161b4edb1d2a7ed853575ed5dcd7aeb7388ebeab87239ea993233ea5ac554e984d8d0e73c13c8e6cc7cd7e676e192e668c321e603d098e5fdd998e329c42fe293de15e23a58aee1e899f6e1c00aefe0466f40dfc005fcdedfcd84ddbba01fdd6ea5dadd1950dedc9f5b07dc185a64dbbbd8b2db89aee9db8828b0db57c61adb38df51db234179d8726130d7b762f6d74b9fccd723b091d6711ffdd600ba5d
  | 7, 6 => 0xffdf9f6a
  | 8, 0 => 0x18f6971718d249fc1795e897168f19c1165c071915dc6f64155cd01c1527ed7e14d87607145fd9fd143b447a1398ef5013172ba712621fea1212504612034bf411f56dd811337061100673930fd78a7a0fccaf800f3fa5900f3ad1d20f0eb80d0ebc67fb0dd52f760dcb36fc0d8df5e50d82bce40c773f860c5d09e50b179fc80ab35a530a7b81a90a6e173a0a4627ff0a39349c0a332f510a1fa6d6089092cb0833f081074f616d072f7f9a06f85203069910f8053879fc04d9263804c06354048b09aa0455b239039fa6b5030285c302b2e7c002aad2c5029f3d0302364b0c0207384501dbcf08012c952501203cb5011ae94c00ddf2a30028e6e600274461
  | 8, 1 => 0x3a93fdb639d3396238e13390378e462f37839df337599ab236b8da2f36749073353ad8eb351f28e73517af4534fd8f9434f24128340a2dc333fa8a6f326090e2321af59831cd2cc231a90883316461b031579351304d10ac2ee480802e33970b2d8fa4172d4e2c012d3767d92b6edaf12adb030f2a709c152a4383fa29c1469029bd37e2299e18fb294fefd2292cd5a028f77bf62770017727335ae826e916e925ece7b7254a64ef25050bbd24ebbc022406283b2337f35b224ab55920e76f1520d44a15209f67771f6c42e51f233dd11f1de2f31ca7503e1c92f1f71c726da01c4f9d401bfa5e071b7a5e6c1b5837d81afe2ed51ac0a6871ab270b819056fde
  | 8, 2 => 0x5b642e405ab1743c5a2c7f7159e3bf545709eed657071c3856dea9755531749d54faa4b65471611c53af9a6d52993f325146eedb4f47666b4f3dc68f4ef8d9b44ddd2f934d654bd94d1f0d0a4c197ce34beff0934bc1e32f4b8bd0864b7de2204b68370a4b1a6c944a3e12424982a83a493fdda948f213334881287348729a87485d335647fcc98a47aa86504750e8494732c7a1465f8381460f732745c4a49d454ab35b4518904744bce07c44542e9c43cfec7243007ac44210a9cf41a7931141a5e61041270551411db98441063c8740bb7374404f1c0b400668273ff68f7c3f96d4a93f6bf1183ef803273ea9d6383d4653de3d09ae7a3c1a0eb13bef7fd4
  | 8, 3 => 0x7dbe67387d7af2fe7cd1c3137c5139427be224367b71e4607b4f81ea7b0410d47a73dcc57a4a86af79eed83c78ddd36878bbf1df78684b4e7719b25a770394487610422374b531aa7433b9e774202eff71e3484c6ff842d26fefbffa6fdeeb236e9f6f316def1a866d7021b16c3fb0cc6c2af9786be756ea6a98c82a69a020e9694327da687be4eb668492776673a3f365a9e55465a3f96a658d4dec64fe0ced63e0daa3632cf8986256236e623d59bb61f8a7b861ea5a3f61cbcfb861aab76f619d587e6176ff93611f4c9560e283725ffebdc45fe8db155faa0f485f0070025ed814615ec4e5225e2929975e10b92b5d9313835cd9d4965c99a7b05bbbe13e
  | 8, 4 => 0x9f7083209ea809f79d99e6009d88b8ae9d74f3089cf57c319c2db8489b2729919af4a6149a6fb15599f3538198a02c33980b9786971b78fa96c7ac3d95cf9faa95aafc0f95a5e40293ef512a93ed392e93bd736392e93b1e92e0a5cc92b76c1d90bdf752904481bd8fd5b8278f7e68f48f7d2c1b8ed83cbc8e8a72468d8d8c8c8d7050208d6196138cf9d90f8ca08ee28c564a1f8af104c38abc432d891d8b73887fc317887d9a7e878f7c00873ff224873a78128679d8ee84a4eb09848e733984554d6184515c6283f51b858379858d82912c5381825f1680bf2f29805cdfa18028538a7fd0a08c7f4e6f717f3218677e66cd0b7e64327c7e22d36f7ddf8e82
  | 8, 5 => 0xbf932072bf604b5fbeaa9bedbe46a967bda79e73bd501a59bd29a123bca76cc7bc493651bbe65413bb73ec4ebb57e24fbb314856baf6b536bac7e909ba6412eaba5dd02cba193071b917cd8fb8fca74cb8d96746b87c35b6b873dd03b6ad522db63c66bbb5f3d32ab3a73663b36f1e86b359fd8cb3294770b270e6dfb1c7f7b8b1b9b89cb1b2272ab1835a13aec60e88adb40031ac905a35ac857047ac0707d9abd1ae2fab8d39dcab8343f3aaf8f363aa8f5ebaa854886da8249728a7451c10a7325707a6ccf1cda6c36e48a69ea38aa641cd3da54897d8a4c972f6a390573ea2dc573ea2bcd0bba250b03aa22ad984a1227608a0cdf1f5a01ea3699fe86e8d
  | 8, 6 => 0xdfdc66f4dfdbee33dfb9ecf3dfae7212df632782df4c7c1bdf333469ded08536de19c3cddd4e61d9dcdb46dbdcae7700da67937eda3e4308da3bba91d9ce1a0cd980a4dad8bf007fd863f1f0d85ec19bd7202886d702bf77d6069045d5c491f4d553ab03d4289873d4029aa7d3803890d303e22ad2cc32a8d220727dd12c9509cf7e006acee4c0d7ceb0de56ce092ae1cdfdc547cd75390ecd087d4bccf611f9cb510693cb4cccc0cb0bf4d2caada87dcaa8a944c7b2b977c6ac745fc6961c3bc665ab70c5abd254c57678aac541960cc4068671c401c7bcc3c94e1ec397ce49c35c2706c31a71ffc28895cfc23db30dc1c961a3c1a17268c0b1d38bc01f313f
  | 8, 7 => 0xff4ee851fea82cddfe1aa226fe02d276fdae81a5fbfa4a8afbb805a1fb8c9ad2fb7f6cb6f9eda84ff9cf5244f98187cef9305a69f8213c27f7e6f7f4f7705476f6ba45b7f5d284e5f50052a3f4ea3e47f4d53b27f4d26aa8f4afca68f3e99500f3481209f2d2750bf2a3282df23707acf2301733f1c13b9ff1551f9cf0fd7c3cf0c94cbff02010b5ee9ef714ee4e9137ed407379ed235708ec49cb77ec02065ceb9a0147eb6e52dfe9ece1f0e9c11186e7b46f4be7484ecae6c9add1e6b6c017e646e807e5b3348ae4f1973be4ee52bee48b24f7e3db6be9e39c45fae2b31bb3e2699555e1daa23be1b418c1e052c65fdff6d8e6dfdf8bdf
  | 9, 0 => 0xd54d50f2d292fa8ecbc2a3a1be137c31b777c4cfb34acaf8b2f317faac004ad6a31aba40a11191f49222e7707b9511f56aa6156163e0daa35c4f4d0e5c19f364586cdc5d4328eb013dd5d1c13d421e4436c21e23343d60ba31caa44b2eaf12402a92cbe415d5932113753dcd12859ef011f2fca40542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x11c10440300
  | 7, 0 => 0x22a0b10080118324804000000000400460d5200002188690000115450800000002c200000000000200000000010000e0588000000000006004608520100000000010000e028804008c19240200000000030000c0b100000d82148040000000000000380a201001a86a90000184454800004a12a4020000000000000000000180118104800000000000000460c52000001c051008001225480400c222a4020025095201
  | 7, 1 => 0x24071008004101880000c082c40200054142000022a8a1008018905880000000000060000016101000240510080000000004006098040000455142010022a8a1008000000000000ca81c40200350d52000022a011000000000000c0000000004000480e200003006a90000012054800008c10a402000000000200230649008001505080000c022a4000000000002000240310000118214804000002c2020005802200
  | 7, 2 => 0x10000e35480000000000040000000002002306a9008019503880000c62124020045416200001aa0310000000000008000000000600350d52010002407100801183548040000000006000000000000024071000000615480400c41aa40200350d5201000240710080012028804002081c4000062416200003188290000115450804008621a4000026504200000240510080000000000006a1aa40200460d5200
  | 7, 3 => 0x3020b10080012354800000102c400000080e2000022a0710080194214804000100c400004540a201001b0429008000000000800c2a104020000000003000000000100000000004000000000400600d520000218869008000000000c0020824400000585520100000000010000000000800c6212402000000000000000000018011545080000000000040000000004001b0209000018141080000c621240200460d5201
  | 7, 4 => 0xc0b100800c5310804008c1aa400000000000100000000010010c434800004ca0840000058062000032a051008000605880400c620240000610d52010002a0a1000000000000800c482c4000000000000003020b10080105410800000b00c40200304c020000000000018000000000000000000000000000002003006a900000d810480000010aa40000610d520000000000000005415480000208804000000000000
  | 7, 5 => 0x3028210000094254804002a8a840200310c520000302861008010c434804000000000800104402000000c6a90080055150804000002c20000000000010018a621008011503880000000000060000000001002188690080012008800000b0aa4000045412201000000000180184354804006298840200154542010022a031000001603880000c21aa402004010120000000000010000000000800000000060060508201
  | 7, 6 => 0x22a09100000d821480400c2a10402000080620000000000000001635480400c222a40000360852010030a841008001604880000208804000060508201000000b0800000000000c00c082c40200610d52000001c2a900800d821480400c2a10402000000000300000000018011821480400000000000000000000000aa051008000000000400c622a4000000000002000000000080006254804008621a4020036041200
  | 7, 7 => 0x10a421008000603880400c620240000000000010000c051008000000000c00c41aa40200048552010000000001000852108040000000002000180a2010020a8210000041300800000301c4020015454201000a82a900000d4354804000000000400601152000000c051008018435480000000000040010440200003188a90000000000010000101c400000589520100000000008000205480000c0a104020063115201
  | 7, 8 => 0x318829008010441480400c482c4000042508201000000000180000000000008c082400000580a20100230629000001200880000070aa400004250820100318829008000000000800000000040062416200003106a90080000000004000702c4000040101200000aa03100000852108040000000002000581520000212841008000603880400c41aa40200460d5201000040710000085210804000302c4000003806200
  | 7, 9 => 0x3188a90080118214804000900c4020004806200001906490080181058804000900c40200038162010022a8a10000118354804008220a4020010402200000000b0808000e05880000c622a400000381620100208829008000a058804000000000400048062010032a861008018c414804000000000400310c5200000000000100000000008000002c2000000000002000140b100801810588040000000002000580e201
  | 7, 10 => 0x240b1008004105880000c620a400006211520100000000010018845480400000000060003895201002306a9000001604880400c622a4020000000002002302090000000000008000000000400631152010012a0510080002354800006419240200048552000001c6a9008000000000000c222a4000000000001000000000180000000004006419240200350d5200000240b1000001203880000c622a402003540a201
  | 7, 11 => 0x3120b1000000000000000000000040061115201000000000000000000000000702a40000000000000022a0310080012354804004a12a402006050c2010001c031000018c454800000000000600058d5200003088a9008001501880000c222a4020000000003003108a9008000000000000000000020015055200003108a9008001205880400c21aa402006050c201003008a9000000000000c00ca80c4000000000002
  | 7, 12 => 0x16100
  | 8, 0 => 0x908000000038400000002c200000000e10000000010800000040040000000242020000000003000000308080000008400000000c20200000551000000007080000000000000000000006000000610000000030800000000000800000242020000006101000006a8800000000840000002022000000000003000000000100000038400000020820000000000020000009080800000184000000218200000000a101
  | 8, 1 => 0xa880000000384000000000006000010c101000000000100000000008000002c202000000610100000828808000000000800000000040000115100000000308000000430404000022820000000c51010000000001800000000040000024202000010110000000000018000000000c0000000000000000e10000000000018000000000000000042000000105101000000308000000058400000010a202000010c101
  | 8, 2 => 0x200800000003840400000000040000012100000000908000000058400000002a20000000d4101000006288080000048400000000c202000000000000000030800000000000c00000042000000000002000000b0808000001840400000242000000000001000000000100000058404000012a2020000006101000000b080000003504000000004200000000a10100000608800000041040400001882000000105101
  | 8, 3 => 0x30800000042440400000802000000000001000000908000000050400000020020000000000000000000000000000584000000024200000000000100000000010000005840000001aa20000000d4101000000708000000000000000018020000000c5101000000000080000320404000020a20000000d4101000000000080000000008000018a2020000000001000006a88000000048400000002a200000000e100
  | 8, 4 => 0xb0808000043040000001aa200000001210100000000018000005040000000aa20000000c51000000084880800000000000000000000000000e101000004208080000000004000020a202000010410100000000010000000000c00002122020000000000000008488080000038400000002420200000000010000082080000002504040000000000000001610100000000018000003840400000000020000016100
  | 8, 5 => 0x308000000000004000001c20200000d5101000008a08000000008400000012a2020000108101000000308080000028404000001c20000000d5101000000708000000210404000001c200000011510100000000000000000000400002082020000041100000002a88000000214404000000c200000001210100000000018000021040400001082020000006100000000000180000410404000001c2020000012100
  | 8, 6 => 0x8a08080000000000000000c200000000000000000000008000003840400000042000000000000000000000000000008400000012a2020000006101000008a0808000000000c00000a82000000006101000000000100000038404000001c200000000000000000000010000002840400001882000000012100000006a08080000434400000012a20200000d51010000000000000000000080000218200000000a101
  | 8, 7 => 0x50808000000000c000002c2000000014100000000b08080000038404000002c2020000006100000000000080000018404000001c200000001210100000000010000000000800000aa202000010510000000640808000000000c000000c200000010d10000000640808000004840000001882020000000000000000b080800000484000000228202000000e100000000a8800000000000c0000190202000000e101
  | 8, 8 => 0x100000000000000000c2020000000002000000000000000048400000018a20000000c5100000000b08080000058400000022a2000000054101000008a0808000001840400000a82020000104100000000908080000000000000000c202000000e101000002a88080000018404000001c20000000000020000009080800000484000000024202000001610000000030808000015440400000822000000000000
  | 8, 9 => 0x90800000000000c000002c20200000000030000000001000003244040000000006000001610100000840808000000000400000aa2020000012100000000b080800004344040000210202000000000000000648808000000000c000002c2020000000003000004288080000000000000000c2020000054101000000108000000058400000000000400000d510000000840808000000000c00000a82020000002100
  | 8, 10 => 0xb0808000025040400000000040000000000000000508080000018400000002c20200000021000000001080000000000040000000002000005510100000000010000005840000000042000000000002000000b0800000043040400000a82000000016101000002a08000000000004000000c200000000000300000648808000045440000001802000000012101000006488080000310404000002c2020000041100
  | 8, 11 => 0x800004104040000000000000000610000000808800000045440000001282020000000002000000000100000018400000000000200000000030000086080000000284040000000002000000a101000000108000000154400000021a200000009410100000000008000001840400000000040000108101000008a880800000184000000000004000000e10100000000008000043040400000242020000000002
  | 8, 12 => 0x8688080000000008000021820200000851010000000001000000584000000004200000000000000000868808000000840000002282000000016100000004a8808000000000c00000822000000000000000000000100000058400000002c20000000021000000086880800000384000000014202000001210100000608800000010440000000000060000000003000000b08000000038400000001c202000000e101
  | 8, 13 => 0x80000254404000018020000000161010000009080800000000080000014202000001210100000208800000000000c000001c202000000a10100000000010000001840000000142020000000000000004288080000038404000002c20200000000030000005080800003504000000182200000010c100000004288080000354404000002c200000000000300000050808000000000c00000242020000000003
  | 8, 14 => 0x708080000310400000000420000000121000000064080800003544040000000006000000e1000000009080000000384000000014202000000e101000008288000000018400000022a20000000c0100000000000100000000008000000c200000000a101000000b0800000003840400000142020000016101000000000080000048400000001c2020000002100000000000080000048400000001c2020000000001
  | 8, 15 => 0x60000012101000008a880800003504000000188202000000a101000000308080000048404000002c200000011510100000000018000031040400000000020000000002000000908000000048404000000000200000d51010000003080800000384000000000000000005510100000050808000010040000000000060000002100000008a88080000310404000022a2020000100100
  | 9, 0 => 0x2000000000000000000000000000000000000000020000000001000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000004000000000200000000010000000000800000000040000000002000000000000000000000000000000400000000020000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 1 => checkCutEntry dom_119 roots_119 9 s ws hint
  | 2 => checkCutEntry dom_95 roots_95 7 s ws hint
  | 3 => checkCutEntry dom_125 roots_125 7 s ws hint
  | 4 => checkCutEntry dom_87 roots_87 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_87 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 14 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 0 = true)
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
private theorem z7_272 : ∀ i, 272 ≤ i → i < 276 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 272 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 276 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)) (range_split (range_split z7_208 z7_224) (range_split z7_240 (range_split z7_256 z7_272)))))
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
private theorem z8_304 : ∀ i, 304 ≤ i → i < 317 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 13 304 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 317 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 z8_96) (range_split z8_112 (range_split z8_128 z8_144)))) (range_split (range_split (range_split z8_160 z8_176) (range_split z8_192 (range_split z8_208 z8_224))) (range_split (range_split z8_240 z8_256) (range_split z8_272 (range_split z8_288 z8_304)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 30 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 14 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 30 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 7 → Bool) : Bool := (340266789475737914481703483222203039744 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 1]⟩, ⟨.and, [5, 7]⟩, ⟨.and, [4, 8]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [5, 10]⟩, ⟨.and, [2, 11]⟩, ⟨.or, [3, 12]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [6, 15]⟩, ⟨.or, [9, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_110757__k11_aux

theorem PEqualNP.Outside.V_meta_110757__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340266789475737914481703483222203039744 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340266789475737914481703483222203039744 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_110757__k11_aux.upper, PEqualNP.Outside.V_meta_110757__k11_aux.lower⟩
