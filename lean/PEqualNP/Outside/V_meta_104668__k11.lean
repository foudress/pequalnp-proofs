import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_104668__k11_aux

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

def dom_115 : Nat := 0xf000f000f000f000f000f000f000f
def goal_115 : Nat := 0xeeeecccc00000000cccc000000000000eeeecccc00000000cccc000000000000
def roots_115 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffccccccff000000cccc000000000000ffccccccff000000cccc000000000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfff0f000ff00f000f0f0000000000000fff0f000ff00f000f0f0000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xfefecccc00000000fcfc000000000000fefecccc00000000fcfc000000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffeeccccff000000cccc000000000000ffeeccccff000000cccc000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffaf000ff00f000f0f0000000000000fffaf000ff00f000f0f0000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffcfcccff00f000fcfc000000000000fffcfcccff00f000fcfc000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffefcccff00f000fcfc000000000000fffefcccff00f000fcfc000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_115
def pairsG : List (Nat × Nat) := [(18, 50), (19, 51), (34, 50), (34, 98), (35, 51), (35, 99), (48, 50), (49, 51), (49, 113), (66, 98), (67, 99), (81, 113), (82, 114), (83, 115), (96, 98), (97, 99), (97, 113), (112, 113), (112, 114)]
def r1sG : List Nat := [18, 19, 34, 34, 35, 35, 48, 49, 49, 66, 67, 81, 82, 83, 96, 97, 97, 112, 112]
def r2sG : List Nat := [50, 51, 50, 98, 51, 99, 50, 51, 113, 98, 99, 113, 114, 115, 98, 99, 113, 113, 114]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [54028028437042, 106803781251682]
def xsM : List Nat := roots_115.map (· &&& dom_115)
def goalM : Nat := goal_115 &&& dom_115
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x3e6b0387
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f00000000000f000f00000000f0000000f0000000f0000000f0000c000c000c000c000c000c000c000ca000a000a000a000a000a000a000af000f000f000f0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 116 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_115 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_115 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_115 == dom_115) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_115 goalM u ys) : RunD dom_115 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_115 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_115 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_115 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_115 roots_115 goal_115 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_115 goal_115 := by
    have h0 : isConstB dom_115 goal_115 = false := by decide +kernel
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

end S_115

theorem low_115 : Lower dom_115 roots_115 goal_115 6 := S_115.noCircuit

namespace S_122
def pairsG : List (Nat × Nat) := [(18, 50), (24, 88), (26, 58), (26, 90), (34, 50), (34, 98), (42, 58), (42, 106), (48, 50), (56, 58), (56, 120), (66, 98), (72, 88), (74, 90), (74, 106), (80, 88), (82, 90), (82, 114), (96, 98), (104, 106), (104, 120), (112, 114), (112, 120)]
def r1sG : List Nat := [18, 24, 26, 26, 34, 34, 42, 42, 48, 56, 56, 66, 72, 74, 74, 80, 82, 82, 96, 104, 104, 112, 112]
def r2sG : List Nat := [50, 88, 58, 90, 50, 98, 58, 106, 50, 58, 120, 98, 88, 90, 106, 88, 90, 114, 98, 106, 120, 114, 120]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [46292405475378, 81544691069538, 61754791057458]
def xsM : List Nat := roots_122.map (· &&& dom_122)
def goalM : Nat := goal_122 &&& dom_122
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x194ed3ea
  | 5, 0 => 0x53eefe43
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x28282828000000002828282800000004040404040404040404040404040404a0a00000a0a00000a0a00000a0a000140014001400140014001400140014020202020000000002020202000000005050505050505050000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x56a05
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0x3e03f80368fdc70e1e61db38000787ff800
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3f27faaf6bfde76ebf67db39725fafffcaa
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_122 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_122 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_122 == dom_122) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_122 goalM u ys) : RunD dom_122 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_122 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

def isoMv_124 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_124 : Lower dom_124 roots_124 goal_124 6 :=
  lower_iso isoMv_124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122

theorem low_119 : Lower dom_119 roots_119 goal_119 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000f000f000f000f000f000f0, 48, 52)] (by decide +kernel) (by decide +kernel) low_115

namespace S_123
def pairsG : List (Nat × Nat) := [(18, 50), (19, 51), (24, 88), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (34, 50), (34, 98), (35, 51), (35, 99), (42, 58), (42, 106), (43, 59), (43, 107), (48, 50), (49, 51), (49, 113), (56, 58), (56, 120), (57, 59), (57, 121), (66, 98), (67, 99), (72, 88), (73, 89), (74, 90), (74, 106), (75, 91), (75, 107), (80, 88), (81, 89), (81, 113), (82, 90), (82, 114), (83, 91), (83, 115), (96, 98), (97, 99), (97, 113), (104, 106), (104, 120), (105, 107), (105, 121), (112, 113), (112, 114), (112, 120)]
def r1sG : List Nat := [18, 19, 24, 25, 26, 26, 27, 27, 34, 34, 35, 35, 42, 42, 43, 43, 48, 49, 49, 56, 56, 57, 57, 66, 67, 72, 73, 74, 74, 75, 75, 80, 81, 81, 82, 82, 83, 83, 96, 97, 97, 104, 104, 105, 105, 112, 112, 112]
def r2sG : List Nat := [50, 51, 88, 89, 58, 90, 59, 91, 50, 98, 51, 99, 58, 106, 59, 107, 50, 51, 113, 58, 120, 59, 121, 98, 99, 88, 89, 90, 106, 91, 107, 88, 89, 113, 90, 114, 91, 115, 98, 99, 113, 106, 120, 107, 121, 113, 114, 120]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [62858615415346, 91504737006193, 82580064055896, 115634366591586, 46292422318386, 38840654518322]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 5 => 1
  | 6 => 6
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x2708bf40
  | 6, 0 => 0xcd1a069192263c09569c0c2d3a0d1654249a578420203355
  | 7, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000f0f0f0f00000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a3030303030303030303030303030303f0f00000f0f00000f0f00000f0f0000f000f000f000f000f000f000f000f00e0e0e0e000000000e0e0e0e00000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cf0f0f0f0f0f0f0f0000000000000000
  | 0, 1 => 0xf0f00000f0f00000f0f00000f0fe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e00000000f0f0f0f000000000f0f0f0ff0f00000f0f00000000000000000000c0c0c0c000000000c0c0c0c00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0x7316c060743b10604316a06743160970743860607436506
  | 7, 0, 0 => 0x7431606
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 32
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
  | 0, 0 => 0xffc0007fff0019b36566cccaffc3867f000ce03f807f00ff1e007e78f0fc19800066ff00003c7980fff3ffffff800000
  | 0, 1 => 0x1fc07f80ff0019bf7de6fffb003fff8000ffe03f8000000000000000ff00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffea51ffff5339b36566cccab5038654000cf53fae7f55ff9e15fe78f0fc7bea51efff534afc79abfff3ffffffd4aaac
  | 0, 1 => 0xac05180aa007bff7deffffb0015ae0000acf53fae5400ac4ae851abff53
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 1
  | 6 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x908448b
  | 6, 0 => 0xb25c85777dacd9be60d528e841e4e9c03ec86bce37f61ac400801e3f
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x100000c0100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x15a9
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 1 => checkCutEntry dom_115 roots_115 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)]]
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
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 6 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 0 = true)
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
def pairsG : List (Nat × Nat) := [(12, 76), (13, 77), (20, 52), (21, 53), (24, 88), (25, 89), (28, 60), (28, 92), (29, 61), (29, 93), (36, 52), (37, 53), (44, 60), (44, 108), (45, 61), (45, 109), (48, 52), (49, 53), (49, 113), (56, 60), (56, 120), (57, 61), (57, 121), (68, 76), (69, 77), (72, 76), (72, 88), (73, 77), (73, 89), (80, 88), (81, 89), (81, 113), (84, 92), (84, 116), (85, 93), (85, 117), (97, 113), (100, 108), (100, 116), (101, 109), (101, 117), (104, 108), (104, 120), (105, 109), (105, 121), (112, 113), (112, 116), (112, 120)]
def r1sG : List Nat := [12, 13, 20, 21, 24, 25, 28, 28, 29, 29, 36, 37, 44, 44, 45, 45, 48, 49, 49, 56, 56, 57, 57, 68, 69, 72, 72, 73, 73, 80, 81, 81, 84, 84, 85, 85, 97, 100, 100, 101, 101, 104, 104, 105, 105, 112, 112, 112]
def r2sG : List Nat := [76, 77, 52, 53, 88, 89, 60, 92, 61, 93, 52, 53, 60, 108, 61, 109, 52, 53, 113, 60, 120, 61, 121, 76, 77, 76, 88, 77, 89, 88, 89, 113, 92, 116, 93, 117, 113, 108, 116, 109, 117, 108, 120, 109, 121, 113, 116, 120]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [62867205352500, 115815677965388, 93703793030257, 115815492629592, 61763397176628]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 5 => 2
  | 6 => 9
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x4cabd8430e3729b9
  | 6, 0 => 0xd61221bdce189fc0ab927ca78b63455073bf584e3d78b30f33d087b320e0c8c40437be2d
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc00cc00cc0000000000000000033333333000000003333333300000000cc88cc88cc88cc8800000000000000033330000333300003333000033330000cc00cc00cc00cc00cc00cc00cc00cc032323232000000003232323200000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c33333333333333330000000000000000
  | 0, 1 => 0xcccccccc00000000cccccccc000000000000000333333333333333300cc00cc00cc00cc00cc00cc00cc00cc3030303030303030303030303030303c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8cb3330000000000003333000000000000cc88cc88cc88cc88cc88cc88cc88cc8a2222222222222222222222222222222
  | 0, 2 => 0x3333000033330000333300003333
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xc4184aa4188205
  | 6, 0, 0 => 0xc30a200620c287819c620c286310286818c41a18063106b08188a185006311230818c40a0076
  | 7, 0, 0 => 0xc4185006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 29
  | 6 => 34
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1e001e000000fff0007ffc001f9cdf000000e00fe07f03fc1e001e78f3f319f00066fc0001ef0180ffcfffffff800000
  | 0, 1 => 0xfff8003ff0000007fffffe1ffe1870c0cfe10fe7f003019ffd9e6ffefe000007f00001f9cdf7efbfb199cd966cb2a
  | 0, 2 => 0x1ff01f80fc03
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x9ea57fd0a2b3fffa807ffd4cbfbdffd4a2b3f55ff47f5ffc9ea57ff8f3f37bfa806ffd4c4bef0babffcfffffffd4a2b3
  | 0, 1 => 0x57f8002b30000002b5d4c615a80070c0cb410f45400307bffdbefffeff55a807f5d4cbfbdfffefbfb399cd966cb2a
  | 0, 2 => 0xaa00b80a003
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
  | 5 => 1
  | 6 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x8b460619
  | 6, 0 => 0xf476c5d5c3e03a50aed23dd25c549113328aca9e
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x50100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 19 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x1f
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 1 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 2 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 0 = true)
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
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 8 := by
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

theorem low_125 : Lower dom_125 roots_125 goal_125 8 := S_125.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(12, 76), (14, 78), (18, 50), (20, 52), (22, 54), (24, 88), (26, 58), (26, 90), (28, 60), (28, 92), (30, 62), (30, 94), (34, 50), (34, 98), (36, 52), (38, 54), (38, 102), (42, 58), (42, 106), (44, 60), (44, 108), (46, 62), (46, 110), (48, 50), (48, 52), (56, 58), (56, 60), (56, 120), (66, 98), (68, 76), (70, 78), (70, 102), (72, 76), (72, 88), (74, 78), (74, 90), (74, 106), (80, 88), (82, 90), (82, 114), (84, 92), (84, 116), (86, 94), (86, 118), (96, 98), (100, 102), (100, 108), (100, 116), (104, 106), (104, 108), (104, 120), (112, 114), (112, 116), (112, 120)]
def r1sG : List Nat := [12, 14, 18, 20, 22, 24, 26, 26, 28, 28, 30, 30, 34, 34, 36, 38, 38, 42, 42, 44, 44, 46, 46, 48, 48, 56, 56, 56, 66, 68, 70, 70, 72, 72, 74, 74, 74, 80, 82, 82, 84, 84, 86, 86, 96, 100, 100, 100, 104, 104, 104, 112, 112, 112]
def r2sG : List Nat := [76, 78, 50, 52, 54, 88, 58, 90, 60, 92, 62, 94, 50, 98, 52, 54, 102, 58, 106, 60, 108, 62, 110, 50, 52, 58, 60, 120, 98, 76, 78, 102, 76, 88, 78, 90, 106, 88, 90, 114, 92, 116, 94, 118, 98, 102, 108, 116, 106, 108, 120, 114, 116, 120]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [61771903808562, 81735112471628, 81493486219864, 41877179095090, 94756076794466, 61702748130356]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 2
  | 6 => 59
  | 7 => 34
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xcda5a994c4cc0139
  | 6, 0 => 0xfdfd1678fb022fcefaa842a3f7f4fd23f14685faef1d8f74ee5d262bd5a02b4fd53f521ecfcc128ccba6fcd3c7524398c6003b02b9965a73b71210b9b6213bcdaffe837bae5a0ed7adb1ba19ac59e2bfabe7c392a5fb77a3a4d84378a4a4584aa419e3219c47d3458e2ce43a8870eb7687a198527bbcf7f877c76deb721a0e6b70e476ec6d81282560b214fe5de930955a0c8e9358781d43567c295552bfc12f5204903b4900c2cb47d0e34d3960d27e365b9890321fc6b12f2285752cc3c1982a39445f24ddc689233de51b20b6c2f51fd30ae5139df4ce0cc297790bd32a630794ed700466d66f0114de3f
  | 7, 0 => 0xfb022fceef1d8f74dd5a9d66d37497c9ce5d6c26caad8994c9dcc0d1c4b9451aafb03a38a95904f9a6db6515a17fd5a89f0900429eb586be9ea5623e9629d1cc91edaff88ed5037677c76deb743552236b3ea21163fab46e635d6ed14900c2cb45cf79b544996c48407e18383b20f4e13960d27e34e3af232cdfff61183a16db17d70c3014e06d24
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaa00000000000000000000000155555554000000015554000000000002222222222222222222222222222222255555555000000005555555500000000aaaa0000aaaa0000aaaa0000aaaa000141414141414141414141414141414142222222222222222222200002222000055005500550055000000000000000000
  | 0, 1 => 0xaaaa0000aaaa0000aaaa000000000000000000000000000155555555555555548888888888888888888888888888888c444444400000000444444440000000000000000aaaaaaaa00000000aaaaaaab55555555555555540000000000000002aaaaaaaaaaaaaaaaaaaaaaa8000000055005500550055005500550055005500
  | 0, 2 => 0xaa00aa00aa00aa00aa00aa0000000000015401540154015401540154015401542828282828282828282828282828282c4444444555555554444444455555555aaaa0000aaaa00000000000000000001540154015401540110011001100110000002aaa80002aaa80002aaa80002aaad5555555555555555555000055550000
  | 0, 3 => 0x2222222200000000222222220000000155555401555554015555540155555402a8000002a8000002a8000002a80000000550055005500555555555555555555aa00a000aa00a000aa00a000aa00a00154015401540154015555555555555556a2a2a2a000000002a2a2a2a0000000055555555555555555500550055005500
  | 0, 4 => 0xaaaa888800000000aaaa88880000000155555555555400015555555555540002aaa8000000000002aaa80000000000055555555550055005555555555005500aa00aa0000000000aa00aa000000000154015401540154014001400140014002aaa80002a8000002aaa80002a80000055445544554455440000000000000000
  | 0, 5 => 0xaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a151515151515151515151515151515152aaaaaaaa22222222aaaaaaaa222222255445544554455445544554455445544aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a155555555540154000000000000000002a802a802a802a802a8000002a80000000550055005500550000000000000000
  | 0, 6 => 0xaaaaaaaaaaaaaaaa888888888888888955555555414141415555555541414142aaaa2222aaaa2222aaaa2222aaaa22255505550555055505550555055505550
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xc608501440c20405
  | 6, 0, 0 => 0x10308528060c808d2ca61035c214a63840c215660c81552ca60c80942ca60c620214a63842021516110202153610308548a610215128061100c2140610f20214a63840c808d60c808c2ca62432021476
  | 6, 0, 1 => 0x10320d54a610308c58a610808c44a60c80852ca611e74214a67040c214a63840c214061036c214a60c21562ca66840c214a61030851c0610320c54a60c864214a62021512ca63840c808561036021406
  | 6, 0, 2 => 0x10320250a610308c280610308d58a69c320214a69a520214a610315558a69038c214a610808d44a61030a214a638320214b612120214a610320216061032027ca610815544a60c214b280668e1030856
  | 6, 0, 3 => 0x3840c8155610308558a610320216a610308d2806103a4214a610808544a610315528063840c808c610215644a61030852a860e520230a6
  | 7, 0, 0 => 0x320214b29840f020214a710320214a01c440320214a711e0c808529c03840c8085612f0c808529c40c8b8214a710320215129ed10320214a70040c214a018910320214a710320215629c40ec20214a710322b08529c010320214a6
  | 7, 0, 1 => 0x9840c808529c010320234a6103202cc529c40c80852ca70040c8155298e10320214a710320214a1dc40c88c214a710321d08529c010320230a610360808529c40c808529379040c808529f210320214a710394808529c4c4320214a7
  | 7, 0, 2 => 0x40c2156298010808544a6
  | 8, 0, 0 => 0x10320214a6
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
  | 0, 0 => 0xffc00000000003ff0000f800000003373419ef35bff0000ffff000e03f803e003ff00ef00e079cf1b003373400033507001f00000000
  | 0, 1 => 0xe03f803e000000000000fffffffffcc8cbe610ca4000000067b000003fffc0003fffffffff0000000ffffffffffc0007001f0e7e0fe3
  | 0, 2 => 0x1c007c39f800038ffe0f181f01cfc43fc7e18c39000ffff067bfffe03f80000000007001f00660cc21fc07fc1ffc00ffffffff800ffc
  | 0, 3 => 0xffc0003e610003f0fff0ffe0fff00000038003f838ffe0ffffffff00000039e03f8c7001f0fffffff03800001ffc003ffffffe7e0fe3
  | 0, 4 => 0xe000003f9ec003fffe00ffffffce000003e000003ff01f0fffffe31c000039f800007001f00780f03e000003e003f8070cdfd0000000
  | 0, 5 => 0xe3bf83bfe73ffc0efdcf07fffdffff3737ffff35870cdfde7fbff7ffffffc1e73c6fff01f000000001c007c38003f838ffe0f0000000
  | 0, 6 => 0xffffffc19ef35bfff00efffff1be03ff37f9efff87ef1fee7fcffb
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffea4261548003ffa909ffff55c24f3734b9ef35bffa909ffff55cf23fa83eab7ff12ef05e579cf1b24f3734b9ef35a7457f68540aa3
  | 0, 1 => 0xf23fa83eab7ff00000007aad55cdb0c8cb4610ca49389092e7b4540015bd80002a8fffffff8552aa3fffffffffffffe7457f6e7e0fe3
  | 0, 2 => 0x9d15fdb9f83f8d8ba809181f01cb443e86a18c39093dfff2e7bef7f23fa820002a827457f6a760ee30dc057c154800ffffffffffffff
  | 0, 3 => 0xdb080034610423fcfff6ffedfff9015a838a83f818ba8097abf55c9915bdb9e83f8e7457f6ffedfff6fea425fffd573ffffffe7f2fe3
  | 0, 4 => 0xf6ea427fbfd573ffffa9ffffffcf22a003eab5573fffffffffffff9d004039f815027457f6c7c0fa3f23fa83eab7ff2f7dfff8552aa3
  | 0, 5 => 0xfbbfbfbfef7ffdbffddf7ffffdffffb737ffff77af7dfffeffbff7fffffff5f7beefffffff8552aa39d15fdb9f83f8d8ba8090012000
  | 0, 6 => 0xffffffebdefbdffff95ffffff5ff6fffb7fbffffb7ef7fef7fcffb
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 52 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 52 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 52 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 52 then wireAt i else 0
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
  | 6 => 27
  | 7 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xf7a7b8d0e0379701df64ab5bd876c4e6d37497c9cf097fc5cbfa0de6c9dcc0d1c4476d03a44baa91a17fd5a88d5c9d228329b9df78a8109f7829dace74da41bc6806fd8b672c3e165ea12fa059c88df7556cd20e535ce44929bc494728dd5a3c1f376cbd1c041e2e14e06d24
  | 7, 0 => 0xffa47019ce630649be7047f68a8e20287d93125060b05f565f4485972faee1db2ebb9d3527880699112cbf77
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x50101c01000000000001
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 6, 0 => 0x1c46451100010
  | 7, 0 => 0x145004
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 1 => checkCutEntry dom_124 roots_124 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 2 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 0 = true)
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
private theorem z6_48 : ∀ i, 48 ≤ i → i < 59 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 59 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 34 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 34 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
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
def pairsG : List (Nat × Nat) := [(12, 76), (13, 77), (14, 78), (15, 79), (18, 50), (19, 51), (20, 52), (21, 53), (22, 54), (23, 55), (24, 88), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (34, 50), (34, 98), (35, 51), (35, 99), (36, 52), (37, 53), (38, 54), (38, 102), (39, 55), (39, 103), (42, 58), (42, 106), (43, 59), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 50), (48, 52), (49, 51), (49, 53), (49, 113), (56, 58), (56, 60), (56, 120), (57, 59), (57, 61), (57, 121), (66, 98), (67, 99), (68, 76), (69, 77), (70, 78), (70, 102), (71, 79), (71, 103), (72, 76), (72, 88), (73, 77), (73, 89), (74, 78), (74, 90), (74, 106), (75, 79), (75, 91), (75, 107), (80, 88), (81, 89), (81, 113), (82, 90), (82, 114), (83, 91), (83, 115), (84, 92), (84, 116), (85, 93), (85, 117), (86, 94), (86, 118), (87, 95), (87, 119), (96, 98), (97, 99), (97, 113), (100, 102), (100, 108), (100, 116), (101, 103), (101, 109), (101, 117), (104, 106), (104, 108), (104, 120), (105, 107), (105, 109), (105, 121), (112, 113), (112, 114), (112, 116), (112, 120)]
def r1sG : List Nat := [12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 34, 34, 35, 35, 36, 37, 38, 38, 39, 39, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 49, 56, 56, 56, 57, 57, 57, 66, 67, 68, 69, 70, 70, 71, 71, 72, 72, 73, 73, 74, 74, 74, 75, 75, 75, 80, 81, 81, 82, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 96, 97, 97, 100, 100, 100, 101, 101, 101, 104, 104, 104, 105, 105, 105, 112, 112, 112, 112]
def r2sG : List Nat := [76, 77, 78, 79, 50, 51, 52, 53, 54, 55, 88, 89, 58, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 50, 98, 51, 99, 52, 53, 54, 102, 55, 103, 58, 106, 59, 107, 60, 108, 61, 109, 62, 110, 63, 111, 50, 52, 51, 53, 113, 58, 60, 120, 59, 61, 121, 98, 99, 76, 77, 78, 102, 79, 103, 76, 88, 77, 89, 78, 90, 106, 79, 91, 107, 88, 89, 113, 90, 114, 91, 115, 92, 116, 93, 117, 94, 118, 95, 119, 98, 99, 113, 102, 108, 116, 103, 109, 117, 106, 108, 120, 107, 109, 121, 113, 114, 116, 120]
def mpG : Nat := 0x1fffffffffffffffffffffffffff
def pool6G : List Nat := [54045274420274, 82597478151246, 82838736161880, 47396228847666, 82838919066700, 63046350025841, 111253501588066, 111296282505841, 82648580764770, 61771920651570, 81493671621964, 82597308419160, 62797980262964, 62875795287092, 42152074369330, 62875728175666, 82666195343436]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 6 => 66
  | 7 => 877
  | 8 => 525
  | 9 => 36
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xfca3a56ffaad9388fa9a7e07f5d78a13f50b1b13f49403c3f490ecd5e99a75fbe704dad0e3df57a6e0a9ec1ae0a272b6df4548b4d64eb3d1d5dbed87d1b97baccdd0280cc921fb43c5ea56eac11ed75ac016526db96108cfb49ed874b35c6029ad8774acabd2690da7e4e630a06331889e7bb6d48ed620b58e5639198cdb9e19891b0260890e09fe85e9cabf77555d4674168b857009635a67a19834612a5bd4601dac3f594311d452156d8051c871dc3dca5a8c3701c3713440d64632ee2fee2c78091528c95c4d28227f3626a205921aab9cdc17f6bf5a17440a6c12681e640fe430d20df1aa980bbbec00084bc9f2077eb0bd06300c4f0239c64c01c6b552
  | 6, 1 => 0xfeda1a1ffde2d5be
  | 7, 0 => 0x124a94ac1216783e11fcca3611bc458511949130119315e1115b715010c2f50510820ec21012983e0fec53740e9bf3170e6fa2b50e150fb00dd129210ccb350e0ca492aa0c6576df0c52c6710ba052fb0b9faaee0b37ca880b0786ce0a8910280a8682730a35e04f09ecdd2d09e8b8d709e815d9098f4acd093deaba090bc326089e3b37089a90f10891d3ec087b95a0087b508f0877c898082dcb2a07b3f6a507689f950728576d06e6a5af06da9beb05b0d54a0573648d05356f3f0531292b04dec94f04d04f75047e33be03a601e302c0323a029d95b701e3fbdb01db182601d9bbc601cb17110153bb1500bd337000a61875008cadbf0082846700086ca6
  | 7, 1 => 0x255f1053251ff9a024a7126b249ed592246cacb8244f057323daaaca22fa8dcb22ee04ba22eb418d2290d0282271615e2220601b21aef5ac2180fbc1214ee9ae214a7dcd20cd21e820ae5540209172372078117a200418631ffdbfd21fb278471f33d85e1ed15e401ec9a6f71e6bce7c1e40eba91e22fe391df8bd821d524b421c8e841f1c71e4881bb52a8d1b28e6421a8ed1bd1a8af6b419edad7f19a027c118d90b41188ddd57188bb0621885cd541815c0da17f3691517e67a6017dcf0d8179f56e0175f864b175e0d3116ac241d165248d9163d2d1715e1007b158ea45c155cd01c14e9bf22143cdd421424bc5813fdc17713cca60e1380f38d13675ed8
  | 7, 2 => 0x36c2c61036b585e2368c4a3b36823e5536156009352a871634fb3b3333b070ed33a7fd003382ae1f33153461328181fc327dfa05327a358731932a86312906ef30fdd95130c7cc3530c1874830b6c09b300cc5472f3605002f3496002efc0c8a2ee83a8a2ebf4c122ea2529b2e62bb862e5488252e08965c2de1a7bd2da28bf22d7716ed2cc663a72bef5f272bd80c312bb31bf82b895bc02b6ded562adb17f52a838c252a6230c029e3487529aa786a293cc1c128e7344628b5ac20289969d028115a8227eb5c7527c49a3a279dba682757fe68274327e3272ca486270a080326ee0abc26653d7e263428a326332fcf2604191425fe02b425b64e9e259602d1
  | 7, 3 => 0x488aaf3a48471d164842a79c483e998a47fe183d47ea74944767001747629c2a46c10f3d464570ed463fb21946343317461875a545b5c21a4575c7ca45553f8844c5664a442856a043ce9078434e2aa4433ac4fe42eea78f42ea6715428bfec14207394041e127b141c8dd0941bfbb2641af5a81419026f0412ec88440d2088b40bc82d5407d670a4074f29f406732c9403d4dc33eca3a3f3ec2225c3ea2494b3e43a00d3df1af803dab0aa53d6d90453cf23fa03ccb2da33cabcc2d3c2e3a943c26095c3bc6ce883b9c97af3b6e41603af7f12a3adc8da83abcb91e3a6769953a12801f39c4b5a939c3ebeb395d73d2393dcc74380140bd380135dd36e04617
  | 7, 4 => 0x5c5f392f5bf9ce315bb5aa935b9b31fa5b71ce475b2f385c5b21f82e5b0e716459b96e77593190ac584c301f5833e86857ef206b57e3f66c570331b856e1778d56db7eb156cf2e8f56b5173b56b3e7e056b1918656996fef566ff81e562077c3556ef3b35566d9d95506e36754d16d1a546b02085455a11554357bce53b74a9a539ee276533f520a531613a65283bea751f3d5ae51bceae6512140b0511e7b2550447e7d5025c54b4fd24aa64f96f76b4f8217a04edfaee24e6491014e5062214e04f6154d8ff10f4d1dba7f4d11f1314ca12d4d4c83a5fa4bec6c984bd606374b21f5f64b1f58a549dd75b7498c6bec496638ed494dc8ea493c1125491384b7
  | 7, 5 => 0x71f0a601713c407e70d40c7e70bf0e7c708c04e0705a60a2703e3a6a6ff9f4c36ed9ebf36e93a4626d0287296cf638bd6cf2899a6c7f68416c5f0b096bf5dc346bcf0e766b828e3b6b7f01cc6b704acf6b34f9f16b0d74ed6b03f0276a9842116a5d6d8d694ad3366931d896690039886884795d67f866216782860067607f7d6713104d66f00f7066e94840669225b265f834e6659cd13d656a310665148ae764e9940364c6c071649f9cbd6482279c64271bc163a10d95630a18df62f2ad8e61e7721761b207b261a56128619bbb0c6134f11b60927ba85fc575fd5fa1511e5f4173ee5ec709475e5e39bd5e253fc65e0842b65de5ef405d557ca95c6f0635
  | 7, 6 => 0x85a16367852758b684d3cffb84b54a5f84b001f284a63bd9848f9194847892e4844e2534840328a083af9dc383af0ef983337b938319158283134f6282a48f0e8286d9c88266625e82649a208255a15a821c838c81ce560881c1eef581b2137381a4018580b06233806297bd7ed47d647ebd748f7e1cc0b37ddf644f7d870b357d475ee27d2177ed7d0df1417cc8de507c5e952b7c06d0a07ba719f27b7453dc7b5f54757b594f7c7b205a2c7b0af8cf7a33cbf27a219d0b799459167923b56e7918179b786ac26e77be71ec77a19b8977919002776d562d76f25705765d3c6c7533679174c24d2f73405c5672b1571272723b47721a85c3720bcf6a72045d52
  | 7, 7 => 0x9b7673659b680f909b56ddee9b3fa7739b0e5f319abc16a09a8db0ae9a75bfff9a552cae9a383f6a99a96ef699a7df6a994f053598deb09c9886f9ef9810e8aa980233ce96ffd3bf96ec295d96c38503960ed42695cf48e89531616493b4f316937bc7e492cbdb9a929ff4d291d10b019194307a9162ab0991238f3e91109a7f910866ae8fd9e90b8f89be728f7062738f5a87fa8f58542e8e51afca8e1d882c8e0bc07a8de4625f8dc931fe8d93fd858d32f1478d321c798d1a424e8c3351a28c1c911a8b6ea78d8a87e84989b4ce2488f805f588de689b88bb8eed88a91eb688856b3a8876fd1487ef607b875cc5a7875bae16865fd6458645f25586388b14
  | 7, 8 => 0xaff90b2baff6235bafe89d7eafa095e0af4ca8e9af39fd97ae34a141ae31b906ad5428b2ad3007c6acc2a15dacbd1471ac9d4b7eac65e7a8ac5bd2c7ac523555ac2d1129ac16f3faabc92984ab739c09aafffa6caa9420a4aa5056b2aa1d5a1ca9e43a3ca9c70475a9966fc6a92d13a9a8c8c70fa826bf85a7beda6da7a959eca6b7216ca681b707a668c145a5ed39f8a5ecd2b1a5112a3ca47ea962a4291be7a3b10deea359989fa2d7f20ba2c9a55ca299a634a209c314a1ff4b3ca1c4a359a1bba7cca0c97d86a0c698b2a003669f9fa7d0499f73db939e7e74ea9e5a14da9e4b06549e1e2fe69e176ecb9d7261319d0baa739cda10aa9cb6e0b29bd8e9f9
  | 7, 9 => 0xc3aba13ac38904b7c3246cf4c2b50eb4c2a8e7b8c292d9e1c25696b2c24691a7c1cd4310c1894602c17e92afc1389ad5c0c99b53c047c27ec0266b67bff1fc78bfd151e2bf7ad17dbf3f0888bf127549be844f39bdcde662bd492427bc7cbc86bbc864ccbbc3745abbb2d512bba7e2a8bb0557aabae4bf4cbace1b3bbaa00935b9f8178bb9f0fb6ab9a4f6d3b94cd0e8b91a2336b908a40ab8c3dad5b8342741b7c8b347b78b51cbb6c626e1b63473b7b5c9bb84b5a3bbd3b574d8fab55bb435b5582c3eb54488cab50de9bfb50cda0bb4098ec8b3dd09e5b3dc40a1b3a1fe6eb35a91ceb2e6f780b23aac22b1ea7882b134eff2b12eba5eb125e16cb03068af
  | 7, 10 => 0xd331080cd275bea4d2514c02d240b5b8d202a09cd1d9204fd16d7dc2d140a754d0daff20d0a8c17ad066fb3cd045cd86cfe00e55cfcce651cf64d7cccf57979ecf007eb0cefcf6b9cec6b64cce2061b1cd886acdcd7581b5cd46c8e9cd2dcdf1ccccd2a2ccb0237dcc9c318dcc8bc1fbcc669e25cc478247cc057ca9cbce7f2ccbc5e90bcb9fec7acb9de560cb86661ecb24dcb8cb214f4fcb03894ccad384d9ca413250ca31ef17c9f7080bc98542edc945605bc8c84686c8958e33c847c3bdc7e7b523c770eb89c6b7e4fdc5d810bac5bbbe75c5687563c56630fac5411131c537b917c5330afec5321e52c5186684c4ce538dc465a25dc4556c58c42598aa
  | 7, 11 => 0xe459506ae44858dae3e5fccbe36cade1e329c42fe31ee36be31ab5a9e26e299fe23a58aee1e899f6e1db59c8e1d7d1d1e1c74f9de16b748fe163807ae13de105e0a9ec1ae02fe6a6e0268d43e021a401e004ade6df690362df669d13df358e02dea88205de50faa1de096a95ddbba01fddae5ff1dd5f9754dd455094dcdda2addc203b73dc198727dbd46349dbbbd8b2db60e298db2e107ddae8fa02da1b93c2d9ec8cf9d969bdaed8b3a6c1d896998dd7f3419cd7d4e6b9d71006a7d6fde017d69cffafd6711ffdd670a0d3d663dfcfd63069a2d5fe0f03d545c405d52c3a82d4c81b18d460756dd4550fcad43ee6d4d40d082cd3cffe8dd3bf3db6d39c51fe
  | 7, 12 => 0xf51533c6f4cad83af48dc47df46e1d1ff3e65ab9f2f19ae5f234ecb7f1e5d68df1a6c6a7f180af1bf0b3f493efeb3a30efd50b66ef55f99cef2bee39eefe3d26eea940afee5b7639ee0f2c2aee0c8738ee08eb95edc280a3edbdd211edb1d2a7ed853575ed4a3ecaed32a9ffed145c1aecc76e41ecc76811ecc37b31ec1a5c24ec0c0acfeb50b2f4eb477ce2eb1ba777eaf91bcfeae07d5beab89a10eab07953ea5ac554ea55b66aea450fffe9f30323e9d2a346e984d8d0e8b96856e8a85c02e8975068e8551ca6e82947f4e7911db5e76f26d8e74bdd42e7014dfae668c321e6422b07e5d3c32de5abbc3ae592816be5170c23e4d0d922e485ba91e473c037
  | 7, 13 => 0xff900cd5ff7f6ccdff369054ff0e5f39fed7e13afe756334fe3e28e3fe1ab7c0fdacc1effd9c6aa0fd94492dfd3cf676fd03d696fcd3c5d1fc792c06fc6db308fc6a6169fc67ec09fc5fb3e8fc5978d2fb44f4a7fac76612fa6d2ca9fa4772e4fa009b7ef9dc8960f9d702d7f9573119f926833ff8e643b8f8cce7b9f8b68fc1f89ec72ff85763bff8452433f7ae3510f7a652a3f7a0f4e2f748b841f7481018f6c39d6ef6c0d7e3f68800fcf66241cdf5ef30d3
  | 8, 0 => 0x28d33cda28c93b4a2837ab3426e916e926bb18582603f20d25ece7b725050bbd24bbdf5924b7414724582c84212b6303211ed87820d53b2f20d44a152073dbac1fdcceb81ee09f861ebe6d631d6cc1251cf51ab41ca7503e1bcad3701a69146e19cec221191da05119056fde179e9253168f19c1166078f415c9f8f4155cd01c14e4c63814d8760713e03d4013d5d67113525e1412afea6012621fea12034bf41134d98b10cf47f7100673930e5087eb0d8df5e50c7be21b0c5d09e50c3965cf0b179fc80b0609310a7c280e0a1fa6d609362f25090539cd07778738072f7f9a06e1b5240681adb4040b5797039fa6b5030285c302c61e3b0207384501203cb5
  | 8, 1 => 0x4729fcca454ab35b451c491b44a1f91244542e9c431145a44210a9cf41bedf38416b83fa41579f7d4129e34b411db98440c24e1740bb7374400668273fb6052e3f3c68383f2f8ff33ea9d6383e8e344a3e70b6583d09ae7a3b6409d33ab9038339fd135939d33962394fb8b438fa1ff638bf936638b59803379bce513758d8c135fd664934fd8f9434ee810e3415ef4933af252d3380ffa73320e7c3331bd8e2326090e231fa58a8316461b030f8a7682f822b562f407caf2ecb0af82e8161812e33970b2de250752d8fa4172d5db3a82d3767d92c54b4db2c07c3d52bef5f272b61d0852b1fd4852a68cb132a23fcd82a134ad929cf964b299e18fb28e43b1e
  | 8, 2 => 0x61c4ca0961aab76f619d587e6176ff9361437d3a60de9ed75ffebdc45fe8db155ed814615e76f40d5e46c38d5e2929975e10b92b5df314645d220a4f5cf92bd15cd9d4965ccd19515c5f392f5c09abb45bbbe13e5b104e755b03cc9f5b0107145aec5f875a659f515a4f1bf45a3189ca5a2c7f7159e3bf5458afec9556dea97556cab36256bc14ea555817c954faa4b65471611c536d36bc5320374052f4ce4052c7434052993f325259d3f652564fcc51e8ca4851b693ab5184b1504fd860234ef8d9b44ed7a1fb4d5b0f1f4bc1e32f4bb054c54b8cf7014b7de2204a80849f4974c04748c49ed048812873485d335648262bfc479eb2bf4750e8494747e7a8
  | 8, 3 => 0x7c9d6db97bf5a68f7be224367b71e4607b6994847b4f81ea7adff66a7a915ed17a8977857a4a86af79fcbc3978ddd36878bbf1df78684b4e7824a817781bbe887806fb3477d546257761408c7719b25a7656ba3b75ae762f741e585273d65445739aba4d737e3fee72b23c1771d18b37712eded37124643071219ea5709007b37014b70e700d6a296e9f6f316deb298d6ddf9bf86ddf391b6d7021b16ccba2d86c7230226bc50eb06ba5f3e66ba28d866b6945db6aad1ab569f4777369a020e96990f250694327da68cac9576810f87c66a00faf669636966633c4bb66337e2b65cf86ba65a3f96a63ea43a3632f3cb562af06496256236e623d59bb61f8a7b8
  | 8, 4 => 0x95aafc0f94be327a948b2054943c37c093ef512a93b4f316936e5d7d9292db56924c0e4492251e76913ca0a890f3b9b0903fd50c9016997d8fd5b8278ebfc4d98ebcff4e8e51afca8e446f9c8e2a5d028d7050208d2ca4e58cf9d90f8cf5db518ca08ee28bf9ac1f8bf8ef468b485b348b313f378b1197d98af699a08a59084f8a31c0758a2c30a988895147887fc317873abcfc873a781287229b2986b12f5d869920c38679d8ee863e8dca862c0e7884554d61843c13038379858d8366f5eb8335bccb82912c5381a0fddb81825f16817a4a49814eb24380761e00805cdfa18028538a7f4e6f717ee18e567e64327c7e439ce07e29b6107dbe67387caee35a
  | 8, 5 => 0xb6c71285b655f301b5fea94eb574d8fab55cf615b4e46663b4ca53c9b4c678f3b3a73663b36f1e86b3294770b2f97e81b2eae545b2aee19fb270e6dfb1c7f7b8b1b9b89cb1969067b1835a13af29480eae0204a9ad512624acf5c393ac857047aba938e9aba72f48ab8d39dcaaf8f363aaab0016aa8f5ebaa9167427a81a4110a7451c10a6ca2c42a69ea38aa6132c8fa3bc95ada2dc573ea2856c09a22ad984a1227608a0580e3aa01ea3699fdffdca9ef185e49d74f3089d5b548d9d4346a79cf57c319c702a6a9c5450049b2729919abe4f199a1ae87b99f3538199563c299953801d9856c76d97c1956c9749932f973ed5bb971b78fa96bfd52d961097e3
  | 8, 6 => 0xd4f48d21d4e71ac7d4a1fb70d4950c5cd4289873d395ba5ad303e22ad2e7ae7fd220727dd2093797d170931fd157a9bfd134612bcf7e006acf56029bcee4c0d7ce092ae1cdfdc547cd6a2309cd1adb1fcb9ed109cb510693cb4a5d35caa8a944ca6f605dca30b375ca247a61c9c5b1c5c9c2ec3ac954b4f9c93813c2c8056c20c74fc98cc749d4ecc57e8c6bc50d2899c4c3a943c4852277c44606acc4068671c397ce49c292d9e1c25b793ec24a4dcbc2054b3fc1c7c6d9c0b1d38bc01f313fbe91cc00be9151c1bcfa3e40bceb6dddbcb08eaabca76cc7bc61b383ba7e2584b9797ea2b9344ae2b8c3dad5b8a6039ab816bc4ab7f3667ab7709ca2b6e81122
  | 8, 7 => 0xf8213c27f81e769cf7705476f5d284e5f4e5aef1f4abbd70f2d80fa1f2a3282df2301733f1551f9cf062e301ef463ff4eef680fbeef0d408ee43f5cfed1372d8eb9a0147eb96dffceb6e52dfea5ac554e9b0e5b2e8975068e7a23e5ee6c9add1e6b6c017e6666fb2e60659a2e548998ee5439b84e5010fa0e4fa4eb6e4ee52bee3e7eb29e3db6be9e0197569dffc3c88dff6d8e6dfdf8bdfdfdbee33dfae7212df7e4a35df632782df333469df3041e7deea97d0ded08536dd999779dd2676c2db9cc1d4db8dcdb0dacbd15ada67937ed9997548d980a4dad95c10dbd92f797bd8bf007fd863f1f0d833a1aad76b586dd7575791d744e4e4d64c5e49d553ab03
  | 8, 8 => 0xfea82cddfe1aa226fcfd74c7fc1715cdfbd7cab9fbb805a1fbb7c077fb6a3b2bfaea3f8cfa3b72c5f9eda84ff88aecd1f855826c
  | 9, 0 => 0xf7e6f7f4f4ea3e47f1b3c92fe0183b01dec9a6b6ddcd7784d54d50f2cd3d5fe9c56e85b2c2f82f95b777c4cfb398956eb34acaf8ac004ad6aa83b7faa4f402a5904481bd85e9baae7be7163e4d8b8bdc4328eb013d421e4436c21e2331caa44b30be63352efa42272a92cbe419d9378512859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff06b831c80542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffffffffffff0000000000000000ff00ff00ff00ff000000000000000000ffff0000ffff0000ffff000000000000ff00ff00ff00ff00ff00ff0000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ccccccccccccccccccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffff000000000000000000000000
  | 0, 1 => 0xffff0000ffff0000ffff0000ffff000000000000ffffffff00000000ffffffffeeeeeeeeeeeeeeee0000000000000000ffffffff00000000ffff000000000000ffff0000ffff00000000000000000000ffff000000000000ffff000000000000ff00f000ff00f000ff00f000ff00f000cccccccc00000000cccccccc00000000
  | 0, 2 => 0x11001100110011ffffffffffffffffeeeeeeee00000000eeeeeeee00000000ccccccccffffffffccccccccfffffffffefefefe00000000fefefefe000000000000ffff0000ffff0000ffff0000ffffffffffff00000000ffffffff00000000ff00ff00ff00ff00ff00ff00ff00ff00fffefffefffefffe0000000000000000
  | 0, 3 => 0xfffafffa00000000fffafffa00000000ffeeffeeff00ff000000000000000000ffeeffeeffeeffee0000000000000000ffaaffffffaaffff0000000000000000ffaaffaaffaaffaa0000000000000000fafafafa00000000fafafafa00000000ff00ff0000ff00ffff00ff0000ff00fffffefffe00000000fffefffe00000000
  | 0, 4 => 0xffaa0000ffaa0000ffaa0000ffaa0000cccccccccccccccccccc0000cccc000000000000ffffffffffffffff00000000fffe0000fffe0000fffe0000fffe0000ffffffffffff00000000000000000000ffff0000ff000000ffff000000000000ffff0000ffff00000000ffff0000ffff00ff00ff00ff00ff00ff00ff00ff00ff
  | 0, 5 => 0xffeeffeeffeeffeeff00ff00ff00ff00ffff00000000ffffffff00000000ffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fff00ff00ff00ff00ff000000ff000000aaaaffffaaaaffff00000000000000000000ffffffff00000000ffffffff000000ff00ff00ff00ffffffffffffffffffffffff00ff00ff00ffffff00ff00ff00
  | 0, 6 => 0xffffffff0000000000000000fffffffffefefefefefefefe0000000000000000fcfcfcccf0f0f000fcfcfcccf0f0f0000000000000000000fffffffffffffffff0f0f0f0f0f0f0f0f0f00000f0f00000ff00ff00ff00ff0000ff00ff00ff00ffeeeeeeeeeeeeeeeeee00ee00ee00ee00ffeeccccffeecccccccccccccccccccc
  | 0, 7 => 0xffff0000ffffffff0000ffff000000ff00ff00ff00ff0000000000000000fffaf0f0fffaf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000ff0000ffff0000ffff0000ffff0000ffffff0000ff000000ffff0000ff000000ff00ff0000000000ff00ff0000000000ffffffffff00ff000000000000000000
  | 0, 8 => 0xfafafffffafafffffafafffffafaffffffffcccc00000000ffffcccc00000000ffffffffffffffffffffffff0000000005050505050505050505050505050505aaaaffff00000000aaaaffff00000000ff00ff00ff00ff00fffffffffffffffffefecccc00000000fefecccc0000000001010101ffffffff01010101ffffffff
  | 0, 9 => 0xffaaffaaaaaaaaaaffaaffaaaaaaaaaa33333333333333333333333333333333fafafafafafafafafafafafafafafafaeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffffffffff00ff00ffffffffff00ff00ffccffcc00000000ffccffcc00000000ff00ff00ff00ff00f000f000f000f000cccccccccccccccccccccccc00000000
  | 0, 10 => 0xffffffffffffffffff00ff00ff00ff00ffffffff00000000ffffffff0000ffffffaaffaa00000000ffaaffaa00000000aaaaffffaaaaffffaaaaffffaaaaffff00ee00ee00ee00ee00ee00ee00ee00eeaaaa0000aaaa0000ffff0000ffff0000cccccccccc88cc88cccccccccc88cc88ffaaffaaffaaffaaffaaffaaffaaffaa
  | 0, 11 => 0xfafa0000fafa0000fafa0000fafa0000ffffffffff00ff00ff00ff00ff00ff00ccccccccffffccccccccccccffffccccccccccccccccccccccccccccffffffffffaaffaaffaaffaacc88cc88cc88cc88aaaaaaaaffaaffaaaaaaaaaaffaaffaa33333333333300003333333333330000aaaaaaaaafafafafaaaaaaaaafafafaf
  | 0, 12 => 0xffaaffaaffaaffaaaaaaaaaaaaaaaaaafefeccccfefeccccfefeccccfefeccccffeeff00ffeeff00ffeeff00ffeeff00aaaaaaaaffffffffaaaaaaaaffffffffffeeffeeccccccccffeeffeeccccccccf0f0f000f0f0f000f0f0f000f0f0f000fefefefefefefefef0f0f0f0f0f0f0f000550055005500550055005500550055
  | 0, 13 => 0xff00ff0fff00ff0fff00ff0fff00ff0fffffffcc00000000ffffffcc00000000ffffffff00000000f0f0f0f0000000000f0f0f0f0f0f0f0f0f0f0f0f00000000aaaaffaaaaaaffaaaaaaffaaaaaaffaacccccccccccc0000cccccccccccc0000ffffff00ffffff00ffffff00ffffff00ff000000ff000000ff000000ff000000
  | 0, 14 => 0xffff0000ffff00ffffff0000ffff00ff00000000fffffffffffffffffffffffffffffffffffff0f00000000000000000cccccccccc00cc00cccccccccc00cc000505050505050505000000000000000001010101010101010101010101010101ffaaaaaaffaaaaaaffaaaaaaffaaaaaaffffffffffffffffffff000000000000
  | 0, 15 => 0xffffffffff00ff00ffffffff00000000fafafafafafafafa0000000000000000ffaaffaaffffffffffaaffaaffffffff00000000ffff000000000000ffff0000ffffffffffffffffffff0000ffff0000ffffffff00000000ffffff00000000000000ffff00ffffff0000ffff00ffffffff00ff00ff00ff000000ff000000ff00
  | 1, 0 => 0xffff0000ff000000ffff0000ff00aaaaaaaaffffffffffffffffffffffffffeeaaaaffeeaaaaffeeaaaaffeeaaaaffaaffaaffaaffaafffffffffffffffffcfcfcfc00000000fcfcfcfc00000000aaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaaaaaaaaaaffffffffaaaaaaaacccccccccc00cc00cccccccc00000000
  | 1, 1 => 0xfafafafafafafafafffffffffffffffff0f0f0f0f000f000f0f0f0f0f000f000ffeeffeeeeeeeeeeffeeffeeeeeeeeee0000ffffffffffff0000ffffffffffffffeeffeeffeeffeeffeeffeeffeeffeeaaaaaaaa00000000ffffffff000000000f0f0f0f0f0f0f0f0f0f00000f0f000000050005000500050005000500050005
  | 1, 2 => 0x550055005500555555555555555555cccccccc00000000cccc000000000000fefeaaaafefeaaaafefeaaaafefeaaaaccddccddccddccddccddccddccddccddaaaaffffffffffffaaaaffffffffffff00000000ffffffff0000ffffffffffffeeee0000eeee0000eeee0000eeee0000000000000000000000ff00ff00ff00ff
  | 1, 3 => 0xffffffff00000000ffff0000ffffeeee00000000ffffeeee00000000eeeeeeeeeeeeeeeefffffffffffffffffffffcfc00000000fffffcfc0000000000ff00f000ff00f000ff00f000ff00f0ffaaffffffaaffffffaaffffffaafffffefef0f0fefef0f0fefef0f0fefef0f0ccccccccccccccccccccffffccccffff
  | 1, 4 => 0xffff0000ffffffffffff0000ffffffffaaaaaaaaaaaaaaaaaaffaaffaaffaaffeeeeeeeeffffffffeeeeeeeeffffffff00550055ffffffff00550055fffffffffefefefefefefefefefefefefefefefe0000000000000000ffffffff00000000fffff0f000000000fffff0f00000000011111111111111111111111111111111
  | 1, 5 => 0xccccccccccffccffccccccccccffccffffffffffffff0000ffffffffffff0000ff00ff00ff00ff00cc00cc00cc00cc0033333333000000003333333300000000ffff0000fff00000ffff0000fff00000ccccccccc0c0c0c0ccccccccc0c0c0c0fefefefef0f0f0f0fefefefef0f0f0f0ffaa0000ffaa00000000000000000000
  | 1, 6 => 0xfafafafafffffffffafafafafffffffffffffffff0f0f0f00000000000000000ffff0000ffff0000ffff0000f0f00000ffeeffeeffeeffeeeeeeeeeeeeeeeeeeffff0000ffff0000fcfc0000fcfc0000ffeeffeeffeeffeeaaaaaaaaaaaaaaaaffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000
  | 1, 7 => 0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcaaaaafafaaaaafafaaaaafafaaaaafafcccccccc0000cccccccccccc0000ccccff00ff00ff00ff00ffffff00ffffff0000000000ffffcccc00000000ffffccccffffffffffffffff00000000ffffffff005555550055555500555555005555550000000000ff00ffffffffffffffffff
  | 1, 8 => 0xfffff0f0fffff0f0000000000000000000110011001100110011001100110011ffeeffeeaaaaaaaaffeeffeeaaaaaaaaffffffaaffffffaaffffffaaffffffaaaaaaaaaaaaaaaaaaffffaaaaffffaaaaffaaffaa00000000aaaaaaaa00000000aaaaaaaabbbbbbbbaaaaaaaabbbbbbbbffff0000ffff0000ffff0000cccc0000
  | 1, 9 => 0xffffffffffff0000ffff0000ffff0000ff000000ffeeffeeff00ff00ffeeffeeff00ff00ffeeffee00000000ffeeffee00000000ff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00ffffffffcccccccc0000000000000000ffaaffaaffaa0000ffaaffaaffaa0000
  | 1, 10 => 0xffffffffffffffff0000000000ff00ff3333333333333333333300003333000005050000050500000505000005050000ffaaffaa000000000000000000000000aaaaaaffaaaaaaffaaaaaaffaaaaaaff0f0f0f000f0f0f000f0f0f000f0f0f0011111111111111110000000000000000aaaaaaaaaaaaaaaaaaaaffffaaaaffff
  | 1, 11 => 0xfffff0f0fffff0f0fffff0f0fffff0f0ff00ff00ff00ff00ff33ff33ff33ff33ffee0000ffee0000ffee0000ffee0000ffffff0000000000ffffff0000000000ff00ff00ff00ff00ffffffffff00ff00ffaaffaaaaaaaaaa0000000000000000fffafffaff00ff00fffafffaff00ff00f0f0f0f0f0fff0fff0f0f0f0f0fff0ff
  | 1, 12 => 0xf0f0f0fff0f0f0fff0f0f0fff0f0f0ffffffffffffff0000ffff0000ffff0000ffeeeeeeffeeeeeeffeeeeeeffeeeeeeffffffccffffffcc0000000000000000ffaa0000ffaa0000aaaa0000aaaa0000ffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000fffafffafffafffafffafffafffafffa
  | 1, 13 => 0xffff0000ffaa0000ffff0000ffaa0000fcfc0000fcfc0000fcfc0000fcfc0000ffffffff00000000ff00ff00000000000f0f0f0f0f000f000f0f0f0f0f000f00f0f0f0f0fffff0f0f0f0f0f0fffff0f0ffffffffffaaffaaffffffffffaaffaafffafffafffafffa0000000000000000fffff0f0fffff0f0f0f0f0f0f0f0f0f0
  | 1, 14 => 0x550055005500550000000000000000ffffffffffaaffaa00000000000000000055ffff0055ffff0055ffff0055ffffcccccccc00000000cccccccccccccccc00003333ffffffff00003333ffffffff0000ffff0000ffff0000ffffffffffffffff0000ffff0000ffff0000ffffffff05050505000000000505050500000000
  | 1, 15 => 0xffffffff00000000fffff0f000000000fffefffefffefffefffefffefffefffeaaaaaaaaffffaaaaaaaaaaaaffffaaaaff00ff00ff00ff0000000000ff00ff00aaaaffffaaaaffffaaaaaaaaaaaaaaaa0055000000550000005500000055000033333333330033003333333333003300fffffffffff0fff00000000000000000
  | 2, 0 => 0xaaaaffffaaaaaaaaaaaaffffaaaaaaaaffaaf0a0ffaaf0a0ffaaf0a0ffaaf0a00055005500550055ffffffffffffffffffffccccffffccccffffccccffffcccccccccccccfcfcfcfcccccccccfcfcfcffefefefeaaaaaaaafefefefeaaaaaaaafffafffaf0f0f0f0fffafffaf0f0f0f0aaaa0000ffff0000aaaa0000ffff0000
  | 2, 1 => 0xffffccccffffccccccccccccccccccccffffffffffffffffffaaffaaffaaffaaffeeffeeffeeffeeccccccccccccccccfffaff00fffaff00fffaff00fffaff00000000ff000000ff000000ff000000ff00000000ffffffff0000000000000000ffaaffaaffaaffaaf0a0f0a0f0a0f0a0eeeeffffeeeeffffeeeeffffeeeeffff
  | 2, 2 => 0xff00ff00ff00ff00ccccccccffffffffccccccccccccccccff00ff00ff00ff00ff00ffffff00ffffffaa0000aaaa0000ffaa0000aaaa000011110000111100001111000011110000aaaaaaaaaaaaaaaaffaaffaaffaaffaafffffffff0f0f0f0fffffffff0f0f0f0fffafffafffafffaf0f0f0f0f0f0f0f0
  | 2, 3 => 0xaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbfffa0000fffa0000fffa0000fffa0000ff00ff00ff00ff00ff00ff00ffffffffffccffccffccffccffccffccffccffccffffccccffffcccc0000000000000000aaaaaaaaffffffff0000000000000000ffffffff00000000ffffcccc0000000000550055000000000055005500000000
  | 2, 4 => 0x550055555555550055005555555555fffaf0f0fffaf0f0fffaf0f0fffaf0f011111111000000001111111100000000ffeeccccffeeccccffeeccccffeeccccaaaaaaaaaaaaffffaaaaaaaaaaaaffffffffffff00000000fcfcfcfc00000000ffaaffaaffaaffaaffaaffaa00000000aaaaaaaaffffffffaaaaaaaaaaaaaaaa
  | 2, 5 => 0xff00ff00ff00ff00ff000000ff0000aaaaffffaaaaffffffffffffffffffffccccccccccccffffccccccccccccffffffff0000ffcc0000ffff0000ffcc0000ffffffffffccffcc0000000000000000f0f0f0f0f0f0f0f0f0f0f0f0fffffffffffafffafffafffaff00ff00ff00ff00ff00ff00ff00ff00ff0fff0fff0fff0f
  | 2, 6 => 0xaaaaaaaaaaaaaaaaaaaaaaaafffffffff0f0f0f0f0f0f0f0f0f0fffff0f0ffff3333333333333333333333330000000000ff00ff00ff00ff00cc00cc00cc00ccffaaaaaa00000000ffaaaaaa00000000ffffffffff000000ffffffffff000000ffffffffffffff0000000000000000000000ffff0000ffffffffffffffffffff
  | 2, 7 => 0xffaaffaaffaaffaaffaa0000ffaa0000ffaacc88ffaacc88ffaacc88ffaacc8800000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafaf0000000000ff00ff0000000000ff00fff0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5ffffffff00003333ffffffff00003333ffffffffffff0000ffffffff00000000
  | 2, 8 => 0xffaaaaaaffaaaaaa0000000000000000fefefefefefefefeaaaaaaaaaaaaaaaaccccccccc8c8c8c8ccccccccc8c8c8c80000000000000000ffffffffff00ff000000ffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff00000000fefe0000fefe0000fefe0000fefe0000fefefefefefefefecccccccccccccccc
  | 2, 9 => 0xaaaaaaaaaaffaaffaaaaaaaaaaffaaff33333333303030303333333330303030ffaa000000000000ffaa000000000000ff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000ff00ff00ffaaffaacc88cc88ffaaffaacc88cc88ffaaffaaf0a0f0a0ffaaffaaf0a0f0a0fefefefeccccccccfefefefecccccccc
  | 2, 10 => 0xfffffcfcfffffcfc0000000000000000ffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000000000000000ffffffff00000000ffffffffffffffffaaaabbbbaaaabbbbaaaabbbbaaaabbbbccccccccffccffccccccccccffccffcc000000000000ffff000000000000fffff0f0f0f00000f0f0f0f0f0f00000f0f0
  | 2, 11 => 0xccccccccccccccccfffffffffffffffffffcfffcfffcfffcfffcfffcfffcfffcffff0000ffff0000cccc0000cccc000000ff00ff0000000000ff00ff00000000ffffffffccccccccffffffffcccccccc00003333000033330000333300003333ff00ff00ff00ff00ee00ee00ee00ee0000ff00ff00ff00ff00f000f000f000f0
  | 2, 12 => 0x333333330000000033333333ffffccccccccccccffffccccccccccccf0f0f0f0f0f0f0f0ffffffffffffffffffffffffccccccccccccccccccccccccf0f0fffff0f0fffff0f0fffff0f0ffffffccffccffccffcc0000000000000000000000000f0f0f0f000000000f0f0f0fffffffccffffffccffffffccffffffcc
  | 2, 13 => 0xffffffffffccffccffffffffffccffccffff0000ffff0000f0f00000f0f00000ffff0000ffff0000ff000000ff000000fffffffffff0fff0fffffffffff0fff0ffffff00ffff0000ffffff00ffff000000000f0f00000f0f00000f0f00000f0f00000000000000000f0f0f0f0f0f0f0fffccccccffccccccffccccccffcccccc
  | 2, 14 => 0xfffffffffffffffff0f0f0f0f0f0f0f0ffff0000cccc0000ffff0000cccc0000ffffffffffffffffff000000ff000000ccccffffccccffffccccffffccccffffffffffffffffffffff00ff0000000000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00fffffffff0f0f0f0f0f0f0f0f0f0f0f0
  | 2, 15 => 0xfffffcfcfffffcfcfffffcfcfffffcfc00ff000000ff000000ff000000ff0000ffffeeeeffffeeeeffffeeeeffffeeeefff0fff0fff0fff0fff0fff0fff0fff0ffffffffffffccccffffffffffffccccffffff00ffffff00ff00ff00ff00ff000303030303030303030303030303030300000000000000003333333333333333
  | 3, 0 => 0xffffff00ffffff00ffff0000ffff0000fffffffffffffffffafafafafafafafaffffffffffffffffffffccccffffccccfffffffffffffffffcfcfcfcfcfcfcfcffffffff00000000cccccccc00000000ffffff00ffffff000000000000000000ffffffffffffffffcccccccccccccccc00330033003300330033003300330033
  | 3, 1 => 0xfffffffffffffffffffff0f0fffff0f0ffffffffeeeeeeeeffffffffeeeeeeeeffff0000000000000000000000000000f0f0f0f0fffffffff0f0f0f0fffffffffffffff0fffffff0fffffff0fffffff0ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00ffccffccffccffcccccccccccccccccc
  | 3, 2 => 0xfffffffffcfcfcfcfffffffffcfcfcfcfcfcfcfcfcfcfcfc0000000000000000ffff0000f0f00000ffff0000f0f00000ffffffffffffffffeeeeeeeeeeeeeeeefffffffffffffffffff0fff0fff0fff0fffffafafffffafafffffafafffffafaffffffffffffffffffffffffffff0000fffffffffafafafafffffffffafafafa
  | 3, 3 => 0xffffffffffffffffffffffffccccccccffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0ffcc0000ffcc0000ffcc0000ffcc0000fffff0f0f0f0f0f0fffff0f0f0f0f0f0ffccffccccccccccffccffcccccccccc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x481e11018083cc000903c06020e819800120784406020e30001e0c0880c041b60004434030404c0ec000786406020081d8000f0c044060203b0002e1207844060260003c22030b0540ec000885006020981d800120784406020830001e03010380c0d60003006020082c0cc000502406080081d800050180802000330000a040180802006
  | 6, 0, 1 => 0x481e11010b43ac00060b006020082d8002201820020703303c1411018200e1b70004806020981856c000880c04011501d800290903c060206b00024281380c04076000481e110189836c001283c2203010058001212044060203b00014030100446066000882203040040ec0009044060200885800120780c04200eb0001e1f0880c10076
  | 6, 0, 2 => 0x481e111a8040ec001a03c221401809800120780c040615b000181119808020b60003c3403040800ec000903c0602008c98000f0d00c10070330001e1401808400760003c2203010383ac000509c22030401d8000f0a00c0407033000240f018c404066000481e11018c00ec000904406020987580012078bc06020330005c110180802076
  | 6, 0, 3 => 0x880602008000cc000784406022001d80012088cc4c0105b000243f0880c04016000481e030106c7cc000903c223d0101d80005088f0040100300024030104c0c0d6000487603010040ec000903c042d03035800120784406020eb000743901808023860003c2203010046ec000904406020987180034078443403043000240f018080c366
  | 6, 0, 4 => 0x420903c06020db0001e112080c04076
  | 7, 0, 0 => 0x3ca011018541c077000487411010045a077000481e4f0880c9c07700108240f2680c04077000481e4c010b4400770004804011684c0e0670012c1e4a01808020770003c0649010041c077000481e0324004400770004822470180826077001181e03010040e067001140a110180802007000d0240f0880c044470003c0608008801c0770004822030b00826077000481e110180886077
  | 7, 0, 1 => 0x1181e500880c04077000481e1101808b007700048ae030100426067000481e03009380e3e700048064c0108026077000481e111993004077000481e50018080e3e7000d0240f088f0040170012c1e390182002077000481e110d00c9c077001581e1101808020770003caa11018081c077000d0240f0880c04547000481e0301080a6077000d0240f2904406027000481e500880ca2077
  | 7, 0, 2 => 0x481e03011800e067000481e5f018080e067000481e5e0180802067000481e11010b40e1b70003c22032e8041c077000481e110197002077000481e1a0180840077000480a110182002077000481e1101808b6077000482201270b426077000481e03010800e0d70003c2203011681c07700048a011010b426077000481e1101804b2077000481e2f0880c040770003c0615008801c077
  | 7, 0, 3 => 0x108240f018049c0770004806023384c0e06700108240f2800c04077000481e113300c04077000481e570880c041b7000481e650880c040770004822030104c0e1b7001141e111e00802007000481e11011905a077000282203040040e0b7000481e110182002387000481e630880c04077000d0240f08988040170004804011688026077000481e113080c04077001181e030100440077
  | 7, 0, 4 => 0xd0240f0880c90017001141e112680c040070004406022a04c1c0770003c22033682002077000d01e1101820020e70004822030119026077000481e1101004d8077000482203011ac26077000d0240f0180802067000d0240f0200c04017000481e1101938c00770003c1411019a802077000481e112f80c9c0770004822330100426077000481e11018208807700048d2680193004077
  | 7, 0, 5 => 0x48ee110180802077001d88a0f0880c040170003c064c010380e067000481e030400400067000481e111e02002077000481e1101808027570012c1e39019d002077000481e11018080e737000481e1101808e40770003ce211018081c077000481e1101820a8077000d0240f08930042d700048e01101808020b7000481e6f0180802077001b81e110180802077000481e5f0180840077
  | 7, 0, 6 => 0x481e113102002077000d0240f0886806027001141e11019200200700048f6112680c040b70003c1411040045a077001e81e110180802077000449a030104c1c077000d0240f0880c040d70003c22030b0081c077000d01e1101854020e700048220301004f2077001141e030100400067000d024110193004137000d0240f2784406027001141e0401808020070004806020084cf0077
  | 7, 0, 7 => 0x78282283018080207800208681207844042d7000481e11350045a077000481e09018049c07700204240f0880c04077000481e03400040e067000d02411010045a137000481e27088085a077001fc1e110182002077000481e030101c0c7e7000d08c0f0880c04017000481e11019d002387000d0240f01808023e70003cfa11018081c0770003c220304004f80770003c0401168380e067
  | 7, 0, 8 => 0x481e110180910077000a4240f018049c077000481e04018200207700048f6030100416067000482203010050e0770003cae03010041c0670003c064c010801c0770000c0401098380e067000481e110a00c0407700218240f0880c04077000481e850880c040770002822030400426077001141e11018049c00700210240f0880c04077001141e500880c04007000481e111989802077
  | 7, 0, 9 => 0x3c220304005180770003c0401168801c0770010868120780c04017000481e8b088085a077000d0248a0784406027000481e1101005120770003c18112680c040770020868120880c04137000481e11019380e7e70004822033500426077001141e030100440007000481e112680c2a077000e82203010041c0770003c2201270b41c077000484e1101808260770003ca011010b41c077
  | 7, 0, 10 => 0x481e4f0880c100770003c0602338380e067000481e030100520067000481e030a8040e0670003c2203010380e1b700048f611018049c0b70023c68120784406027000481e11470080238700048f6500880c040b7000481e8d0880c040770004406012704c1c077000481e03010800e7e70014022030104c1c0770012c1e390193004077000d0240f0880c04607000d0240f0897c06027
  | 7, 0, 11 => 0x480a11010045a077000482208008b426077000481e110193004387000481e1101a5004077000481e1101809260770003c22030100524077000481e03040040e3e7000481e112680ce8077000481e110d00c10077000481e11488085a07700048f60301004400b70000c04011004c1c0770003c2233010041c0770003c1803010040e0670004916110180826077000480a110193004077
  | 7, 0, 12 => 0x481e11010045a387000481e9a0880c04077000481e114c80c0407700000240f018080c0d6000481e1101a6002077000481e1101930041d7000481e033a0040e067000481e11018092e0770003c1811018049c0770003c18500880c040770003c181101a58020770012c720301004260770004822034880826077000481e500880c2a077000481e114a80c040770003c14030100400067
  | 7, 0, 13 => 0x481e1101820c0077000481e112f80c10077000481e03012800e0670003c2203010053e077002781e11019300407700108240f0182002077000481e1101974020770027468120784406027000d0240f0480c040170003c18030100440077002701e110180802077001a4d003010041c077000d01e1101930040e7000481e4d019380e067000481e030100536077000481e030a80440077
  | 7, 0, 14 => 0x481e11011505a077000d0240f0880c047e70002822680182002077000481e11018094c0770003c2203528541c077000481e1101809480770004822a30180826077000d01e11010045a0e7000481e500880ce80770004822030100426387000481e03260080006700049440f0180802067002841e110182002077000a468120780c04017000481e111e13004077000481e11018080e2b7
  | 7, 0, 15 => 0x481e112680d58077000d0220301004260e7000481e4d019384007700049561101808020770003c22a30a00c04077000481e1131130040770003c4e11018081c077000481e02008b40006700048f60f0880c041b7000481e03550040e067000481e115480c04077000481e033a00440077000481e11018080ea870012c1e550880c0407700048220301110260770029c220301004f8077
  | 7, 1, 0 => 0x496a110180802077000481e500880d540770004806020084c00067000481e1101ad004077000481e11018080e36700048223c0100426077000481e0301280400770004822b30180802077000481e50019380e067000481e110180964077002c42203010056007700208680f0880c040e7000481e1101abc02077002b81411019a802077000d0240f018095a0170003c2203350041c077
  | 7, 1, 1 => 0x481e112380c0407700048226201004260770003c060200ae81c067001141e110182002007000d0240f0880c2a017000481e0355004400770004814090180802077000481e0901820020770003d1611018081c077000481e110180972077002e0240f0880c04017000481e0300ab00e0670003c22b7018081c077000481e11470049c077000481e040193004077000481e03010056c067
  | 7, 1, 2 => 0x481e030119c00067000481e1101809820770004980110180802077000481e11240045a077000481e095f80802077000481e500193840077000d0240f2680c04067000481e1101808001b7000481e11018097c0770003c2208008b41c0770004822035e80426077000481e7d0880c04077000a4240f0182002077000d024bc0780c040170003c22030100576077000d01e0c0880c04017
  | 7, 1, 3 => 0x4874110180802077000d0240f0880ce801700048f61101820020b7000481e03260080e3e700208240f018080e067000142203010041c0770004406080084c1c077000481e0300ab0400770004808030100426077000d024c307844060270003c2203260541c0770003c22142680c040770003c2203488081c077000481e110180984077000481e11018200e7e7000481e500880d58077
  | 7, 1, 4 => 0xd0240f2680c04207000d0240f0880c04a07001181e11010045a0770003c22a3018081c077000481e02008b40e3e70003c2203010041c387000001e110a00c04076000481ec50880c040770004988270880c04077000481e11010b40e0d700048d2270880c04077002c422030400426077000d0240f08934064e70003c2215008b41c07700048224c010b4260770004822032400426077
  | 7, 1, 5 => 0x903c22bf010040ec780004806020084c0e3e700208240f01808400770003c18110182002077001ec181101808020b700048221a018082607700108240f0193004077000d0240f018049c067000481e112680c4c077000d0240f2800c04067000481e11018098c0770004822030104c0e0d70003c2203011101c0770004406150084c1c07700208240f0880c9c077000489e110180826077
  | 7, 1, 6 => 0x3c06020083800067000481e110199c9c077000499c110180802077000481ecd0880c040770003c223c010041c077001fc1e03040040e06700108240f010045a077000481ecc0880c040770004996030100594077000481e4d018200e0670003c2203011501c077000481e030100592067000d0240f08a3804017000481ec80880c04077000d0240f0880d540170011822030100426077
  | 7, 1, 7 => 0x3c2262010041c077000481e1101809a6077000d0240f0880c02ac70010824030100426077000d0240f018049c207000481e1101005a4077000d0240f2800c04207000481e11018080ed170003ce0110180802007000481e1101809a00770010868120793406027000481e11010b4c00770003c2203010059e007000001e110d00c10076000d0240f28044064e7000481e03130040e067
  | 7, 1, 8 => 0x2b81403010040e0670003c0803010041c077000481e090193004077000481e50018200e067000481e110180802d77000481e031300440077000481e1101805ac077000481e1101a942a077000481e1101809aa077000481e4d0182040077000481e500880c4c077000482203011802607700048225f0180826077000481e11018080ed47002b814112680c040770010904120780c04077
  | 7, 1, 9 => 0x481e2c018049c077000142203010040e0070003c0602320380e06700048500f2800c04077003701e1101820020770003c224c010b41c0770010868120780c024e70036c240f0180802077000481e11470200207700108681207940060270003c2203240041c077000a4240f0193004077000481e11018080eda7000481ed90880c04077000481e116c00802077001141e110193004007
  | 7, 1, 10 => 0x481e030125c0e067000302203010040e0b70038824e10880c0401700048f61101930040b7000481e55018080e0670003c22145f80c0407700044064c0104c1c077000481ee00880c9c0770003c9e11018081c077002b81411018049c077002b814500880c040770037c14110182002077001141e11010045a007000481ede0180802077000481e1f0880c04077000481edd0880c04077
  | 7, 1, 11 => 0x3c0602008380e3e7000d0240f0880c04677000481ee50880c04077000481e03248049c0770021084120780c040770003c2203321381c077002b81403010044007700114220301004260070003c221a018081c077000481e110180802e470012c74390180802077000481e1101809c60770003c2203010380e0d7000481e5001820400770004812030100426077000481e115b80c04077
  | 7, 1, 12 => 0x3c22eb010041c077000481e11019302a077000d0240f0893406087000481e550880c9c0770004822030104c0e7e7003a81e550880c040770004844110180802077000481e11018080ee970003c0602320801c077000481e1126ba00407700048f611010045a0b7000481e1173808020770004404011684c1c077000a4240301004260770039814110180802077000481e030100574067
  | 7, 1, 13 => 0x481e110a8045a07700049de500880c0407700208240f0880c10077001081e03010041c077002106812078440602700049be117700802077000480a110180802077000481eed01808020670004806025680426077000481e11471d002077000d102120784406027000481e550180840077000d0240f0880c4c0170003c18110193004077000481e1101005d80770004874110180802387
  | 7, 1, 14 => 0x481e1101820ce077000481e1101809ea077000d0240f1600c040170004822030a80426077000d0240f0880de80170003c220301005e6077000481e035a0080e067000481e11018080238700048220301005e40770003c1811010045a0770004806022a04c0e06700049e2110180802077000d0240f01820020670003c2203011801c0770003c225f018081c077000481e1101809e0077
  | 7, 1, 15 => 0x482203013ec26077000481e710880c9c077000d0240f7004406027000489a030104c0e067000481e113a0045a077000481e1101809f4077000481e1101805f2077000481e030b0080e067000d15c0a0880c040170004822032a13826077000481e110180802f87001fc1e110180802007000481e11018080ef77000d0240f28044060870003022030100426077000481e500880c04f67
  | 7, 2, 0 => 0x3fc1e1101808020770004822033a00426077000481e11012805a077000481e03013080e067000481efe0880c0407700048f61101898020b7000481e040180802007000d0240f0192404017000d01e1101808c80e70003c2203013f41c0770004806022a080260770004874112680c04077000d0240f01820022070003c060200839f8077000481e030100446067000481e520880c04077
  | 7, 2, 1 => 0x489a03010802607700048220301280260770004a08117700c02077000481e030b00840077000481e1101c0c02077000a41e03010041c077000487403010040e067000481e01270b40e067000481e11018080e1d7000d0240f2a8440602700048224d0193826077000481e118100c04077000481f010880c040770003c2203014001c077000481e1147130040770003c1203010041c077
  | 7, 2, 2 => 0x481e1101c2404077000487411018049c0770004874500880c04077000481e50089385a07700048220384008260770004822030141c260770003c18110189802077000481e57018049c0670004806012704c0e067000481e2c018200207700048a0030104c0e06700048f62c01808020b7000481f060880c040770010868120780c1001700414240f0880c040770003c2203010380e7e7
  | 7, 2, 3 => 0x2c41e1101820020770004874030100440077000481e1100ab05a077000481e01270b440077000481e390180802387000481e1101c34040770004822030110c26077000481ee00880c1007700048228e0100426077002b814110182002077000481f0c0880c040770003c0602568041c07700048d00301006160770003c220301005750a7001ec2203010041c0b70004822035500426077
  | 7, 2, 4 => 0x481e11198049c077000d0240f890440602700048a0030108026077000d0240f38844060270003c182c0180802077000d0241101808a8137004441e114180802077000481e03339380e067000481e118800c04077000481e11019380e1b7000481e11019321e077000481f0e0880c041b7000481e03248200207700048a01101938260770003c2203041901c077000481e03011900e067
  | 7, 2, 5 => 0x3c221401930040770003c9a03010380e0670003c22030a9901c077000481f1501808020770003c14112680c10077000481f140880c04077000481e03010040e3e7000d0240f0193004067000481e11019909c077000481e8b0880c041d7000481e03010800e1b7000481e550880c10077000481e110180a2607700048220300ab0260770003c22030a8041c0770004806012708026077
  | 7, 2, 6 => 0x481e0301006360670003c22033a0041c077000481e1175808020770003c2203010380f1a70003c2203528081c077000d0240f010045a067000481e112680cd4077000d024112680c04137004641e11018080207700208240f088085a077000d0240f0880c2c027000481e0301190400770012c1e390180802387000481e110180a3007700108240f8b80c040170003c22038b0041c077
  | 7, 2, 7 => 0xd0240f0193004207000d024030100426067000481e110180a3e077000481f1e0880c04077000481e27018080e06700108240f018080207700049140f0880c040770903c1411018080e1b8001181e115f80c020770003c224d019381c0770020824110180826077000481e11018080c0d7000481f1d018080207700048d268018049c0770003c1403040040e067000481f1c0880c041d7
  | 7, 2, 8 => 0x481e710880c100770003c14500880c1007700048220304150260770023c240f0880c04077000d0243a0880c040170003c9a03010801c077000d0240f088049c2d7000481f240880c04077000481e110180a460770003c2203012801c0770003c23220180802077000d0240f28044042d70020868120780c04067000481f210880c04077000481e03350040e0670003c2203014801c077
  | 7, 2, 9 => 0x481e110180a4e077000481e500880cd40770003c14030400440077000481e8b018080e067000a4240f0180802007000d02411018049c1370003c2203550041c077000d024500880c04137000481e270880c9c077000481f260880c040770004822030119c26077000481e110180a4a077000d0240f010045a207000480a111e008020770003c0601270380e0670003ca003010380e067
  | 7, 2, 10 => 0xd024030100440137000d0240f088cc040170010868120780c98027000481e270180840077000481e1101808032b700108240f0180802067000d0240f01808ce067000481e119500802077000481f290880c04077000282203010040e237000481f280180802077000d0240f0880c041b700208681207844064e7000481e11130045a0770003c228e010041c077000481e030138c0e067
  | 7, 2, 11 => 0x481e03488080e067000481e03010065e077004b8240f0880c04077000481e1101cb40207700048220313004260770004a58110180802077000d0240f0880c04647000481e1101809fa077000484403010040e067000481e08008b40e067000481e2c01930040770020868120780c042070003ca011019381c077000481e033500440077000480a112680c0407700048224d0182026077
  | 7, 2, 12 => 0x481e570182002067000480a03010040e067000481f330880c040770004806080084c0e067004c814110180802077000480a04018080207700274240f0880c04077000481e110180a00077000481e112680c0438700108681207808022d70003c220300ab01c077000481e1101808033170003c0601270801c077002b8141101930040770003ca003010801c077004c0247b0880c04017
  | 7, 2, 13 => 0x481e08008b440077000481e11018066a077000481e03010047006700048580301004260770010904340903c06027000d01e112680c040e70012c1e39018049c0770010868120180802137000d024693400c04017002b81411010045a077000480a1101920020770004874110182002077000481e50088205a077000481e032493004077000481e030100668077000481e8b0180840077
  | 7, 2, 14 => 0x240f0880c041d6002081e11018081c07700049c0110180826077000481e030419c0e067000481e4d0180800067000481e03011100e067000481e11018200e1b7004e014110180802077000481e034880840077000481e110180a6e077000480a11018049c077000480a500880c0407700048a01101820260770003c2202320b41c077000481e119b00802077000481ea3018080e067
  | 7, 2, 15 => 0x481e119d00c04077000481e1101820c8077000d0240f1384406027000481e11018049c3870004806490100426077000481e500880c043870004406023204c1c077000481e55088085a077000d01e03010041c067000480a0301004400770004806080088026077000481e111982002077001fc1e030100400067004e41e110180802077000d01e0a0880c1001700048f61119808020b7
  | 7, 3, 0 => 0x481e110185402077000481ea3018084007700048aa110180826077000481f3f0880c04077000481e500880c041d7000481e030100440387000481e110193888077002b822030100518077000481f3e0880c04077000482203010067a0b7000481e110180a78077000d0240f0880cd4017001d8240f0180802067000d1b6120780c040170003c72030100676077000481e03011500e067
  | 7, 3, 1 => 0x481e11019509c07700510240f0880c040170004822030100686077000487411019d00207700049780f0180802077000481e030111040077000481e030100684077000481e11a080c040770003c18110180802077000481e1101d00040770003c141101858040770004934110180826077000d01e11018049c0e7000d01e500880c040e7000481e111e120020770003c22030119c1c077
  | 7, 3, 2 => 0x481e030093800067000481e500180800067000481e111e0049c0770021084340903c060270003c224d018201c077000481e1101c5802077000481e110180a8c077000d01e0301004400e7000481e2c0189802077000481e1101809f6077000481f1c0180802387000481e112680e8a077000481e1101854c807700048d2680182002077000d0240f45844060270003c18111980802077
  | 7, 3, 3 => 0x3c0608008380e067000481e11310049c077000d0960f1c80c04017000d0240f0880d22027000481f490880c040770004822022a0b426077000481e11018080f1a7000d0240f08820022d7000481e1101a9404077000481e11a400c040770003c2203130041c077000481e03011504007700049860f0880c04077000481e112680c90077000481e11018080f4770004822030104c0e2b7
  | 7, 3, 4 => 0x2086812078440608700108680f01808020e7000481e11018069c077000481f4d0880c040770003e98030100696077000481f4a0880c04077000d024050880c040170004874114700802077000d024110182002137000481e4c010b40e067000481e110180a400770004814270880c04077000481e270880c100770003c224d018541c077000481e03240040e067000481e040192002077
  | 7, 3, 5 => 0x481e1101c200407700551440f0880c04017000481e110180aa60770003c2203a90041c077000481e110180a0e0770003ca011018201c07700028220301006a2077000481e04018049c077000481e110b0085a0770003c5803010041c077001181e112680c04077000482350010042607700048e2110180826077000481e4d018080e3e7000481e110180a9e0770004850680180802077
  | 7, 3, 6 => 0x481e1a018080e067000481e0326564040770004874110193004077000481e0301006b00770003dc011018081c077000481e030101c0c0d7000481e110180803577000d0240f08a8c06027000481e500880c9007700048220301006ad5570003c0615008380e067000481e57019300406700048064c0104c0e067
  | 8, 0, 0 => 0x481e0a01808020703400024110180802135801e00012078440602ae8040f000078440602008801c078000481e1101808035c03c000240f08bb406020081e000000903c220300ab00ee00000481e03009384007700000240f2800c042003b802b612078449a030101e0001207828224d018080f0002583c2203010041c07800000240f28044064e03b800240f0880c0401ad01e00012078440615010040f0000903c22030100574078
  | 8, 0, 1 => 0x481e1101808036103c002b6120794022030101e00034228481e1101808030005703c1411018080207800001041207844060203b800240f0504406012701e0001207828a011018080f000095801e1101808020780057c240f0880c040103c000240f0880c04019e81e0000f8e0440602008380f000000d0240f08934060270056c240f01808020703400068120784406080081e0001207d782203010040f000091ec1e111980802078
  | 8, 0, 2 => 0x481e112680c040705c0002504078449a030101e000ae0903c2203260080f0000903cae03010040e06800000681207844060127380000340903ca01101809c00000903c22030119c0ee006f83c2203010041c07800048236301808021303c000240f0880c0401ab01e0015b0903c0602008800f0000903c2203010040e238000481e0a01808022003c000240f2b8449a030101e000120784406020081ec5000000d0240f0180802067
  | 8, 0, 3 => 0x481e1101c3c040103c000240f08bb806020081e000000903c06080081c0ce000903c06020081c1606800114240f0880c100103c00068125103c220301006000128203c06020081c0d0000903cae11018049c078000481e11018080200034000240f2815c22030101e000ae0903c2202008b40f000000481e112680c10077004c8240f0880c040103c002ca120784406020081e000001a0481e030100440e000903c2203b200802078
  | 8, 0, 4 => 0x481e500880c040705c002a8120784406020081e000000903c5803010040ee000903c220301150260780004a080f28044060203c0006812078282203010060001207da02203010040f0000010868120780c0401700388681207844060200c000240f0880c0401b381e0001207b80224d018080f0009c0481e110180802078002b8241101808021303c00025660784406020081e000126584406020084c0f0000903cae030100440078
  | 8, 0, 5 => 0x481e112680c041303c00000120780c92020081dc0000078440602320380ee00090457e03010042607800000240f01820022003b800681207b84220301006001042303c2203010040f0001a0481e110193004078000481e0301004400705c000001207b8022030101dc00128203c0602008800f000002b81411018080207700000240f28044060803b80096121d04406020081e00034ad8481e1101808030000903c2203009380e0b8
  | 8, 0, 6 => 0x481e3a0880c040103c000240f0504406080081e000340903cae1101808030000903c2203010040e3e8000d0241101808021303c000240f0180802130381a00012b583c2203010040f0000903c2203010040f1b800000240f2a844060203b80222120780c04010381a0000f0880c0401071f00f0000903c224d018081c078000481ee028044060203c00068120784404011681e0001207844060200da80f0000903c220301006d2078
  | 8, 0, 7 => 0xd0250407844060200c00222120780c04011001e0001207846e003010040f0000903c22030093826078000481e500880c041303c000240f3804406020081e0016f0903c2203010040f0000903c2203b70080207800444240f0880c024e03c000240f08db406020081e0001207844060200b3c0f000888481e500880c04078000481e502a844060203c002d8120784406020081e000120780c04010701c0d000410d0240f0880c04078
  | 8, 0, 8 => 0x5c4240f0880c040103c00000120780c980203819c00450903c2203260080f0000903e38115f80c0207800000240f38844060203b800247b078449a030101e000120780c0401100380f000000482203011502607700000681207844060800b8015c0f0880c04010701e000120780c04011004c0f000210481e110180802078000d0240f0880c040105c000240f0880c024e0701e00012079402203010380f0000903c220301006a2078
  | 8, 0, 9 => 0x481f760880c040103c000240f0880c0401038e20001207846ea03010040f0000903c2239018049c07800000240f010045a070338002469079a006020081e00000090449a030104c0ee00228481e11010045a0780003c22bf01808020e03c000247b0780c04010381a0004b0903c7203010040f000000481e110185804077000482203ba008021303c000240f08dcc06020081e000120795c2203040040f000b90481e110180802078
  | 8, 0, 10 => 0x481e110180802b003c000240f018080220ae01e00000090e82203010040ee00000481e11009385a07700000240f28044042d03b80069110903c220301006000120504406020081c170000903c2203040040e0b8000481e112680c040700400000120795c060200819c00000903c064c010800ee00091ec1e11018049c078000002403010042607033800247b0794022030101e000450904406020084c0f0000903eee03010040e068
  | 8, 0, 11 => 0x2411018049c1303b800240fbe04406012701e0001207844066d010040f00000048a0110180826077000d0240f0880c0401074002f6120784406020081e000760903c2203010040f000000481e02008b440077000481f7a0880c040103c000240f08ddc06012701e000340903c220301004270000903ca011bb80c0407800048f60f01808022003c000240f0880c0401bc81e00034078440602008380f0000903c220301006f0078
  | 8, 0, 12 => 0x481e11018049c07004000240f280440602038020001207844060200df80f000000481e1101808c8077000481e1101808030b03c0009612078440602008e20000f0880c04010701e15000095f41e110193004078000481e0a0880c980203c00000120180802200981dc00000903c06023381c0ce00000481e11018080e1b7000481e8b8e044060203c000240fbb80c04011001e0001207844d003009380f0000903c06020081c00068
  | 8, 0, 13 => 0x681207844064c013800240f0893407810101e000340903c22390180803000888481e1101820020780056c240f08808022d03c000fe120784406020081e000120780c04011001c010000903c22030100700078000481e1101808027c03c000246907844c4020081e000123483c224d018080f0000903c23630180802078000481e0a08808022d03c000257f0784406020081e000120794022030101c370000904406020084d94078
  | 8, 0, 14 => 0x1e0a0880c100103b8009612078449a030101e00045078440602008380f0000903c0781010040e068000481e11018080207c1400000340903c2202008b5c0012078440608008380f0001a048f60f0880c040180056c241101808021303c0022212078457e020081e000123483c06020081c0d0000003c224d018081c077000481e050880c040103c000240a0880c04010981e000120784406080084c0f00000048d2680180802077
  | 8, 0, 15 => 0x481e1101854020e03c000240f2504406020081e000340903c226801808030000903d961101808020780000068120880c040109b800681207df0220301006000126203ca011018080f000af8d0240f0880c0401800000240f13844060203b80024690784406012701e000123483ca011018080f0000003c0602008380e067000481e110180b060103c000240f0880c04014601e000120795c2203260080f0001a0481e11bb80c04018
  | 8, 1, 0 => 0xd0240f0880c0401004000240f01e0404011001e0001207844064c0101c170000903c2203009380e068000481e111c80c100103c000240f2809c22030101e00000078440601270380ee00091181e110180802078000001e500880c040e03b8001f4c0880c04010701e0004b0903c06020081c0d0000903ca01101e0404078000481e11c200c040103c00024690780c04011001e000120795c2202008b40f0000020868120784406027
  | 8, 1, 1 => 0x594681207844060200c000240f4594022030101e000000903c2208008b40ee001a0481e118b80c04018000481e11010045a0705c000240f2f04406020081e00012078470c4d018080f000091ec1e1101820020780004b0a0f0880c040103c00096120784406012701e000128203c2202008b40f000258481e500880c04078000001e0301004400e03b800240f8e0449a030101e000122b84406020084c0f000000481e8b0880c04077
  | 8, 1, 2 => 0x481e113400c100103c00000120284406020081dc00000904406080084c0ee000903ef8110182002078000481e114180c040103c000240f08a8c9a030101e00012078440601270800f0000904406020084c0e0b800049420f0880c040103c00025040880c04010981e001110903c2203550040f0000903e3803010040e06800000960f1c80c040103b80000120784406910101dc001207846ee03040040f000258481e030100440078
  | 8, 1, 3 => 0x49be0f01808020703400000120784546030101dc01110903c2203260080f000570481e11019a802078000d0246907844060200c0000012078440602008e1c0012078440788010040f0000903e38500880c040780056c1e1101808020e03c000240f018080220038fa00012c383c2203010040f0003d83c181101808020780012c240f8e00c040103c000240f0880c04019d81e0000f050440602008380f0000902822680180802078
  | 8, 1, 4 => 0x49be0f28044060203c000241101808021303d56000000903c2203011500ee001a0481e110180802068000481e1101930040e03c000003407844060200839c001207e282203010040f0000903c2203010040f0a8001141e110180802070040006812078440781010060001207844064c0104c0f000000481e11018088807700550681207844060200c00312120784406020081e0001207c700602008800f0000903c2203040040e008
  | 8, 1, 5 => 0x3c238c01808020e03c00024690784406080081e000340903c220301004410000904406020084c1c078000481e1101dd0040103c000258b0784406020081e000123d84406020081c170000795c2203010041c07800049be0f01808022003c000240f08808022d0701e00034258481e110180803000888482203010042607800000240f0180802000338008a1207844060200802000120784404011684c0f0000937c1e11018049c078
  | 8, 1, 6 => 0x108681207844060200c000240f08ddc064c0101e00012078302203010040f000000481e11260085a077000481e11018200207034000247b07844064c0101e00000078440608008380ee001a0481f1c0880c04018000481e1101808029003c0001e1101808020e0382e000000903c0803010040ee000903c0781012b402078004101e1101808020e03c000240f0880c040103e36000b10904406020084c0f0000903c22390193004078
  | 8, 1, 7 => 0x481e1151afc060203c000001207844060203835c007f0903c06020081c0d0000003c22030a8041c077000481e113400c980203c00000120880c98020981dc001207df02203260080f000000481e4f0880c040770029c1e1101808020e03c00024111c80c04010981e000121403c2203010040f000258481e11018200207800048f60f08808022d03c0031c1207844064c0101e0001207d302203010040f000078282203010040e008
  | 8, 1, 8 => 0x49be0f0480c040103c002220f0880c04010701e000ae0903c224d018080f00009046ee030100426078000481e1101930040700400024a20784406020081e000120780c0401105f80f000000482202008b426077000481e1101820022003c00000460784406020081dc00000903c06020081c7ce00091ec2203010042607800640240f08934060203c000258f0784406020081e000000903c221a018080ee001a049be0f0880c04018
  | 8, 1, 9 => 0x49b80f0880c040103c00024110180803560981e0004b0903c22033a0040f0000903e1c500880c0407800644240f0880c040103c00000120784406023001dc00000903c225f018080ee00570481e03010040e0680003c2203010041d4b03c00000420903c06020081dc00123d83c220301004170000903c2202008b40e00800388240f0880c040103c0001e110180802130701e00012089a006020084c0f000095f022030100426078
  | 8, 1, 10 => 0x481ebf0180802070340001e110180802ba0701e000123483c2203260080f0000903c2203ca13004078002b8240f0880c024e03c0015c120794022030101e00012079402203011800f0000903f2611018080207800048f60f0880c4c0103c0002592078449a030101e0001207b842203010040f0000937c1411018080207800049be0f0880c100103c001d4120794022030101e000120784406020081d6d0000904406020084c0e008
  | 8, 1, 11 => 0x11424050880c040103c00000120782406020081dc001207844064c0101c0d0000903c2203010040f96800048f60f1600c040103c000000f0880c98020701dc00123483c2202008b40f000980481e1101808020780003c223901808020e03c0009612078451c020081e0001207e542203010040f0001a0481e112680c0407800049cc0f0880c040103c0015c120780c04011001e000126f83c22bf010040f000078440615010041c078
  | 8, 1, 12 => 0x3c237701808020e03c000240f01e2004010381a000000903c22030101cfce000903c238c01808020780012c240f0880c980203c000240f5f80c04011001e00012c383c06020081c0d0000003c2202008b41c07700048d21101808021303c00068120780c04010381a00000148481e03010040ee000903c2381010045a078001ec1e1101808020e03c0032e120784406020081e000002283c22030100400e000903ca0115f80c04078
  | 8, 1, 13 => 0x481e1101808020764c00068120780c04011001e0001207844064c010800f0001a0481e11018049c07800048220301004260703400000120780c04ad0081dc001207ddc0649010040f0001a0481e500880c0407800000247b0880c040105b8001e113400c04010701e0004b0903c2202008b40f0000903f3011018080207800000220301004260e03b8001f7c0880c04010701e0001207a2c2203260080f0000904407810100426078
  | 8, 1, 14 => 0x481f1c08808022d03c0008a12078449a030101e000120880c04011004c0f0000003c18110180802077000481f9a0880c040103c00000120784406150081dc001207845d003010040f0000929c1e1101808020780003c2203010041c070040002504078457e030081e00012cc83c2203010040f0000903c2203010040ec78000d15c1207844060200c0481e0a08afc06020081e400450903c223c010040f0002584822030100426078
  | 8, 1, 15 => 0x2b8240a0880c040103c0015c120784406080081e00069078440602008380f000096701e11018080207800114240f0880c900103c0000012078449a032701dc019b0903c2203010040f000228481e03010040e06800114240f0200c040103c000251c0880c04010981e000126f83c2203260080f0001a0481e115f80c040180010868120780c040103c000240f08a8c064c0101e000120784406020081eab000000481e4d018080e067
  | 8, 2, 0 => 0x78440602008380e06800114240f01808022003c0033a120784406020081e00012078440602320380f000078440781010041c07800000240f018049c0703380024df0880c04010981e000000903ca0030101c0ce00588481e11018080207800114240f0880c024e03c0008a120794022030101e000000903c9a03010800ee00000481e110180940077
  | 9, 0, 0 => 0x903e381101808020780903c22030100440078258481e1101808020780903c2203010040e0680003c2203010041c0770903c2203c080802078091a41e1101808020780903c2203010040e0080903c2268018080207800048220301004260770903ef81101808020780903c23770180802078000481e11010045a077091ec1e110180802078000481e1101930040770903c22390180802078
  | 9, 0, 1 => 0x903c2203010040e0b8094101e1101808020780903cae110180802078000d0240f0880c04017ad8481e1101808020780903c14110180802078000481e030100440077000481e11018049c077000481e500880c04077000481e03010040e067228481e110180802078000481e112680c040771a0481e1101808020780903c22bf0180802078570481e1101808020780937c1e110180802078
  | 9, 0, 2 => 0x903c2203010041c0780903c22030100426078888481e110180802078000481e110182002077
  | 10, 0, 0 => 0x481e110180802077
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xfffffffffffff0000000000000007e000001ff80000000000000003c0007fff00003ff8000000000001f8000007fe01f83ffc00000000003f1fe0000fc001fe1f87f81e780000f0f1f879800f0ff3fc3ccf038e36666e332b8e666659999555ffffc0000000000000000000000
  | 0, 1 => 0xf0001fffc0000ffe000007ffff800000ffffffff800000003fffffc38e37e7eff3ec00000000000001ffffc00000001ffc00000000000f0001fffc00000000000000000078000000000007ff0000000000000000000000003f07f8001fff81e0000000000000003c3fcf000000
  | 0, 2 => 0xf007206040004ffffffffffffff871c60000000071cfcffbc00000000007fffffffc00787f9ffffffe1c7f800000001c73fffff0000000fffe0003ffff001fffff800007fffff000000007fffffffc0000003f000000ffc03f07ff801fff81e1fffbfff7fffe00000000000000
  | 0, 3 => 0xfffc00000000ff9ffffe00000007fc60001ff800000000000000003fe37e7efffec000000000000001ffff3337fffe000000000000000ff8d999bffca00000000000000071fe0000000071cffcff00000003f007fff003fff07ff8000007e01fff800000001ff3fffff000000
  | 0, 4 => 0x199980000ff8000007fff5000000f0f1f879800000003c3ccc000007fffffffffffffffe00000000003fff00001ff000000fffff0ffffffffc00000000000000000078000000000007ff000000000003c0007fff00000007ffffe00001fe07fffff801fe07c003ff0003f0
  | 0, 5 => 0xff8df9fbfffbfc1ffe007ffe07f80000001fffffff00000000003fff03807fffc0fff80781e01f8601f8000007fe01f8000000fffc000ffff999bffff0000000000000007ffffffe0000000ffffffffffc3c0ffffff003ffffffffffffffffff8000007fe01fffffc00fffc0f
  | 0, 6 => 0xffffe00000000000000007fffff871fefffdfe7f80000000000000000007f8000000007fff9ffe079e0000000000001ffffffffffffff003f1fe0000fc000000007f81e007e000001ff8001f000ffc000fc038e37e7eff3ef807e7801f9f01c00003f3f7e1e6003c3fcff0f33c
  | 0, 7 => 0xfffe0003ffffffe000007ffff8781fffffe007f80000000000000000fc7fe6003f0007f87e1fe079e007e3fc0001f8003fc3f0000000003fe000000fffc0001fffffe0078000000000007ff000003fff0003f00000000003f07ff800000001ffffc0007fe0000000000000000
  | 0, 8 => 0xffffff9bffffe39fffffffe5f7f8000000000007fff0ff3c000003ffffffffffffffffffffe000001e380400c8e60238c00c030034100fffe00000000e39fffff80000007e000001ff807fffffffffffffc00000000000038e787f9e000001e3807fffffffe38c00000ffffff
  | 0, 9 => 0xff8d999b8ccaff9fff966665557ffff0f0e07867ff0f00c03c330c38ff7fe6e33fb8e7fe7f9ff97de1c71bf3f7f9f7c73f3feffcfbbeffffe0003ff00fffffffffffe0787e00000000007e0ffff3c0000003f000000ffc00007f8001fe001e00003c3c7e1e6003c3fcf000000
  | 0, 10 => 0xffffffffffffffc1ffe007ffe07fffff000000007fffffffc00003c3fe3000000003fe7ffe580000001ffff3337ffffc73fffffcccaaf0038df9f800fb038001f78001d800000cccc00007ff000003ffffc000006060fc30800787f9fe1e4581ff1b3337ff95ff3fff2cfffeaf
  | 0, 11 => 0x1ff980000e38000007fe5f07ffff0001ff807e0fff003fff03c00007ffffc3cc00787f9ffffff800003c3c7e1e6003c3fcfffffff0ff8d999bffca001e1f86787916071c6cccdffe571cccccb3fffabfffff878700003ff8780601e19801c71b33ffff97c733332cccfeba
  | 0, 12 => 0xff8d999bffcae399999666655500000fffdf879f1cf0ff3fffeff03f007e7effc03fe7ff801ffff7e1c71bffffffffc733332cffffff0ff8de1e3f0f3ff9ffff7f8799e00000ff000000000ff0003fc0f3c38ff7ffeff3fc007f87e1fe079fe00e4ccc8006a00c000d3000150
  | 0, 13 => 0xfc0e0003ff03fc1ffe07fffe07ffe00000000007ffffff3c000003ffff800000000007f87e0000001ff81c03fffe07ffc03c0f0000000ff8d999bffcae39fff9666655780000f0f00000000f0ff3fc3ccc3ff007fffffc03fffff801fffffe0000000000001f8000000fffc00
  | 0, 14 => 0xf0001fffc00ffffe000007ffff800000fffffffffffffffffffffffffffffff003f000000000000000000000007e000003c3fcff0f00cf1c02006473010000000000000078e01000201800e300000000100038e36666e332bfe666659fffd55fffffffffffffffc00000000000
  | 0, 15 => 0xffffe0003ff00ffffffff800000071feffcdc67f0000000000000003fe37fffffffffe7ffe59fffffe00003fff8000000000000fffff0fffffffffffffffe000007ffff87ffff000000007fffff0000000003fffffffffffc007ffffe0007fe1f8000007fe00003ffc0000000f
  | 1, 0 => 0xfffe0003ff00001fffff800007871c6ffffffffffffffffffffffc38e37e7ee332bfe666659ffff741ff1b3337ff95ffffffffffffff003f000000000001fffff800000071c6cccdc6657fffffffffffffc38e36666e332bffffffff999554000000007e000003c3fcf000000
  | 1, 1 => 0xe3fdff9b8cfeffffffffffffff801f800000000000ff0fc3fc003c3fe37e7eff3effe7fffdff9f77c1fffffffffffe003fffffffffff0ff8df9fbfffbff9ffff7ffffdf871c6000000007fffffffc000003ff03807fffc0fff80000001f861e000400c8000200c00003000010
  | 1, 2 => 0xf0072666400351c666669999aaa800000000000000000000000000038e37ffee332b8e666659fff7f5e00e7cfcfe1ee00fc3fdff0f37c0ffffffffffffe39fffffffffff80000ffffffff800fffffffffffc00007e7e000038e000001f9f760000000000000007c003ff0003f0
  | 1, 3 => 0x1ffffffff000000007ffff87f1c6000000007fffcffbc00000038e37e7eff3efffffffffffffffe07e000000001ffffffff000000f03f1fffc00fc03e001f80001f807fffcccdffffffcfffffffffabc00fc7ffe003f38e7f87e1fff7fe00003c3c7e1e6003ffffff0f33f
  | 1, 4 => 0xf0001ffffffffffe000007fffff871c6cccdc66571fcccfff332fe838e37ffffffff8e7e7fdfffffffe00e7fffffffe00c000d3ffffff0e3fdfffbfcffe39ffffffffdff80000000000007fffffffc000003c0fc000000003ffff87e0000001e38e40c08060838c0c010030441
  | 1, 5 => 0x1fffff0ff001e1fe7f879fe7fffffffe00007ffffffffffffc03f000000ffc0000787801e1e019ffffc00000001ffc3c030000000f0001fe000000ffe000007fffe000000f0000078000f0ff3fc00c3038ff7f80003f38e7ffffffe079e000033330000000000000000000
  | 1, 6 => 0xe3fdffffffffe39ff9fe7ffffffffffff00007e000000000000003c0007fff00003ff800001fe07801ff1bf3f7fff7c73f3feffcfbbef0001fffc0000000000007ff9f807fc6fcfdfffdf1cccccb3332aabffff8000ffffffffffffe00001e1fffc00000000003fffff000000
  | 1, 7 => 0x3f1ffe3f0ff001ffffffff9ff87fc7cccdffe5f1cccfcbf332aa800000000fc3cc00787f9e0000181f8000007fe01fffffc00ffffff00001fffff0f3000000007ffffe7ffffffffffff800000003ffffffc71c99991ccd4019999a60002aa00003fff801ffffffffffffffff
  | 1, 8 => 0xf03f1fffc00fc0000000000000078039030200020030000400001003fe36666e332bfe7fffdf999555fff1bffffff95ffffff2cffffff0e38d999b8ccafff999967ffffd07fc60000000071cccccb000000038e367e7e3f3b8e6666599f9dd7e0003fff80001ffc00000f0f330
  | 1, 9 => 0x7ffffff8000fffe00007ff000003fff0003fe30000ffc03fe7fffdffff81e1ff1800000001ff3fffef0000000fffe0003fffffc1ffffffffe0787e000001ff80000fff00000003ffffff878fc3cc000000000000001ff1b33300001ff3fff2cfffea0
  | 1, 10 => 0xfffffffffffff000000000001f87ffff0f0e07867ff0000003c3303c000001900000718000000068201ff1800000000000000000000000e3ff999b8cffe39999ffe665557fe0000ffff807ff00f00003f0c3c71c818100c10000000000000001c71b33371995c73fffffcccaaf
  | 1, 11 => 0xf03f1fffc00fcffffe1f87fffff87e000001ff807fffff0c3fff33c00007e7e00003fe000001ffff61ff80000000001fffffc000000000fc000003ff00fffffffffffe0787fc6cccdc6650000000000000003fff0000ffc03fe7ffff9fff81e007e3fff801fe003fc3f0ff03ff
  | 1, 12 => 0x3fffe0000ff001fe1ffff81e7ffffffffe00007ff000003ffffc038e37e7eff3effe7e7fdfffff7dff803ffffffe6000000000000000000199980000e380000066655078000fffe00007fffffffffffffc0000000000003ff800001ffffe01fffbff37fffdff3ffffcffffef
  | 1, 13 => 0xf000199980000ffe000007fff5000000fff00000000000003ffcfc3ffff800000003f07ff800000001ff81c0007fe01ffc03c0f00fc00003f1fffc00fc001fe1f87ffffffffffcccdffe57fffffffffffabc3fff7fe6ffff800000000000001e07e3fff801f8003fc3f0ff03cf
  | 1, 14 => 0xf007266640035000000000000007ffffcccdffe5000000000000003ffff9999ffffc01fffffe0002be0000000000000003c3fcff0f33c0ffffffffffff0001e0187fffff87fff0001ffff800ffffffffffffc0007fff00003ff800001ffffffe38040000000038c00c03000000
  | 1, 15 => 0xffffe00000000ffffe1f800000007ffefffdffffffcfffffffffffc38e37fffe332b8e666659fffff41f8000007fe0000000000fffc0f0ffff999bffffe39999966665557800033320000003000000000543ffff800003c03ff8780601e1807ffffffc07fff800000000000000
  | 2, 0 => 0xffff999b8ccae39fffffe66555001c0cccc00647fcff0c83fffabfc01c9999000d7ffffffffffffffe0003ffffe1e7fffc3fcffffffc00001e1fffff3001e1fe7f87f9e071fecccdc66571cffffff332aa83fff7f80003f3fe7ffff9fe079e00003fff80001c7000000fffff0
  | 2, 1 => 0xf0001fffff0f3001e1fe7f8799e7ffffffffffffffcfffcb3fffabc3fe37e7efffec00787f9fe1e6781f803ff37fe01ff3ffc00ffffef003fe000000ff000001ff80000000000ffffffff8000000000000003fe36666fff28007f8641fe051e1fffff3f7ffffc73ffffffcfbbf
  | 2, 2 => 0xfc1ffe007ffe0780000ffffffff800f0ff3fc3ccf03f000000ffc03f07ffffffff81e0000333300001ff000000cccaa0f0000060400001c600000018220071c6cccdc6657fcfffcb3fffabfffffff80003f3fffffffffe079e1fffbff37fffc003fc3f0ff03cf
  | 2, 3 => 0xe38d999b8ccafff9f99e67e77580000ffcc00007fc000003ffff803f000000ffc03f07ff801fffffe1f803c3c7ffe7f83fffcfffff3ff0001fffff0f300000000000000071c6ffffffff800000000000003ffff800000003fff87f9e000001e00e40000000000c000d3000000
  | 2, 4 => 0xf00726664733500600069999aaa801f8ffcc007e7fcff0fc3ffffbfc71c8000000007181802000000000003f3f7e1e7ff3c3fcfffffbc0e38d999bffffe3999996666557fffff00000000000fffffc0000003fe36666fff2bfe7ffe580000001c71bffffffffc733332ccccaaa
  | 2, 5 => 0xf03fffffc00ff03e000000001f807fffcccdffffffffffffffffffc00007878ffffc00787f9fe1e67fe0003c3c00001ffc00000ffff30fffffe1e3fff300000000000000001f8ff00007e000ff0fc3fffffc3fff7fe6ffffbf07ff801fff81e1f8000007fe01fffffc0ffffc3f
  | 2, 6 => 0xe38d999b8ccae39999967fffff801f8ff00007e000fffffffc0f3fffff878703c33ff878060000001e07fffff801fe000003cf0003300e38c00000000ff9999960000007ffff000000007fffffffffff003ffffffffffc00000000000000001fffc0007ffffffffffffffffff
  | 2, 7 => 0xff8d999bffcaff8000007fff5000000cccdf8617fcf0fc33fffab00000000000000007ffffe00001e1c71b33371995fff33f2fccfeba00001fffc00ff000000000001f8781f9ff32007e803ff0fcffc0f7fffff800003c33fffffffe000007ffffffff80001ffffffff000000
  | 2, 8 => 0xe38d999b8cca00000000000000071fefffdfe7ff1cccccb3332aa800007860e03c800787f9fe186580000000000001fffffffffffc0f0fffe0003ffff001fffff800000781fffffe007f81f000ffc00000000007ffe000038e000001fff7e01c7fbfff7f9fe003c3fcff0f33c
  | 2, 9 => 0xe38dffff8cffe39999966665fd7ffff0f0000067ff0f00c03c030c0000000000003fe0000000000001f803fffffffff83ffc00ffffff000000003ff00000000007ffe0787fc6c0c1f8617fcfffcb3c3c8b03fe3660000323fe7ffe59fe051e1c7fbc3c7e1e7c73ffffff0f33c
  | 2, 10 => 0xf03f1fffff0ff000000000000007ffffffffffff800fffffc00003c3fff8000ffffc00000000000001ffffc00000001ffffffffffffff0ffff999b8fcee399f99e66655580000f0f1fff9800f0ff3ffffcfc00000000ffffc0000000000001e007e0000001f8003fc3f000000f
  | 2, 11 => 0x1e1e3f0f3ffffffffffffff87ff8fff1fffffe0ffffffffffffc0007fff0000000000001e1e661e07fc0000000007c003ff000000fffffe1e3f0f3fffffffff8799e07fff000007860000f00c000000c3f000000ffc03807e7801f9f01de07fffff801fe000003f00003c0
  | 2, 12 => 0x1e1c0f0c00000000078661f8000f0f1f879ffff0ff3fc3ccf000fc7f80003f3fffffffffffffffffffc3c7e1e6003c3fcff0f33c0fffffe03ffff001fffffff81e787e00f0f1fff98000000000000000000007fffc0c0000000001f861ff803ffffffe7ffffffcfffffff
  | 2, 13 => 0xfffffe1e3fff3ffffffffffff9ff8000fffe0000000000003fc0f03c0007fff00003f0000001fff801ffffffc07fff9ffffffffffffcfffc01fffc0000fffffe007ffff807e070001ff8180000f03c0000000000000000003ff80781e01f86000003c3c7e1e7f83c3fcfffff3c
  | 2, 14 => 0xfffffffffffff001fe1f87f81e7f8000f0f000007ff000003c3ccc3ffffffffffffff0000001fff8001ffffc3c7fffe003ffffff0f33fffffffffffffffc1ffe000000007ffffffffffffffffffffffc0f3fffffffffffffffffffffffff81fffffffc0001f8003fc3f0ff03cf
  | 2, 15 => 0xf03f1fffff0fffffffffffffffff8000fffe000001f000000000fc3f8e37fffff3effffe7fdffffffc1ffe3fc07fff9f83ffff0ffffcfffffffffff0f3fffffffffffffe7fe00ffffff807e0fff003fff03fff03800703c03ff8000000018000000000000001ffc3c0300f0cc3
  | 3, 0 => 0xffc01ffffff00ffe000007ffff87fffffffffffff1cffcff3ff2fbfffffffffffffffff87f9ffffff9ffffffffffffe003ffffffff3ffffffe00000000001e1fe78000007fe00ffffff80000000000000003ffffffffffffc00787f9fe1e679e07fc3c38001807c000300000c0
  | 3, 1 => 0xfffffffffffffffffe1f87fffffffffffcfdfe7dffffffffff3eefbc00000000000000000000000000007e3fffffffe003fc3f0ffffffffff1fffffffcfffffff87fffffffffffffffffffe0ffff3ffffcffffffffffffc03fffffffffffffe1f803c3c7ffe6003c3fcff0f33c
  | 3, 2 => 0xfffffffe3f0fffffffffffff9ff801f8fff1f87f800000000000003c0007f8000003ff800001fe0781fffffffffffffc73f3feffcfbbeffffffffffffffc1ffff87fffe7ff1feffffc67f7ffffcff3fffffffffffffffffffffffffffffffe1fffffff3719fdffffffffffcbef
  | 3, 3 => 0x3fffffffffffffffffffffe1e679ffffffffffffffffffc00ffffffffffffffc00fcffffffffffffff80000f0f000007e0000003fffcc3c0fc7f80003f3ffff87e1fe079e1f803c3c7e1e7f83fffcff0f33c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffffffffffff92155545555607c7e905557ffae480aaa002aab03fe4927fff4a803ffaaaaebffffe11fa41555ffeb9f83ffc00fffc0f44bf1fe0095fc495fe1f87f81e79124bf0f1f879925f0ff3fc3ccf078e36666e332b8e666659999555ffffeaaa48147242aaa8a000000
  | 0, 1 => 0xf9249fffd2a00ffeaaabafffff8000005556dfae000000002aab03cf9e7fe7eff3ee0854551551501dffffeaaa48147ffffffff5553f0f9249fffd2a00920000005556007c924aaa800007ff5555d5554fc236482aab6fd73f07fa801fff81e4492e82848146497c3fcf505330
  | 0, 2 => 0x40040040000006deaaabaaaa9f81f3cfa8a92051f3dfcffbd514ec08925fafbffffc92f87f9ff5fe7efdffeaaa48147dfffffff5553f006db60002d5ff00155545000007fffffaaa92051ffffffffd554fc23f482aabffd73f07ff801fff81ffffffffffffff242aaa8aaaac0f
  | 0, 3 => 0xdfffd551240a2ffdffffe2aa9f05ffdffdffffffc90aaaa2aaab03effeffeffffffe4855551555581f3ff7f777fffff242aaa8aaaac0f9ffadbbbfffde92155504555607af5feaa89005175effcff1550f823f48000090003f07ff800aaa001ffffeaaa48147ffffffff5553f0
  | 0, 4 => 0x99209bbbd2a00ff8aaa927fff501124bf0f1f879925f0ff3fc3ccf000002aab6fd71b7aaaaebfffffff2493fffa5401ffd55575fffff0fffffffff6aa3921555455556007c924fffe95007ff5555d7ffffc3e4927fff4a80248000001555800e05beaaa0014607c003ff0003f0
  | 0, 5 => 0xbffbffbfffffffe1fff457ffe07fc924aaa84aae7ff5555d5554ffeed03807fda80eda80781e01f8611fa41555ffeb9f83ffc00fffc0f1efbf999bddff82155545444407836db5557b551800aaaa2aaab001c0b7d5540028dbfaaaffeaaa7e1ffed3fffffeb9fffffd75ffffff
  | 0, 6 => 0xfffff555240a3921555450000003f7fffffdfeffc10aaaa2aaaa03d9bfdffd0b57fdb7fffffffea7fe0000000000000dbd555755553f044bf1fe0095fc495fe1f87f81e7c7e905557ffae48faaa5d6aabffcf9e7fe7eff3ef987e7d15f9f01d76d3ff7fff5e76d7c3fcffaff3c
  | 0, 7 => 0x6db60002d5ff6dffffffaaa9ffb816faaa80051810000a2800000376fe7fef6fff36d7f87e1ff5f9e897e3fc012bf892bfc3f0ff03cf89096aaad2aa3fc0aab457ffe007c924fffe95007ff5555d7ffffc23f48000090003f07ff800aaa001fffffffffffff242aaa8aaaac0f
  | 0, 8 => 0x5efffff9bddffebdffdff7fe5f7fdb6faaa92051ffff5fffd554fc3fffffffffffffffffffffffffff4280400c8c40228400c030034101efbf111240a3e39dddd722215047e905557ffae7effff5d7fffffde9b7d5549028fbffafffeaaa7e102001555b7eb820000000aaac0f
  | 0, 9 => 0x9ffad999bcccaff9fff966eed556edb40f0e07866da0f00c03c330d7aff7fe6e77fbaf7fe7f9ff97de7cf3ff3f7f9f7cf7f3feffcfbbefffffffffffffffffffffffffffd7edba0a12051fe5ffff3d554cc23f482aabffd73607fd001ff581e4492fc3c7e1e6497c3fcff0f33c
  | 0, 10 => 0xffffffffffffffe1fff457ffe07fffffaaa92051ffffffffd554fc27feb44449020bfe7ffe58aaa5403df7f3337bbffc73bbbaecccaaf3029f515000a303a001f78001d80c104cccc840077f5555d7776fc08925f878fc3cc92f87f9fe1e6793ff5b777fffbdff3fff2cfffeaf
  | 0, 11 => 0x58249ff990800ebcaa8ba7fe5f07ffffffffffffff0fffa2bfff03c8925fafbfebcc92f87f9ff5fe784492fc3c7e1e6497c3fcff0f33c9ffadbbbfffdeb69f5f867d7f178f1c6dddfdfef71cccccb3bbbabf76da0787028036d0780601e19803c71b337f5d95c733332ccceeaa
  | 0, 12 => 0x9ffadbbbfffdef39ddd96777757bd36ffffdfc79f7ff5ffffffeff2ffca7effffd73fefffacbffff7e3c71b777f7fbdc733332ceeeeafbffbff1f3f0f3ffbffff7faf9de225b0ff004aae24aff05c3fc0f3dfbfffffeff7ff2d7fd7f5ff579ec00a48880004200c000d3000150
  | 0, 13 => 0x8fd26aaafff5ffc1ffe057ffe07fffffaaa92051ffffffffd554fc3ffffd5549028f6d7fd7f4aa07817681c03fed4076d403c0f00fc301efad999bdddee39ddd966665579124bf0f1b051925f0ff3fc3ccc3ffda7fffffd73fffffaebffffff12001555a5401f8155400fffc00
  | 0, 14 => 0xf9249fffd2a00ffeaaabafffff8000005556dfae36f5555d7ffffffffffffffffffe4855551555581e4492fc3c7e1e6497c3fcff0f33ca1402006462011000040100120040800000201000800000000010027ce36eefebb2bfe6eee59fffd55fffffffffffffffffffffffffff
  | 0, 15 => 0xfffffffffffffffffffffffffffaf5feffcdceff410aa8a22aa203e7feb6eeffff7bfe7ffe59fffd5e00001555a540000000000aaac00ffffffffffffffffffffffffffffffffaaa92051ffffffffd554fc01b6d8000b57fc0055551400001f1fa41555ffeb9202aa800aaac0f
  | 1, 0 => 0x6db60002d5ff001555450000078f1c6dddfdfef77fddddf7fffffefce37effebb2bfeeeeedbffff753ff5b777fffbdffffff7dffffff66ff7554240a36dffffffaaa9f80f1c6cccdc66577fddddf7776fe878e36666e332bbfeeeefbbbb7f44492fc3c7e1e6497c3fcff0f33c
  | 1, 1 => 0x5ebfdff9b9dfeeffffbfeffedffa25f8ff004afe24aff0fc3fc0f3effeffe7eff3effeffffdffbf77c0db6d555ffffe002aaa8aaaac0fbffbffbffffffffbffff7ffffdf8f1c68889004177fddddf5554fc2ed03807fda80eda80781e01f860400040080000200400003000010
  | 1, 2 => 0x60052444000210c6222698888a81124ba0a12051925f0ff3d414cc1f8f37ffeeb32bbfeeeefbfff7f4c49afcbc7e1e649fc3fdff0f37c1efbfbbbfffffe39dddd7777757800005556dfae000000002aab03ce0827e7e4a0039eaa2acbf9f760000000000000003c001750003f0
  | 1, 3 => 0xaaadbf5c00000000555607ffbefaaa92051ffffdfffd554fc0f9e7fe7eff3efbffefffffbf7fdffffeaaa48147ffffffff5553f0702d9555000a003e001fa8001f84ffdfdddfffffffcfffebbfffabdf2fe7ffe6f7f3bfffafebfff7fe4492fc3c7e1e6497c3fcff0f33c
  | 1, 4 => 0xf9249fffdbf5cffeaaabaffffff8f1c6cccdc66571fcccdf7332fe8f9e7fefffffff9efe7fdffdff7ec00a5dddb7efa00c000d3aaad5f7effffffbfdffeffffffffffdff800000000000036f5555d5554fc3f6fe555400283ffffafeaaaa7e1830c00c0806083080c010030441
  | 1, 5 => 0x22497e1e3f0f324be1fe7f8799e7ffffffffb551fffffffffffffc23f482aabffd72d07d7801f5f81fbb6d028200001b683c0300500c0f9249fffd2a00ffeaaabafffff81124bf0a16879925f0ff3fc14cf1fbffffd4b57ffbffffffffea7ff32413777a540124000000aaac00
  | 1, 6 => 0x5ebfdffbfbffeebdff9fe7ff7f7fffffffa96affc90aaaa2aa8003fe4927fff4a803ffaaaaebffffe17ff7ff7ffffffef7fbfeffeffbff9249fffd2a00ffeaaabafffff85ffdffdfffffff9ceeeebbbbbabfffffd554b57fffffffffeaaa7fe0db6c00048146002aaa8a000000
  | 1, 7 => 0x66ff7ffe3f5ff6dfffffffff9ff8f3c7cccde665f1cccecbb332aa88925d050b43cc92f87f9ea0a6791fa41555ffeb9fbfffd75ffffff00000aaadba50000000005556067ffffffffffffc90aaaa2aaab03d831c9110144d4019111a60002aa0000000000000dbd555755553f0
  | 1, 8 => 0xfdbf9fffdbffc92154140555607a002002000000002000040000102ffeff676f33affeffffdfbbb775fffdbffffffbdffffff7dffffff1e38d999b8ccaeffbbbbeeeedfd4ffd68889204179ceeecb1110a8078e366e7e3f3b8e6666599d9d57f2493fffa5401ffd55575fffff0
  | 1, 9 => 0x7c924fffe95007ff5555d7ffffc2ffeffeffffffffeffffdfffff7f7ff7ea2a48147ff7fffef5553b08fdb6aaaffffffc1fff457ffe078369000016aae000aaa00000003ffffffd7cfc3ce485555154140193ff5b777ed505ff3fff2cfffea0
  | 1, 10 => 0xfffffffffffff92155545555607eedb40f0e07866da0f00c03c330e8400001908800508008020068213ff5a22248105242aaa080000001e39f999b8cebe39999d76665555da0400ffb5005b500f01403f0c30618018100c10400100000408023c71b33371995c733332ccccaaa
  | 1, 11 => 0xfdbf9fffdbffcffffebfaffffffc7e905557ffae7eafff0c3fff33ee4827eff4a803feaaaacbffff61ffed2aaa48001fffffd755553f08fd20aaafff5cfdfffebaffffffcffd6cccde665490aaa82222202b7fff7fefffffbff7ffff9ffffde897e3fc012bf892bfc3f0ff03cf
  | 1, 12 => 0x44bf7fe0095ff495fe1fd7f81e7fffffffffb551fffffffffffffc2fde7feffffbeffefeffdfffff7dfffffffffffff242aaa8aaaac0f99209bbbd2a00f38888927777507c924fffe95007ff5555d7ffffc00000000000001b7aaaaeaaaa7e1bfffbff7ffffdffbffffcffffef
  | 1, 13 => 0xf9249fffd2a00ffeaaabafffff830120fff0900036f5555d7ffcfc3ffffd5549028ff87ffd14aaa0017681c03fed4076d403c0f00fc3044bf1feadbffc495fe1f87fd7e7ffffffffffffffffffffffffffff7fff7fefffffa4855551155581ffb7f3fffb7ff9b6bfc3f0ffafcf
  | 1, 14 => 0x6005244400021000000410000007ffffffffffffc90aaaa2aaab03d9b7d9110b57fc01d555b60002be4492e82848146497c3fcf50533004920aaadbf5c00014000555607836db00016aff800aaaa2800003fe4927fff4a803ffaaaaebffffe1428040080800228400c03001010
  | 1, 15 => 0xfffff555240a3ffffffffaaa9f87ffffffffffffffffffffffffffc78e36eefebb2b8e666659dddd551fa41555ffeb9202aa800aaac0f1efbf999bddffe39dddd7666557b00202220000000300014400054376da078703c336d0780601e1987fffffffffffff242aaa8aaaac0f
  | 2, 0 => 0x1efbf999bccebe39dddd76665554edd4dddedfee7fcff5c93fffabd8014911000085b7aaabeeaaa7e1f6dbffffff5e7fffd7ffffffffc22497e1effaf324be1fe7f87f9e3f7ffeeede675f7fffffff776feb7fff7fc4b57fbff7ffff9fea7de30413777a5401c7111124eeeea0
  | 2, 1 => 0xfb6dffffffaf3b6be1fe7fd7f9e7ffffffffffffffcfffebbfffabeffeffeffffffedafd7f9ff5fe7fbfed3ff7ffeb9ffbffd74ffffef00096000000a300000145000000000005556dfae000000002aab03e7feb6eeffff7b6c7fd651ff5d1e7df7ff3f7fbffcf7fbfeffcfbbf
  | 2, 2 => 0x6c0aaa002aa8001124bf5f7ffff925f0ff3febfcfe3f482aabffd73f07ff801fff81f3241333321001ff155524dddaa0c104006040200184020080182200f1c6cccdc66577cdddcb3776aabffffffd4b57fffffffffffea7ffbfffbff7ffffdb6bfebf8ffafcf
  | 2, 3 => 0x1e38d999b8ccaebd9b99e66e5756c924ffde95007fe5555d3ffff823f482aabffd73f07ff801fff81f5fb6fd7dffffff97fffcfffff3ffb6dffffffaf3921415455556060f1c6dddfdfef410888822aab03fffffd5549028ffffffffeaaa7e0c00a48880004200c000d3000150
  | 2, 4 => 0x6005266643335006000699112aaeedfcffdedffe7feff5fd3ffffbf06180100000006101802002008176d3ff7fff5e7ff7d7fefffffbc1e38d999b9ddee3999996666557fffffaaa92051ffffffffd554fc27feb6eeffff7bfe7ffe59fffd5e3c71b777f7fbdc733332ceeeeaf
  | 2, 5 => 0x702df555000a303e001ff8001f80f7dfcccdeefff7fffffff776ffc8925f878fd7fc92f87f9fe1e67ff2493fffa5401ffd55575fffff0fffffffffffff92155545555607a25f8ff004afe24aff0fc3fc0f3f7fff7fefffffbf87ffd11fff81f1fa41555ffeb9f97ffc05fffc3f
  | 2, 6 => 0x1e38d999b8ccae3999996666555225f8ff004afe24aff0fc3fc0f3f76da078703c336d0780601e1986e05beaaa00146054003cf0003309f38d11120082ff9bbb962aa9507ffffffffb551fffffffffffffc3ffffffffffffe4855551555581e0db6c0005abfedbffffff5553ff
  | 2, 7 => 0x9ffadbbbfffdeff9fff967fff57cdb46dddffd697fcf5fcb3fffab00000000000000000000000000003c71b33371995cf73372dccdaba000000000000000000000000000325f9ff204afea4bff0fcffc0f7fffffd554916bffffffffeaaa7e7ffffffffed547fffffffffffff0
  | 2, 8 => 0x9f38dbbbfaeca921111045556053f7fffffdfefff1ceeeebbbbaabc8925f870f43cc92f87f9fe1a6780000000000000dbd555755553f006db60002d5ff00155545000007b816faaa8005181f000ffc000fc1e0927ffe4a003bfaaaaebfff7e0fdffffff7fbff4d7ebfcffafb3f
  | 2, 9 => 0x1e38d999b8ccae39999966665556edb40f0802866da0f00c03c030e6482444400003fe2aaa48aaa5411fa41555ffeb9f83ffc00fffc0f00000aaadbf5c00000000555607cffd6d8d9f8697fcfffcb3d7cab27feb6ec4b577bfe7ffe59fea55efdfffebe7e1e7dffffffff5f3fc
  | 2, 10 => 0xfffffffffffff92155545555607fffffffffffffc90aaaa2aaab03c1b6d8000b57fc0055551400001fffffeaaa48147ffffffff5553f01ebad999b8dcee399d9966665559124bf5f7ffff925f0ff3febfcfc00000000255700000000000001e897e2a8012bf892bfc3f05503cf
  | 2, 11 => 0x22497e1e3f0f36dfebffffaf9fe77ffbfff7fffffefffffffffffffe4927fff4a802daa82a8bf5fe60e05beaaa0014607c003ff0003f0ffffff5f3f0f3fffffffffaf9fe02490000002860000a000000000e3f482aabffd73d07f7801fdf81ee05beaaa00146068003fa0003c0
  | 2, 12 => 0xa0c0f0c00000000050601fdb6ffaf9f879ffff5ffffd7cff112fc7f80257f1b7ffafebfea7fffffffebe7e1e76d7ebfcff0f33c46ff7fe02d5ff495ff5fd7f81e7d7edbf5f7ffffc80aaaa2aaab03c0000002b4a80000000000015801fffffffffffffffffffffffffff
  | 2, 13 => 0xffffffffffffffffffffffffffffc924fffe95006da5505c3febf03e4927fff4a803f82aa801fff801ffffffffffffffffffffffffffffff69ffff6a00fffffebafffff8012030001200180000a02800000000000000000009280280a00a0615692fd7dff5e7f97d7fcfffff3c
  | 2, 14 => 0xfffffffffffffdb5ff5fd7fd7e7fc924faf890007ff5555d7d7cfc3ffffffffffffff87ffd15fff81e4db6fc3c7ebfe497ebfcff0f33fffffffffffffffe1fff457ffe07fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffea5abffb6bfebfaff03cf
  | 2, 15 => 0xfffffffffffffffffffffffffffb8124aaa8000001f0005d4000fc3fdf7ffffffbeffffefffffffffd9ffe3fd5ffff9fabffff0ffffcfffffffffffaf3fffffffffffffe7ffb4ffffffae7f0fff003fff03e6402000702802480000000018000000000000000928140300500c0
  | 3, 0 => 0xfff69ffffff5cfffffebaffffffffffffffffffffdeffeffbffbfbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff555240a3b6bf5fe7a829987ffb4ffffffae490aaa002aab03fffffffffffffedafd7f9ff5fe7ea049028200000068000300000c0
  | 3, 1 => 0xfffffffffffffffffffffffffffffffffefdfe7dffffffffff7effbe49255540000248000000000000897e3fd5b7ff892bfc3f0ffafcfffff9fffffffcfffffffafffffffffffffffffffff5ffff3ffffcfffffffffffffffffffffffffffff5fb6fd7dfffff697ebfcffaff3f
  | 3, 2 => 0xffffffff3f5fffffffffffff9ffb37fbfff1faff800aaaa2aaa803fe4927fd400003ffaaaaebfea7e1fffffffffffffef7fbfeffeffbffffffffffffffff5ffffd7fffe7ffdfeffffdfff7ffffdff7ffffffffffffffffffffffffffffffffffffffffb7bbffffffffffffdbff
  | 3, 3 => 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd4800f5f695007e5555517fffcc3f6fe7fd4257f3ffffafebfea7ff5fb6fc3c7e1e7f97fffcff5f33c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 109 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 109 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 414 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 414 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 414 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 414 then wireAt i else 0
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
  | 6 => 30
  | 7 => 924
  | 8 => 674
  | 9 => 29
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xf114413dec160c32e7ac770ddd4dcfbbdbfcd65bd323245bc2559553b7a5a1beaf7d30c8ae029b34a68f7abaa127d3219d94dab09b9edc3e94eefe018b25fc2b67ac2c745fefa67b5fc575fd5ce14c78585e837344257aef3ccd807b386861583061a6e52e4448f12acc9de8285bbc8f14f07e8708368c43
  | 7, 0 => 0x130fd46b124f981e12468c3812373fbc12344f221217d218120d0f3e10f592d810a1038e1067e67b0ef32bf10d95e8dd0d4eb07c0d1c85c60c5b59e90c51f0e90c33e2950be626c50bd97f010b9cd77b0b90e4b00a91bd830a5779500a106d070998f6710975d7d209717e6808ff991c08ff05a508ec05ad085d631f0854b334080ed28007afb53307778738076ca8b50748f83706b831c806a5887306931115067b72fa06702c4b061c45b5060dadcc053fd13904f27c6e04c274a204bc783904b784ae049c212e03fd3d6703b66013039d8bc8036ac188034829b802d6b59702af43b60285c8da01c0a2e700e3454100ddacaa00d8554d00bc689c00957acb
  | 7, 1 => 0x21f97daf21821d1c21811b9d20f2b3e120e55250208cfc252086e9f02070c3f52014f6c61f0d534a1e9c7e4d1e1458bc1d5ce7251d1a6fe91d1043301cbc460c1caf01861cadccc41c1b4f211bf5e1041bd8fca61bbca6341b93884a1b4ae3291ae869901ade52591ad7126d1abab8251a7d1fc81a42a17d19f6988819c2d881198d37cb19564e121946c9ac1931313f191cc7be190d62d619011df91874ded01833a235182592c0181c0ca317f82e60175808f0172eb57916658c1a166030cc165ad6cc163044fe162304d0160187df15fa42c915e7beba15cdc5e3156458fb152e33751515822c14a2713213db80c413b004451399e5af137d159a13525e14
  | 7, 2 => 0x32efd1de328d535f32607e9c323d58473233e70f31469f1d311bc6c130e893b330be63352f9746aa2f4f3ae72f497c342e51cea52e2d98992dc2b55f2d8fa4172d62ead42d57fae02d36a8552cf997152cb24ee02c46766c2be83dee2bdfc8002b60a86c2b4fb9e82a4e6ff529f3164c29ab40a12931c02928a985ec2891e9e228727a44283e12892822d25f27e6ad5c279d91ff278b7ca526d01b1826cf67d326a0a84a268b5817267858ab265d7657264359e625c8bcd825c807b925c134f624510b1c243de989242877e823c3d3e623bd7fd623aa1506238c1e2823622185234d7525231151c22307a13a22ee679722ebc6ca22a62f7222776461222105b1
  | 7, 3 => 0x4855136e480d3d3747b8accd4747644a47227eea45e1b816459003fa452fd3f844a83e89449cab7f446036eb4417dafc43c3903843c02be143bbe51b4316f3cd42bf322f425cbab841add908412de94d4128b8584112e01640a27009405a00c3403b1c19403878c83fd7371e3fbaa9753f8a34523f61959f3f4384b93e5784fc3d7fd1de3d53b7463d536e2e3d2f48c03c1464d73b8dcaae3a6dfa2b39fd1359399a680e39886664393070e13927368d38e8bcf2388c8e93386bca8c3804dfb937535db637246ae436e9b4de36a54b3236633b5d3652973f3642a91835d2ac59356bab40354007b034ee810e34d458c7343e2e1c342ef2dd33a2557d336bcf10
  | 7, 4 => 0x5c0ba2075bfa40e15bc1c96e5b4549cd5ae63bb05a3f1ea55a25d2055a0cd13059fde2ca5991b0c8598fc8a5585f81d55821f3d6575a4205571f670657105f8757070c4f55e5f96d55d71e3d55cf1240549851f05476faa35442c47554414aa354340bc05402e19b53fe502253f4d42852ffcd5b52fb25a852f5349d52bede43529eb812528d876d526598325258715f5240d572517586c7511a28bf4fe661fa4fd0fd9e4fcd1ab84f6ec1b74e91e46c4deb8f024dd2f6ac4d5727714cdeec904cafc42b4caa79dd4c87408b4c1affd44bd466e34b4b224f4b01ae4b4afbefe14af7ca634ad4bf8d4ab3b23d4a80849f4a716f15495d7fa1492d725748f03d51
  | 7, 5 => 0x6fd68da76f61bd9c6f2616a76ed607c66eaa9c526ea2cc196e295eb96e0e64b46de78ef06d33b51a6d0f56f16cb71cf26c85ab036b78404b6b0268d26ac05b686a923fd669fc764669fb154c6989a0f66920167868ca457668c920746889e0736810f87c67d0742167be211367ba188f679e922067886c836770f194675cdf6966fe057966c92d0465cee4de6568628564eddaac64e4a61b63ea43a363e0daa3632f3cb562d1bbfe62ccf2c4610e0eaf6105ed1760c7496560979dc5601236de5fe1b2e85f57bf115f4ccf1d5ef28c9d5e9287d65e2af37d5e0501665ddd122b5d448e255d378f395d2738d75cc5affb5c240b335c19f3645c16ec3d5c10f28a
  | 7, 6 => 0x81d3c32f8159c9f0812d36fe80c26a0880a4b7f07ff077797f34ac6f7f16c98d7e36f1407e1af66f7e0913087dfe23147d96e0037d6c15fc7d58310d7d4e079d7d43dbcd7d3b79e17d2cd0197d0a8db37cf9946c7cf068a87ceb1ffd7caee35a7c8e66227bf5e21c7b67c22f7b4e07a07b3c6fc47b2246947a8a32b67a8977857a5cc87a7a19c8db79a807f8796ca7a078af36c178975718785591a877805b8c77210dc9768628ac7679e2cb7610b7967609b9cf75e24ff775b5bd057567283f748ce2ca746f70fc73a2ad4573a2247d7318b350729ab36a72395a88722e46e5722a8a6e719899b9717cb6c07116ec2970dfdc7e70abd6ca7075e59c704013f5
  | 7, 7 => 0x93cfc4f89254013c923e8a8f920711b691a2186d919a97cf915194519117501e9113a2ba9110daea90faa9729085ce4d901d9a778faa386b8f561c6c8f212ce38f0e14ce8eec82708e112fb38deb1aab8de891008d4f442b8d4c72af8d31ab898ce6217b8c484c108c3f7de58bee0bd78bcf54e98b7232308b4205528b02c9b08afb01f28ac96ee18a6c67b389a81592896d434e8890981d8850a22587cb361f878ee18486c4cffe86a577988698f625868ac88b867d885d85ef501e859960f1859142d4857a9b80852c864884677fe983b60a8a83969ad58395fa128386b1e2836a57f88366f5eb833ce7a08327345182c4879382b6e30482483f6781d4f8b6
  | 7, 8 => 0xa6b39975a640357ba62644baa5b5c75aa5b44f89a596f8baa56db6dba52edc54a4f402a5a4d3afe8a3db5171a3c6529da364ba00a3120dc9a2d4b0bba20e0a97a1d88848a17419bfa0fd57dfa0fc0317a022a53e9fdbda659f473ef19f1a58fd9ef5815a9ee8402f9eaa30019e8f5cc69e6b03ba9e103f359dede79d9dbfc3e49d693aad9d3b65509d1eedb49d1cd3b69d1992669ce7d7389c5871cf9c5450049beccdd89b78c7539a757b5a9a3a2cdd99eba47299d39a8b998ff080993fbe53993a630597acbdb1979656a2975d36c29752cf47972a9ea595fc9fc695a0e2ee959819669584891e9574a01095567c7d94f64d1294e862f89408121693d14b0e
  | 7, 9 => 0xb9344ae2b8d73c9cb89f86c5b89c9b0fb89a4bd5b7a1f54db78e6097b777c4cfb7599c14b739b4d9b71603e4b6c19e31b60e8ab9b5ece8e1b5e91c9cb5afe1ccb5a4d64fb57b861fb56e394bb55e57c8b537b285b50a61c8b4ca4e05b3cdf45bb3a760c3b398956eb374fb76b34acaf8b34a013ab2e488ceb2df2d80b2b73e45b1dc7a61b1c24a7fb1a32fb5b16d63a3b0fcf396b0164068afcbf7edaf52cb6aaedc33f9adc0bf04adbfe1a6adadf1bbada54cd5acf5c393ac2a7b54ac124d99ac004ad6ab8d39dcab4eace8aaaf3a22aa06d6bfa9cf8fa6a9cdad30a9c19100a9b9bcbfa9430d46a91c6da3a8b2df49a868787fa84c7657a6daaecca6d67604
  | 7, 10 => 0xc99c7949c871f6cbc861f688c820d431c6db6c58c6adc326c639b204c61e73d1c5fce653c5bf63e6c5ba0898c57678aac4a1cf13c49e94e4c490a242c48290e4c4484cb1c43be9b6c439c78cc3b5201bc3a682a9c35bdff7c2a30e25c29cc184c24e5a2fc21db6f2c18604b2c1816788c1609695c1275bc5c11c134cc041c7fec03691f8bff9f808bfcc71d9bfb8d8f8bf59e20bbf4c849dbf0d2c90be6838b1bdb64b1ebda6d551bd816734bd67066dbd339cbebd0f724abcdc24c8bcb82618bc8cd5b6bc62989dbb907953bb8dba61bb45ae94bacbf2a2babe8c3aba856c5aba28122bb9b809ecb9b17a84b9b1511cb99ec3b6b99d2edcb98de3f4b9375b9f
  | 7, 11 => 0xd936c051d8c02ba6d8726130d85fe81dd833a1aad818a4a0d7c9d0fdd7b762f6d74b9fccd739dc77d72631afd723b091d6ecf6dfd6cee20ad6867c52d633f60ad6076318d600ba5dd5810646d4fca1f7d4f9c91cd42cda16d3984e2ad33df032d31ed56bd31eb0b6d1b12bfdd168923cd153557bd127e10ed10f2d3ad0e8f49cd0e5aa67d09f043ed06cba6bd02833bacffc8818cfb91ec9cf1008b0ce8db02ace85770ace3ec4abce3195c8ce143b7dcded8847cdd1fc9ccdb430fbcd679067cd3d5fe9cd27f3c5cd203388cc493475cc446739cbc0b069cb82671bcb7526edcb503a95cb1388dccb0f0259caf61bb6cae3e5e9ca82e4d1c9e741a6c9dbe0cf
  | 7, 12 => 0xea010cc7e9a35f3de95de944e8e23e30e8bdf12de87e4c4ee7e1bd1ee7c77049e776c717e6e25abfe6d02b6de6af0601e690109fe676e192e6264571e603d098e5fb1fdbe5eb0704e4ae3a4ae475ed45e43dce63e3e840e8e3d9d697e37b7936e2e25028e293de15e2443485e2269ec9e20b14a5e0f8803fe0d06929e0cf0ae9e05786c3e02ea024e01c9ac7e0183b01dfdf8bdfdfcc4edcdfc005fcdf6a9961dede61eade6f68a2de0b3602dda7b50cdd6ea5dadd1950dedc9f5b07dc9a3549dc4ff650dc2f9540dc223d35dc1e7956dc185a64dc16dd87dc0ef2b0dbef145fdbc2816ddb57c61adb126aabdac952a4da9b2f8cda706628da6b6eeed9c529f5
  | 7, 13 => 0xfa51a22ffa0eb0fffa03ea7bf9fde3c6f9f3480af94afaa9f9400ab5f906bdb1f8b10098f8aa079bf885c36ef86e9ce7f853e3f6f84907b6f7b43823f7aedcd5f783d16bf766e720f737c9bdf6be1b59f6650233f64e45d9f5f49226f49dd205f494a606f47d0dc4f4216b0bf40ddffff3f11e62f3412ecff3340a00f2a5904bf264f621f1ee5b8bf1797b3df0efa983f06e3af4f0231878efd9d97defc08131ef505835eefdf988eeaa9cb3ee9f484bee9d5c85ee5ea42fee587d50ede010e7edc161b4ed828e9eed328da2ecdf4bdaecd6a87fecbb661ceca061deec4c176cec48cf8fec3145c3ebbf6fd7eba62559eb8a2c20eb5b6847eab87239ea267ae4
  | 7, 14 => 0xffe59068ffdf9f6affd04390ffc39132ffb09ff9ff9e5649ff6babe3ff68985bff5e4a71ff4a72cdfeff169ffee102d9fed01455fde618fefdde9c9bfd8d0b63fcef2995fce5e926fc38c45cfc09642efb914d86fb6a3b2bfb3647f0fb28c0b0fb1b8d44faf72a31faa06856fa73d564
  | 8, 0 => 0x13f1825713e213d41398ef5013741cbf13172ba7127e0843121250461207000811f56dd811aa665d11337061112dad7010fb98ac1088948f0fd78a7a0f3fa5900f3ad1d20f0eb80d0e6e27760e5a47ce0e1ba54d0e0815b50dc84fe20c96cc030c773f860c6a0e1c0c5937bf0c0d30c80bfe0a830adca4e30abeb7b10ab35a530a944c7d0a7b81a90a6e173a0a4627ff0a2c1565089092cb0833f08107db97c807b290a5074f518406f85203069910f8068a02260632ec6405dedabf053879fc04d92638048b09aa0449746d0437229603c5ab72030b9f2e02b2e7c0029f3d0302364b0c02211b0c01dbcf08011ae94c00e34df100ddf2a30028e6e600274461
  | 8, 1 => 0x2d964cd22d85324f2b7606152b6edaf12adb030f2a709c152a4383fa2a03bd0c29c14690298a64c92946da27292cd5a028f77bf628c7ba9328c111d327fbd72727b71d742788a41f2770017727335ae82629e4ba25c7729b254a64ef24ebbc022406283b23d66c0123c8f7f123511c7e2337f35b22e9472922e2f89f22cbe4a522a83ace2272cfa3224ab559209f67771f6c42e51f598dcd1f521a9e1f233dd11dedaf2f1d48f2521d29cf891c726da01c4f9d401bfa5e071b7a5e6c1b458e0c1b23c1681afe2ed51aea0a4d1ab26ac1194af0fa18f6971718d249fc182316f117d0b1b817beeb921795e897165c071915ecdf7b1527ed7e1526407d143b447a
  | 8, 2 => 0x462e36a1460f732745c4a49d455186bb44cc331244bce07c43cfec7243007ac44273a13c41a7931141a5e6104127055140fbaa51407127ea404f1c0b404bf1993ff68f7c3f565a033f22939f3ef803273ebff62d3e95daab3e26646d3d79f0be3d5b38783d4653de3d421e443cecc7523ceb48163cc3a4413c82caf53bef7fd43bec44403b772aa23b6203c23ac240543a9b4ae03a5d6d8d39b58883392c4c5d378e462f37839df3375cae6736703f8936650291360b263135a63ddb357b370535758c3a353ad8eb351f28e73517af4534f24128340a2dc333fa8a6f33dee00a32c6f13132624d2e321af598315793512efb36e42ee480802e5ad0f42dc2dfc4
  | 8, 3 => 0x5b642e405b4549cd5abc8ed05ab1743c5aa50f235a126cd75a04d7e25985c23758d9d4175843cc14583fe4dd57897d185709eed657071c3856f6dacc56821911566fec935628883b55802c5955432b30551bf51d54acda40547a381d53af9a6d5398c6f2530624a652d9dbb35288adbf528823fa520cb6185169f3c25146eedb50a4bc874fd261444fb656414f67b15a4f47666b4f3dc68f4f23b3f54ee79c974eca5aec4ddd2f934d654bd94d6518eb4d625a1e4d4d1ae64d1f0d0a4ceeee9e4c976bcf4c197ce34beff0934b8bd0864b1a6c944ad6c4c9498803884982a83a48f2133348729a8747fa03ff47b97a1f47aa86504732c7a14719203d465611ed
  | 8, 4 => 0x738e4b2472de8bd972ddcc4d7265fc27724be98d723112c271e3484c709f29e06ffb47d66ff842d26fe334a96fdfd4706fc23a426f18262b6efb5b9c6def1a866dc9ac696d9071996ce1db266caaddd26c3fb0cc6c2af9786c21c35c6be59fe46ad2bbe86a98c82a698745fb696c7d4d687be4eb686b79bd6845dcd767f6d03567c383356718f764670c27f966a83bea668492776673a3f3661c891c65ac0cb865a9e55465a07173659bd6d4658d4dec6589e6d0657e3cb1650d0185640b0b2163e0daa3638c7ff9632cf89862e4a82461ef8f45615cecf9611f4c9560e283725f0070025ec4e5225dfdfb1f5df503545d9313835d2be6265c99a7b05b94ae00
  | 8, 5 => 0x887d9a7e8870e3ea87d44ae6878f7c00878bfb77873ff224866a8faf85f541f485618e7785096e75847d64f584515c6283a7510f82ef92268245fc6c813494a080f8674380bf2f2980a4cea98059a2528033a9f3800163fe7fd0a08c7fc58d287f3218677eb1fcf27e6dab6a7e66cd0b7e5546467e22d36f7e1a41d17e1902957d7af2fe7cd1c3137cc8d37b7c5cd0ed7c35fc257b34b1e67b0410d47a7d51517a73dcc57a72d5957a32246e79eed83c79eac4a479925e63796de2c7789c2ad6775fe21d7703944876f5200b76ce8273769239d87610422375a338447583527675799391755088bc744b2fc67433b9e77432ac4a74202eff73f2d57473c806ee
  | 8, 6 => 0x9e87d3649e7fde839e6b37349e57715f9d9b0b2d9d99e6009d7dd3be9d5b9bb69d1eedb49c5f7a039c2db8489af4a6149a6fb1559a6434249a24df7599eba47299e605dd99d191d898a02c33980b9786971b0b0c971576b396f806e596c7ac3d969dce7695f6170295dafd7595a5e4029575775e9430861d93ed392e92e0a5cc92b76c1d9258643392239134920cf37f9176e311916cbbed9117501e90ca03d590bdf752904481bd8fb8059a8fac9e2b8f7d2c1b8f532f108e9eb3de8e8a72468dbb17a38d8d8c8c8d6ad0bf8d6196138d217f1f8cac0e998c564a1f8bd5dd3d8b1feaf78af104c38aebb8cd8abc432d8a80765f89e55ab8891d8b73890870db
  | 8, 7 => 0xbb314856baf6b536bac7e909ba6412eaba5dd02cba193071ba0d321fb9a9397fb94a71c2b917cd8fb91526ddb8fca74cb89cf869b7304f88b6d8d75bb6b87180b5f3d32ab359fd8cb2c58594b2716118b1b2272ab12b8a76b1209a82b0ba412eb07988ffb066533bafe6373aafdf0f0dafb0dd90af18598aaec60e88ae42d19aadeac070ade478c5adb40031acade3f4ac905a35ac88f15aac0707d9ac03c689abd1ae2fab8343f3ab31a285aae6729eaaa5def9a9dcb0daa87d0737a854886da8249728a7b45779a787170ba7325707a61d6b52a5131d6fa46ebd41a4396397a381d7eaa2bcd0bba1f93924a1b7ccb9a08c4c909f7083209f665d639eb0b855
  | 8, 8 => 0xd85153c2d714b7dfd702bf77d6069045d5a17579d56e1b5dd56a2110d4faffb6d4a43cbbd4029aa7d33a43c5d3261dd9d2ef3c3dd2cc32a8d1d1994cd1866965d0a58c92d0a04b2ccf2bfc21cf1e1ca8cf0f4546ce88a557cd8669b3cd75390ecd087d4bccf611f9ccaea0ebcb4cccc0cb0bf4d2cb078035caada87dc88e04d1c7b2b977c78ef939c6fce2b0c6961c3bc665ab70c5abd254c57678aac550af1cc520b378c4fea445c401c7bcc3c94e1ec3b48228c3951c46c35c2706c31a71ffc1c961a3c1a17268bf932072bf604b5fbeaa9bedbea0b357be46a967be3cff8dbda79e73bda2c2a9bd29a123bcb47917bc493651bbec2fc5bbe65413bb73ec4e
  | 8, 9 => 0xf29d48ebf23707acf16dda4df110d2ecf0fa02bdf0ec9208f0cb414af0ca0198f0c94cbff09d6ea6f02010b5ef56e089eda38237ed4cb68ced407379ed235708ec49cb77ec02065ceb5d2db6eb3a2a73eb2abf7bea35130de9ece1f0e9b49d18e98d012ee955a311e9310227e90c618ae7b46f4be7919837e6dd75bfe646e807e642a797e6004226e5ca1755e5b9d19ce5b3348ae5443967e4f1973be48b24f7e39c45fae2b31bb3e2699555e1f7d916e1daa23be1b418c1e1424fc0e052c65fe02ff8c6e00c7aa9dfdc66f4dd4e61d9dcdb46dbdcae7700dc400327db22e5a3da4257a3da3e4308da3bba91d9ce1a0cd962ace9d8a178c2d8a058a1d886ad6c
  | 8, 10 => 0xff4ee851ff42f187ff27f417fe2600bafe02d276fdcbb131fdae81a5fd7c02acfc481500fbfa4a8afb8c9ad2fb7f6cb6fb12882dfa8ae9a3fa551912fa15893bf98187cef9305a69f7e6f7f4f7cc7253f76ac41ff6ba45b7f6b1a46cf65a6128f60a30a3f5fca222f589f083f50052a3f4ea3e47f4d53b27f4afca68f4a87c20f3481209f2d2750b
  | 9, 0 => 0xfbb07c3ff98822deebbf6fd7d292fa8ecd087d4bcbc2a3a1c439c78cbe137c31b2f317faac905a35aa179779a31aba40a11191f49222e7707b9511f56aa615616992b6f763e0daa35c4f4d0e5c19f364586cdc5d475dbbe83f2081f13dd5d1c1343d60ba2eaf1240227957f715d5932113753dcd
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x3088a901000003004000084824404000580a202000000a0800000041040c00000142060002914202000000708000000028400000000c20000000000010002c07101000000000180082814404000000000000000000028000001840c000122840400048942020000040881f00d5250c08004a0284011c354943020023020901001181048000000180202006508120000000280820000000000800802084060046041203
  | 1 => 0x4a0800018c454808008001c4040040406202000006408180019048808000d12840400058022020022a4a10100118354808008aa28404000001610200212841010018831480800070244040000041100000002088180100018808000b12840400400122020000c091010000a04880800c422a40400431002020021a861010010d048808006aa004040000000003001aa6a1010000043040000010244040000000004
  | 2 => 0x20a80101000c1028808004a80c4040045094202001920310100188354808008c9284040000012100003120b101000160488080001128404004540a202002004a1010000005840c006092840400260152020022a011010000003840c008081c40400651092020000c0710100015048808000b2284040000012103000000b080001183048080080014404006500a2020002c829010011800880800000142040060115202
  | 3 => 0x18a4a10100180354808004a824404000189420200014071010010c02880800ca1024040032412202000000708100180414808008aa004040000002102002180110100006028808000b2004040000006102002184a10100016304808006a81c404004041220200000840810019503880800001022000005915202001aa031010000004840800c6212404002540e202002008a101000981548080001014404003240e202
  | 4 => 0x22a0710100000320408000b0aa4040000094103000146a10100115018808000000420000008d42020002c6290100016018808000018020600350942020019264101001190388080000128204001540a2020002c861010000040040c000722840400154022020020a07101000c5028808006a824404000080e2020000c8a101000552508080062804404006010d2020000403101000952508080007128404004600a202
  | 5 => 0x2c0a901001094008080080928404003140e2020002c869010010c038808000b2124040000100100001820910100015028808008600c40400400d42020022a09101000d8028808000a928404004340a202003086a90100109028808008680440400058d4202000aa8010100109008808006a92840400434942020018a80101000002044080000028206003040e202002124a10100012450808006080c4040041412202
  | 6 => 0x2c6a9010001501880800091a840400654122020021a0710100016254808008481c40400058c92020021a0310100109018808006a8144040035402202000aa091010001640480800c221240400314122020012a05101000c902880800071a840400254022020000080081000c900880800031a84040060109202001b209101000c925080800860244040036494202002020510100184324808002a81c4040043500202
  | 7 => 0x6288100000414408000019220400000d4102000006088100000054408000012a2040000114102000002088100000424408000022a2040000085102000002a8810000043440800001aa2040000101102000008608100105008808004aa00404000540e20200192801010019105880800c682c4040041494202
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 6, 0 => 0x4030606060500090604060a060502090806070403030605040203020100
  | 7, 0 => 0x1a20101f1e02141d1c0e141b1a021902181716151014131211100f0e020d0c0b
  | 7, 1 => 0x330f3017023231302f2e0f2d2c14122b2a292202282726122524170223220f21
  | 7, 2 => 0x46451224441c1243423b4114403f2a2b173e3d3c3b0f3a393837293602243534
  | 7, 3 => 0x5655021202540f535210021402515015234f314e144d4c200f224b4a49480f47
  | 7, 4 => 0x5d0258120f365c02075b1252125a3a200f595702020f3502584e46155716171e
  | 7, 5 => 0x1a1b1012653f1758313f120f0264020f1a6362611060452f155f46302027175e
  | 7, 6 => 0x2023a2f156d6c6b022b026a5539470220200235696814672232662c02101229
  | 7, 7 => 0x22740212730f7224420261200f100220384b711458464420245023706f35316e
  | 7, 8 => 0x822d810f3080103f20587f120f3e7e7d177c6910247b7a79784136775776753a
  | 7, 9 => 0x222047108a89381488872f0f7286205a85480284650f83442f2f120224304412
  | 7, 10 => 0x22310253054e91029190022b338f69398e4e8d8c17351c7b8b12023202023f55
  | 7, 11 => 0x3f0f0f30001227029610029502917c5a942a654c573093026642509224611023
  | 7, 12 => 0x12120f0f219d32156982729c9b3f2d9a990f13284e8336629824020c45973a28
  | 7, 13 => 0x83161c2e12101010248e48a20fa13b38581769220f1224342aa00416029f479e
  | 7, 14 => 0x2930202aa5312a9880f710f3e3d06a8120f020f705548a733a6a5a4123f9ca3
  | 7, 15 => 0xf5602127c34276647b048020f0242af61020f245a12aead2057964cacab0224
  | 7, 16 => 0x22d410e720f307758122f0277b3656183028281b25cb103109c106210304569
  | 7, 17 => 0x2421202420ba022c023812293fb97bb8b7b6101916b50f2e8802b43f4423160f
  | 7, 18 => 0x20121246445369121693123a10583f770c0f9169160f713f0f10221c141010bb
  | 7, 19 => 0x2227026613160f2a02bf58520cbe9cbd0fbc5a3028127c5702216902101c964b
  | 7, 20 => 0x20f471417c2201b02210ec10b0262651483304512578281021220c015020212
  | 7, 21 => 0x1ac83382c710c6587b452e3447743f27c51202690fc4a53f0f882a0219c31072
  | 7, 22 => 0x4ccd39150fcc24cb3514151612ca02475602326612023e3d02953f14c9026950
  | 7, 23 => 0xc0e0b280f500223560f5231d20f16159612a9d102d0cf201469ce2b719c4b93
  | 7, 24 => 0x6258472c3f024824222458479cd419227c105c02d30f3917130f021e0f0f0b52
  | 7, 25 => 0x1a88da2e2914d972d80202201412241222d72a306583474c243682d681d53a21
  | 7, 26 => 0x52123002240f0f2bdd243e0f3ddc0f20127b120b61b81247365c02db3302102c
  | 7, 27 => 0xe33b0b02149c5ce277123f9314e17b4b023ee0df46de44145812124c553b223a
  | 7, 28 => 0x2834695742690261025c0f15e6020296020fe5e44e910202200f5856
  | 8, 0 => 0x10773477ec1010243f02eb774191240210701020ea9ee9e8101077580270e719
  | 8, 1 => 0x7491ed4770f1f0cb104110100f20e81002770bcb3024efee342f911058ed9e66
  | 8, 2 => 0x240274166641cb0f24cb126934f4749124f302910ff27734414e1024523f1048
  | 8, 3 => 0x3410f50fe966f29177022466661a100f101034f241e8660270100fe7104170f5
  | 8, 4 => 0x3074a6a630240212106602484752f141020234662434e99124ed770feef62410
  | 8, 5 => 0x12ebf724f5023f246b3f101024cb77102441f4021024f30224104110f6302434
  | 8, 6 => 0x10249e2f1677ecf3cb020f240fe816104eefeb7069e702706966cb10e9101512
  | 8, 7 => 0x70104e0f0f1210100f17663bf07424e7100fea77340f417712240f1520f62477
  | 8, 8 => 0xf5f041f470020ff30f246b74120f4710022474470f12770266ea0f9102f1e791
  | 8, 9 => 0xf9e1277ec0e0b101266241024eb916624020f7077f26b24e99c2441022410cb
  | 8, 10 => 0x1034773f101770102441f077eef648470ff6589c1019f1021530107024eaee24
  | 8, 11 => 0x342416ed103fcb910f2402026910190f177710a6300266663410100e12ef020b
  | 8, 12 => 0x16e991cb22416624743414cb9cf22469107410026b0f02529c66f5f71210f724
  | 8, 13 => 0x10122424414748f4411010190f9e247758ec6652ee0e100beb0f691041701010
  | 8, 14 => 0x12f7122f70207441740f101a24174734741724340f249191a6ed15f09166241a
  | 8, 15 => 0xe7120f2474ebcb910eea0f0b6624f224700f91f59c2402522410411441020210
  | 8, 16 => 0x102424025834342f41107724911af3ef3477101002ee7041e8911914240f700f
  | 8, 17 => 0xcb10f4f31058f702cb3414915210102f4e2441e8100ff13474022474f0a63458
  | 8, 18 => 0xef101a41122034240f661710740f14660f120f104e15ea1691701202740219cb
  | 8, 19 => 0x103ff102f7102410743466482417107766772491302ff60f0fec9141ed15cb70
  | 8, 20 => 0x2410f410166b0e0b483491100f10690f66cb020f410f12244e1077029c411074
  | 8, 21 => 0x100f
  | 9, 0 => 0x1010020210020202022410020202020224020202022410021024240202
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 1 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 2 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 3 => checkCutEntry dom_123 roots_123 8 s ws hint
  | 4 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 5 => checkCutEntry dom_119 roots_119 7 s ws hint
  | 6 => checkCutEntry dom_115 roots_115 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 66 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 66 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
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
private theorem z7_864 : ∀ i, 864 ≤ i → i < 877 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 864 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 877 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)))) (range_split (range_split (range_split z7_208 (range_split z7_224 z7_240)) (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304))) (range_split (range_split z7_320 (range_split z7_336 z7_352)) (range_split (range_split z7_368 z7_384) (range_split z7_400 z7_416))))) (range_split (range_split (range_split (range_split z7_432 (range_split z7_448 z7_464)) (range_split (range_split z7_480 z7_496) (range_split z7_512 z7_528))) (range_split (range_split z7_544 (range_split z7_560 z7_576)) (range_split (range_split z7_592 z7_608) (range_split z7_624 z7_640)))) (range_split (range_split (range_split z7_656 (range_split z7_672 z7_688)) (range_split (range_split z7_704 z7_720) (range_split z7_736 z7_752))) (range_split (range_split z7_768 (range_split z7_784 z7_800)) (range_split (range_split z7_816 z7_832) (range_split z7_848 z7_864))))))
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
private theorem z8_512 : ∀ i, 512 ≤ i → i < 525 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 13 512 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 525 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112))) (range_split (range_split (range_split z8_128 z8_144) (range_split z8_160 z8_176)) (range_split (range_split z8_192 z8_208) (range_split z8_224 z8_240)))) (range_split (range_split (range_split (range_split z8_256 z8_272) (range_split z8_288 z8_304)) (range_split (range_split z8_320 z8_336) (range_split z8_352 z8_368))) (range_split (range_split (range_split z8_384 z8_400) (range_split z8_416 z8_432)) (range_split (range_split z8_448 z8_464) (range_split z8_480 (range_split z8_496 z8_512))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 36 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 4 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 36 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340277109735906477829617576860759097344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 6]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [5, 12]⟩, ⟨.or, [4, 2]⟩, ⟨.and, [6, 14]⟩, ⟨.and, [3, 15]⟩, ⟨.or, [13, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_104668__k11_aux

theorem PEqualNP.Outside.V_meta_104668__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277109735906477829617576860759097344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277109735906477829617576860759097344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_104668__k11_aux.upper, PEqualNP.Outside.V_meta_104668__k11_aux.lower⟩
