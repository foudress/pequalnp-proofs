import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_79326__k11_aux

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
def goal_15 : Nat := 0xe880e880e880e880e880e880e880e880e880e880e880e880e880e880e880e880
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0xaa888800aa888800aa888800aa888800aa888800aa888800aa888800aa888800
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0xe8e88080e8e88080e8e88080e8e88080e8e88080e8e88080e8e88080e8e88080
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0xaaa0a000aaa0a000aaa0a000aaa0a000aaa0a000aaa0a000aaa0a000aaa0a000
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_57 : Nat := 0x303030303030303
def goal_57 : Nat := 0xaaaaaa00aa000000aaaaaa00aa000000aaaaaa00aa000000aaaaaa00aa000000
def roots_57 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xeae8e880eae8e880eae8e880eae8e880eae8e880eae8e880eae8e880eae8e880
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xeac0eac0e880e880eac0eac0e880e880eac0eac0e880e880eac0eac0e880e880
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xaaaaaa00aa888800aaaaaa00aa888800aaaaaa00aa888800aaaaaa00aa888800
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xeaeac0c0e8e88080eaeac0c0e8e88080eaeac0c0e8e88080eaeac0c0e8e88080
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xaaaaaa00aaa0a000aaaaaa00aaa0a000aaaaaa00aaa0a000aaaaaa00aaa0a000
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xeaeaeac0eae8e880eaeaeac0eae8e880eaeaeac0eae8e880eaeaeac0eae8e880
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_15
def pairsG : List (Nat × Nat) := [(3, 7), (3, 11), (5, 7), (5, 13), (6, 7), (6, 14), (9, 11), (9, 13), (10, 11), (10, 14), (12, 13), (12, 14)]
def r1sG : List Nat := [3, 3, 5, 5, 6, 6, 9, 9, 10, 10, 12, 12]
def r2sG : List Nat := [7, 11, 7, 13, 7, 14, 11, 13, 11, 14, 13, 14]
def mpG : Nat := 0xfff
def pool6G : List Nat := [5510594890503]
def xsM : List Nat := roots_15.map (· &&& dom_15)
def goalM : Nat := goal_15 &&& dom_15
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x57e3d3b0
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000000000000000000000000000000000000000000000000000000000f0f0000000000000000000000000000000000000000000000000000000000000cccc000000000000000000000000000000000000000000000000000000000000aaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc00000000000000000000000000000000000000000000000000000000000000c3c000000000000000000000000000000000000000000000000000000000000033300000000000000000000000000000000000000000000000000000000000000cf
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfea0000000000000000000000000000000000000000000000000000000000000ebd0000000000000000000000000000000000000000000000000000000000000b7700000000000000000000000000000000000000000000000000000000000005df
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_15 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_15 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_15 == dom_15) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_15 goalM u ys) : RunD dom_15 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_15 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

namespace S_27
def pairsG : List (Nat × Nat) := [(3, 11), (3, 19), (9, 11), (9, 25), (10, 11), (17, 19), (17, 25), (18, 19), (24, 25), (26, 27)]
def r1sG : List Nat := [3, 3, 9, 9, 10, 17, 17, 18, 24, 26]
def r2sG : List Nat := [11, 19, 11, 25, 11, 19, 25, 19, 25, 27]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [9908776407819]
def xsM : List Nat := roots_27.map (· &&& dom_27)
def goalM : Nat := goal_27 &&& dom_27
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x9d277db1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0000000000000000000000000000000000000000000000000000000000000f000f00000000000000000000000000000000000000000000000000000000000c0c0c0c000000000000000000000000000000000000000000000000000000000a0a0a0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3e0000000000000000000000000000000000000000000000000000000000000031c0000000000000000000000000000000000000000000000000000000000000293000000000000000000000000000000000000000000000000000000000000006f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3ea000000000000000000000000000000000000000000000000000000000000035d00000000000000000000000000000000000000000000000000000000000002b700000000000000000000000000000000000000000000000000000000000003ff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_27 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_27 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_27 == dom_27) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_27 goalM u ys) : RunD dom_27 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_27 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_27 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_27 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_27 roots_27 goal_27 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_27 goal_27 := by
    have h0 : isConstB dom_27 goal_27 = false := by decide +kernel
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

end S_27

theorem low_27 : Lower dom_27 roots_27 goal_27 5 := S_27.noCircuit

def isoMv_23 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]
theorem low_23 : Lower dom_23 roots_23 goal_23 5 :=
  lower_iso isoMv_23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15

def isoMv_29 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_29 : Lower dom_29 roots_29 goal_29 5 :=
  lower_iso isoMv_29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27

def isoMv_57 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_57 : Lower dom_57 roots_57 goal_57 5 :=
  lower_iso isoMv_57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27

namespace S_31
def pairsG : List (Nat × Nat) := [(3, 7), (3, 11), (3, 19), (5, 7), (5, 13), (5, 21), (6, 7), (6, 14), (6, 22), (9, 11), (9, 13), (9, 25), (10, 11), (10, 14), (12, 13), (12, 14), (17, 19), (17, 21), (17, 25), (18, 19), (18, 22), (20, 21), (20, 22), (24, 25), (26, 27), (26, 30), (28, 29), (28, 30)]
def r1sG : List Nat := [3, 3, 3, 5, 5, 5, 6, 6, 6, 9, 9, 9, 10, 10, 12, 12, 17, 17, 17, 18, 18, 20, 20, 24, 26, 26, 28, 28]
def r2sG : List Nat := [7, 11, 19, 7, 13, 21, 7, 14, 22, 11, 13, 25, 11, 14, 13, 14, 19, 21, 25, 19, 22, 21, 22, 25, 27, 30, 29, 30]
def mpG : Nat := 0xfffffff
def pool6G : List Nat := [10016300862221, 9908574291723, 6619015286023, 5510594890503, 3410305615627, 6717413590798, 10016301583885]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 5 => 6
  | 6 => 10
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xcd39c9f0a9e727017f95d5884f6731102515df9714e17f6b
  | 6, 0 => 0xb762f0afb41bdfa3aacb8ff0974979bd599be9b21f16380d14e17f6b0d59fc0a09e2bbbd090d6eb4
  | 7, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaa000000000000000000000000000000000000000000000000000000000f0f0f0f0000000000000000000000000000000000000000000000000000000000ff00ff00000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000cccccccc0000000000000000000000000000000000000000000000000000000055555555
  | 0, 1 => 0xffffff0000000000000000000000000000000000000000000000000000000000fcfcfcfc00000000000000000000000000000000000000000000000000000000eeeeeeee00000000000000000000000000000000000000000000000000000000ffaaffaa00000000000000000000000000000000000000000000000000000000fff0fff00000000000000000000000000000000000000000000000000000000033333333000000000000000000000000000000000000000000000000000000000000ffff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x437965321085217585431065417655432105
  | 6, 0, 0 => 0x43217060321785e43217643d2176043176504321750432105432c1764b321764a32176
  | 7, 0, 0 => 0x432175
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x70e3f00000000000000000000000000000000000000000000000000000000039f3e0700000000000000000000000000000000000000000000000000000000007f01ff000000000000000000000000000000000000000000000000000000000fff0000000000000000000000000000000000000000000000000000000000000f80fe00000000000000000000000000000000000000000000000000000000000c60c1f800000000000000000000000000000000000000000000000000000000031831c7000000000000000000000000000000000000000000000000000000000ff8f1c0
  | 0, 1 => 0xffffe00000000000000000000000000000000000000000000000000000000000f78f1ff00000000000000000000000000000000000000000000000000000000031f3fff000000000000000000000000000000000000000000000000000000000f87fe3f000000000000000000000000000000000000000000000000000000000fe0fff8000000000000000000000000000000000000000000000000000000000ce7ce38000000000000000000000000000000000000000000000000000000000000ffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5af5e7f00000000000000000000000000000000000000000000000000000000018d1a0600000000000000000000000000000000000000000000000000000000007b016d000000000000000000000000000000000000000000000000000000000fff0924000000000000000000000000000000000000000000000000000000000f84fe92000000000000000000000000000000000000000000000000000000000e72e5f9000000000000000000000000000000000000000000000000000000000b59b3cf000000000000000000000000000000000000000000000000000000000a50a180
  | 0, 1 => 0xfffffb6000000000000000000000000000000000000000000000000000000000f7bf7ff000000000000000000000000000000000000000000000000000000000fffffff000000000000000000000000000000000000000000000000000000000faffeff000000000000000000000000000000000000000000000000000000000ff6fffb0000000000000000000000000000000000000000000000000000000004a64c30000000000000000000000000000000000000000000000000000000000000f6db
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 10
  | 6 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xce52c4fab41bdfa3989ce8d77f482aa1599be9b252b9fb64472e25f7466d415d3f47ba241f16380d
  | 6, 0 => 0xd5d7a2cec3e14ac662f72036564c935634b0cb8f202fbf561e29e5df
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x3000000000000200000000000030000000000000000000000000100000000000000000000000000000000000000100000000000020000000000000
  | 6, 0 => 0x3000000000000000000000000020000000000001000000000000300000000000000000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_29 roots_29 5 s ws hint
  | 1 => checkCutEntry dom_27 roots_27 5 s ws hint
  | 2 => checkCutEntry dom_15 roots_15 5 s ws hint
  | 3 => checkCutEntry dom_23 roots_23 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_31 == dom_31) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 10 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 0 = true)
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
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 8 := by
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

theorem low_31 : Lower dom_31 roots_31 goal_31 8 := S_31.noCircuit

namespace S_47
def pairsG : List (Nat × Nat) := [(3, 7), (3, 11), (5, 7), (5, 13), (6, 7), (6, 14), (6, 38), (9, 11), (9, 13), (9, 41), (10, 11), (10, 14), (12, 13), (12, 14), (33, 41), (34, 38), (35, 39), (35, 43), (36, 38), (37, 39), (37, 45), (40, 41), (42, 43), (42, 46), (44, 45), (44, 46)]
def r1sG : List Nat := [3, 3, 5, 5, 6, 6, 6, 9, 9, 9, 10, 10, 12, 12, 33, 34, 35, 35, 36, 37, 37, 40, 42, 42, 44, 44]
def r2sG : List Nat := [7, 11, 7, 13, 7, 14, 38, 11, 13, 41, 11, 14, 13, 14, 41, 38, 39, 43, 38, 39, 45, 41, 43, 46, 45, 46]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [10076732394763, 10055108331277, 6610662008327, 10046551951115, 6778046318350, 10085290544653, 6756722674951, 40832405932807, 46329913804555, 10076734164491, 10046031662603]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 5 => 8
  | 6 => 9
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x78fd1a202f9f757d1e84921819fcdcbd16b4c83a0f49110e058fe465035bd33d
  | 6, 0 => 0xe2354b11d975ad8467219c703c08d0233b576e790bf0396e058fe465058847cc05616d1d
  | 7, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f00000f0f0000000000000000000000000000000000000000000000000000ffff0000000000000000000000000000000000000000000000000000000000005555000055550000000000000000000000000000000000000000000000000000ffff000088880000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000cccc0000cccc0000000000000000000000000000000000000000000000000000aaaa0000aaaa
  | 0, 1 => 0xffaa0000ffaa0000000000000000000000000000000000000000000000000000aa000000aa000000000000000000000000000000000000000000000000000000fafa0000fafa0000000000000000000000000000000000000000000000000000a0a00000a0a0000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000000000ffff0000000000000000000000000000000000000000000000000000f0c00000f0c00000000000000000000000000000000000000000000000000000333300003333
  | 0, 2 => 0xffcc0000ffcc0000000000000000000000000000000000000000000000000000f0000000f0000000000000000000000000000000000000000000000000000000ffff0000f0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x33c4172986d0b14c20216a31010a530d2102986041d4c3104aa4188205
  | 6, 0, 0 => 0xc31040e600c410294cf1882063486208180618820530c4101d80618825530c51081a06188206
  | 7, 0, 0 => 0x6188205
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 29
  | 6 => 34
  | 7 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe3cf830000000000000000000000000000000000000000000000000000000003ffc0000000000000000000000000000000000000000000000000000000000003e4bc700000000000000000000000000000000000000000000000000000000003ffc0030000000000000000000000000000000000000000000000000000000003e03f8000000000000000000000000000000000000000000000000000000000031c307c0000000000000000000000000000000000000000000000000000000000c38c7300000000000000000000000000000000000000000000000000000000001b438f
  | 0, 1 => 0x3fb7f8f000000000000000000000000000000000000000000000000000000000000038000000000000000000000000000000000000000000000000000000000031f73ff000000000000000000000000000000000000000000000000000000000018000c00000000000000000000000000000000000000000000000000000000001fc07f0000000000000000000000000000000000000000000000000000000000003fff000000000000000000000000000000000000000000000000000000000300307000000000000000000000000000000000000000000000000000000000033c738c
  | 0, 2 => 0x3e3bff300000000000000000000000000000000000000000000000000000000030030000000000000000000000000000000000000000000000000000000000003fff07c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6246820000000000000000000000000000000000000000000000000000000003ffc240000000000000000000000000000000000000000000000000000000000284a8600000000000000000000000000000000000000000000000000000000003ffc6d70000000000000000000000000000000000000000000000000000000003f27faa00000000000000000000000000000000000000000000000000000000039db97d0000000000000000000000000000000000000000000000000000000002cfacf700000000000000000000000000000000000000000000000000000000017b579f
  | 0, 1 => 0x3fb7fbf000000000000000000000000000000000000000000000000000000000172578a0000000000000000000000000000000000000000000000000000000003ffffff000000000000000000000000000000000000000000000000000000000119111d00000000000000000000000000000000000000000000000000000000000d80550000000000000000000000000000000000000000000000000000000000003dbf00000000000000000000000000000000000000000000000000000000039db97d0000000000000000000000000000000000000000000000000000000001305308
  | 0, 2 => 0x3ffffff00000000000000000000000000000000000000000000000000000000039039280000000000000000000000000000000000000000000000000000000003fffb7d
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 19 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 19 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 19 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 19 then wireAt i else 0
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
  | 5 => 4
  | 6 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xd975ad843b576e79137fdc2e0a53b1a8
  | 6, 0 => 0x7f3856a214f99a1c
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_15 roots_15 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_47 == dom_47) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 8 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 0 = true)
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
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 8 := by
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

theorem low_47 : Lower dom_47 roots_47 goal_47 8 := S_47.noCircuit

theorem low_59 : Lower dom_59 roots_59 goal_59 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c0c0c0c0c0c0c, 9, 11)] (by decide +kernel) (by decide +kernel) low_57

def isoMv_55 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]
theorem low_55 : Lower dom_55 roots_55 goal_55 8 :=
  lower_iso isoMv_55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47

def isoMv_61 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_61 : Lower dom_61 roots_61 goal_61 6 :=
  lower_iso isoMv_61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59

namespace S_63
def pairsG : List (Nat × Nat) := [(3, 7), (3, 11), (3, 19), (5, 7), (5, 13), (5, 21), (6, 7), (6, 14), (6, 22), (6, 38), (9, 11), (9, 13), (9, 25), (9, 41), (10, 11), (10, 14), (12, 13), (12, 14), (17, 19), (17, 21), (17, 25), (17, 49), (18, 19), (18, 22), (20, 21), (20, 22), (24, 25), (26, 27), (26, 30), (28, 29), (28, 30), (33, 41), (33, 49), (34, 38), (35, 39), (35, 43), (35, 51), (36, 38), (37, 39), (37, 45), (37, 53), (40, 41), (42, 43), (42, 46), (44, 45), (44, 46), (48, 49), (50, 51), (50, 54), (52, 53), (52, 54), (56, 57), (58, 59), (58, 62), (60, 61), (60, 62)]
def r1sG : List Nat := [3, 3, 3, 5, 5, 5, 6, 6, 6, 6, 9, 9, 9, 9, 10, 10, 12, 12, 17, 17, 17, 17, 18, 18, 20, 20, 24, 26, 26, 28, 28, 33, 33, 34, 35, 35, 35, 36, 37, 37, 37, 40, 42, 42, 44, 44, 48, 50, 50, 52, 52, 56, 58, 58, 60, 60]
def r2sG : List Nat := [7, 11, 19, 7, 13, 21, 7, 14, 22, 38, 11, 13, 25, 41, 11, 14, 13, 14, 19, 21, 25, 49, 19, 22, 21, 22, 25, 27, 30, 29, 30, 41, 49, 38, 39, 43, 51, 38, 39, 45, 53, 41, 43, 46, 45, 46, 49, 51, 54, 53, 54, 57, 59, 62, 61, 62]
def mpG : Nat := 0xffffffffffffff
def pool6G : List Nat := [18730940828441, 18950372003349, 6756991110407, 6747547307302, 6855391057174, 18940908930865, 6846767565582, 10008283129355, 18850764098837, 18730454486553, 5510594890503, 10054805296397, 18941814050323, 6748368147207, 18842174163731, 10154277408269, 10046550116107, 10144815908649, 66219957619470, 18730942802201, 6846464726286, 40832540676871, 6846330506518, 66220092363534, 18941813788179]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 29
  | 6 => 357
  | 7 => 773
  | 8 => 248
  | 9 => 17
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xe1656550b809f354a4b9b14d9cf8e6b698a1db1e93c40a2a91262c6283ab48487b5365da703378256bcedebf6ade0f2b60fcfdaa59df37c5534e83745188236240ba5b353d4f6ad73c80e11638b6d6a136915c6e32d0932930c455fb23c528b21ede97f31c7a4cc315363d5a0ee204da0330ce76
  | 6, 0 => 0x15ac2a1515a298ce15268f3614f1126714d959591493f6ed14862f0b13cc6aba13ad68fa1344276f1314a0c912e888991278fa6211f3b8e91161e45f10a530650f8aac2a0f66ac310f3aec1d0f3815940f343e280efd143c0e6880cd0e117a380dbccb910d891f440d797dc50d20fe830cf0b81f0ca3b5de0c75a06b0c4514960c2133e40bb7f2590ba656c00b3216060aea1fe70a532bb40a29e4d60a2717aa09cf5899094b9d5707c903990759c822073c0d4907198c0706a037c505fcea2e05e376d104ebb28c0451af0403f7fdbe03e8417903b34bc003335433032e490f031445660240226302307ac1017bfb4c014ae29b013248aa00c78cfd001b1c23
  | 6, 1 => 0x2d555d492cf6ecc32c9ef41c2c3c61902ab140392aa5d5152a39884f298c2afd2979221b295f47c128f54f4928c277d0275b9205271970ac263f8ca325fe2e6a25ad2857255ee66324f7fe9d2406fccf23af0428238ec98923620fd72323dc05228932ab2272e82421b5e52121a84b1b217163b7212acd6b20ffd9201fe878561fd528dc1fb469791f17b8491eec24cd1ebd7f301eb2532d1e1608841e08e4c21de8e6291d0440411ce15ce41c6ef66f1c0316c31bbf33121b6e9d7c1abc21a51aadd0301a31cd941a077bf219f7414419a4c6871933962019151d48184febc5177170ee170db36c16b7bd0716b5fea716ab8c8d165701d01642f6d315c319b8
  | 6, 2 => 0x42ad9c65427ba605422ec186421efd3341fabde640ff086f408e166f4064dfc43fbf8a8c3e51fe3b3e3f8dae3e26d9273df2511e3dd9bdca3d6089e83ccf8b983bbc95cb3b3d39543aaaf6cd39f56f6d39b2066d39562719394fcac638d4220938c2cc7738a6759d388a91db385f4f11383ef5c937acd33a37aa7844377e5c1037427c7a36d19d763618aeca3605cedd3552552734f66049348314b533d88edc33c80bc03374c581333c467d3333a8683309a5be32fc7e7c329818b031c5695e31ae81d931ad60fd319625d53181ce93307e458730209e242ff75b7e2fd2dc832fd1cef52f7ad77c2f4793a92ec077e72ea3382d2e5295f42dd6ffb62dd1ad8b
  | 6, 3 => 0x667b89e266364cb465ce62d1656b22076341b5bf62ca29936286edd26234573c61a21006619b4dce61464e055f932b0a5f3c4d2a5eec64035e2a011d5e0ee3b75e0050ce5cb15bad5c89fc1b5bec13055bca9ea75a6650985a3b125359df37c5592c192357c70ba957b0af525768ff625738c89656860d7e562b8b6155c4d39e55920f655550317454e8f9e85483357b546f0da5541084a353c4a74b536dca60519fe40d50e448194fde0d8b4d8ba4594d35b9f34d0be7164ce86b4f4cc706e34bef001a4b6882954a9812e849f8dcd249eef863497e06634947355048893a7a47a969a646ce4337460cb9b245d9b2a445b84e384531711044b5f23c44b2fa0c
  | 6, 4 => 0xa8205880a683fe8fa666cda1a5c1ad00a447572ca387c9bca239d0d9a1c44ad6a12a6331a00c002a9f8e79029ed67ed99d5f2b019c1a15d69b9c201e9b5bad729b4865e5986a0d9096053d6d9522500394c75a879391693f92619012911b84658ed17bd68e1fb3d08be05f688b9ab91c8b8de4ab8b3553958af17d8f898984eb8971a01e87e66eab851dd9898485fe9883b15b9282590e0981edbac781b37de8808545537e92c19b7d8f74e47b40b9687b3832d67afb908a79b3a73077ea51907758a99a772dd007754e121e742a114371779eb5713103a370c08671705c82ef6b9dc4316a53a82a69b7b878697db5106929058e69180e58687917c466f9338a
  | 6, 5 => 0xfc02cecff8ae5942f86a8a06f6b5bc52f524d58ef38203e3f1e4be70f17077a9f1120c0af0d7245ce7bf02bce73aa9d4e66f6ee8e39955eed5cd3068d3cf3014d1abfa94d16f0c26cc3dbb03caacd43fc8373744c76d08f5c66735e2c6497383c5c15a20c2a4d524c13137edbe49d5ecb83183a0b6d575dbb5d8941cb5ca921fb57273e1b216ddddb18b9460aa7ed77da98fdba4
  | 7, 0 => 0xaa4f3ca0a3643350a07784409a8b188097f425509313f1d08c04d1d0895d519086df8bb0835910108198c990801277907ce1bcb07a1618d0798ef0d0749dc20070b6e2706fbab2606e4120e06e0c14b06d1977a062c153d0620bd3c05ee8e6e05c6c8a205b8ad5a05b78e4a05b2eac505a82a2b05a7c76305a5dd66059c72340554505405406a460533fba60532d237050cdc2204ee3f8804dbe27c04a878240479dfb4043f6445043d33b90438fa7d03f5a31803e8417903afd081034547c70331cac602db817802d9ded002d338cd02c4fbd302210919021f22460212a70a01ace790015f40100111e89a00d64fc3009978f50084b00c0048bc1c003ab813
  | 7, 1 => 0x141f8fdd13ff4d9413fda56313e889c513ac2e7a13ab2e5f139e8f96138bc72e133bd6551332ca01132f6d1512e4a74a12d6319e1227f09d11e861ff11c9fc591187d0a21182c6e911664cfb1158bc8d112ec5f51117f3001100bba2110084d010f57630109959ad108dfb001082e40b10391595101cf3100fcf05c80fb89c5c0f8e768b0f5e8c8c0f549abe0f4d50c40f4449ac0eeac9300ee047db0ed4fd100eccb7400eb73d540ea563de0e9b4d760e7871670e5684bd0e499dbe0e1717010df384db0de050250d9915d50d37803a0d2f75e70d17b2ad0d152e4a0cfdf2310cb2e1170c3025590c1b94cd0bd00f4f0bb355150b64c0700b236e970ad79ab6
  | 7, 2 => 0x1d64beba1d3625b71d10e4581d0839f91c8ea6f71c6ef0421c6686f61c3444581c166f5f1bb028501ba9074c1b8f4bc21b8989a61b6db4001b5aa7ce1af080381aba23451a939d131a70570a1a5f09bd1a3c6d0519dee4d419b15e681998818419880fa9196c97d41954cdfe19524f05194d07b4194a9f6819324a8918fa400b18b26e2218a064fc18917f941877b4071841966d182077a4181b6ec817ec8ed517e17fa417dadb2a17d58bc317bc20f01783a81817340f3916fac19316f8c3a616ed244d16e4f069168d303e167b58e815c55c541586e4e015653d68152b3c71151f94c71515e26114d1b9a314a50009149a4ea1146dd678144ddb3d1425a526
  | 7, 3 => 0x2726dd4726c65b7f26b7a5be26804281262615ab25c7bf3b25c537292578e986256a2da72565128125613c15255eaa50255cb14a25044d2724f1d90e246a0b8a23efb98523b0b50723ac607e23aa133923a8da94237396c42304dae022c0922a22a39c5a21f40ce021bc88db219e81df213b8299212acd6b20f9197320e11eae20dc7ec920d9601d20d1d0a420b14afe20a99be1208c33c420814bc420448ff31ff874121fde5fbe1fd910571f2f304f1f0fd3db1ecad99b1ec8714f1ec054711ebc9cbe1eb4212a1eb1f0a11e9a33da1e6e87f31e4df89f1e0807f01df5c4f81df3a9141de93ccb1de8e6291dd645d51db9edd31d9ebe2f1d8fd6fd1d772276
  | 7, 4 => 0x33b3dc6c338b1457333fecef33036e71329818b0327951d13278a3aa32681bf43260b7ac320f02f832008a29311656bb3107d3ae30e763cc30b6d8d530b123c53098c381308ead5a303247ff302f8f992f52df4e2f03ee1d2eee210f2e65c3952e1f778a2e19d2062e0d38922ded15fc2de7e42e2dbf2a542d6ecb4f2d460c5f2d0b08af2cdf28f32cafca952ca409f32c002f4b2b77caf02b343acd2b32ee6b2b170a3d2b08aee72ac5b9242ab1ef782a9e670e2a71985b2a6bb0532a62b2842a20277c29e3585e29c95011298caa25297cc0d4293e105d28f2496d28f04e51289b69732889e91d283bdc1f27f773d827d9266427d6774d27c003a92773e486
  | 7, 5 => 0x415ba6e84103ace240eb971d40e06b1a40811af03fbcee743f4ff09c3ec683df3e435d163e26d9273e066e433dc089333d051bed3cfa499c3cd54ec73ca49d893c7bdb083c5fea2a3c54033b3c0964e83bd1ee373bc75aa43b9f59253b0bddbf3ae45aa93ada7dae3a9e17353a7c283e3a7a6f103a728eb63a6372fa39f7320a39a6d15b395c8367394fcac63944bdf9393fefff3929bb1a38f9c63438e99df9389e3ae43861526238168c5938019ffe37f131a5374100aa3722316636e4a74e36c90eb036817d763664453f35e7bfcb354c0f9d353cf1b334c7ce2534bde41134ae4d7b34824e4b3403b3df33f8b6f933e9102333d8322e33be834033b8069c
  | 7, 6 => 0x50ebe3bd50af841c4fe6377d4f968dac4f87c10a4f85907a4f1c75a54d7c1ea04c9039a14bf1bf454bef9b8c4b6d7f204aee95694ae0c4aa4ad286cc4a34c4ee49c16cfa49b6faac499f41ff495faea7494d9cf4494735504904ab3748f220d548ae4b264887d501486b9cc5484290cf4819470e47ef23c547a969a646da15bd46a5aa93464f4da14623f11045e428f445b2ffb8459ded53453591d2451526ee4512459e44e3171544d5ebfc447f138f445383ff444e189143ff470e43e3fd0e432c864e42f9159c42e4851042b870d042a5c7fd42856e2f4266f78e424d62df424c735b421efd334208476141f44f3541f305b641e6977c41b7690441814761
  | 7, 7 => 0x5f66e6445f1837695f16df6a5e88f3ec5e71f8f65e38bf355e2767d55dfc82eb5d186c365c8704475c7c04cf5c0aab315be7e2d45b791fcb5b10def85affc35a5aca5d735ab8a9c85a79a54a5a5957c45a55be6c59f9116059e37c01599470e7594b89205943b16558fd7ae258f9f4ac58f2dead58c7185158b5a95e58acce975874c9ef5830b881580aba2258039e4a57f655b7578a7e975710d06856d3c25556cabbf056590b9555f7ea8955dcb79c5539a68b5531653155073dee5500dccb54b21510549d984f548e179a547d8254542a9fec53aba0db535b431e52fe543752f219fd52afc2575271f78f51ccfdab5164663950fece0850fc017750f4e59f
  | 7, 8 => 0x71c5b78b71c45d7b7162bd4570a7275b7098f8c1706fc19e703978876ff14a9a6fd9346f6fd553446fd024f66f9d17036ef35a186edf7c9c6e6656486d5d4dc16d113c856ce2ddcd6cb4bf456ca5bfe46c6b07056c6767be6bee0e686be1a7606ba70ca76b7a5d706b408f3a6af2f3f26aefe1a56a94442f6a8773836a7bb2e16a6356dd69be6e3d69716f0569527654689eda7667fcab56676ae4a96722ad0067068df5670425a966fae659667cc29c667b89e265819eda65559138652bc5bd649fdc34644d152064499c7664127297632c349262bc2e5c61d9161e61c7627361bfce0460fba71a608f820d605c2bfe602bde88600403e25ff7d54a5f83829a
  | 7, 9 => 0x8a5e23ca8a1656d289c7447a892cdc5e8856635b8833f5518778745f875926028737a30987377158865a60268626c9b88562cae28488c06e846d0fdb8431031883f73f8a83b377ea8379d2b5836543f08346864d83079e27828f2ba3827719248232e66481c08e9b81975c238167be348130b740811163688103242c80f382ad7fd996ed7eb814087eac1aee7d6f894a7d6e9ad67d4a419d7d22d1117d15484b7cf9986b7c3f68397b5f89e47afac6a87ac3e1087aa4be5f7a5120837a1a3cad79b4a8397976ef16795b686a784a37a4772d50a876abcfae76a8ae2676a6eed2765f42f5763e9c907588598474f44fdf739605b472285f1a71faf0d171e21fda
  | 7, 10 => 0xad2c0b55ad09eef0aab8de38aa844201aa4f8b80aa4ba25ea929b3f7a754e387a721479da6768364a672bf8ba296fa28a1e53f60a08d8ed2a06bbb559f8c87a39f6861d19e3bb3879e33d4ec9dfc23f69dcf7e389d3f16bb9c9c72169c8ac0209c6f54319bea9eb89b751e6d9b27740c9ab180269a31aaa6993636ee98a20661977cddc196ed6b4b96dc14bf964ecda7964c72dd95cc8b04957a19a9954d6df69522500394d4a8c7940baf2d9400e2b0939c8143934f2dc492baeec89277121392378418922a94d28f8b65ae8f7d1bab8f533e868d9225708d81b37d8cbb13f68c5fd6378c3afb688c0b847c8ba351498b6a2f168b33bd8c8b19b7c88a7a9db8
  | 7, 11 => 0xf3de0afdf101fc6ef100029eefa2a6e3edf34286ec99ef6dec6e369fe8e13f4fe6d3c175e5752c6ce56e18dedf5e7ba2dc8e32f7dad3c4a1dabae9dada6c3fcbd923af16d7b7ad4dd734ab98d719f753d6827ea1d3c51035d1cce4d6d0649f16cef74cf6ced1b316cdef810bcd197cd1cc68b3bfcc5e9a47cc3dbb03cc1d501fcb69ce5ecb5b9707c7e4a317c6da70acc69e7be3c4f17c22c37b4137c3248b03c1438dfbc11a504dc060a091bf48c4b4bf1361a9bade97aebac6ac71babaebcfba2fc850b91f90c3b89f0619b8329afdb6a0caf9b554a760b21631a8b2069b61b16daea2b0ff93c3af957413af7c994caf2def3daedbeef0ae45eeb5ad74bff1
  | 7, 12 => 0xfd676c26fc02cecffaf397f8f6b5bc52f4b303e2
  | 8, 0 => 0x19e4b47719c2d80519b15e6819728323196939d2196926bf194d07b418bc18ae18b98c20180f157b17c2485d179ba5681773f915172371541703b38d16ed244d169f5cd9159b56a6155b0707141f8fdd140ddc3213ec0a3313b478a2134220d9128177ed126ac74e11c9fc5911b6e00f1106cdc710eee49c10af5719108a8de8108a262d106602d20f1c517e0ecd7e060eccb7400e9187990de1f81f0d4c5b2b0d31a8270cf6d6570cda57470bedd9ed0af1fed60a9f6c030a5133e10a4a180909c8d28f0907828d0801277907e6419707a389060769545206e4120e06c8af810626d8910544cdf604be9b5d02f5fddb01dd076b01c0cf2f00f26ece002f4827
  | 8, 1 => 0x414c634940b9cff83fd89f2f3f643da43eb72f933e51fe3b3e22f7d83d88f5423d084ce73ce83b323cc117773ca49d893c5cd0913bcc4b8e3b6b92a33a9cdd1a3a2919be3a1aa6c2382614fb380b1a5e36fa74a836aa157734bd92e333dbc03533c0c90033ac49493357dd27335495453263f9b831c32ec3315f0dca3092a0e230797d6f30452eee2ceb381e2c9d909e2c8995d12ad2a9b42a9cb8fe2a339e29292e66d928f2496d28a5bcb427a4a97826dddbc7268e2ccc2595651924f1d90e22b3913a225227cd2222d264220a9a9b21f40ce020bd10b42085ba6f1f28e87e1d0c61251cc1ea541c8d2d2f1c1a73291ae554351a52295d1a28899f19edd2a9
  | 8, 2 => 0x84fccbd184d2c17583b31a7d83490ab0824f20f68077f7197f82a65d7f1e4fa97db0481d7c3a52057ac3e10878e4f5a2779b444e76abcfae75910ad3759045d8752fd48171e3fb2170227bd66ea16f056d5d4dc16afb3f026aeac5db6a866f276952e2d9679e3ab8679b211f6722ad006716b47367103ec5664a2e4d644d152063e020e4630363cc6013f4555db7a25f5b8a9b54592b668a58845ced53fc1e2653fb90b35325690852b2351451646639509cfade50429db54f85907a4f1c75a54eb1e7524c1021324a258bc548a30f48477294e64716cec646e757da45d1eda144efaef644aae862448b58424488eff6440fed9243a4cbbe42de0743417604ab
  | 8, 3 => 0xf92dd199f63e7977f4c886ecec58a0dbe5f93c5de5685c65e042b81dd5f72ec6d4034cd6cdef810bcddc3d11ca1e5d15c972257ac52d073fc2d474bfc18ac36bc1645d2cc060a091c016ba9bbe620e8cbd880469ba2b822db7f96484b7794bf6b749d50ab3c7f7b0b275c1e6af359018adcd7c31a906a98fa8aceb64a888922ba837e8f9a3bd12ada0c6aa129deb9d439a31aaa697e410729542aab192a935379244de8392427637907613238f8b65ae8f66a91b8f0252678d452c7b8c0b847c8b9a7c8c8ac1d32888c8f86088a3b6dc87a84624877f470c872633628513d73f
  | 9, 0 => 0xf92dd199ee12c54db749d50ab40748eeb03b1c5fa42346308f8b65ae69904ec95d017f5144efaef6448b58423ef2c9303e51fe3b3d084ce7358f846f242a74e0196926bf
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaaaaaaaaa0000000000000000000000000000000000000000000000003c3c3c3c3c3c3c3c0000000000000000000000000000000000000000000000000000ffff0000ffff000000000000000000000000000000000000000000000000ffff0000ffff0000000000000000000000000000000000000000000000000000fafafafa00000000000000000000000000000000000000000000000000000000fa00fa00fa00fa00000000000000000000000000000000000000000000000000c8c8c8c8c8c8c8c8000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0
  | 0, 1 => 0xa5a5a5a5a5a5a5a5000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000eeeeeeee00000000000000000000000000000000000000000000000000000000eeee0000eeee0000000000000000000000000000000000000000000000000000ee00ee00ee00ee000000000000000000000000000000000000000000000000008888888888888888000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000ff00ff00ff00ff00
  | 0, 2 => 0xc0c0c0c0c0c0c0c00000000000000000000000000000000000000000000000005555555555555555000000000000000000000000000000000000000000000000c0c0c0c0c3c3c3c3000000000000000000000000000000000000000000000000666666666666666600000000000000000000000000000000000000000000000099999999999999990000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f000000000000000000000000000000000000000000000000ffffffffa5a5a5a5000000000000000000000000000000000000000000000000cccccccccccccccc
  | 0, 3 => 0xc3c3c3c3c3c3c3c3000000000000000000000000000000000000000000000000ffffffff8888888800000000000000000000000000000000000000000000000000ff00ff00ff00ff000000000000000000000000000000000000000000000000f1f1f1f1f1f1f1f1000000000000000000000000000000000000000000000000000000005757575700000000000000000000000000000000000000000000000000000000ffffffff000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e0000000000000000000000000000000000000000000000000ffffffffa8a8a8a8
  | 0, 4 => 0xf0e0f0e0f0e0f0e000000000000000000000000000000000000000000000000ffffffffaaaaaaaa000000000000000000000000000000000000000000000000aaaaaaaaa8a8a8a8000000000000000000000000000000000000000000000000ffffff00ffffff00000000000000000000000000000000000000000000000000c2c2c2c2c2c2c2c2000000000000000000000000000000000000000000000000ff05ff05ff05ff05000000000000000000000000000000000000000000000000fafa0000fafa0000000000000000000000000000000000000000000000000000ffffffff11111111
  | 0, 5 => 0xffffffff05050505000000000000000000000000000000000000000000000000eeeeeeeeeeeeeeee000000000000000000000000000000000000000000000000ffffffffcccccccc000000000000000000000000000000000000000000000000cccccccccc00cc000000000000000000000000000000000000000000000000000505050505050505000000000000000000000000000000000000000000000000ff11ff11ff11ff1100000000000000000000000000000000000000000000000000ff00fa00ff00fa000000000000000000000000000000000000000000000000fe00fe00fe00fe00
  | 0, 6 => 0xff00ff00fa00fa000000000000000000000000000000000000000000000000000000000077777777000000000000000000000000000000000000000000000000fafafafafafafafa000000000000000000000000000000000000000000000000cdcdcdcdcdcdcdcd000000000000000000000000000000000000000000000000f0f0f0f0e0e0e0e000000000000000000000000000000000000000000000000000000000eaeaeaea000000000000000000000000000000000000000000000000fefe0000fefe00000000000000000000000000000000000000000000000000003333333333333333
  | 0, 7 => 0xfcfcfcfcfcfcfcfc000000000000000000000000000000000000000000000000ffff1111ffff1111000000000000000000000000000000000000000000000000fffffffffcfcfcfc000000000000000000000000000000000000000000000000ea00ea00ea00ea000000000000000000000000000000000000000000000000001f1f1f1f1f1f1f1f000000000000000000000000000000000000000000000000afafafafafafafaf0000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a00000000000000000000000000000000000000000000000000fa00fa00fa00fa
  | 0, 8 => 0xffff0000fafa0000000000000000000000000000000000000000000000000000ff00ff00ee00ee0000000000000000000000000000000000000000000000000011111111111111110000000000000000000000000000000000000000000000003232323232323232000000000000000000000000000000000000000000000000fffffffff0a0f0a0000000000000000000000000000000000000000000000000eaeaeaeaeaeaeaea000000000000000000000000000000000000000000000000ffff0505ffff0505000000000000000000000000000000000000000000000000cccccdcdcccccdcd
  | 0, 9 => 0xf0f0f000f0f0f000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffffffffff00ff00000000000000000000000000000000000000000000000000aaaaaaaaaaaa0000000000000000000000000000000000000000000000000000ff55ff55ff55ff550000000000000000000000000000000000000000000000005555555555005500000000000000000000000000000000000000000000000000ffffffffa0a0a0a0000000000000000000000000000000000000000000000000ffffffff55555500
  | 0, 10 => 0xaaaaaaaa88888888000000000000000000000000000000000000000000000000fffffffff0f0f0f0000000000000000000000000000000000000000000000000f0f0f0f0a0a0a0a0000000000000000000000000000000000000000000000000dddddddddddddddd0000000000000000000000000000000000000000000000004444444444444444000000000000000000000000000000000000000000000000ffee0000ffee0000000000000000000000000000000000000000000000000000f5f5f5f5f5f5f5f5000000000000000000000000000000000000000000000000fff0fff0fff0fff0
  | 0, 11 => 0xffffffff30303030000000000000000000000000000000000000000000000000fffffff0000000000000000000000000000000000000000000000000000000005a5a5a5a5a5a5a5a000000000000000000000000000000000000000000000000fffa0000fffa0000000000000000000000000000000000000000000000000000aaaaaa88aaaaaa88000000000000000000000000000000000000000000000000ffffffff0c0c0c0c00000000000000000000000000000000000000000000000000000000fffffff000000000000000000000000000000000000000000000000000ee00ee00ee00ee
  | 0, 12 => 0xc0c0c0c0c0c0c0c000000000000000000000000000000000000000000000000f0f0f0f0f0f0000000000000000000000000000000000000000000000000000055555577555555770000000000000000000000000000000000000000000000000000eeee0000eeee00000000000000000000000000000000000000000000000000000000fafafafa000000000000000000000000000000000000000000000000ffffffffcc88cc88000000000000000000000000000000000000000000000000aaaaaaaaa0a0a0a00000000000000000000000000000000000000000000000007777777700000000
  | 0, 13 => 0xaaaaaaa8aaaaaaa8000000000000000000000000000000000000000000000000aaaaaa00aaaaaa00000000000000000000000000000000000000000000000000aaaaaaaaaaaaa8a8000000000000000000000000000000000000000000000000ff00fa00ff00fa00000000000000000000000000000000000000000000000000f0e0f0e0f0e0f0e0000000000000000000000000000000000000000000000000000f000f000f000f0000000000000000000000000000000000000000000000005555555055555550000000000000000000000000000000000000000000000000cececececececece
  | 0, 14 => 0xecececececececec00000000000000000000000000000000000000000000000000000000cfcfcfcf0000000000000000000000000000000000000000000000000000000000ff00ff000000000000000000000000000000000000000000000000eaea0000eaea000000000000000000000000000000000000000000000000000000ff00ff00ee00ee000000000000000000000000000000000000000000000000ffff0005ffff0005000000000000000000000000000000000000000000000000f3f3f3f3f3f3f3f30000000000000000000000000000000000000000000000003030303030303030
  | 0, 15 => 0xcccccccc88888888000000000000000000000000000000000000000000000000a8a8a8a8a8a8a8a80000000000000000000000000000000000000000000000005f5f5f5f5f5f5f5f0000000000000000000000000000000000000000000000000000000003030303000000000000000000000000000000000000000000000000babababababababa0000000000000000000000000000000000000000000000002222222222222222000000000000000000000000000000000000000000000000ff88ff88ff88ff88000000000000000000000000000000000000000000000000aaaaa0a0aaaaa0a0
  | 1, 0 => 0xffffffff001100110000000000000000000000000000000000000000000000003737373737373737000000000000000000000000000000000000000000000000f3f3f3f300000000000000000000000000000000000000000000000000000000ffff1515ffff1515000000000000000000000000000000000000000000000000f0f0e0e0f0f0e0e00000000000000000000000000000000000000000000000000303030303030303000000000000000000000000000000000000000000000000555555005555550000000000000000000000000000000000000000000000000000000000fffafffa
  | 1, 1 => 0x50505050505050500000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e00000000000000000000000000000000000000000000000000000000eeeeeeee000000000000000000000000000000000000000000000000fffafffa00000000000000000000000000000000000000000000000000000000f0f0f0c0f0f0f0c0000000000000000000000000000000000000000000000000ffff0000eeee0000000000000000000000000000000000000000000000000000fdfdfdfdfdfdfdfd000000000000000000000000000000000000000000000000ffff8080ffff8080
  | 1, 2 => 0xffffaaaaffffaaaa000000000000000000000000000000000000000000000000aaaa8080aaaa8080000000000000000000000000000000000000000000000000f8f8f8f8f8f8f8f8000000000000000000000000000000000000000000000000ffffff5500000000000000000000000000000000000000000000000000000000ccccccc0ccccccc0000000000000000000000000000000000000000000000000aaaaaaa0aaaaaaa0000000000000000000000000000000000000000000000000bbbbbbbbbbbbbbbb000000000000000000000000000000000000000000000000aaaaaaaaaaaaaa88
  | 1, 3 => 0xffffffcc0000000000000000000000000000000000000000000000000000000000000000fefefefe000000000000000000000000000000000000000000000000cfcfcfcf00000000000000000000000000000000000000000000000000000000ff00ee00ff00ee000000000000000000000000000000000000000000000000000000000055555555000000000000000000000000000000000000000000000000ff00ff00ff05ff0500000000000000000000000000000000000000000000000015151515151515150000000000000000000000000000000000000000000000000202020202020202
  | 1, 4 => 0xea00ea00ea00ea000000000000000000000000000000000000000000000000ff80ff80ff80ff800000000000000000000000000000000000000000000000003f3f3f3f3f3f3f3f000000000000000000000000000000000000000000000000ffff0101ffff0101000000000000000000000000000000000000000000000000ffff5555ffff5500000000000000000000000000000000000000000000000000aaaaaa80aaaaaa80000000000000000000000000000000000000000000000000fffffffff0f0f000000000000000000000000000000000000000000000000000ffffffff80808080
  | 1, 5 => 0xffffffff000000aa000000000000000000000000000000000000000000000000ffffffff01010101000000000000000000000000000000000000000000000000cccccccfcccccccf0000000000000000000000000000000000000000000000000f0f0f0f0e0e0e0e000000000000000000000000000000000000000000000000ffffffffffffcccc0000000000000000000000000000000000000000000000005f5f5f5f0000000000000000000000000000000000000000000000000000000000fe00fe00fe00fe000000000000000000000000000000000000000000000000ffffffff00000033
  | 1, 6 => 0x7f7f00007f7f000000000000000000000000000000000000000000000000eaeaeaea00000000000000000000000000000000000000000000000000000000ffffffff15151515000000000000000000000000000000000000000000000000fefefefe00000000000000000000000000000000000000000000000000000000cccccccccdcdcdcd000000000000000000000000000000000000000000000000ffffffff555555550000000000000000000000000000000000000000000000005555555555550000000000000000000000000000000000000000000000000000aaaaaaafaaaaaaaf
  | 1, 7 => 0xffffffffdddddddd000000000000000000000000000000000000000000000000ffffccccffffc0c00000000000000000000000000000000000000000000000000101010101010101000000000000000000000000000000000000000000000000aaaaaaaa0a0a0a0a000000000000000000000000000000000000000000000000000000ff000000ff0000000000000000000000000000000000000000000000003333333033333330000000000000000000000000000000000000000000000000ffccf0c0ffccf0c0000000000000000000000000000000000000000000000000eeeeeecceeeeeecc
  | 1, 8 => 0xffa0ffa0ffa0ffa0000000000000000000000000000000000000000000000000fffffffff0f0a0a0000000000000000000000000000000000000000000000000ffffccccffffcccc000000000000000000000000000000000000000000000000cccccc00cccccc00000000000000000000000000000000000000000000000000ffff8888ffff8888000000000000000000000000000000000000000000000000f0f0f0f0f5f5f5f50000000000000000000000000000000000000000000000000f0f0c0c0f0f0c0c000000000000000000000000000000000000000000000000f2f2f2f2f2f2f2f2
  | 1, 9 => 0xaaaaaaaaaa00aa00000000000000000000000000000000000000000000000000fffffff0fffffff0000000000000000000000000000000000000000000000000ffffeeeeffffeeee000000000000000000000000000000000000000000000000ffff0c0cffff0c0c000000000000000000000000000000000000000000000000ffffffffffffaaaa0000000000000000000000000000000000000000000000007777777777777777000000000000000000000000000000000000000000000000f0f0a0a0f0f0a0a00000000000000000000000000000000000000000000000000055005500550055
  | 1, 10 => 0xffffff00aaaaaa000000000000000000000000000000000000000000000000003333333333330000000000000000000000000000000000000000000000000000ccc0ccc0ccc0ccc0000000000000000000000000000000000000000000000000fefefefefefefefe000000000000000000000000000000000000000000000000ffffccc0ffffccc0000000000000000000000000000000000000000000000000ffaaffaaffaaffaa000000000000000000000000000000000000000000000000ffccffccffccffcc000000000000000000000000000000000000000000000000ffffffffeeeeeeee
  | 1, 11 => 0xfffcfffcfffcfffc000000000000000000000000000000000000000000000000ffffffaaffffffaa000000000000000000000000000000000000000000000000ffffaaa0ffffaaa00000000000000000000000000000000000000000000000000000000033333333000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000ffffc0c0ffffc0c000000000000000000000000000000000000000000000000000000f0f00000f0f000000000000000000000000000000000000000000000000fffffffffafafafa
  | 1, 12 => 0xfffafffafffafffa000000000000000000000000000000000000000000000000aaa0aaa0aaa0aaa00000000000000000000000000000000000000000000000003330333033303330000000000000000000000000000000000000000000000000fffffffffff0fff0000000000000000000000000000000000000000000000000cfcfcfcfcfcfcfcf000000000000000000000000000000000000000000000000fffff0f0aaaaa0a0000000000000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000fffffffffffff0f0
  | 1, 13 => 0xffddffddffddffdd000000000000000000000000000000000000000000000000fffff0a0fffff0a0000000000000000000000000000000000000000000000000ffffffffffaaffaa000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000ffffffffffeeffee000000000000000000000000000000000000000000000000fffff0f0fffff0f0000000000000000000000000000000000000000000000000ffff5555ffff5555000000000000000000000000000000000000000000000000fffffafa00000000
  | 1, 14 => 0xff000000000000000000000000000000000000000000000000ffff0055ffff00550000000000000000000000000000000000000000000000003333333322222222000000000000000000000000000000000000000000000000ff0aff0aff0aff0a000000000000000000000000000000000000000000000000ff30ff30ff30ff30000000000000000000000000000000000000000000000000ffff0f0fffff0f0f0000000000000000000000000000000000000000000000002a2a2a2a2a2a2a2a000000000000000000000000000000000000000000000000ffffffffffa0ffa0
  | 1, 15 => 0xaaaa0a0aaaaa0a0a000000000000000000000000000000000000000000000000fffffafafffffafa000000000000000000000000000000000000000000000000ffffffffc0c0c0c0000000000000000000000000000000000000000000000000ffffffffffccffcc000000000000000000000000000000000000000000000000aaaaa8a8aaaaa8a800000000000000000000000000000000000000000000000033333333303030300000000000000000000000000000000000000000000000000000000022222222000000000000000000000000000000000000000000000000fffffffffffcfffc
  | 2, 0 => 0xaaaa8888aaaa8888000000000000000000000000000000000000000000000000ff33ff33ff33ff3300000000000000000000000000000000000000000000000000330033003300330000000000000000000000000000000000000000000000005544554455445544000000000000000000000000000000000000000000000000aabbaabbaabbaabb000000000000000000000000000000000000000000000000ffeeffeeffeeffee000000000000000000000000000000000000000000000000fafafaaafafafaaa000000000000000000000000000000000000000000000000ffffffffffffffaa
  | 2, 1 => 0x777700007777000000000000000000000000000000000000000000000000f0f0f0f0c0c0c0c0000000000000000000000000000000000000000000000000ffff4444ffff4444000000000000000000000000000000000000000000000000ccccc8c8ccccc8c8000000000000000000000000000000000000000000000000ccc8ccc8ccc8ccc8000000000000000000000000000000000000000000000000ffffffffffff8888000000000000000000000000000000000000000000000000ffffffff0f0f0f0f000000000000000000000000000000000000000000000000fffffcfcfffffcfc
  | 2, 2 => 0x5555555544444444000000000000000000000000000000000000000000000000fffffffffffffff00000000000000000000000000000000000000000000000008080808080808080000000000000000000000000000000000000000000000000a2a2a2a2a2a2a2a2000000000000000000000000000000000000000000000000c4c4c4c4c4c4c4c4000000000000000000000000000000000000000000000000ccccccccc8c8c8c8000000000000000000000000000000000000000000000000ffc0ffc0ffc0ffc0000000000000000000000000000000000000000000000000ffaacc88ffaacc88
  | 2, 3 => 0xaaaaaaaaaaaaa0a0000000000000000000000000000000000000000000000000aeaeaeaeaeaeaeae000000000000000000000000000000000000000000000000ff00ff33ff00ff330000000000000000000000000000000000000000000000000000000005050505000000000000000000000000000000000000000000000000ffffffffff55ff55000000000000000000000000000000000000000000000000ffecffecffecffec0000000000000000000000000000000000000000000000003322332233223322000000000000000000000000000000000000000000000000ffffccccffff8888
  | 2, 4 => 0xffffffffecececec000000000000000000000000000000000000000000000000aa88aa88aa88aa8800000000000000000000000000000000000000000000000055555f5f55555f5f000000000000000000000000000000000000000000000000ffffffff44444444000000000000000000000000000000000000000000000000ffff3333ffff3333000000000000000000000000000000000000000000000000ffffeaeaffffeaea0000000000000000000000000000000000000000000000000f0f0f000f0f0f00000000000000000000000000000000000000000000000000ffffffffeaeaeaea
  | 2, 5 => 0xfffff0f0fffff0000000000000000000000000000000000000000000000000005555505055555050000000000000000000000000000000000000000000000000cccc8888cccc888800000000000000000000000000000000000000000000000000030003000300030000000000000000000000000000000000000000000000000000000000003333000000000000000000000000000000000000000000000000ffffffff333333330000000000000000000000000000000000000000000000000f0f0a0a0f0f0a0a000000000000000000000000000000000000000000000000ffffeeee00000000
  | 2, 6 => 0xf0f3f0f3f0f3f0f3000000000000000000000000000000000000000000000000aaaaaaaaaaaaaa00000000000000000000000000000000000000000000000000ffffe0e0ffffe0e0000000000000000000000000000000000000000000000000dcdcdcdcdcdcdcdc000000000000000000000000000000000000000000000000ffffa0a0ffffa0a0000000000000000000000000000000000000000000000000fffffefefffffefe000000000000000000000000000000000000000000000000ccccc0c0ccccc0c00000000000000000000000000000000000000000000000000000000000005555
  | 2, 7 => 0xf0f05050f0f05050000000000000000000000000000000000000000000000000ffffc8c8ffffc8c8000000000000000000000000000000000000000000000000f0f0f0f050505050000000000000000000000000000000000000000000000000000000aa000000aa00000000000000000000000000000000000000000000000000000033000000330000000000000000000000000000000000000000000000000f0f0f0f0a0a0a0a000000000000000000000000000000000000000000000000ffffffff0a0a0a0a000000000000000000000000000000000000000000000000fafafafaeaeaeaea
  | 2, 8 => 0x22220000222200000000000000000000000000000000000000000000000000003f3f00003f3f000000000000000000000000000000000000000000000000eeeeeeeeeecceecc000000000000000000000000000000000000000000000000ffffff55ffffff55000000000000000000000000000000000000000000000000f0f0f0fff0f0f0ff000000000000000000000000000000000000000000000000aa80aa80aa80aa800000000000000000000000000000000000000000000000004040404040404040000000000000000000000000000000000000000000000000eeeeeeeeeeaaeeaa
  | 2, 9 => 0xaaaaaaffaaaaaaff000000000000000000000000000000000000000000000000fafaf8f8fafaf8f80000000000000000000000000000000000000000000000005454545454545454000000000000000000000000000000000000000000000000fffffffff8f8f8f80000000000000000000000000000000000000000000000003333330033333300000000000000000000000000000000000000000000000000eeeee0e0eeeee0e0000000000000000000000000000000000000000000000000ffffffffffc0ffc0000000000000000000000000000000000000000000000000ffffffffaaaa8888
  | 2, 10 => 0xffffffccffffffcc000000000000000000000000000000000000000000000000ccccddddccccdddd000000000000000000000000000000000000000000000000faeafaeafaeafaea00000000000000000000000000000000000000000000000000001111000011110000000000000000000000000000000000000000000000000000005500000055000000000000000000000000000000000000000000000000fafafa00fafafa00000000000000000000000000000000000000000000000000ffffaaaaffff8888000000000000000000000000000000000000000000000000ffffffa0ffffffa0
  | 2, 11 => 0x555500005555000000000000000000000000000000000000000000000000ffa8ffa8ffa8ffa8000000000000000000000000000000000000000000000000eeeeeeeeecececec000000000000000000000000000000000000000000000000fffff5f5fffff5f5000000000000000000000000000000000000000000000000ffffffc0ffffffc0000000000000000000000000000000000000000000000000ffffffff00550055000000000000000000000000000000000000000000000000ffffffffaaaaaa000000000000000000000000000000000000000000000000000000fafa0000fafa
  | 2, 12 => 0xffffffff00330033000000000000000000000000000000000000000000000000ffffffff000000ff000000000000000000000000000000000000000000000000fffffffafffffffa000000000000000000000000000000000000000000000000fffffffff5f5f5f5000000000000000000000000000000000000000000000000ffffffff22222222000000000000000000000000000000000000000000000000d5d5d5d5d5d5d5d5000000000000000000000000000000000000000000000000fffffffcfffffffc000000000000000000000000000000000000000000000000ffaaffaaffaaff00
  | 2, 13 => 0xcc88cc88cc88cc88000000000000000000000000000000000000000000000000f0c0f0c0f0c0f0c0000000000000000000000000000000000000000000000000ccccccccc0c0c0c0000000000000000000000000000000000000000000000000ff00ff00ff55ff55000000000000000000000000000000000000000000000000fffffffffefefefe000000000000000000000000000000000000000000000000555555ff555555ff000000000000000000000000000000000000000000000000000000000000aaaa0000000000000000000000000000000000000000000000008a8a8a8a8a8a8a8a
  | 2, 14 => 0x333300003333
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x2408080803d400090407c0e0550007808080704d4000902038261d50002408080e04d400040405c0e1b500010100e098694000902020321350006008080b85940009020202a07500024100e0a0154000902020261250004408080803d4000e06830160a500024100703015400040180802005
  | 5, 0, 1 => 0x9020203e1650009808080b895400180405c0e0550002408080b01943024020202e07600024080e05851400040407c0e1a50002408081181d4000902088200f50002442020080140020020201c13500024080e0584d40004040381a135
  | 6, 0, 0 => 0x24082a0e0400ec0004810100e1704d80009020d4040100300012040400400166000240808070d00ec0004810661003875800040403820071930001208188380e306000bc08080805824c00040385c0d050158002d020201c2c0b3000120404004002b600010540e0801c34c00048101c10038a580009020a01c100b30001204040400e276
  | 6, 0, 1 => 0x241c2e058280ac00048f8100e170298001e020201c170b30007a090205c0e1d600024080e1e0402cc00178201c1003815800090403020071db0004202070400e1a60002410101d0e40ac00048102007090e180009020dc200709300012080c8402c0560002408080803c56c00020202007090d980009020d402000eb000120417028241d6
  | 6, 0, 2 => 0x248c0e060400ec000202c20070906980009020a81c0a22b0001208060640e0a600024040e080580ac000701c601d02869800090202032161830001204040382c4460010c100e0801c0ac0002034200709075800090210820000eb0001241040402c126000240808071000ec000002408080f81d40021070400e1d0d30001208188fc2e076
  | 6, 0, 3 => 0x10102e0c82834c00048201807180498000902020381618300012042813c2016600080100e060400ec0027134480e038c18004d120382007263000120e0602c200a6000381a0b0801c0ac001f0201c0d0801d800090212c1c102530009208070402c056001200808070400ec000491c100e080598002f020201c071830001204040d468006
  | 6, 0, 4 => 0x17c100e0801c0ac002f010100e08059800000481010102ea8009204040382c30600010103f0b85834c0004970100e038c180009020201c5b183000b4080801c2405600010100e0801cb2c000481020070916180026020202057093000ac04041542016600024100e2a14c0ac0004948100e038c180009020081c1618300012040414402076
  | 6, 0, 5 => 0x101c2e0507434c00048a01c0c0801d800560219820070eb0001204040382065600010060e0081c3ac0004820020709015800201f0201c1003b0001208070402c64600010100e0801cc6c0031010100e0805980009110841c1003b0000803010380207600098080e081843ac00020201c600b0c180009208201c07183000080e0682c0e306
  | 6, 0, 6 => 0x1389a0e0801cdcc00020d406020800180009020201c1036b00012040702c0207600024086c070040ec0004810106b08059800180203820070eb000080e0801c701a60001010030800056c00048109e10039a98000404038020731b00012041f85c2c1d600024080807040d2c0010010100e0801d8000902020d00733b00012040405c0e256
  | 6, 0, 7 => 0x24100c0c81c60c00048106a0b0800180009021b06a100030009c24070400e75600024100e3a01c60c00020206a100018d8000902038200739b00012720403820076000240846198400ec000f010100e0b0c180004070400e1d1b300008080183868076000241071039c00ac000202c32100386980004040b81a0a093000120404038206f6
  | 6, 0, 8 => 0x101017039f834c000481010103e8ad80009020202e073e3000120404038f67a600024420e0801c70c00048105c0b0504980009021e41c103730001204140380207600024080207040f0c00040381807180698000902020ee170b300012040c8400e58600010100e038c0ecc001781010100384980009020cc161003b0001204040385c146
  | 6, 0, 9 => 0x1010850705860c00048106a103e87580009420201c1003b000120404040b61260002408830801c3ac000481010100383d80009020d404103eb00012040405c2c82600024103f3a05c0ec0004810960e08205800040403820074030001204010402c126000b4100e3f81c0ac000201c60120e8698000904064200702b000100e068402c056
  | 6, 0, 10 => 0x1680808070402cc00048f8100e080598000902020a8530930001204070f002076000240817039f83ac000482038100381580009020201c072230000808070342c3060002408281a84000c000f0101c2e0507580008070040e050d30001241040400e1260021c0808070400ec000203416100384980009040380e8602b000120e0601c601d6
  | 6, 0, 11 => 0x24100e051140ac0004820d60c0801d800094502020070930001204040380216600024620e0801c3ac000491c100e0081d80009070040e1d02b0001204040700e306000200610038480ac0004810100e080598000901038020702b0009208070400e05600010102e0686414c000481010890b8598000904058601202b0001288070400e1d6
  | 6, 0, 12 => 0x240808198402cc00048101000180ad80009020fc041703b000080e1702c141a6000248e081a84000c00048d420000e8158000904038200732300008081a800601a6000240808288411ec000202006071804980009020206a0022300012080801d1c056000201c10038151ac000202032100b06980004460201c100b300012040422c20166
  | 6, 0, 13 => 0x252e08070412cc00048212a170381580094020201c100b3000080807150a61a6000241810038483ac000202006010380180009020201c934930007a09020202e16600024080e17028b0c0004810100e2a2458000404038205b0d30001204210f0200060002408080704120c00020081c100b06980009020200e3047300008080701c608d6
  | 6, 0, 14 => 0xbc0808070d00ec000481138830801d80004040040e120d30001204360382078600010100e0818536c0004884040e08059800092083820070eb000000902020200f5000101c0d0801cb0c00178101010000ad80009022681c1003b00012040404000996000201c161801434c0004810101703a61800090202032540b30000808068402c126
  | 6, 0, 15 => 0x247c08070400ec0004810100e08289942040403820073738014008070400e0560027c080807040b6c000f0101c2e058298000923038200702b00012080c81c14056000241c0c0581c60c000183820070e815800040403820074f300012040403820136000241c16180740ac0004274200709015800040400c1c072230000018020202e075
  | 6, 1, 0 => 0x24080b0c8402cc0002020381003869800040403820070db000120453038201660f09008080705c0ee00020201c100b0d980009238dc1c1003b0009a3d020202e076000600808070402cc00048207e075281580004040400e1246b000120e3a0400e1d6000254808070400ec000481010890b81d80009518201c100b300008080183802166
  | 6, 1, 1 => 0x244202070040ec00048100410000ad8000902020380a22b0001204040401e00600010101003a3834c00020201c9d0805980009020202e7e0b30009204010382007600010100e0511434c00048301610038498001e040382e0702b001500404038200760001010161804834c00048101c1003a9d800091f0a81c1003b00012311403820076
  | 6, 1, 2 => 0x78100e038c00ac0017810100e080598000e080583a050d30001204040fc2e1660002408080801d58c00048fc2e070e815800091a88404100030003c040103820076000240822070040ec0004810040e1a01d80049040380e3002b000920404040002b6000207e170381434c0055934480e0801d800040403820aa0b30001204070400ea96
  | 6, 1, 3 => 0x10040e0801cc6c0004810100e5981d8005a02020201609300012080b81d04056002c808080704162c001001010190801d89c4d12038201703b800080e0682c20166002840808070402cc000202032070506980009020201c105830015e04040382007600024a408070402cc0057010100e0801d8004e268901c100b30001204040395a076
  | 6, 1, 4 => 0x2408080e0402cc0010010100e1702980009020201cb80530001204040382c86600024100e0801d6ec00020201cb608059800b5020201c1003b0001204040380e1460006012040405c0ec0004810161003a3980049020201c103730001204041c42c70600024420e058400ec0002021680e0805980003108081c1003b000120e3a0f020076
  | 6, 1, 5 => 0x2800808070402cc001e89808080b81d800090202002071cb0001204040380eba6000980808070404ac09120101017039f9c0048020201c100b30000808068640e30600010101703a0834c000483820070e9918000404038201646b00012245c838200760c0900808070400ee0024810100e0805980049070400e1d02b0000009020200e065
  | 6, 1, 6 => 0x12040403814456001389a0e0801d76c0004810103f0b29580009020202c300930001207180483a056
  | 7, 0, 0 => 0x24080e038c0f41d7000240808070402c81700024080807040dc0a70000012041a840001d60001010b41a83820077002fc12040403820077000101035018380e307000257c0404038200770002408790403820167001581208070402c05700024080e0b81c141d700024100e1704014057000240808070400ebd70000012041a80820006000240808070400ebc7000b44c04040382e077
  | 7, 0, 1 => 0x240808070419416700024080e648400e1d700010100e0801cf01a7000f41204040380e30700024100e0801d900570012408c70403820077000240808210400e127003192e0404038200770002448c504039880770002448c304038200770002408086103820077000009204040d420006000240808070400ec17000001204040386807600010100e2a0402c1a70002408086003820077
  | 7, 0, 2 => 0x12081f85c0e0560028448040403820077000003c04040382007600024080e0801d1e1d700348100e0801c0a1a7000241031070b82007700025a208070402c05700024480404038205b7003401204040385c0a70002408080801d9e1270012408500403820077000259c04040380e307000259a040420c20077000259804040400e1270032c5a040403820077001340808070400e577
  | 7, 0, 3 => 0x2408500403820927000107e0e0801c3a1a700000100e068302007600024a008108382007700000100e080580a1a6000981247040382007700098120e0801c3a05700010101003858241a7001581204040382c307000201c10038480a1a70013412240203820167000240808070b80e3070002410d40703020077000240808081f42c12700025a6040403820077000240851070400e1d7
  | 7, 0, 4 => 0x1584c04041542007700011a4080701c601a700024100e211d02007700024080e0801cf01d70002408d1040382c30700024100e060400e16700025ae040403820077002ac1204070400e1d70002408081a9442016700024a0080701c600570002408080701c60c870002408080701c60d6700024080e2a0402c1d700024080e058642007700024080807041aa167001341204040fc2e077
  | 7, 0, 5 => 0x11a20801838200770036c12040403820167000259c040403926077000b41204230382007700010100e038c0241a7000240808070402cd9700024100e0801cfa057000240808038c024397000001204040385c0a6268244804070402e078000001204042542e0760013812da0403820077000244808070400ed97000b412080801c24057000f41204040fc2e0770036012040403802077
  | 7, 0, 6 => 0x24080e1e0402e07700000120e080583a05600024080817064201670002408101d01c241d70031408080701c601a70002408081f8b82e07700025bc0404038206e700025ba040403820077000240808080002c8f700024081003858241d700000080807058601a600024100e0801c0adc7000241c10038483a057000201c100b81c0a1a70009812040701c601d7000201c10038280a1a7
  | 7, 0, 7 => 0x2408086a03820077000980808070400ee17000241010038c02405700000120e0602c2007600024080e2a8400e1d7000b412040702c200770002408081a8400e39700010100e170402c1a7003801204040380e3070002408df040400e127001380808070400e757000240808070405816700340120423038200770002408080801c8a1270002408081a86420077000240808070402c127
  | 7, 0, 8 => 0x240808070400e2b7000b44c08070400e0570002510040403820077000001204040400e3b60002448e90403820167003a008081a83820077000b412040401c601270002408e70403820e6700078085004038200770002408082a0400e1270002408080701c60e57003901224020382007700024103f070402c0570000012040438c0e67600025c4040403820077000259a04040380e307
  | 7, 0, 9 => 0x3b41204040400e12700024102e060400e12700000120407058601d6001389a04040400e1270000008084e8400e126000241c100b81c3a0570002408080801c24ec70002408086a03802077003ac12040403820077000101035070040e1a700010100e3b8400e1a7000241c10038283a05700025d40404039260770034012040702c200770002408081a8380e86700025d404040fc2e077
  | 7, 0, 10 => 0x240808070040e2b700025e404040402c127000240808070400ef17000244804070400ecf7003c0920404038200770002408ef0403820077000240808070402e16700025dc040403820077000b412040705c0e1d7003a80808070402c1a700024a408070b82007700024080e058400e30700024080807040141670002408083883820167000258a040701c601d700091d408070400e1a7
  | 7, 0, 11 => 0x1381204070402c1d7000240808070040e16700010100e212d820077000240850040385c0a70002408082106420077000bc1204040382007700010100e0801d041a70002408084a838201670002408d225838200770002408f404038200770002408081f8382c30700024080e170402c1d7000001204040640e0a60002408f30403820077000252e040801c241d7000000803070400e1d6
  | 7, 0, 12 => 0x240808070400efb700010100e210400e1a70002408080701c60fa7000240808070400ef97000240802070400e00700134ac08070400e05700010103f0183820077003e012040403820077000b44c04040380e307000240808070400ef77000000808070400e63600025ec040403820077000101c2e0682c20077000240808070400ef5700024083501038020770012408081a83820077
  | 7, 0, 13 => 0x2408086a0d42000700025fc040403802077003f412040403820167000249608070402c0570000012046883988076048900808070400e7e8003f01204040380e30700025d4c30403820077000240808070402c677000240835070040e1d700024080e3b8400e1d700024080e0b81c601d7000101035018400e12700024080e03828601d70002408710701c601d70000140040403820076
  | 7, 0, 14 => 0x2410350701c600570002408080701c60bb700134122475038200770002408081a840002b7000001204040fc0ea56001345a04040382016700024080e082440e1d7000240808288400e8f7000259c04040400e1270000012040401c6012600000be04040380e306000240808808382007700400120404038200770000040040403820076000240808070400eff70002408d2041ac20077
  | 7, 0, 15 => 0x4241204040402c127000261004040fc2e07700024080e210400e1d700024480404064200770002408081a840001670002408080701e0e307000240906070400f057001580808070400e9b7000240808070400f04700024080807042060770002409020403820167001581204040402c12700134ac04040380e3070012412040403820167000240808170400e12700024080e0801d041d7
  | 7, 1, 0 => 0x2408d1040402c1270002408081a8386807700025fc04040d4200070000012040403a1607600024080807064201670009812080703020077000240808070400e7a7000240850070400ebb700024100e038006005700078100e0801c14057000251408070b820077000252e0404038020770002448046f83820077004281204040382007700024084b040382c30700025bc040403820167
  | 7, 1, 1 => 0x11be08070400e1a70007808081a83820077000262208070400e05700024100e0801cfc05700010100e0801c8a1a70002409100403820077000240808070400f0f7000240808070402c397001385a24040382007700024100e870400e0570002408080713c20167000f44c040403820077000261a040403820167000101c10038583a1a7001681204040400e12700025d4040403a18077
  | 7, 1, 2 => 0x2408080e0400e45700024100e1701c14057000b4120e0801c3a0570002408500401c6012700025a40807030200770015812040403a2407700010100e2a0400e1a7004241208070400e0570031408080801c241a7000240808070400e8170013564040403820167001584c0404038201670002408080701ce07a70013812e90403820167000005a040403858076001581204040402e167
  | 7, 1, 3 => 0x240808070402d17700024100e0801e0a057004581204040382007700024100e0801e2a0570000012080c8400e0560002409060403820167000201c2e060400e1a70002408080701c604470002408080701e2830700124480404038200770000012080703020166000259a04040400e12700024100e08058a6057000252e04040d42000700024100e060400e1270002408080704226167
  | 7, 1, 4 => 0x240808070400f1c70046c1204040382016700134120404064200770002408081ab2420077003401204040382016700025d40404254200770002408081a8385c0a700024080e0801d4a1d700024091a04038200770002408080801c24dc700024080e0801c8a1d70002482040403820077000240808070400f1970002630040403820077000240911040380e30700010101003828241a7
  | 7, 1, 5 => 0x1204040640e3060009812040403802077000001204040380e44600026440404038200770002408080801c2521700480120404038200770001010d40183820077000240808070400f1f700024100e060402e077000240822070400e2b700024080807058a6307000240808070423c0770002408081a94420077000b412040701c601d700024091d0403820077000003c04040382e076
  | 7, 1, 6 => 0x3380808070400e1a7000240808070586070700010103507034200770027c4804040382007700010100e1703420167000101003070400e2b7000259c040413c20077000240808070424c167000b44c04040400e127000240808070400f2570049012040403820167000241c2e060400e1d7000264604070400e1d7000001202070400e05600010101003848ce1a700024080e0801c3aec7
  | 7, 1, 7 => 0x489008080805c0e0080002448e90403820077000106a03070400e1d70002410350801c240570002408081f8402e1670032c120404038201670049c120404038200770002448046883820167000101003070400e167000009208070400e05600024100e0801cc205700135fa040403820077001580808070400e757000240808071500e457000240911040fc2e0770002408081706420077
  | 7, 1, 8 => 0x981204040cc2007700140100e0801c0a1a700010100e0801d901a70002408080801e0e1270002408080801c2529700025d404040642007700024081003848ce1d700134ac04040400e127000981204040d42000700000120404038021660001118d2040382007700000ac0404154200760013492040403820077003f8080801838200770033650040403820077000001204010380e306
  | 7, 1, 9 => 0x252e04040382c307000240808071ec0e307003a1d4040403820077001341208108382007700024080e1702c2016700010101003848721a7000009204040380e3060002408080701cc23070002410311f838200770000008081f85c0e1a6000244804280380e307000240802070b8200770002408081a954200770002604080703020077000f41204070400e1d7000101035070400e637
  | 7, 1, 10 => 0x24a4d10403820077000259a040403a5a0770002408081a83820e67000244804040385c0a70002408080705c14167000001208070400e6460025c08080183820077000240808070400f2c700340120404038fe07700024100e0801c0a9b70013412080701c6005700000c4040403820076000240808070400f2b70002408081a81c6012700000120404144208f6004a812080701c60057
  | 7, 1, 11 => 0x90080807034200770002408080701cdc307000240808170400e8e70002408080701c609b70002408081a83a160770002408082883820167000240808070402c8f70002408080732420167000265e040403820077000240808070402d2e7000249608070400e05700024080807058607a7003340808070400e1a700024080e058400e007000259c04040382092700134ac04040402e077
  | 7, 1, 12 => 0x240808074d020167000003c04040380e3060002408081701c14127000266604040d420007000266404040382007700178085004038200770036012040403a2407700024084b040380e307000259a04070400e1d700024080e084c40e1d700010103f070402c1a7000240808070400f3070002408081a8400e007000240808600380e307000981208070402c057003601208070400e057
  | 7, 1, 13 => 0x24100e0805824057004e412040403820077000981204040382c307003601204040380e3070002408089c038200770002408080801c2505700025a408070402c0570002408089b83820077000240808070400f36700024080808058242b7000266a040403820077000261a040403820077002ac120404038201670002408081a8040e00700024080808058a6127000244808070400e787
  | 7, 1, 14 => 0x2410d4070400e057000206a0e0801c0a1a700010100e0801d761a70002448ea6883820077000240808074fc20167000267c040403802077000240808074f420167000240808080e82c1270013564040403820077001341204040385c0a70013812e90403820077000240808070400f3c70002408080705c0e7a7000240808070400f3b7000240808070400e2570002408080801c253a7
  | 7, 1, 15 => 0x24100e080040e057000800808070400e4570000012040405c0e826000109608070402c1a7000001204010400e1260036cac04040382007700024080e058400e457000240808a183820077000240808070400f4270002448040401c60127000261004070400e1d7000240808210400e00700024080807154201670002408080e03820077000240808070402d4170002408080750020077
  | 7, 2, 0 => 0x241c2e0602c200770002408081a8382016700024080e330400e1d7000000808070340e3060000008080183820166000246a0e0801c3a0570002408086a0380e3070001010350701c601a70046c120404038200770002448c5040380e30700024100e0801ce005700024100e0805c2c05700026880404038201670002410d4188382007700024100e080282c0570002408080705860127
  | 7, 2, 1 => 0x240808070400e7c7000b41204040d420007000240808070400f4670002408350103820007000001208038c024056000240808070400e8e70002408080705c2c3070002408080701c2c307000240808070282c307000240808388382c30700000b404040382007600024080807040002b700000123e040382007600024080807514200770002448048883820077001341204070400ebb7
  | 7, 2, 2 => 0x2408d10406420077000240808070400f4b70002408080752820077000240808070402c8270013412040401c601270001010b41f8382007700524120404038200770052012040403820077000240808070400f47700024a008070302007700024080807041221670002408080801d781270002408086a0fc2e077000980808070400e617000122208070400e1a700010100e0801cfc1a7
  | 7, 2, 3 => 0x240808a703820077000240808072e02007700010100e0801e0a1a7000240808070400e997000240808070402d4d70000008080c8400e1a60002408081f85c0e1670000012040422c2007600024103f0705c0e057005303c040403820077000240808070419e16700024100e0801cf4057000240808071082016700010100e08058a61a700010100e1701c141a70000012040403802076
  | 7, 2, 4 => 0x252e040403884107000001204040b81412600026a0040403820077000000802070400e1a6000001204040cc200760002408080701c607a700025b497040382007700024080844838201670009008080701c601a7000101035018400e007000240808070402ce17003601204040400e12700024f208070400e057002ac9a040403820077000240808070429e077000800808070b820077
  | 7, 2, 5 => 0x240808071502c5370001010350801c241a7000007a09020202e076000240808070400f5370025c0808070402c1a70002408df0403820167000240808a90382007700026a2040403820077000240808070402ca57000240808070402c4570002408080715020537000252e04040fc2e0770002408082883820077000240879040380e307000259a044e03820077000001204040d402006
  | 7, 2, 6 => 0x240808080282c1270002408080755820077000240808aa8382007700024083f0103820077001583c040403820077002c81208070402c057001389a04040382016700000100e038c00a1a6000240808070402cec7000244808070400eec70002408080801c242b7000240808070400f5470002610040403a62077001341224020380e307000000808068400e1260000012040410820006
  | 7, 2, 7 => 0x240808170640e307002c81204040382c307000109608070400e1a7271340808070402e0780036c1204040380e3070002646040701c601d700010100e0801cdc1a70001010d45a03820077000780808070b80e0a7004a8120404038201670002408f4040400e127000241035070400f5870002408081a8400e7d7000240850040d420007000240835010400e1270055d3e040403820077
  | 7, 2, 8 => 0x8080183802076001341204070400e6e70002408081a83820077000004c040403820616000240808070400e98700024103f0701c600570056412040403820077000259c040403820167000981204040fc2e077000f412040403820167000001204040382c3060002408080801dfe1270002688040403820077000241071070400e057000981204040388410700000120e038c03a056
  | 7, 2, 9 => 0x11a2080703420077001241208070400e057000003004040382007600024080e0801c981d700010100e08058241a7000252ee90403820167000266604040380e30700026b8040403820167000001204040fc2e166001380808070400ecf700026b604040382007700568120404038200770002408080801cf4127000000808070b8141a6003f41208070400e057001340808070400ee17
  | 7, 2, 10 => 0x12045303820076000240808080e80e39700010100e0805c2c1a7001241204040380e30700010100e080282c1a7000240808288382c3070015812040702c200770002409600403820077000000808070400e36600025d208070400f5f700024095e04038200770000008081a80c2000600024a4d20403820077000240808071082007700024080807574200770001010d4070400e1a7
  | 7, 2, 11 => 0x12040405c0e7e600026c2040403820077000240808070402cbb70002448040422c2007700024080807150200a7000001204040d4207d6001347a040403820077001240808070400e167002c80808070400e9b7000000808038c0241a6000240808070400e5b70000012040586420076000240808448382007700024080e1702c0e0a700025bc04040380e30704810100e083100e6e8
  | 7, 2, 12 => 0x240808288402c12700024080807438201670002408b9040382007700010103501838020770007808080704014167002c81204040380e307001252e0404038200770002408081a8382c30700010f208070400e1a70002408221a8382007700099640404038201670002408080758820167000240808071502e167000240808070402cb17002c81208070400e05700010100e0801cf41a7
  | 7, 2, 13 => 0x10103f0701c601a700000120404038205b6000240808198b820077000009c4d1203820076000244804040382c30700026ca04040382007700098920404038200770000012040404074396000001c10038740a1a6000240808070422a167000001204040fc2e076003f44c04040382007700590120404038201670058c1204040380e307000240911040382016700024080807040fc167
  | 7, 2, 14 => 0x2448c5688382007700024080807040dc167003780808070400e1a70002408080701c14457001341204040382c307000240808070400f6970002408080385860127000240808070400f6870002408081a8402c1270059c120404038200770002408081f8382016700598120404038200770000142040403820076000247e0e0801c3a057000009204040382016600024080807040c2167
  | 7, 2, 15 => 0x98120404038206e70002408081f9082e07700024096c040382007700060120404038200770009812040401c60127000241c10038583a05700024080807040742b70002408086a03820167005ac12040403820077000240808070400f6a7000240808288400e127000b412040406420077000252e040401c6012700099640404038200770002408080758820077000240808071502e077
  | 7, 3, 0 => 0x900808070402c1a70000012040403814456000244804040fc2e0770000012040405860126003b41208070400e057
  | 8, 0, 0 => 0x240808070400e4c7130240808070400e128000240808070b80e30704810f208070400e0a81302408d2040382007804810a0081f83820078000003c0404038200760002408080805c0e007000240808070418807700024084b0403820077268240808070b820078000240808070400e6e7000240808070400e9b7001341204040380e30700024100e170400e057004a81204040380e307
  | 8, 0, 1 => 0x48900808070400ebb80002408d2040382016704811a408070400e128000244804040400e127000001204040385c0a604b39d404040382007800025d404040380e30704b792e04040382007800024080807042da07704810a008070400ee68168240808070400e1682b02408081a83820078130258a04040382007826825d404040382007800098120404038201670036012040403820077
  | 8, 0, 2 => 0x4811a408070400e0a8000240808070400e53704811a208070400e0080002408086a03820077000101035070400e1a7000240808070400e577000258a0404038201670002448c5040382007704810100e0801c2c30804b140808070400e128000240808070402c127721581204040382007804b1408d20403820078130240808070402e07804811a2081a83820078130240808070400e0a8
  | 8, 0, 3 => 0x240808070400e7070002408350103820077000240808070402e16700024080807042de077000240808070400e757000240808070400e1670002408080704014167000240808070400207700010100e0801c001a77013812040403820078000240808075b820077168252e040403820078590240808070400e16804b340808070b82007804811a408070402e078000240808070400e2b7
  | 8, 0, 4 => 0x481204d2040382007800025b4040403820077001240808070400e00704810100e0801c607a80000012040401c6012600024080e0801c001d72b0244804040382007804810103f1a8382007800025fc04040382007704ba80808070426207804ba40808070400e16870025d40404038200780000012080801c2405604b140808070402e078000240808070407407704b140808070400e0a8
  | 8, 0, 5 => 0x168240808070400e1286c02408081a838200780002408790403820077001581208070400e057680981204040382007800025d404040400e127048101051070400e16804810100e0801c2c8f80002408081f8382e077000240808070400e7a7000900808070400e1a704810a008070400e16804d5c4804040382007804c21d4040403820078658252e040403820078000240808170400e127
  | 8, 0, 6 => 0x240808070400ed970481010d41a8382007804811be081f8382007804b140808070400e30865898120404038200782b0240808070b82007800000100e0801c0a1a61e958120404038200780489008081f83820078001581204040380e307001341224020382007704a5c08080732420078168258a040403820078000b41204040382016700025a208070400e057000240808070400eca7
  | 8, 0, 7 => 0x4ba808d10403820078048900808070418807800024103f070400e057048101035070400e168048101035070400207800000120404038201660002408080704058077048900808070400e6e8000240808070400e127048101035070400e2b800000120e0801c3a0560002408081706420077002c8120404038201670000008080701c601a604811a208070b8200780036c12040403820077
  | 8, 0, 8 => 0x1345a040403820077003f41204040382007704a5c08081a83820078001381204070400e1d70002408084a838200771e82408081f838200780002408081f8380e30700025e404040400e127000240808070402e077003a80808070400e1a7000240808070400e0a7000240808388382007704810100e0801c001682682408081f8382007804b140808070400f70800025d2040403820167
  | 8, 0, 9 => 0x268240808070400e168048101035070400e12800024100e0801c2c05700024090604038200771302408081a83820078001584c040403820077001581204040402e077048900808070400e168680b412040403820078130240808071542007800025bc0404038200770002408081a8400e007001581204040400e12700124120404038200770002408082883820167000240808070402c8f7
  | 8, 0, 10 => 0x6d82448040403820078000252e04040380e3071302448040403820078268252e04040382007800000120404038020760032c12040403820077048101035070402e078048101035070400e0a804811ce5004038200780002408080701c60707002c8120404038200770002408080701c2c3072b02408d1040382007800010100e1703420077000240808070400f2670002408081a83820167
  | 8, 0, 11 => 0x1208070402c056000240808080e80e12700024100e0801c24057000981204040380e30700025a408070400e057002ac12040403820077048900808070402e078048900808070400e0a800010103f070400e1a7000981208070400e05700024080828838200770002448040403820167048900808070400e1280002408080701c607a704810100e210402e0782b02408081f83820078
  | 8, 0, 12 => 0x2408080701c14307000240808388380e30704811a408070400ec880002408081a83820077268240808070402e078268240808070400e0a804b7848040403820078000001204040382c30600024100e0805c0e0570002408080701c601270013412040403820167048101035070400e308168240808070400e008268240808070400e12800024080807154200776d93412040403820078
  | 8, 0, 13 => 0x1204040380e30604a5c08081f83820078004a8120404038200770002408080801c14127001389a04040382007704810103f070400e1680025c0808070400e1a70002408df0403820077000240808070400ea570481010d41f83820078000240808070400ee1700010100e0801c2c1a70002408080710820077000240808070400e82704810100e170400e0a80002408080705c0e307
  | 8, 0, 14 => 0x4a5c0808070400e1680002408081f83820167130240808070400e9b80489008081a8382007800010100e0805c0e1a71302408081f83820078000000808070402c1a600010100e0801c241a7048122208070402e078000001204040fc2e07604b1408d10403820078000240808070400ec876593812040403820078000240808070b8200a7000259c040403820077000f412040403820077
  | 8, 0, 15 => 0x2408081f8382007704a5c08d2040382007804810100e0805c0e168000240808070400f157000240808070400e7e7130240808070400e168048101035070b820078000240808070400ebb7
  | 9, 0, 0 => 0x10100e0801c34c0004810100e038c189a09020201c1003b8001208070400e056048900808070400ee09020206a0e0801dc0009020201c1003b0b41204040382007704810100e0805c0ee09020201c1003829c12c5020201c1003b8001204040382016604810100e0801c24e2604810100e0801dc1297020201c1003b8240808070400e167
  | 9, 0, 1 => 0x2408081f83820077
  | 10, 0, 0 => 0x12040403820076
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 58
  | 6 => 67
  | 7 => 76
  | 8 => 76
  | 9 => 67
  | 10 => 58
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1dd803c3c3f00000000000000000000000000000000000000000000000000f7bdfe7bc3c03f00000000000000000000000000000000000000000000000000003fff8003ffff00000000000000000000000000000000000000000000000000ffc0007ffc000000000000000000000000000000000000000000000000000000c631fd8000000000000000000000000000000000000000000000000000000000c0300060033c000000000000000000000000000000000000000000000000000000001c000003c7000000000000000000000000000000000000000000000000000001c000000038
  | 0, 1 => 0x39cfc21cc0c03800000000000000000000000000000000000000000000000000c631e0630303f800000000000000000000000000000000000000000000000000318ddf800000000000000000000000000000000000000000000000000000000031800018fc000000000000000000000000000000000000000000000000000000300c001800fc000000000000000000000000000000000000000000000000000000001c0000000700000000000000000000000000000000000000000000000000ffffff8000000000000000000000000000000000000000000000000000000000f83e007c03fc00
  | 0, 2 => 0x3c000000000000000000000000000000000000000000000000000fffe227fc3c3c000000000000000000000000000000000000000000000000000000000043c3fc000000000000000000000000000000000000000000000000000318dc398fcfff800000000000000000000000000000000000000000000000000ce723c670300070000000000000000000000000000000000000000000000000039ce1f9cfcfc0700000000000000000000000000000000000000000000000000ffffff9cc0c03800000000000000000000000000000000000000000000000000318c1e18c0c3c7
  | 0, 3 => 0x84201843c3fc000000000000000000000000000000000000000000000000000ffffff800000070000000000000000000000000000000000000000000000000007c1ff83fc03ff00000000000000000000000000000000000000000000000000ce73e0670303f8000000000000000000000000000000000000000000000000000000007fffffc0000000000000000000000000000000000000000000000000000000007fffffff000000000000000000000000000000000000000000000000000001c0000003f800000000000000000000000000000000000000000000000000ffffff8000003f
  | 0, 4 => 0x398e1f9cfcfc0700000000000000000000000000000000000000000000000000ffffff803c3c3f000000000000000000000000000000000000000000000000000001dd8000003f00000000000000000000000000000000000000000000000000fffe007ffffc0000000000000000000000000000000000000000000000000000000001803c3fc000000000000000000000000000000000000000000000000000f9fe027cc3fc0000000000000000000000000000000000000000000000000000c60000633c000000000000000000000000000000000000000000000000000000ffffffe7030000
  | 0, 5 => 0xffffff9cc0c00000000000000000000000000000000000000000000000000000318ddf98fcffff00000000000000000000000000000000000000000000000000ffffff98c0c3c700000000000000000000000000000000000000000000000000318c1e1800c0000000000000000000000000000000000000000000000000000039ce021cc0c00000000000000000000000000000000000000000000000000000fe7e207f03fc000000000000000000000000000000000000000000000000000007c1fd83fc03ff00000000000000000000000000000000000000000000000000f03c007803fc00
  | 0, 6 => 0xf83e0060033c00000000000000000000000000000000000000000000000000000000007ffffff800000000000000000000000000000000000000000000000000c631fde33f3fff0000000000000000000000000000000000000000000000000039ce1e1cc0c3c700000000000000000000000000000000000000000000000000c631e0000003f800000000000000000000000000000000000000000000000000000000003c3fff00000000000000000000000000000000000000000000000000f780007bfc000000000000000000000000000000000000000000000000000000ce73e1e73f3c38
  | 0, 7 => 0xf7bdfe7bc3c3ff00000000000000000000000000000000000000000000000000fff2207fff000000000000000000000000000000000000000000000000000000fffffffbc3c3ff0000000000000000000000000000000000000000000000000000000000003c0000000000000000000000000000000000000000000000000000fffe3ffffffc070000000000000000000000000000000000000000000000000039cfdf9cfcfc3f0000000000000000000000000000000000000000000000000000001d803c3c07000000000000000000000000000000000000000000000000000601fd833c03ff
  | 0, 8 => 0xffc000633c000000000000000000000000000000000000000000000000000000f83e001800fc0000000000000000000000000000000000000000000000000000ce72206703000000000000000000000000000000000000000000000000000000c631e1e33f3c3800000000000000000000000000000000000000000000000000ffffffe0030038000000000000000000000000000000000000000000000000000001dd803c3fff00000000000000000000000000000000000000000000000000ffce027ffcc00000000000000000000000000000000000000000000000000000318e1e18c0c3c7
  | 0, 9 => 0xc630006303000000000000000000000000000000000000000000000000000000fffffffffc000000000000000000000000000000000000000000000000000000fffffffc03fc00000000000000000000000000000000000000000000000000000001dd803c000000000000000000000000000000000000000000000000000000fffe227fc3ffc000000000000000000000000000000000000000000000000000fffe227c03c00000000000000000000000000000000000000000000000000000ffffff8000003800000000000000000000000000000000000000000000000000ffffffffc3c000
  | 0, 10 => 0x1dd8000000700000000000000000000000000000000000000000000000000ffffffe30303f800000000000000000000000000000000000000000000000000c631e00000003800000000000000000000000000000000000000000000000000fffe3e7fc3c3c700000000000000000000000000000000000000000000000000318c0218c0c3c000000000000000000000000000000000000000000000000000f980007cfc000000000000000000000000000000000000000000000000000000ffffe27fc3c3f800000000000000000000000000000000000000000000000000fe3fe07f03fff8
  | 0, 11 => 0xffffffe303003800000000000000000000000000000000000000000000000000ffffe00000000000000000000000000000000000000000000000000000000000c6303de33f3fc700000000000000000000000000000000000000000000000000fe00007f3c00000000000000000000000000000000000000000000000000000000001c003c3c0700000000000000000000000000000000000000000000000000ffffff98c0c007000000000000000000000000000000000000000000000000000000007ffffff8000000000000000000000000000000000000000000000000000181df80fc03ff
  | 0, 12 => 0x318c1e18c0c00700000000000000000000000000000000000000000000000000c631e06300000000000000000000000000000000000000000000000000000000ffffe3ffc3c3f800000000000000000000000000000000000000000000000000000ddf8000ffff00000000000000000000000000000000000000000000000000000000633f3fff00000000000000000000000000000000000000000000000000ffffff9800c007000000000000000000000000000000000000000000000000000001dd8000003800000000000000000000000000000000000000000000000000ffffe380000000
  | 0, 13 => 0x1dc003c3c3f00000000000000000000000000000000000000000000000000000000003c3c00000000000000000000000000000000000000000000000000000001dd803c003f00000000000000000000000000000000000000000000000000f830007c033c0000000000000000000000000000000000000000000000000000c031c0600303f80000000000000000000000000000000000000000000000000001c01f80fc000700000000000000000000000000000000000000000000000000fffe207fc3c3c000000000000000000000000000000000000000000000000000318c1f98fcffc7
  | 0, 14 => 0x318dde18c0c3ff000000000000000000000000000000000000000000000000000000001cfcffc70000000000000000000000000000000000000000000000000000000003fc03ff00000000000000000000000000000000000000000000000000000000003c00000000000000000000000000000000000000000000000000000007c1ff80fc03ff00000000000000000000000000000000000000000000000000ffc0027ffc000000000000000000000000000000000000000000000000000000ce73e1e73f3ff800000000000000000000000000000000000000000000000000c631e063030038
  | 0, 15 => 0x318c1e00000007000000000000000000000000000000000000000000000000000001dc0000003f00000000000000000000000000000000000000000000000000fffe3fffffffc700000000000000000000000000000000000000000000000000000000043c3c0000000000000000000000000000000000000000000000000000c631fde33f3c3f000000000000000000000000000000000000000000000000000001c1803c3c3800000000000000000000000000000000000000000000000000f83e1c7c03fc07000000000000000000000000000000000000000000000000000001c0003c0038
  | 1, 0 => 0xffffff8300000000000000000000000000000000000000000000000000000000ffffe3fffffc3800000000000000000000000000000000000000000000000000ce73e18000000000000000000000000000000000000000000000000000000000fffe227fffc00000000000000000000000000000000000000000000000000000c601c0630003f800000000000000000000000000000000000000000000000000084201843c3c0000000000000000000000000000000000000000000000000000fffe007fc3c000000000000000000000000000000000000000000000000000000000007f3fffff
  | 1, 1 => 0xc63020630303c000000000000000000000000000000000000000000000000000318c1f98fcfc070000000000000000000000000000000000000000000000000000000018fcffff00000000000000000000000000000000000000000000000000fe3ffd8000000000000000000000000000000000000000000000000000000000c63000630303c000000000000000000000000000000000000000000000000000ffc00018fc000000000000000000000000000000000000000000000000000000fffffe7fc3c3ff00000000000000000000000000000000000000000000000000ffc0007ffc0000
  | 1, 2 => 0xffc1ddfffc3c3f00000000000000000000000000000000000000000000000000000000003c000000000000000000000000000000000000000000000000000000c631fc630303ff00000000000000000000000000000000000000000000000000fffe220000000000000000000000000000000000000000000000000000000000318c0018c0c3c0000000000000000000000000000000000000000000000000000001c0003c3c3800000000000000000000000000000000000000000000000000ce73fde73f3c3f000000000000000000000000000000000000000000000000000001dd803c3c07
  | 1, 3 => 0xfffe1e00000000000000000000000000000000000000000000000000000000000000007bffffff0000000000000000000000000000000000000000000000000039ce1f8000000000000000000000000000000000000000000000000000000000f80c007c00fc00000000000000000000000000000000000000000000000000000000007fc3c3c000000000000000000000000000000000000000000000000000f83e007cc3fc0000000000000000000000000000000000000000000000000000fffe227fc3c00000000000000000000000000000000000000000000000000000000001803c3c00
  | 1, 4 => 0x1dd803c03ff00000000000000000000000000000000000000000000000000f83e007c03fc0000000000000000000000000000000000000000000000000000fffffffffffc3f00000000000000000000000000000000000000000000000000ffc2007ffc000000000000000000000000000000000000000000000000000000fffe227fffc00000000000000000000000000000000000000000000000000000000000003c3c0000000000000000000000000000000000000000000000000000ffffffe303000000000000000000000000000000000000000000000000000000ffffff80000000
  | 1, 5 => 0xffffff8000003f00000000000000000000000000000000000000000000000000ffffff8400000000000000000000000000000000000000000000000000000000318c1f98c0c3c70000000000000000000000000000000000000000000000000039ce1f98fcfc0700000000000000000000000000000000000000000000000000fffffffffcc3c700000000000000000000000000000000000000000000000000fffe3f80000000000000000000000000000000000000000000000000000000000781ff83fc03ff00000000000000000000000000000000000000000000000000ffffff80000038
  | 1, 6 => 0x3fff8003ffff000000000000000000000000000000000000000000000000000001dd8000000000000000000000000000000000000000000000000000000000ffffffffc3c00000000000000000000000000000000000000000000000000000f7bdff8000000000000000000000000000000000000000000000000000000000318c1e1cc0c3c700000000000000000000000000000000000000000000000000ffffffffc3c3c000000000000000000000000000000000000000000000000000fffe227fc00000000000000000000000000000000000000000000000000000000001df803c3c3f
  | 1, 7 => 0xffffffffc3c3c700000000000000000000000000000000000000000000000000ffcc1e7ffc03c00000000000000000000000000000000000000000000000000008420004000000000000000000000000000000000000000000000000000000000001dd803c3c07000000000000000000000000000000000000000000000000000001ff800003ff00000000000000000000000000000000000000000000000000ce73e0673f3c3800000000000000000000000000000000000000000000000000f9b0007cc303c000000000000000000000000000000000000000000000000000318c1e18fcffc7
  | 1, 8 => 0xf83fc07c03fc3800000000000000000000000000000000000000000000000000ffffffe300003800000000000000000000000000000000000000000000000000ffcc1e7ffcc3c700000000000000000000000000000000000000000000000000318c0018c0c00000000000000000000000000000000000000000000000000000ffc01c7ffc000700000000000000000000000000000000000000000000000000c631e07fc3c3f80000000000000000000000000000000000000000000000000039cc1e1cfcc00700000000000000000000000000000000000000000000000000c631e1e33f3ff8
  | 1, 9 => 0x1dd80003c0000000000000000000000000000000000000000000000000000ffffe07ffffff800000000000000000000000000000000000000000000000000ffcddffffcffff00000000000000000000000000000000000000000000000000ffcc1e7ffcc00700000000000000000000000000000000000000000000000000fffffffffc3c3f00000000000000000000000000000000000000000000000000ffffe3fffffff800000000000000000000000000000000000000000000000000c601c0630000380000000000000000000000000000000000000000000000000007c02203c003c0
  | 1, 10 => 0xfffe00003c3c0000000000000000000000000000000000000000000000000000ce73e1e73c000000000000000000000000000000000000000000000000000000300c001800c3c000000000000000000000000000000000000000000000000000f7bdfffbffffff00000000000000000000000000000000000000000000000000ffcc007ffcc3c000000000000000000000000000000000000000000000000000f83fddfc3ffc3f00000000000000000000000000000000000000000000000000f9be1e7cc3ffc700000000000000000000000000000000000000000000000000ffffff98fcffff
  | 1, 11 => 0xffbffe7fc3ffff00000000000000000000000000000000000000000000000000ffffddfffffc3f00000000000000000000000000000000000000000000000000ffc1c07ffc3c3800000000000000000000000000000000000000000000000000000000673f3c3800000000000000000000000000000000000000000000000000fffffffffffc0000000000000000000000000000000000000000000000000000ffc0007ffc03c000000000000000000000000000000000000000000000000000000e1f8000fc0700000000000000000000000000000000000000000000000000ffffffe33f3fff
  | 1, 12 => 0xfe3ffdff3fffff000000000000000000000000000000000000000000000000000001c000003c3800000000000000000000000000000000000000000000000000ce33e067033c3800000000000000000000000000000000000000000000000000ffffffff03fff80000000000000000000000000000000000000000000000000039ce1f9cfcffc700000000000000000000000000000000000000000000000000fff1e0003c0038000000000000000000000000000000000000000000000000000000001cfcfc0700000000000000000000000000000000000000000000000000ffffffffff03f8
  | 1, 13 => 0xfffe3e7fc3ffc700000000000000000000000000000000000000000000000000fff1c07fff003800000000000000000000000000000000000000000000000000fffffffc3ffc3f000000000000000000000000000000000000000000000000000000000003ffff00000000000000000000000000000000000000000000000000fffffffcffffff00000000000000000000000000000000000000000000000000fff1e07fff03f800000000000000000000000000000000000000000000000000fffe227fffc3c000000000000000000000000000000000000000000000000000fff1fd80000000
  | 1, 14 => 0x3ff00000000000000000000000000000000000000000000000000ffc0227ffc03c000000000000000000000000000000000000000000000000000ce73e1803c3c3800000000000000000000000000000000000000000000000000f83e1dfc3ffc0700000000000000000000000000000000000000000000000000fe3fe07f03fc3800000000000000000000000000000000000000000000000000ffce1ffffcfc07000000000000000000000000000000000000000000000000000001dd803c3c3f00000000000000000000000000000000000000000000000000fffffffc03fc38
  | 1, 15 => 0x1d803c3c0700000000000000000000000000000000000000000000000000fff1fdffff3fff00000000000000000000000000000000000000000000000000ffffff800003c000000000000000000000000000000000000000000000000000fffffffcc3ffc7000000000000000000000000000000000000000000000000000001dc003c003f00000000000000000000000000000000000000000000000000ce73e1e303003800000000000000000000000000000000000000000000000000000000003c3c3800000000000000000000000000000000000000000000000000ffffffffc3ffff
  | 2, 0 => 0x1c003c000700000000000000000000000000000000000000000000000000fe7fe1ff3ffc38000000000000000000000000000000000000000000000000000641e1833c003800000000000000000000000000000000000000000000000000f9be027cc3c3c0000000000000000000000000000000000000000000000000000641fd833c3c3f00000000000000000000000000000000000000000000000000f9bfdffcffffff00000000000000000000000000000000000000000000000000c631dde33f3c3f00000000000000000000000000000000000000000000000000fffffffffffc3f
  | 2, 1 => 0x3fe38003fff800000000000000000000000000000000000000000000000000c631e0000003c000000000000000000000000000000000000000000000000000ffcc027ffcc3c00000000000000000000000000000000000000000000000000031801c18c003c700000000000000000000000000000000000000000000000000300c1c1800c3c700000000000000000000000000000000000000000000000000fffffffffc000700000000000000000000000000000000000000000000000000ffffff9cfcfc0700000000000000000000000000000000000000000000000000fffdfe7fffc3ff
  | 2, 2 => 0xfffe2218c0c3c000000000000000000000000000000000000000000000000000fffffffffffff80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c1803c3c3800000000000000000000000000000000000000000000000000318c0218c0c3c000000000000000000000000000000000000000000000000000318c1e000003c700000000000000000000000000000000000000000000000000f83e007c03ffc000000000000000000000000000000000000000000000000000f80c1c7c3cc007
  | 2, 3 => 0x1dd803c003800000000000000000000000000000000000000000000000000318ddf98fcfc3f00000000000000000000000000000000000000000000000000f83fe1fc03fc38000000000000000000000000000000000000000000000000000000001cc0c00000000000000000000000000000000000000000000000000000ffffffffc3ffc000000000000000000000000000000000000000000000000000f9bfde7cc3ffff00000000000000000000000000000000000000000000000000c833c1e43f3c3800000000000000000000000000000000000000000000000000ffcc1e7ffc0007
  | 2, 4 => 0xffffff98c0c3ff0000000000000000000000000000000000000000000000000000001c00003c0700000000000000000000000000000000000000000000000000fffe3fffc3ffc700000000000000000000000000000000000000000000000000ffffff98c0c3c000000000000000000000000000000000000000000000000000fff3e1ffff3c3800000000000000000000000000000000000000000000000000ffc1ddfffc3fff0000000000000000000000000000000000000000000000000039ce001cfcfc0000000000000000000000000000000000000000000000000000ffffff803c3fff
  | 2, 5 => 0xfff1e07fff000000000000000000000000000000000000000000000000000000fff0207fc303c00000000000000000000000000000000000000000000000000031801c18c0000700000000000000000000000000000000000000000000000000004001803c00000000000000000000000000000000000000000000000000000000000000033c3800000000000000000000000000000000000000000000000000ffffffe73f3c380000000000000000000000000000000000000000000000000039c01d9cfc3c0700000000000000000000000000000000000000000000000000ffcddf80000000
  | 2, 6 => 0xc671e1e33f03f8000000000000000000000000000000000000000000000000000001dd803c3c0000000000000000000000000000000000000000000000000000ffc1c07ffc03f800000000000000000000000000000000000000000000000000f7bc3e7bc3c3c700000000000000000000000000000000000000000000000000ffc1c07ffc003800000000000000000000000000000000000000000000000000fffdffffffffff0000000000000000000000000000000000000000000000000031800018c003c0000000000000000000000000000000000000000000000000000000000003c3c0
  | 2, 7 => 0xc63020630303c000000000000000000000000000000000000000000000000000ffc01c7ffc03c700000000000000000000000000000000000000000000000000c631e0630303c0000000000000000000000000000000000000000000000000000001dd8000003f000000000000000000000000000000000000000000000000000001e1800000380000000000000000000000000000000000000000000000000039ce1f803c3c0700000000000000000000000000000000000000000000000000ffffff803c3c0700000000000000000000000000000000000000000000000000c631fd803c3fff
  | 2, 8 => 0x1c180003c3800000000000000000000000000000000000000000000000000003fff8003fc3f00000000000000000000000000000000000000000000000000318ddf98c0ffc700000000000000000000000000000000000000000000000000fffe227fffffc000000000000000000000000000000000000000000000000000c631ffe30303ff0000000000000000000000000000000000000000000000000000000000003c0000000000000000000000000000000000000000000000000000000000000003c000000000000000000000000000000000000000000000000000318ddf983cfc3f
  | 2, 9 => 0x1ff803c3fff00000000000000000000000000000000000000000000000000c631fc633f03ff00000000000000000000000000000000000000000000000000f7bc227bc3c3c000000000000000000000000000000000000000000000000000ffffffe30303ff00000000000000000000000000000000000000000000000000ce7200673f3c00000000000000000000000000000000000000000000000000003181c018fc03f800000000000000000000000000000000000000000000000000fffffffc03ffc000000000000000000000000000000000000000000000000000ffffff803c0007
  | 2, 10 => 0xfffe1e7fffffc70000000000000000000000000000000000000000000000000031be3e18c3c3c700000000000000000000000000000000000000000000000000c031dde03f3fff000000000000000000000000000000000000000000000000000032200003000000000000000000000000000000000000000000000000000000000022000003c000000000000000000000000000000000000000000000000000c63000633f3c0000000000000000000000000000000000000000000000000000ffc1ddfffc000700000000000000000000000000000000000000000000000000ffffc07ffffc38
  | 2, 11 => 0x3e220003c3c000000000000000000000000000000000000000000000000000f83fdc7c03fc3f00000000000000000000000000000000000000000000000000318ddf98c0c3ff00000000000000000000000000000000000000000000000000ffffe27fffc3f800000000000000000000000000000000000000000000000000fffe007fffffc000000000000000000000000000000000000000000000000000ffffff83c003c000000000000000000000000000000000000000000000000000ffffff803c3c00000000000000000000000000000000000000000000000000000031fd80033fff
  | 2, 12 => 0xffffff833c003800000000000000000000000000000000000000000000000000ffffff800003ff00000000000000000000000000000000000000000000000000fffffdffffffff00000000000000000000000000000000000000000000000000ffffffffc3c3f800000000000000000000000000000000000000000000000000ffffff803c3c3800000000000000000000000000000000000000000000000000fffe227fc3c3c000000000000000000000000000000000000000000000000000fffffe7fffffff00000000000000000000000000000000000000000000000000f83fddfc3ffc00
  | 2, 13 => 0x300c1c1800c00700000000000000000000000000000000000000000000000000c03000600303c000000000000000000000000000000000000000000000000000318c1e000003c000000000000000000000000000000000000000000000000000f83e007fc3ffc000000000000000000000000000000000000000000000000000fffffffbffffff00000000000000000000000000000000000000000000000000ffffffffc3c3ff0000000000000000000000000000000000000000000000000000000000003c3f0000000000000000000000000000000000000000000000000000001d803c3c07
  | 2, 14 => 0x33e180033c38
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5ad7ddad7d7c7f00000000000000000000000000000000000000000000000000529598294d4c3600000000000000000000000000000000000000000000000000003eee8003eedb00000000000000000000000000000000000000000000000000ffc1117ffc112400000000000000000000000000000000000000000000000000ffffff8020220000000000000000000000000000000000000000000000000000f83e88fc13fc9200000000000000000000000000000000000000000000000000b5ac7e5ac6c7cf000000000000000000000000000000000000000000000000004211c421090879
  | 0, 1 => 0x4211c42109087900000000000000000000000000000000000000000000000000e739e6738b8bf900000000000000000000000000000000000000000000000000ffffff8020220000000000000000000000000000000000000000000000000000ffc1117ffc112400000000000000000000000000000000000000000000000000f83e88fc13fc920000000000000000000000000000000000000000000000000010845c0844444f00000000000000000000000000000000000000000000000000ffffff8020220000000000000000000000000000000000000000000000000000f83e88fc13fc92
  | 0, 2 => 0xa52866528283c900000000000000000000000000000000000000000000000000a528225282838000000000000000000000000000000000000000000000000000a52866569293c900000000000000000000000000000000000000000000000000ef7ba3f7bbbbb00000000000000000000000000000000000000000000000000010845c0844444f0000000000000000000000000000000000000000000000000018c6198c74740600000000000000000000000000000000000000000000000000ffffffa1292a7900000000000000000000000000000000000000000000000000b5ac7e5ac6c7cf
  | 0, 3 => 0xad6a67d6b2b3c900000000000000000000000000000000000000000000000000ffffff8864664f0000000000000000000000000000000000000000000000000007c17703ec036d00000000000000000000000000000000000000000000000000e739e6738b8bf90000000000000000000000000000000000000000000000000000000056929180000000000000000000000000000000000000000000000000000000007fdfddff00000000000000000000000000000000000000000000000000e739e6738b8bf900000000000000000000000000000000000000000000000000ffffffa96d6e7f
  | 0, 4 => 0x18c6198c74740600000000000000000000000000000000000000000000000000ffffffad7d7e7f000000000000000000000000000000000000000000000000005ad7dda96d6c7f00000000000000000000000000000000000000000000000000ffff99fffffdb600000000000000000000000000000000000000000000000000ad6a67d6b2b3c900000000000000000000000000000000000000000000000000f83e88fc13fc9200000000000000000000000000000000000000000000000000ffc1117ffc112400000000000000000000000000000000000000000000000000ffffff80202200
  | 0, 5 => 0xffffff8020220000000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000ffffffdae6e7cf00000000000000000000000000000000000000000000000000b5ac7e5802c682000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f83e88fc13fc920000000000000000000000000000000000000000000000000007c17703ec036d00000000000000000000000000000000000000000000000000f83e88fc13fc92
  | 0, 6 => 0xf83e88fc13fc9200000000000000000000000000000000000000000000000000000000779b99b000000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000b5ac7e5ac6c7cf00000000000000000000000000000000000000000000000000e739e6738b8bf9000000000000000000000000000000000000000000000000000000007fdfddff00000000000000000000000000000000000000000000000000ffc1117ffc1124000000000000000000000000000000000000000000000000004a5381a5393830
  | 0, 7 => 0xf7bdfe7bcfcfff00000000000000000000000000000000000000000000000000ffc1117ffc112400000000000000000000000000000000000000000000000000fffffffbefefff00000000000000000000000000000000000000000000000000f83e88fc13fc920000000000000000000000000000000000000000000000000018c6198c747406000000000000000000000000000000000000000000000000005ad7ddad7d7c7f0000000000000000000000000000000000000000000000000018c6198c7474060000000000000000000000000000000000000000000000000007c17703ec036d
  | 0, 8 => 0xffc1117ffc112400000000000000000000000000000000000000000000000000f83e88fc13fc920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a5381a539383000000000000000000000000000000000000000000000000000fffffff12baaf900000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000ffc1117ffc112400000000000000000000000000000000000000000000000000b5ac7e5ac6c7cf
  | 0, 9 => 0xe73980738b89b000000000000000000000000000000000000000000000000000fffffffffc332400000000000000000000000000000000000000000000000000fffffffc33fe92000000000000000000000000000000000000000000000000005ad7ddad7c302400000000000000000000000000000000000000000000000000fd3eaafe93ff9200000000000000000000000000000000000000000000000000a528225002828000000000000000000000000000000000000000000000000000ffffffa1292a7900000000000000000000000000000000000000000000000000ffffffd2a2a380
  | 0, 10 => 0x5ad7dd8864644f00000000000000000000000000000000000000000000000000fffffff3ababf900000000000000000000000000000000000000000000000000e739e621090a7900000000000000000000000000000000000000000000000000b5ac7e5ac6c7cf00000000000000000000000000000000000000000000000000a528225282838000000000000000000000000000000000000000000000000000ffc1117ffc112400000000000000000000000000000000000000000000000000e739e6738b8bf900000000000000000000000000000000000000000000000000ff3feeff9bfffb
  | 0, 11 => 0xffffffa1292a3000000000000000000000000000000000000000000000000000ffffff8020220000000000000000000000000000000000000000000000000000bdee3bdef6f78600000000000000000000000000000000000000000000000000ffc1117ffc1124000000000000000000000000000000000000000000000000005ad7ddad7d7c7f00000000000000000000000000000000000000000000000000ffffff88646606000000000000000000000000000000000000000000000000000000007fdfddff0000000000000000000000000000000000000000000000000007c17703ec036d
  | 0, 12 => 0x1084180844440600000000000000000000000000000000000000000000000000e739e67388032000000000000000000000000000000000000000000000000000a528225282838000000000000000000000000000000000000000000000000000003eee8003eedb000000000000000000000000000000000000000000000000000000007fdfddff00000000000000000000000000000000000000000000000000ffffffd866e6cf000000000000000000000000000000000000000000000000005ad7dda129287900000000000000000000000000000000000000000000000000ef7ba380202200
  | 0, 13 => 0x5ad7ddad7d7c7f000000000000000000000000000000000000000000000000005ad799ad7d7c36000000000000000000000000000000000000000000000000005ad7ddad7d7c7f00000000000000000000000000000000000000000000000000f83e88fc13fc9200000000000000000000000000000000000000000000000000e739e6738b8bf90000000000000000000000000000000000000000000000000000c0110064000400000000000000000000000000000000000000000000000000a528225282838000000000000000000000000000000000000000000000000000bdee7fdef6f7cf
  | 0, 14 => 0xf7bdfe7bcfcfff000000000000000000000000000000000000000000000000000000005ed6d5cf0000000000000000000000000000000000000000000000000000000003cc016d00000000000000000000000000000000000000000000000000ffc1117ffc11240000000000000000000000000000000000000000000000000007c17703ec036d00000000000000000000000000000000000000000000000000ffc1117ffc112400000000000000000000000000000000000000000000000000ef7be7f7bbbbf90000000000000000000000000000000000000000000000000042118021090830
  | 0, 15 => 0xb5ac7e0844464f000000000000000000000000000000000000000000000000005295dc294d4c7f00000000000000000000000000000000000000000000000000bdee3bdef6f7860000000000000000000000000000000000000000000000000000000004101000000000000000000000000000000000000000000000000000005ad7ddad7d7c7f000000000000000000000000000000000000000000000000004a5381a539383000000000000000000000000000000000000000000000000000f8bedcfc57fcdf000000000000000000000000000000000000000000000000005ad1d52d7d187d
  | 1, 0 => 0xffffff80202200000000000000000000000000000000000000000000000000004a5381a539383000000000000000000000000000000000000000000000000000ef7be78020220000000000000000000000000000000000000000000000000000ffc1117ffc112400000000000000000000000000000000000000000000000000e739e6738b8bf9000000000000000000000000000000000000000000000000000842018430300000000000000000000000000000000000000000000000000000a5280052828180000000000000000000000000000000000000000000000000000000007fdfddff
  | 1, 1 => 0xa52822528283800000000000000000000000000000000000000000000000000018c6198c747406000000000000000000000000000000000000000000000000000000007fdfddff00000000000000000000000000000000000000000000000000ffffff8020220000000000000000000000000000000000000000000000000000e739e6738b8bf900000000000000000000000000000000000000000000000000ffc1117ffc112400000000000000000000000000000000000000000000000000f7bdfe7bcfcfff00000000000000000000000000000000000000000000000000ffc1557ffc116d
  | 1, 2 => 0xffd7ddfffd7d7f000000000000000000000000000000000000000000000000005ac1552d7c106d00000000000000000000000000000000000000000000000000f7bdfe7bcfcfff00000000000000000000000000000000000000000000000000ffffbb8020220000000000000000000000000000000000000000000000000000b5ac7e5ac6c7cf000000000000000000000000000000000000000000000000005ad7ddad7d7c7f000000000000000000000000000000000000000000000000005ad7ddad7d7c7f000000000000000000000000000000000000000000000000005ad7ddad7d7c7f
  | 1, 3 => 0xffffff80202200000000000000000000000000000000000000000000000000000000007fdfddff00000000000000000000000000000000000000000000000000bdee7f8020220000000000000000000000000000000000000000000000000000f83e88fc13fc92000000000000000000000000000000000000000000000000000000005282818000000000000000000000000000000000000000000000000000f83e88fc13fc9200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008420184303000
  | 1, 4 => 0x7c17703ec036d00000000000000000000000000000000000000000000000000f83eccfc13fcdb000000000000000000000000000000000000000000000000005ad799ad7d7c3600000000000000000000000000000000000000000000000000ffc1117ffc112400000000000000000000000000000000000000000000000000ffe9337ffe93a4000000000000000000000000000000000000000000000000005ad7ddad7d7c7f00000000000000000000000000000000000000000000000000fffffff3ababb000000000000000000000000000000000000000000000000000ffffff80202249
  | 1, 5 => 0xffffff8020224900000000000000000000000000000000000000000000000000ffffff8020220000000000000000000000000000000000000000000000000000b5ac7e5ac6c7cf0000000000000000000000000000000000000000000000000018c6198c74740600000000000000000000000000000000000000000000000000fffffffffef7ef00000000000000000000000000000000000000000000000000bdee3b802022000000000000000000000000000000000000000000000000000007c17703ec036d00000000000000000000000000000000000000000000000000ffffff80202200
  | 1, 6 => 0x3eaa8003ee9200000000000000000000000000000000000000000000000000ffffff8020220000000000000000000000000000000000000000000000000000ffffff8020220000000000000000000000000000000000000000000000000000ffffff8020220000000000000000000000000000000000000000000000000000b5ac7e5ac6c7cf00000000000000000000000000000000000000000000000000ffffffd2a2a38000000000000000000000000000000000000000000000000000a5282252800300000000000000000000000000000000000000000000000000005ad7ddad7d7c7f
  | 1, 7 => 0xffffffdae6e7cf00000000000000000000000000000000000000000000000000ffed7f7ffe93ed0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005ad7dd8c7474060000000000000000000000000000000000000000000000000000006600000249000000000000000000000000000000000000000000000000004a5381a539383000000000000000000000000000000000000000000000000000fdb8f67ed79bdd00000000000000000000000000000000000000000000000000ffffffffffffff
  | 1, 8 => 0xfa3fccfd1bfcfb00000000000000000000000000000000000000000000000000fffffff3a92b7900000000000000000000000000000000000000000000000000ffed7f7ffed7ef00000000000000000000000000000000000000000000000000b5ac185ac6c58600000000000000000000000000000000000000000000000000ffc55d7ffc556f00000000000000000000000000000000000000000000000000e739e6738b8bf90000000000000000000000000000000000000000000000000018c4190c74540600000000000000000000000000000000000000000000000000ef7be7f7bbbbf9
  | 1, 9 => 0x5ad7ddac317c1200000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000ffc5197ffc552600000000000000000000000000000000000000000000000000fffffffffd7f7f00000000000000000000000000000000000000000000000000ef7ba3f7bbbbb000000000000000000000000000000000000000000000000000e711c4738909790000000000000000000000000000000000000000000000000005002202800300
  | 1, 10 => 0xffff99ad7d7c36000000000000000000000000000000000000000000000000004a5381a538302000000000000000000000000000000000000000000000000000b52c6e5a82c7cb00000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000ffed7f7ffed7ef00000000000000000000000000000000000000000000000000faffddfd7ffcff00000000000000000000000000000000000000000000000000fdbefefed7ffdf00000000000000000000000000000000000000000000000000ffffffffffffff
  | 1, 11 => 0xffbffeffdfffff00000000000000000000000000000000000000000000000000ffffddfffffdff00000000000000000000000000000000000000000000000000ffd7ddfffd7d7f000000000000000000000000000000000000000000000000000000002519183000000000000000000000000000000000000000000000000000ffffffffffffb600000000000000000000000000000000000000000000000000ffe9777ffe93ed000000000000000000000000000000000000000000000000000006088000640200000000000000000000000000000000000000000000000000ffffffffffffff
  | 1, 12 => 0xffffffffffffff000000000000000000000000000000000000000000000000005a17ccad197c7b000000000000000000000000000000000000000000000000004a1380a519383000000000000000000000000000000000000000000000000000ffffffffbbfffb00000000000000000000000000000000000000000000000000bdee7fdef6f7cf00000000000000000000000000000000000000000000000000fff9f72d7d1a7d000000000000000000000000000000000000000000000000000000000c54540600000000000000000000000000000000000000000000000000ffffffffffbbfd
  | 1, 13 => 0xfdbefefed7ffdf00000000000000000000000000000000000000000000000000fff9d57fff99fd00000000000000000000000000000000000000000000000000fffffffd7ffeff000000000000000000000000000000000000000000000000000000000003ccdb00000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000fff9f77fff9bfd00000000000000000000000000000000000000000000000000ffe9337ffe93a400000000000000000000000000000000000000000000000000ffffff80202200
  | 1, 14 => 0x4900000000000000000000000000000000000000000000000000ffc1337ffc1324000000000000000000000000000000000000000000000000004a5381a539383000000000000000000000000000000000000000000000000000f8fe99fc77fc9600000000000000000000000000000000000000000000000000fa3f88fd1bfcb200000000000000000000000000000000000000000000000000ffc719fffc7526000000000000000000000000000000000000000000000000005ad799ad7d7c3600000000000000000000000000000000000000000000000000fffffffd3bfefb
  | 1, 15 => 0x5ac719ad7c742600000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000ffffffd2a2a3c900000000000000000000000000000000000000000000000000fffffffef7ffdf000000000000000000000000000000000000000000000000005ad5dd2d7d5c7f000000000000000000000000000000000000000000000000004a5381a1292830000000000000000000000000000000000000000000000000000000002519183000000000000000000000000000000000000000000000000000ffffffffffffff
  | 2, 0 => 0x5ac55d2d7c546f00000000000000000000000000000000000000000000000000fa7f89fd3bfcb2000000000000000000000000000000000000000000000000000241010128002000000000000000000000000000000000000000000000000000a5282252828380000000000000000000000000000000000000000000000000005ad7ddad7d7c7f00000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000ffffddfffffdff00000000000000000000000000000000000000000000000000ffffffffffffff
  | 2, 1 => 0x3aa28003aa9000000000000000000000000000000000000000000000000000e739e6528283c900000000000000000000000000000000000000000000000000ffe9337ffe93a400000000000000000000000000000000000000000000000000b5ac7e5ac6c7cf00000000000000000000000000000000000000000000000000b5ac7e5ac6c7cf00000000000000000000000000000000000000000000000000fffffffffc776f00000000000000000000000000000000000000000000000000ffffff8c74760600000000000000000000000000000000000000000000000000fffdff7fffdfff
  | 2, 2 => 0xa528225282838000000000000000000000000000000000000000000000000000ffffffffffffff0000000000000000000000000000000000000000000000000000004400000049000000000000000000000000000000000000000000000000004a53c5a539387900000000000000000000000000000000000000000000000000a52866528283c900000000000000000000000000000000000000000000000000b5ac7e5ac6c7cf00000000000000000000000000000000000000000000000000fd3eeefe93ffdb00000000000000000000000000000000000000000000000000faed5d7d7ed4ef
  | 2, 3 => 0x5ad7ddad7d387d000000000000000000000000000000000000000000000000005ad7ddad7d7c7f00000000000000000000000000000000000000000000000000f83e88fc13fc92000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffeb3ff9200000000000000000000000000000000000000000000000000ffbffeffdfffff000000000000000000000000000000000000000000000000004a5381a539383000000000000000000000000000000000000000000000000000ffed7f7ffc576f
  | 2, 4 => 0xfffffffbefefff000000000000000000000000000000000000000000000000005896dcac557c5f00000000000000000000000000000000000000000000000000a52e2ad282e78200000000000000000000000000000000000000000000000000ffffffd2a2a38000000000000000000000000000000000000000000000000000ffd391fffd393400000000000000000000000000000000000000000000000000ffffffffffffff0000000000000000000000000000000000000000000000000018c6198c74740600000000000000000000000000000000000000000000000000ffffffffffffff
  | 2, 5 => 0xfff9f77fff9bb400000000000000000000000000000000000000000000000000a528225282838000000000000000000000000000000000000000000000000000b5845c5ac4454f0000000000000000000000000000000000000000000000000000400100200000000000000000000000000000000000000000000000000000000000000001081000000000000000000000000000000000000000000000000000ffffffa5393a300000000000000000000000000000000000000000000000000018c6198c74740600000000000000000000000000000000000000000000000000ffffff80202200
  | 2, 6 => 0xe779e773ab8bf9000000000000000000000000000000000000000000000000005ad7ddad7d7c3600000000000000000000000000000000000000000000000000fff9f77fff9bfd00000000000000000000000000000000000000000000000000b5ac7e5ac6c7cf00000000000000000000000000000000000000000000000000ffd1d57ffd197d00000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000b5a8765ac683cd0000000000000000000000000000000000000000000000000000000000028080
  | 2, 7 => 0xe72922738a83a000000000000000000000000000000000000000000000000000ffed7f7ffed7ef00000000000000000000000000000000000000000000000000e739e652828380000000000000000000000000000000000000000000000000000000440000004900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018c6198c74740600000000000000000000000000000000000000000000000000ffffff8c74760600000000000000000000000000000000000000000000000000ffffffffffffff
  | 2, 8 => 0x1280800128100000000000000000000000000000000000000000000000000000168880016c1200000000000000000000000000000000000000000000000000fffffffef7ffdf00000000000000000000000000000000000000000000000000ffffbbffffffb600000000000000000000000000000000000000000000000000e739e6738b8bf9000000000000000000000000000000000000000000000000005816ccac117c5b00000000000000000000000000000000000000000000000000a528225282838000000000000000000000000000000000000000000000000000fffffffd7ffeff
  | 2, 9 => 0x5ad7ffad7d7e7f00000000000000000000000000000000000000000000000000fffdff7fffdfff00000000000000000000000000000000000000000000000000a528225282838000000000000000000000000000000000000000000000000000fffffffbefefff000000000000000000000000000000000000000000000000004a5381a539383000000000000000000000000000000000000000000000000000fff9f77fff9bfd00000000000000000000000000000000000000000000000000fffffffeb3ffdb00000000000000000000000000000000000000000000000000ffffffad7c766f
  | 2, 10 => 0xffffffffffffff00000000000000000000000000000000000000000000000000b5ac7e5ac6c7cf00000000000000000000000000000000000000000000000000ffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000220000020000000000000000000000000000000000000000000000000000ffff99fffffdb600000000000000000000000000000000000000000000000000ffd7ddfffc756f00000000000000000000000000000000000000000000000000ffffddfffffdff
  | 2, 11 => 0x28220002828000000000000000000000000000000000000000000000000000fabfdcfd5ffcff00000000000000000000000000000000000000000000000000fffffffbefefff00000000000000000000000000000000000000000000000000fff9f77fff9bfd00000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000ffffff82a0230000000000000000000000000000000000000000000000000000ffffffad7d7e3600000000000000000000000000000000000000000000000000003eee8003eedb
  | 2, 12 => 0xffffff8128222000000000000000000000000000000000000000000000000000ffffff8020224900000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000fffffff3ababf900000000000000000000000000000000000000000000000000ffffffa5393a3000000000000000000000000000000000000000000000000000a52866528283c900000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000faffddfd7ffcb6
  | 2, 13 => 0xb0ac5c5846c4cf00000000000000000000000000000000000000000000000000e538e672838bd900000000000000000000000000000000000000000000000000b5ac7e528283c900000000000000000000000000000000000000000000000000f83e88fe93fd9200000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000a52866528283c90000000000000000000000000000000000000000000000000000000000014c5b0000000000000000000000000000000000000000000000000018c65d8c74744f
  | 2, 14 => 0x128080012810
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 369 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 369 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 369 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 369 then wireAt i else 0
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
  | 5 => 22
  | 6 => 545
  | 7 => 1298
  | 8 => 297
  | 9 => 8
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xeb3f8bd6d3ed4a53d38df7ebc8373744c1571dbab3991710767bbec76d7b05bc619cd1a05e0ee3b74cb9adc847c492f2434d08e141909ef93ee1b2491ffc655e1dd47aea1a077bf21931a3ed193147740ca3b5de0c64472b
  | 6, 0 => 0xab111060a34a7db0a33c9650a1299a709fa4f0909d61b6709b104fc097bd7d1096daea40929baf608d7f62e08d38c9608115f4d0805f9750804782a08007da207d76952079652990790d2460720ad8c070bccb8070b6e2706e8e2c806e4120e06ded17406a0cd5e069db9e50682bf94061072300576c9250575f93105190d7004ab0cbb04978d5b0438fa7d03e97c2003d2bc5f03d201c103a9f64f03a9ed5e032e917203160e3802ed76e002e58f2b02d338cd02b63eae02b06b5e02927b050276619a0251cf7a02480164020eb59001d122d001864c95018336130143d971012452de00bf18a70090f8640084b00c005988590024af720017740d00063b19
  | 6, 1 => 0x183d5a6b17ba9f93173c46f816cab25b167b58e81658ec56163922ab160be5361603466915e6266715e4d57e15d9e10515b8806c15993f92158d7e831547b8bb15366d23151b48d315116dbf14cb843c14c746c7149a449b1461d1371447a38e14435bfc13fe5e0b13b9a7de13a100fa13138155129fea29128a575d126c23b31263f20b1206649d11d86e0811ac3f7d1123dc5510de114410c78171108dfb00107445581055145b0fb71aff0f080f9b0edf3f750eccb7400ea563de0e9fc0db0e556da20e4b9e190e33c7b90e2146200dc001ce0d8928540cdf040e0c9149740c340a220c1e936e0c0de3a70c0249c10be80e590bd9accf0b760dc10afd33ad
  | 6, 2 => 0x28ae58f3288899a1277075c0276560c127580c2e25f6d21c25b515bc258dd4282541ffda24fc96af243360aa2417a42e23f5ee3523ead85523d9945d23a8da94237b1fe7237601e32374b2842356c7972315db4222ed29aa22cc354022abcb4422256c1221f40ce021bc88db216e254621373a1e2039fdd72014b8841ff2102c1f5ea4701f29129f1f0c8bcc1ee09f6b1ec054711e5d01b71e2eccf81e06cafd1dca59811d4bb1b41cf976941cf8dd4c1c69b91f1c660f9a1c3edbed1bfa58ac1ba1ee721b8989a61b4d26fd1ae554351aace10f1aa18a8b1a97ec0a1a755d051a64cd631a223a0019e0fc16196ca7cb18fe57cb18d0e53c18917f94185ae160
  | 6, 3 => 0x3b5f91763af777873a9af2043a97d29a3a7cc81f3a45b9f13a290ebc3a1d59af39f7395239ec9a3e39cee14239b9eed639b487b639b2d81e39a6d15b396aa3ac390805553860a14c38375f26379a7acf3747122337465a0a3723f0623712eb95371275ec37110ded3708223c36e4a74e36499911364134b436287075358d181c34bd92e3347e7913339a36b6336b0968331a561132951f29325beb0132008a293083e64c2f7669fe2f63aa312ee5b6912edac6702ece18e22eab36602ea97e682e6a101f2dfa56b02d78d5f52d74dd322d4ed0932d254c882c05dd8b2b95bcd92b58ee472b4fd7bb2b444d022b4219552ab3b9702a98b59e2a836b2f298caa25
  | 6, 4 => 0x4e8a104e4e838fd64e695ed14e66e07c4e1594024d947f0c4d1ff2134cd555c24ca8e9834b0113f54a7955454a522a4349a48e5f494d6eaf48facd01484290cf4802432547a7018747989971474cc98446ab4d1c46949c7f4622d06e46179774456dfb87453591d2451a7cea4514342e44e3171544bc3b87449179a444561256439ca8dc438fc4a2433fda434293091942792c7f42655de9424b102241abbca84182607841814761411a290c40632bb74059996140410a5a3feecaf53f8a94b03f25fd303ef14cd93ead3a703ea1e5db3e94c0443e9155663e74c7453e4e12dd3d7b1e3a3d6e69073d45543c3d22d0e43d09a9933cc117773c5a5e5c3bcc4b8e
  | 6, 5 => 0x67ae2a06673895396701574566fd441266fae65966bf861a666d780766427f576623e6df661467a165fb1cae657e37b6653d59ad65333af3653036f864f83f646412729763eedb59635e23ba632c34926307a40662555491620c3fce617a307c60fbb544606905e65fd6f3aa5f513ba35f26e13f5f16df6a5ea19efc5e71f8f65d6eca4c5c6b9e195ba9e2845ae0380c5a12d7a2596a82475960f88459356f4c591f33c358a3698a5874e646581e6529581e0aa657d4ba1457090ffe566ce365565b554155f2918a55e20adb558bb07254fb75e5549d984f532e86e0532cafce51551b2050e013e250ca877f509a0cc14f4ae3854f2ff3c24ef111bc4ec31ab6
  | 6, 6 => 0x898ac03389410e5f892fa1388825b57d8781cbe387191cef85d6dadd84fccbd182f225d882064d658168ae018103242c80f382ad80274a767ff8f0637fb7d8ea7f5d02fb7f39b5777ef826717eea6f4e7eac1aee7e5f1b2a7e4fd77a7d8abf0b7d30fc317d165b897cb729807cb131b67ca423e57ab6d2f37a1a3cad7976ef1678aca76e77d65711772d50a87720ead276360b0a7582213274536dda73e2a07371ed9de17113bcff70b2846f7089f173706fc19e6ff14a9a6fd531076ecc84cc6e8b596f6e4d8bd16dce3ec56d601cda6d5d4dc16d293e1e6c8380f66c79dab26c20a5576b7abfd96a8f7ecd6a10d72669ee3e9369904ec968af7b6d689eda76
  | 6, 7 => 0xbe9d36e3bd53c5cfbbb7c15fb98347cab8fe78c3b8dd4cebb86ee11ab749d50ab4f1e756b2a00218b08fc139b03ee8f2afdfc9a8ad4fa0b0ad2c0b55aa9b5389aa4ba25eaa268faea82b5118a811ad5fa79c9d6da6768364a6428ec8a4c3d7bca3932204a296fa28a1df63dfa1ba0f55a18edf24a02eab3c9fa8567c9f6861d19eb63d339d8eef8d9d5c6c8c9cdd57e49c6f54319b27740c9af3624a9a2ce15199a9e4029819032597c47a5896dc14bf96b3ad4f9669206d965d1dac9389df11934f2dc49327da6292a96043927e36f2927cc259923784189180cfe591027ae3909d675b8f7d1bab8d30908c8c6edaa78c0b847c8bea21d78a87ae7689f5a011
  | 6, 8 => 0xf9c70b72efba4a12ef959e75ec6f887bec31097aeb01a236e9153832e803160be7e1b5c4e75e9919e7553bb5e707d935e6527f1ce43cc951e1f454f1e0a44614dd57959ddcc9e4eeda77d14bd666a11bd41e9489d061f1fecf994254cc68b3bfcb5b9707c96ab8b3c4e4357fc3248b03c2d474bfc25f196dc1c92910c19b6e3ac060a091
  | 7, 0 => 0x5dba0bf05d2cb9505ab6a770573298d056af0ba0567fa51055fb0270544cdf604fa6d9d04e70ca904d4175504d064d10499b2c1047e8d1504715e16046f3483046cf47e0429783903f53a5403ebf0ec03e863b503e0152903b92f8603a7a7ad039a82b703887dd8036514f10342ee7a03354fe40335143e02fbbdeb02e42d5302d3625402975820028e4848026419aa0253480f02463e47023de7c80229321f020343d901dfe0b301c0cf2f01be086c01a61b81019f51af019b811a018f91e4018e690b0183aeef01766d810129179e01271ba701189fc60118105d00f26ece00bd628100bcc889002f482700252651001c45a100161144001528ba0010041b
  | 7, 1 => 0xa4a18090a49c2db0a3a77c00a200d4a0a1c88f40a0eeb570a01adfb09f7460b09e0494209ca1cde09bde8e109a12a7f0993718c098a34cd097e4be1097a53e00971ca1b09646595095537f9094b9571094a91aa093db6800931d26309309eed090422d808cb9ce108bd92c0088ec9d5087d4564082b9e3d0828fed70814753608028ac807f8a01807e60fd707e5086e07cb813407c8d1c207983db6074e4c28074e33b207493bb1073325e0072330e4071ebcc606d133fa06c8af8106c6272f06b6b95906b4747606a471e50694c2350674bcee0672c3e80661f081065df0bb0630021d0618503a0614be9f0612365d05f6b71805eac08505e596b505e4af24
  | 7, 2 => 0xf8f22d10f7d0cdf0f747f2a0f713d840f250b2c0f232de10ef660410ef2837c0ed51c0e0ecd7e060eabbbcd0e7b5b730e68f5ce0e62c7b30e61175a0e41de8b0e3c2cda0e0b84730de1f81f0dcca99c0db9ad4e0daeef0b0d52fdb80d4b6ee40d31a8270d1a20270d16ec7b0d0fc52b0cd494d50cd3e9650cac17b70c9328990c76b2fc0c4d96010c38382b0c3239c80c2ff16d0c2d1daa0c26e5a30c1f09b30c1de1fe0c11c00d0c10da480bfd7e100bdf8fea0bac83940ba8a9e60b8bbf6b0b70e1e80b66943c0b5d6d290b56d81a0b54099e0b2d9dd90b2837460af1588d0ae4e73e0acc9fe20abd41fb0a9cd3050a75aa570a5db90d0a51d1c70a5133e1
  | 7, 3 => 0x154ef37815303b88151d51991511f02a14eee25d14dd730214d4f99914c746c714c25be714b7c4bd14a46d6214a31b91145be6f114445611140ddc3213f695b113f3fba013eef65413ec0a3313e81e5613e34d8013b4922613b478a2138eec7e135843f7134ffb8f13450253131968a613181fe31300569312e220cf1288b0461274662d125667471255565b1238304e1229b727122391de1218d9d311f546a611dfb0c711ac3450119a20571194d57e11848b151168de381149f222113c00b610f945ef10f31c5810ee709e10ab151e10987933108cbea210873aff106c5f9a106602d2104dd56b10494ce70ffd599a0fe704c20fe3bfab0fe10b760fb172a5
  | 7, 4 => 0x1af7262a1ae777391ae554351adb9ef91ac7ece01a8db47d1a7cb64b1a76b50e1a4bbb151a28899f1a2448241a0a201f19f1274919ed676819e4b47719d3606619c2d80519728323196926bf1929eff6191c880718f4e10a18da7e6718bc18ae18b98c2018b4aa2b189eabce187627b3185ae160184d71d417e0543f17d900ce17c2485d178e4e9e1783d36c1779933a1769b970176707ad172babbb1702826616f1fadc16c7550716c4ecbb16a0d74d169ad4dc169411ed168319a41682538b166975831658ec561656f99b161b607615f9d19d15ef008615e3d4b915c20c2115bf0bfb15b8d2ee15b01190159e41e5159c89ed159b56a6155737d015554fd0
  | 7, 5 => 0x210940e420fdc49f20fb4f1320e5768320cb0c8a20bd10b420aee6cc208cb3242059c65c20583cea2039fdd72014b8841fd8901f1fcadddc1fa102d01f90ec081f25c4b81ee037e11eb906901ea89fbe1e85d81f1e8569621e6e6ef41e69adb71e56cbc31e2098c81e0058df1de527be1de04d2a1dd9276e1dc7c5df1da432d71d9a85901d7fe65b1d7550671d2535041d2407091d1ff9bc1d1a31a91d134ea11d0d8e921d0c61251cf266f11cbc6c011ca711891ca1fc5c1c92106b1c91f0b51c54452b1c468f0a1c0377111c02e4e51bf318101bdc203c1bdb1f341bb8628c1b9b06e31b77905d1b7184981b67bfdb1b2f1de41b23c71b1b0c122d1b01564c
  | 7, 6 => 0x283f1c4d282ec36b281da14c2817f98f27e45fd127bfaf0527bf8f032794709c2787b39d27872db92730f4cd26e2372a26df5c39269d04852663c3e12613f6fd25cd4ba525c92d8825b7586925836aef257d279f2579079a25492096252f45e324d5ba0324c4815c24b28a942461748c2457de7a242a74e02422aaa324103ef623fa4a1723e95a4623cb2a4223a558352371f15e233bab092305e8be22f2b39022b12ef022afc1f522804cc52270d8e9225227cd2230b3e322272e9b2222d264220099e721d6d25821d2836121c06e8b218a64562185dc3721677a512161cccc2156469b214d3e85213fea01213ed207212bd5322125b1672118d8ca21125065
  | 7, 7 => 0x2ee11b4d2edd7aa82ecd445d2ea3657f2e80ed852e7580902e7449d82e5ab8872e46958b2e2cb24b2e1d68462e11824d2dfd8d012ddbe4da2d4d2e3b2d1e106a2d189d522d15dbf32d1399f12cfd4cb22cf45da32ceec5e32ceb381e2cd9d1a82cc994be2cc6b4a22cba5f7d2ca651be2c9c3fd02c60eef42c1be5ab2c05dd8b2bf2514b2b93415e2b55b7142b32a9b92b2a190d2aff1c0f2ad2a9b42aca669f2abf74ef2aa950482a9ac7da2a71ab6e2a18d0022a14a1692a0ae5db29e31ab929bfe79b2961a883292e66d9292d555f28e8dcd028e07b2128d62a6228d0b9a828c3a7c3289b7f932885da4d2880dc40287632fc28708577286eb3dd2841347c
  | 7, 8 => 0x35895b043578c84e3574f6883572de9c3564cd083545db6c35389f973509393734ea9d8534d1c21a34b3dda7348ee9a334647388342730a5340e40b1340c055d33f8bf9833c0d8fd33b2c29e33ac4949339bda72338c9ad2337098c0332b6cf032f5b1f632dfb21b32c69f3432adc48a328aacd032887c6f3276ea7c3217679231f3ad7631c427d731c32ec3318ad8e1313eddd2312ec51630fab30230ec4ec230dd2abe30da716d309c69a13092a0e2308f3f3f3074800e306461c73044b910302a880b2ff39f242fcef3112faa7f832fa75c792fa0d4092f9ebac62f98a1c82f775b232f6289282f3d7c162f27ccae2f27a1862f04aef82ef590472ee6a1a1
  | 7, 9 => 0x3c83af333c7eb0e93c7923253c771e663c6977bf3c5cd0913c33c6be3c05e1c63bfbc27a3bcc4b8e3b6671ed3b5254473b22fa393aefec363aca73853ac7142a3ac456db3a9deb413a99cd023a8e31643a8927f03a5731083a5377493a46f6ad3a1fbb533a12271c39e2597d39bb472c39737e13395f96ae394b5a233924d04338f9f1d038879a07387cf53238673a983865c14c385ed68b385be21d38495668382d8f77381d549c37f723b837c08b4037655348371be021370f03953705812c36f8386a36c497c636b4db0436727dff3664ee0d366071743628707536276dd1362670f835db239335d32ce835ac22d8359ae37e35907712358f846f358ad93f
  | 7, 10 => 0x44efaef644af6d2d448b58424488eff644637b7c43ec9f7343e12dec43a00a7f43662798433fa33f433b59b64328f2a343063dc342a809fe423f8f0e4226eed84222f01b41eec1fc41e2d43441deef1b41d34391417604ab4173da3e41588a4440ffb32940fd5c8940e7045440d54bdf40ba3bb34053abe3400633023fdd96333fd89f2f3fcfecc43fc6f07c3f96f1e83f5b35893f4469d73f36e8fe3ef2c9303eadf8b13e51fe3b3e4fe5173e3ebb453e354ada3e2a98cc3e2909bb3e24e9a83e209aba3e19f81b3e0301fa3dccbcab3dc8296e3da22b0c3d796e353d35d18c3d0ae1263d084ce73ceaa2313ccde6b33cc98e253cc314d03cb7623b3c887e7e
  | 7, 11 => 0x4f0819274ee29ddf4edb151c4ebdb7684e832a774e5aaf8b4e4532634e3c11704e31041e4e2ff7f04e1ede624d2885244d194e6b4cd1a6274cb7f0c94cacc4fc4ca0b7c64c9ad3b34c8b8f134c89535d4c35789e4c2e2dab4c1021324bfbeabe4bd380b74b9779ef4b5a26174b550f714acc8af24ac781234aac3dc34aa656694a6bdb904a0a944549d837ae49b03c2b49a0cb71498aeb90497e8ab74909972048bcadee48a15c3048a0c9da485d290d4816b57647b5fc0247989971478a6e5d477294e6471a06f246e757da46cfadf846b09930466217a946588d09463f6b22462ee2104625c7c745df76c645d1eda145b5059c459a7aba45361a9f45256a4c
  | 7, 12 => 0x5a5fdbb45a4c8fe45a3cffa55a1effc55a046b2659f313b859d88ff4594545ac58a7d39958845ced581d9ded5813abce57c46348577f457256fb2fd856ac9100569400235679d043563a3637563813515621370d55e7a0d655ca84545582580355676c7a55440dc2553eb09b550d954954f4926e54920a80548235c25466d4b0545e03ba541b76c253e05ed2539e25065396465d537f76e65372c9bb5359b3fb5321ec1752b8179652b235145250435052368d01522087b8520b52db51fe031651fb152a51db4f1a51cea8ce51c24eaa51ac9de2509cfade50816807506f73195047ce895047705c50429db5503e3f22502c43f8500d7a314fcc83ec4f47ef4c
  | 7, 13 => 0x66759eef664a2e4d664606fd65fdfdb165f1537665e5a9e965dd7ad365dc67c3655e0be16555e603655258d664ef0a7e64bb1a6864b7656c63a5592a6397fc726354dce762d8cb5d628562b16245d479623567bb622d0e0961b0ce8d61a5907460fd5a8260dd91ac60cfe67b60ce7e49609ba7106093a58e608f0109605ea9186013f4555fe1aeb85fcd3a315f4c913f5f0fe0325f00935f5ef22cfa5ecb72975eb20b5c5e7bfcba5e6ca64b5e2b0c335e0044cb5db7a25f5d470a605d017f515cb2738c5c8048ac5c52e2da5bd2e1685bb9c0fe5b212d615b1b4a615b04eb6c5aef23a75aedf30a5ab5abb15a9cf1fb5a910ab55a799ce85a69bac65a656b81
  | 7, 14 => 0x71541dde7124adf071155ac47108289170e8ab9670db175f70d1106770ac39d1708bef4e707dcbb8704b18026ff442ca6fec830e6fc727d96f658ee36f508a4a6f43ea976f1f7e7a6efc04706eb17b956e9604b16e74d7686e0368886d4cc7806cc833996c4a4ff06c383a706bee9c076bb6c94b6b7e56f36b78b4ba6b504f2a6afb3f026ae8dddb6ad97ffd6ad963c86ac4e77d6a10e98469f45ddb69c9e54d69c1909169bc6b26699d812669904ec9698f8f776986998d697e6e4569548d246941528868ff83c268fcf56368e057d568ddca6368bee2ec688509b667bd3c87679e3ab8679b211f67729a9d673d759c67103ec566c0728d668c78806684cbfb
  | 7, 15 => 0x80e3c6c68077f719806943d1805199b480458e7c7f6c93bd7f491f307f348d087f2619507f1a8fd67eeda02d7eed37017e9f37be7e9e811e7e6b005c7de629e77db0481d7d5b202e7cb55eb97cb3b30f7c2dd0197bde17317bac4d1a7b8acdea7b3759e07a9eb29b7a445da379c81d30798382f1796641d978ebe05e78e4f5a278db4aa87862d6897806e96477e5c57477c666a777993bb17786e695776a5daa768b955476883f0f76010ff075f001ec75a3370775a2edc77489853674391d8f7412504373de7fd073d2f70573a727dd736b23c9734c9f7672b04c0372a641717233e9a8721d4b767206812871ebea7c71e3fb2171d3a02871afb552715adeae
  | 7, 16 => 0x8d8425078d7aed198cd297818c76a0dc8c1589408c096b588bf682a68b9a7c8c8b4b26058b3b80918afb01a48ac1d3288aaa1a038aa94f158a224c2889f3be178997b88788c8f86088b6d63c88ad1ada888b0dc68869664f8838fbc38782d64e873c288b8738119c8726336287198e61870c485c86f9555e868c39b5865f7def864f2f86864345b386355d73861a5c8185cf5b4385c3ded685b1d8b38577d88585475d7585469580852cab0a8521cc8f85079a6384fccbd184d2c17584b1beab84a52c19848eec4d84574fee842e273183b31a7d8369a8098366508483490ab08328c4a28302b3d68265946381dbb5a8819c32b2819b4b088147aab080f41703
  | 7, 17 => 0x9deb9d439da9a9399da56a379d57fc609d3e8f329d185a189ca6e41b9ca61f269c926e6c9c31e4e49bea8a5f9bd7494f9bca85189bab3d6d9b5baa0a9ab8455a9a56ee569a1dcd2a9a158b9b99c9a773995d02aa9929f73198f5fe4c9804149497e4107297bda315969c8921962b57129603f29e95dce18f957c05e6952c8f21952c1b2794ffe11f94ad78179492ddb294603ffe93d89eaf93a98caf9323bdfe92ddd80692a93537925becf9924771119244de8392427637923b94a09231eb73922628d2920b519791cac90e919509529180cfe5900bf66b8ff96af68ff3586c8fab39728f98755c8ed6728c8ed3aa658ecc8e8d8e29d7d78db72a9c8d9af260
  | 7, 18 => 0xbbaadf54bb9f5d81bb067030ba2b822dba042ecbb9f6f76eb9ca7d3ab96455b7b93a9098b9114bf3b7fafb32b7f96484b7bc432ab7794bf6b749d50ab6cf96beb657f013b62fce1db57154edb533f09fb40748eeb3842a74b34b9406b345a3a5b2a00218b275c1e6b21cccbcb1918fb0b11cca9ab03b1c5fafbbda67af7e5c2daf359018af2022c0ae8466bdadb0dd5dad642a73a99d6bb8a987160ea927f774a888922ba862bd1da84a90f6a837e8f9a75add60a63de32ea5ef34eaa5d7242ea5904268a51841d6a50155e6a4234630a3f3bc78a3d38329a3a12717a304b735a2e072faa188a683a0eca533a0e18795a096c288a010042b9fa3366c9e672afb
  | 7, 19 => 0xe7253829e5f93c5de2b96760e278fb6ee0d36f7fe08a5211df604d6ade7f93e3de4dbcd2dcc9e4eedc5b1b28dc56894adc1cc0e6da5e734eda5c102cda2fd49dd9c9159dd7dd9946d69eb6ddd59f3e98d4f26931d4f171c4d4c51439d4138bfad39cc05ad35944dbd33e04d2d32414ffd2db6bbed24ac501d17fd6a4d10ba971d0f86a60d09297b6d00843b7cfed907acf06334fcdc8ba32cc2a050dcaf409afcac05273ca17292dc972257ac90b667ac87c4895c7cee8a8c6fe3e7cc677004bc61b1e54c2d474bfc1b1df49c18ac36bc124aa0ac0df4715c04efcebbfa61ebbbf1f539ebdfcbc5bbdb59ca2bd78731bbca06b93bc885194bbe6e79bbbcc96f0
  | 7, 20 => 0xff3d1588ff083ac1fd536d0dfcecae0dfcb0afc1fba0428cfb2be108f92dd199f535e655ef2c4c96eeb4623aee12c54dec6f887bec663512ec58a0dbec1d97a3ebd032e7eafe163c
  | 8, 0 => 0x17a485a0178028051742223f16ff67ae16c885cc167ebc1d1658ec56161ad83314f312d414c25be7147be17a14755aa7147387c8144456111439cce4133606d9131d3b5412fd05a512d88d1712b5374512a036a6126f593f12374acd122bc8a911f546a6117fcfcb116093e110bcd6ce109989db0f970d4b0eb2ba8a0e62c7b30db6ae630db3a33c0d2c2e290cd29d6b0cc838990c5bdf350b8daa5b0b8bbf6b0b203b970b15b62809efeca50970372308cb2a3507f0d0240790ca2a07852a5a075d3abb07540f0806940e5505c078cc05a02dba0499b2c10451cc9a0426a5410402104d03e5727602c7e1c60253480f020fff7e019bcd0d01737d88011dc737
  | 8, 1 => 0x375c328c36209e1535db239335a83339358f846f3578c84e32db8bcc327c9e7a30b17a1b30a94148307f0a653069bd2d2d7c3bfb2d6782ad2aa950482a5066c52990644b293de185292c0d972900b4f727819342276f815f25e008592547379b25029ba3249d63ef24923197248349f2242a74e0241a19e723fc0e4423d4986c23937e852358f6eb22f2b390226d9e5f2238b79e2232fccd21d460ea21a9023c212bd5322039fdd71feab86f1f96edc61dbf2e791da0f8bb1d43fbd41d291e511d22f2e51c91f0b51c3bd1d81c02e4e51b9b06e31a6beff41a51558f1a4426601a3039c419959b0d1983ef5b19570811189246be1867ad141803566017c02815
  | 8, 2 => 0x613185056091d2585ebd6c475e6214035dfdbd4f5d017f515c5597f65bf8a09c5bcd8fcd5b7badac5ab5abb15a9a33625a910ab5595bb8d457c4634856cff38d56a65876567ab1f45619d07f55e7a0d65516b86d526f455b52377d0751bfab7251a2f1b55111b38450c1bb7d50ba5f8b4f4e6d214f01e97c4e31041e4cfebf194a93910d49dfd619490e14d7482cc71147aec13b479295b946d95771455fb1d04433319843fdcee442a809fe424b4c7341cd32dd41a234a6412582f040fd5c8940f62fdf409e34a43fe16c1f3fd242ec3f1911403ef2c9303da3a9703d9f9c853d9cd9ed3d7b1e3a3d0bb5b13aa5adab3a4a87f9392a12193889bf723860df7e
  | 8, 3 => 0x99f9d8c39941b916991cda3d98a7fe4396f519d996608734958aec4594ffe11f94dbd1b49492ddb293080b4c9150519690943691902d5b0c8ff96af68f9730f68d8425078cb80d3c89941c668911bc2488c3fb85861a5c8185cf5b4385a3bc0f855c728483974926836cb1a68302b3d681a2fbbd816c4ed880067e947fbb0c1d7e67abc27d57e2b57c40e7c27b7c8fb07af98ef179ff8fe979fc07f676e1ad9c76b73a4775a337077596bf2d745985b3742c1b036f321f156f1f7e7a6ce0bd3b6cd46e566bf2d3266b58cb236ad542766a75398c69904ec969415288690b81846608c413655e0be164bb1a6863e033f763716914621b7fc5620d6f8d61b0ce8d
  | 8, 4 => 0xfe09dc14f6b22f67f303e5cdee9a4055ee12c54dec663512e6527f1ce3a3bb46ddce86eedc5b1b28dabcacbbda8a437ada5e734ed963f390d676da41d48d31c6d23eabb7cca5cfb7cb884e68c7b80108c77d5d96c169a7a0bd95ab3dba11faf3b7ba7b55b5bdd37bb40748eeb03b1c5facd99b96ab8e1314a7420870a6ea9da8a4234630a304b735a26835d3a0e187959cee05e09c26fc249bea8a5f9bca85189ba44aeb
  | 9, 0 => 0xa0e187958ff96af68302b3d64e31041e46d957711957081117a485a0167ebc1d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x10000043412200000004340e200000000000000600000000000010000000000001000000090d20000000000000010000000000004000000000000100000000000040000000000001000000090d200000000190d2030000000000005000000000000400000000000010000000000002000000000000300000000000000000000000001000004340a200
  | 6, 0 => 0x190d20000000000000030000000000002000000090d2030000000000005000000180220000000001051020000021484203000002144820700000510c9200000000181220000000214842000000020081200000000000000100000000000000000000000003000005108120700000000000030000000000000000000000000500000000000090000000000001000003540220300000150812000000000000002000000380a207000000000000000000200812000000001802207000000000000300000000000060000045081200
  | 6, 1 => 0x6000001004120700000200812000000000000002000000480220000000000061030000035081200000000000000200000000000010000000000002000000281220300000028c9200000005108d200000000000000100000009092000000000000006000000000000500000510c9203000000000000100000000000050000000000002000002148420300000018c52000000000000006000000000000600000500c9200000000000000700000000000050000002081200000005204120000000000000050000000000002
  | 6, 2 => 0x600000500c520300000000000010000000000005000005304120300000000000010000000000005000000180220700000000000010000004884207000000480620300000000000050000000000002000000104120300000000000060000010041203000000000000000000000000050000000000000000000080e20300000000000010000000000006000000090d20000000450c92000000000000006000001040a203000000000000700000000000090000045440203000000000000100000019052030000000000004
  | 6, 3 => 0x70000003806203000000000000400000000000010000000000002000000000000700000510812000000000000007000000281220300000200812070000000000000000000000000400000000000010000000880207000002108520000000000000020000000000003000003500220000000314c420300000000000010000000000007000004100e200000000080a200000000290d20300000000c810300000000000060000000000001000000000000100000454c8203000003508120000000520412070000000000000
  | 6, 4 => 0x100000200812000000000000004000005004d203000000000000600000038022030000000000002000000280e20300000350052000000000000001000001044020300000000000010000000000001000000000000600000454082000000000000006000003504120700000000000010000015081203000000380a200000000380220700000000000060000002802200000005100920300000350812070000000000001000005300920700000038062030000021085200000000000000500000018022000000000002103
  | 6, 5 => 0x9000000480e203000000000000200000250062070000000000003000000484120300000424062030000000000005000004540820000000000000070000045404203000000000000500000520412070000000000004000003140a20000000000000060000000000001000000000000600000000000090000000000002000000000000500000204802030000000000001000003241220000000000000010000000000001000000000000100000000000020000000000001000000000000000000000021070000000806200
  | 6, 6 => 0x38122000000051081200000000000000400000000000010000000000009000000000000400000048812070000010402203000000000000200000500c5200000005100920700000000000030000000000002000000000000500000324122030000000000003000000000000300000038412030000021085207000004110520300000000000050000000000000000000000000000000000000010000000000003000000000210300000000000010000000000006000000381220300000454c820000000000000040000000000006
  | 6, 7 => 0x70000000000001000000480220000000424062030000000000007000000000000000000000000040000000000008000000000000900000000000030000000000006000001040220700000434122000000021085200000000000000100000204062070000000000004000004504120300000000000020000000812200000000080e20000000450812000000051009207000000000000200000520c5200000003508120300000000000040000000000006000000000000100000000000000000000000000000003140e203
  | 6, 8 => 0x350812070000000000003000000000000400000350812000000053041207000000000000600000048062070000000000004000000480a2070000020406200000005204120000000000000020000000000000000000000000900000000000090000001905203000000380220700000008c42030000000000002000004548020000000500c920000000510812030000000000001000000010d10300000000000030000020480200000000000000400000210852070000034406207000000480e20000000450812030000000806207
  | 6, 9 => 0x3000000480e203000000000000400000000000040000020480200000002048020700000000000090000000000004000004548020000000454802030000000000004000000000000700000000000020000000000000000000080a2070000000000006000000280620000000000000050000000002103000003508120300000500c52000000000105106000000000000300000000000010000000000004000000000000100000038062000000000000008000002148420700000000000080000000000001000001540a207
  | 6, 10 => 0x90d2000000000000005000000000000100000000000030000000000007000000000000700000000000010000000000004000004140e20000000000000090000000000002000000000000200000350412030000000000001000000000000100000314c42000000002881207000001004120000000000000030000045081200000004504d20300000000000060000010404207000000180220000000210852070000000000008000000000000100000350812000000000000002000000000000400000000000070000045005200
  | 6, 11 => 0x280620700000000000050000000000008000004340220700000000000060000004802207000000000000100000028022030000000000000000000180220300000000000010000000000001000000280620300000000000040000004840207000000000000700000104062070000000000002000000381220700000204022070000001005203000004508120300000540812070000000000009000004340e203000000000000500000000000090000000000001000000000000500000000000010000010440207000002040a200
  | 6, 12 => 0x20000041412200000000000000200000028062000000010402203000000000000400000000000060000000000002000000000000600000000000010000051081200000003508120700000000000050000000000002000000200920700000000000050000000000000000000000000200000018022070000000000007000000000000600000000000040000015081203000000000000600000000000050000000000004000000000000300000310c52000000000848207000000000000000000520412070000002806203
  | 6, 13 => 0x10000002840207000000380220000000210852000000003806203000000190d2000000000806203000000181220000000000000040000045081203000001040a207000000000000200000000000070000000000000000004110520300000450022030000000000000000000000000200000324022030000021484207000000090d2030000000000003000000000000100000000000010000002881200000005200520300000000000050000000000001000000480620700000000000010000000000001
  | 6, 14 => 0x280620700000300c1200000002540620700000048022030000000000004000002008120700000000000070000000000006000000000000100000000000010000000000004000000000000100000214482070000000000007000004540220000000454c8200000001004120700000000000040000000002107000000090520300000500c52000000051081207000000000a103000000000000100000000000030000000080107000003540220700000000000060000000806207000003140a20000000000000060000000812200
  | 6, 15 => 0x454802000000000000006000000000000100000038122070000035002207000000000000100000000000070000002806200000000000000200000000021070000000000001000000180e200000000000000100000520412030000000000001000000000000300000000000020000000000001000000000000400000000000020000000000004000000280620700000000000010000000000000000000000000100000520412000000000000004000000000000000000000000010000000000003000001500a2070000000000006
  | 6, 16 => 0x100000000000030000000000007000000000000000000000000010000002806200000000000000100000000000010000000000006000002504120700000038122000000000000007000000000000700000000000040000034412207000000000000700000000000070000000000001000000190d200000000380220300000008062070000002802207000000000000200000500c520300000000000070000000000000000000000000200000008062070000000000001000000000000300000000000000000000000006
  | 6, 17 => 0x4
  | 7, 0 => 0x45406207000000000000100000510812070000000000000000000001210300000000000040000003802207000000000000000000000061030000000006100000000010d1000000000000002000000000a1000000000002103000000004010300000000000060000000000005000000000000700000000000010000000081100000000000a10000000000000030000000041103000000000000100000000121070000000006107000000000e10300000000000000000000000002000000080a2000000000012107
  | 7, 1 => 0x10000000080100000000480a20300000000021000000000002100000000000e1000000052041200000000000210000000001051070000000000004000000004010700000000121030000000006107000000000a100000000001210300000000000080000000000000000000000a1000000000000005000000000a107000000000810700000000000060000000000003000000080a203000000000000100000000801000000025402207000000010d100000000000a103000000010110000000000000000000000000001
  | 7, 2 => 0xe10300000000000030000000080103000000000000600000000061070000000000006000000480a20300000000c910000000000851070000000041100000000001210700000000c51030000000006107000000480a200000000000000200000000c4103000000000a103000000000000200000000000080000002806207000000080a20000000000061000000000000001000000000000700000000000000000000006107000000000000100000200812030000002802200000000000000100000001051000000000000001
  | 7, 3 => 0x81107000000000e103000000088520300000000121030000000041107000000000000100000048022000000000000000000000000000100000000000070000000000004000000000610000000000021030000000000002000000010d10000000001011030000000006100000000000000600000000000050000000000001000000000000100000000000030000000000006000000000e100000000500a20000000001091030000000000001000000290d2000000000000007000000000000200000210852000000000012107
  | 7, 4 => 0x6100000000008110700000001011000000000000006000000000000100000001091030000000084100000000000000600000008c120300000000000070000000084100000000010d100000000000000500000000401000000000008107000000000a107000000000a10700000000021070000000000007000000000000200000200812070000000000001000000001210700000001051030000000000004000003140a200000000008410700000048022000000000000001000000480e20300000048022030000000002107
  | 7, 5 => 0xc110300000000000000000000041100000000000000400000000c9100000000000610700000000000070000000105103000000000e100000000000a10000000000000090000000000007000000000a10300000000061000000000000007000000000610700000000000040000000000006000000000610300000000411030000000000008000000380a2030000000041107000000000210700000000841070000000081103000000000510300000000000010000000084103000000000e10300000000000030000000000000
  | 7, 6 => 0x52041203000000380220300000000000070000003901203000000000e10300000000000070000000006103000000000000600000000811070000000000002000000000a1030000000084107000000000a103000000010d10000000018412030000000080107000000000a1030000045480200000000000000200000000061030000000000007000000380a203000000000000300000000021000000000002107000000000000300000001091070000000000000000000000000500000000000030000000000003
  | 7, 7 => 0x210000000001001030000002880200000000000000200000000d110700000000000060000000000002000000000000700000000061000000005006207000000000000500000000021070000010041207000000000610000000000811070000000000007000000000a10700000000000000000000040107000000010410000000000000060000000000003000000000210300000000021000000000000005000000000000300000000000010000000000002000000000a10000000000081070000000000002000000180a203
  | 7, 8 => 0x481000000000000001000000000a1030000021085200000000080a20000000038062000000000000004000003140a2070000000000006000000000000400000000000040000000085103000000000000000000000000020000000000003000000001210300000500c52000000000000007000000000000000000000000010000000000001000000000000100000000061000000000000003000000280220700000000000000000000000001000003241220300000000000030000000000006000000009110700000000c9100
  | 7, 9 => 0x81000000000002107000000000a103000000000a10300000510c9203000000288020700000000000020000000002103000005108120300000000000020000000049100000000381220700000000411030000004802200000000000000200000000c11000000000081100000000004010000000000021000000000000001000000480e20000000000021070000000084103000000000000600000000801070000000000006000000000000100000000401030000000002103000000000000000000001051070000000000003
  | 7, 10 => 0x60000004802203000000000000000000000c810000000510812030000000000001000000000e107000000000000600000000121030000000081103000000010d10000000000000040000000002100000000000e10000000000021000000000000007000000000210700000000d11070000000012103000000000a1000000000000001000000000000000000000000060000000000003000000000210700000000121000000051081200000000080a200000000000a103000002500220300000210852030000000000004
  | 7, 11 => 0x2101220700000000c91000000000000003000000010d10700000001011030000000080100000000000000100000000c8107000000000000400000520412000000000000000000000000210700000000000050000000085107000000010d10700000000c01070000000000007000000000a1070000000040103000000280e200000000000e1030000000000007000000010810300000000000060000000012100000000000000700000000000020000045480203000000010d1000000021085200000000000e100000001540a200
  | 7, 12 => 0x810000000000021030000000000001000000000000300000000811000000020081203000002100e2000000000002107000000390520000000000021030000000000002000000000000700000000481030000000000006000000384120000000000000020000000085100000000000e100000000000a1030000000002107000000180a20700000038852070000000012107000000381220700000000000010000015002207000000000000000000000000010000000000000000000000000600000038062070000000806207
  | 7, 13 => 0x1004120000000000121070000000080100000000188420700000000c8107000000010d103000000000a10300000001001000000000000007000000480e20300000008c12070000045402203000000010d100000000000d10300000001091030000020081203000000000000300000350412070000002806200000000380220300000000000010000000000001000000000a107000000000000500000000000010000000000000000000000000600000200812000000000040103000000000000300000001051000000000000006
  | 7, 14 => 0x200000000401030000000000006000000000000200000000000030000000002100000000000a103000000000d107000000000210300000000021070000000084107000000001210000000000000070000001884200000000000000400000000d11070000001905200000004540a203000000000000200000001051000000000000006000000000000200000000000060000000000006000001500a2070000000000006000000000000700000000000070000000006107000000380620700000000000020000000012103
  | 7, 15 => 0x300000000000010000000080107000000000000700000414022070000000000000000000000000300000000000000000000000003000001040a2030000000909203000000000000600000000c510300000048812070000045440203000000010d10300000001091000000000000003000000000000600000000121070000000000003000000000000000000000041000000000002103000000000000500000000c1100000000000000400000000000020000000000003000000480620300000000000030000000000000
  | 7, 16 => 0x1210300000000c910000000000021070000000000001000000000000600000210852070000001901207000000010510300000000000010000000000002000000000e1070000000000006000000090d20700000000000020000000000000000000000e10300000000c410300000000000040000000000004000000000000700000000000010000000006103000000001210700000000000060000020002203000000540a20300000000061070000000000003000000000a107000000010d10300000048802000000001802203
  | 7, 17 => 0x300000038852000000000048103000000000000000000018122070000000012100000000000000700000204062070000000000003000000001210300000000021070000003806203000000000e10000000454022070000000006107000000000000300000000000070000000000001000000000610700000000801070000004881200000000000e103000002108520000000000c510300000000000020000000006100000000000000700000000c1107000000000000600000000000040000000000001
  | 7, 18 => 0x80620300000000061030000000006107000000008110000000018c5203000004548020000000000000020000000000000000000380a20700000000000000000000006100000000000000300000000000020000000012107000000004810700000324122070000000006107000000000000600000000000010000020402203000000000000100000038402000000000000000000000000000600000000000020000000012100000000010910000000000000030000000085103000000000000700000000000070000045480200
  | 7, 19 => 0x1885200000000000000700000000000020000000085103000000388020700000000021070000000000002000000001210000000000491070000000006107000000280620000000000000000000000006103000000000000300000000021000000000000002000000000000700000000000000000000006100000000010110000000000c5107000000000a107000000010d10000000000000020000000806200000000000000600000000c110700000404062000000000000001000000000e10300000000121070000000000000
  | 7, 20 => 0x85103000000004d10300000000000030000000002103000001500a2000000045480200000000000210700000000000030000000000004000000000210700000000061070000000000000000000004010700000000061070000000104103000000000000700000000c11070000000080100000000280220700000000021000000000000003000000000000700000000000060000000002103000000000e103000000000a1030000000109107000000000000600000000000010000000000005000000000e1030000000000001
  | 7, 21 => 0x60000000000002000000004010700000000000060000000105100000000000000400000104022070000000002100000000180e2070000000012100000000000000300000000000060000052041200000000000a10000000000000050000000080103000000000610000000001011000000000000006000000000000200000000000030000000002103000000000000800000000021000000000000005000000000000700000350812000000000000001000000000210000000000491000000000002107000000000e100
  | 7, 22 => 0xc810300000354062030000000104100000000000000300000000c010300000000000000000000000001000000000000300000000000060000000000006000000000000900000028062030000000000007000000010910000000000021030000000101100000000000000100000000c110300000000000010000000000007000004140a200000000000000300000000000020000000000008000000010810300000000021070000052041203000000000a1030000000002103000002108520000000000000070000000004107
  | 7, 23 => 0x2000000000000100000000000050000003802200000000000000300000000851000000000002107000000000a1000000000100103000000480e20000000000841030000000000003000000000000300000000c41030000000000005000000001210000000018c12000000000000001000000000000700000000000010000000000007000000000a1070000000084107000000000210000000000841030000000000006000000001210300000000000030000000000006000000010110700000000000040000051081207
  | 7, 24 => 0x10910300000000000010000000000006000000000a10700000200812070000000000000000000000a10000000000061030000000000003000000004010300000000c11000000000008100000000480a20700000000000030000000006100000005108120700000000000030000002881207000000000000000000000121000000000000002000000000a107000000000610300000000c110000000000000010000000000009000000000810700000000021030000000040107000000000000000000000000070000000000006
  | 7, 25 => 0x1000a200000000000000200000000000070000000081107000000000000100000000000030000000000006000000180a207000000000000300000000481070000000000004000000000a103000000000210000000000000060000000000000000000008110000000000000060000000000007000000000000700000000000070000000000002000000000000700000000061070000000000006000001204920700000000841070000004806200000000180e2000000045480200000000000000700000000000010000000006107
  | 7, 26 => 0x210300000000000020000000000007000000000000700000000000000000000000008000000000000400000000000040000000000007000000000610000000000c5103000000010d1030000000000006000000000610000000000401000000000000007000000000210300000028122000000000000002000000000000000000000000090000000002107000000000a10700000028c920700000038062000000020081207000000000000300000038022030000000002103000000000000600000000000070000000901203
  | 7, 27 => 0x6000000004010000000000851070000000000006000000000210000000100412000000032402203000000000000400000000061000000000002107000000000000300000000021070000000002103000000000e100000000000a107000000000000300000000000060000000012100000000000e1000000004802207000000480620300000000061030000000000003000000000000400000000841030000021012200000000000000700000000000040000000000001000000000000100000000021000000000000005
  | 7, 28 => 0x101103000000000000000000000000010000000000002000000000e10000000000000020000000006100000000000000400000008852070000002806200000000480220700000000000000000000012100000000000000300000000000030000000806207000000000a107000000000a10300000000841030000000048107000000001210700000100412030000000000003000000000000100000000000010000000002107000002008120300000000061000000000041107000000000000500000000021000000000008103
  | 7, 29 => 0x480220700000000021070000000000006000001540a207000000480220000000000000040000000000001000000080620700000000481070000000000000000004504120300000000000070000000006107000000390120700000000000010000000012103000000180a2070000000000007000000000a10000000000000020000000002100000002108520000000000021070000000002103000000000000400000000000060000000000001000000000000700000000021000000000080107000000000610300000000c1100
  | 7, 30 => 0x210700000008062070000000000002000000000000800000038022030000000012100000000000000400000000000040000000109107000000000000700000000000020000000085107000000000210700000000000010000000000006000000000a10700000038122070000000000005000000000000200000000c9100000000000000700000048852000000000000000000000090d20000000000000000000000000004000000000000600000000121030000000006103000000000610000000048022030000000002100
  | 7, 31 => 0x10d1030000000105103000000080a207000000000a1030000000000001000000280620000000000000020000000012107000000281220300000000c910000000000c1103000000000e103000000000210700000000021030000000006100000000010d10300000000851070000000000007000000010110000000520412070000000006103000000008010700000000021030000000000001000000000000600000038022030000000000002000000010d1070000000000007000000000610000000000121000000000002100
  | 7, 32 => 0x6000000000610700000000c41070000000002100000000000000300000000121070000000002107000000000210000000000000050000000002103000000000000200000000000020000000000006000000000210300000000000020000000006107000002000220700000000000020000000000001000000000a100000000000a10300000048c120000000000000010000000006107000000000000500000000000000000000000001000000000000700000000000010000000002103000000010d1030000052041207
  | 7, 33 => 0x121030000000002100000000000610700000000000020000000048100000000000610700000000c010700000000841030000000000005000000000000600000000000020000000000001000000010d10000000000000040000000085107000000000000600000000000010000000002100000000000610000000000000000000000101107000000000a10300000000841030000000000004000001000a207000000000e100000000008010700000000000010000000009107000000000000100000000121070000000002107
  | 7, 34 => 0x100000000000070000000000001000000000610700000000401070000000000002000000001210700000000021000000000084107000000000000600000000000040000000000005000000000000600000000000060000000000007000000540a207000000000e103000000010010000000000021000000000000006000000000a10300000000000060000000000003000000000a10700000000000040000000000001000000000000200000000021070000000009107000000000000400000000021070000000006107
  | 7, 35 => 0x210700000210852070000000000006000000000a1070000000000004000000000e1000000000000003000000000000700000048022070000000000007000000000610700000000000010000000002100000000000000600000000000060000000006107000000000510300000000000040000000000006000000000000400000000c110300000000000000000000012103000000000000100000000000010000000000006000000000000200000000021070000000049107000000000000200000000000070000000000007
  | 7, 36 => 0x1000002100220700000000c91030000000000005000000000000400000000000030000043406207000000000e100000000008510000000000061070000000806203000000000000600000000000070000000000004000000001210000000000000040000045480200000000000e10300000210852070000000000000000000000610700000100412070000000806207000000000e100000000000000400000000000060000000101107000000000000700000000481070000000000001000000000e1030000000000005
  | 7, 37 => 0x600000000121000000000000007000000000000600000000000060000000000004000000000a107000000000000700000000000000000000000005000000000000700000000c910000000000000070000000085107000000000610300000000000070000000000001000000000000700000000000010000000012100000000000000000000000000000000000000001000002540220300000000021070000000006107000000000000100000000000010000021002200000000000000300000000000050000000002107
  | 7, 38 => 0x50000000084107000000280620000000000021070000000000007000000000e10000000038022000000000000002000000010d10700000000c01000000000084107000000000000400000000000070000000000004000000000000700000000d1107000000000000600000000021070000000084107000000000a107000000000610700000000021070000000085100000000000000200000000d11070000035402200000000000210700000000000020000020081207000000000000700000000021030000000000004
  | 7, 39 => 0x30000000000001000000188520700000000c01030000000002107000000000210000000000811070000000000006000000000610700000000000070000000000000000000004110700000000801070000000000007000000000000100000000000060000000000006000000000000500000000021070000000000006000000000000200000000000090000000080107000000010d1070000000000002000000000000400000000000070000000000000000000000000200000000000000000000000007000000000a107
  | 7, 40 => 0x280620700000000000060000000000001000000000000100000001011000000000006107000000000210700000000000010000000000004000000004010700000000000010000000012103000000000000700000000021000000000000006000000000210700000210852070000051081207
  | 8, 0 => 0xe100000000008110700000000c9107000000010510300000001091030000000000006000000000a10700000000000000000000105100000000010510300000000c1103000000010110700000000c910000000000c910300000000121000000000000004000000000e1000000000000007000000000210700000000000030000000006107000000000000000000000000000000000000000000000010d100000000000000300000000000000000000041100000000000000000000001011070000000000000
  | 8, 1 => 0x3000000004110000000000000020000000000003000000000000300000000000070000000000003000000004110300000000061000000000012103000000000a107000000000000300000000061000000000041103000000010d10000000000000030000000000001000000000000700000000000030000000085100000000000610300000000000000000000000007000000000610300000000000000000000041100000000000610000000000000050000000006103000000010d1030000000006100
  | 8, 2 => 0x105107000000000000300000000021070000000000001000000008410700000000000070000000040107000000000a1070000000000000000000000000000000000000060000000049103000000000000300000000c91000000000000007000000000000500000000c910000000000000070000000105107000000000a10000000000021070000000000002000000000a10700000000061000000000000007000000010d100000000000000000000000000030000000000003000000000000200000000000010000000041100
  | 8, 3 => 0x30000000000001000000001210000000000021030000000000007000000000000300000000021000000000000000000000000000000000000000000000000085107000000000000700000000c5107000000000e107000000000210700000000000090000000084107000000008010700000000401070000000000007000000000000100000000000040000000000000000000000000000000000000070000000085107000000008110700000000c11070000000000003000000000000000000000801030000000000001
  | 8, 4 => 0x300000000000000000000000007000000000000000000000000000000000000007000000000000700000000c510300000000000070000000080103000000000a100000000008010000000000000000000000000007000000008010300000000000070000000085100000000010910300000000000070000000002103000000000000700000000000030000000000006000000008110000000000c11000000000000003000000010910000000000000040000000000007000000010d10700000000000070000000000004
  | 8, 5 => 0x2100000000010d10300000000000030000000084100000000004010000000000000070000000000009000000010110300000000000070000000101107000000000000300000000c910000000000021030000000000003000000000210000000000000060000000085100000000000a10000000000000040000000000007000000000000000000000000070000000000000000000010510300000001011030000000000003000000000e10300000000021070000000041107000000010110000000000000070000000000007
  | 8, 6 => 0x8510000000001011000000000084107000000000000300000000000070000000000000000000000e1000000000002100000000000000300000000021070000000000001000000000a1070000000081107000000000000100000000000070000000000007000000008110700000000c11000000000048103000000000000300000000000070000000000000000000000a10700000000000030000000000000000000000610000000000021030000000000008000000000a103000000000000000000000c11030000000000003
  | 8, 7 => 0x61070000000000007000000000000000000000000070000000000000000000010d10700000000000030000000000007000000001210700000000061070000000101100000000000000700000000000070000000000007000000000000300000000000060000000012107000000008410000000000000050000000006103000000010d107000000000210000000000000030000000000003000000008010300000000000060000000000000000000000000000000000c1100000000010d107000000000000700000000c5107
  | 8, 8 => 0x70000000080107000000000000700000000000070000000085107000000000000100000000c11000000000000001000000008010700000000000060000000002100000000000000700000000000000000000000007000000008410000000000841070000000000000000000000000300000000000030000000000006000000008510000000000000030000000000000000000000e1030000000084100000000000000700000000121030000000012100000000000610700000000021000000000040100
  | 8, 9 => 0x210700000000021070000000084100000000000000000000000000070000000002100000000000000700000001011000000000085107
  | 9, 0 => 0x70000000000003000000000000000000000000070000000000007000000000000300000000000000000000000003
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_55 roots_55 8 s ws hint
  | 1 => checkCutEntry dom_57 roots_57 5 s ws hint
  | 2 => checkCutEntry dom_59 roots_59 6 s ws hint
  | 3 => checkCutEntry dom_47 roots_47 8 s ws hint
  | 4 => checkCutEntry dom_29 roots_29 5 s ws hint
  | 5 => checkCutEntry dom_27 roots_27 5 s ws hint
  | 6 => checkCutEntry dom_61 roots_61 6 s ws hint
  | 7 => checkCutEntry dom_31 roots_31 8 s ws hint
  | 8 => checkCutEntry dom_23 roots_23 5 s ws hint
  | 9 => checkCutEntry dom_15 roots_15 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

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
private theorem z5_16 : ∀ i, 16 ≤ i → i < 29 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 29 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z7_768 : ∀ i, 768 ≤ i → i < 773 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 768 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 773 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split z7_144 (range_split z7_160 z7_176)))) (range_split (range_split (range_split z7_192 (range_split z7_208 z7_224)) (range_split z7_240 (range_split z7_256 z7_272))) (range_split (range_split z7_288 (range_split z7_304 z7_320)) (range_split z7_336 (range_split z7_352 z7_368))))) (range_split (range_split (range_split (range_split z7_384 (range_split z7_400 z7_416)) (range_split z7_432 (range_split z7_448 z7_464))) (range_split (range_split z7_480 (range_split z7_496 z7_512)) (range_split z7_528 (range_split z7_544 z7_560)))) (range_split (range_split (range_split z7_576 (range_split z7_592 z7_608)) (range_split z7_624 (range_split z7_640 z7_656))) (range_split (range_split z7_672 (range_split z7_688 z7_704)) (range_split (range_split z7_720 z7_736) (range_split z7_752 z7_768))))))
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
private theorem z8_240 : ∀ i, 240 ≤ i → i < 248 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 8 240 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 248 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112))) (range_split (range_split (range_split z8_128 z8_144) (range_split z8_160 z8_176)) (range_split (range_split z8_192 z8_208) (range_split z8_224 z8_240))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 17 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 17 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 6 → Bool) : Bool := (16927600263721183360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 3]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [2, 1]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [9, 5]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [1, 0]⟩, ⟨.or, [14, 12]⟩, ⟨.and, [13, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_79326__k11_aux

theorem PEqualNP.Outside.V_meta_79326__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927600263721183360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927600263721183360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_79326__k11_aux.upper, PEqualNP.Outside.V_meta_79326__k11_aux.lower⟩
