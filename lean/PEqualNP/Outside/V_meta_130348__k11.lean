import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130348__k11_aux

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

def dom_13 : Nat := 0x3333
def goal_13 : Nat := 0xafa0afa0afa0afa0afa0afa0afa0afa0afa0afa0afa0afa0afa0afa0afa0afa
def roots_13 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_14 : Nat := 0x5555
def goal_14 : Nat := 0xcfc0cfc0cfc0cfc0cfc0cfc0cfc0cfc0cfc0cfc0cfc0cfc0cfc0cfc0cfc0cfc
def roots_14 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0xefe0efe0efe0efe0efe0efe0efe0efe0efe0efe0efe0efe0efe0efe0efe0efe
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0x7e7efefe7e7efefe7e7efefe7e7efefe7e7efefe7e7efefe7e7efefe7e7efefe
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0xfafa0afafafa0afafafa0afafafa0afafafa0afafafa0afafafa0afafafa0afa
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_45 : Nat := 0x333300003333
def goal_45 : Nat := 0xfa00fa0afa0afa00fa00fa0afa0afa00fa00fa0afa0afa00fa00fa0afa0afa
def roots_45 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0x6666eeeeeeeeeeee6666eeeeeeeeeeee6666eeeeeeeeeeee6666eeeeeeeeeeee
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0xfcfc0cfcfcfc0cfcfcfc0cfcfcfc0cfcfcfc0cfcfcfc0cfcfcfc0cfcfcfc0cfc
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_46 : Nat := 0x555500005555
def goal_46 : Nat := 0xfc00fc0cfc0cfc00fc00fc0cfc0cfc00fc00fc0cfc0cfc00fc00fc0cfc0cfc
def roots_46 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0x7e7e0efe7e7e0efe7e7e0efe7e7e0efe7e7e0efe7e7e0efe7e7e0efe7e7e0efe
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xfe00fe0efe0efe00fe00fe0efe0efe00fe00fe0efe0efe00fe00fe0efe0efe
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x7676fefe7e7efefe7676fefe7e7efefe7676fefe7e7efefe7676fefe7e7efefe
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0x666600eeeeeeeeee666600eeeeeeeeee666600eeeeeeeeee666600eeeeeeeeee
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xfafa00fafafa0afafafa00fafafa0afafafa00fafafa0afafafa00fafafa0afa
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xfcfc00fcfcfc0cfcfcfc00fcfcfc0cfcfcfc00fcfcfc0cfcfcfc00fcfcfc0cfc
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x767600fe7e7e0efe767600fe7e7e0efe767600fe7e7e0efe767600fe7e7e0efe
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_13
def pairsG : List (Nat × Nat) := [(0, 1), (0, 4), (12, 4), (13, 5), (8, 9), (13, 9)]
def r1sG : List Nat := [0, 0, 12, 13, 8, 13]
def r2sG : List Nat := [1, 4, 4, 5, 9, 9]
def mpG : Nat := 0x3f
def pool6G : List Nat := [14349703905537]
def xsM : List Nat := roots_13.map (· &&& dom_13)
def goalM : Nat := goal_13 &&& dom_13
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb9ef265f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3300c0c2222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 14 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3cb28
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x303b9
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_13 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_13 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_13 goalM u ys) : RunD dom_13 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_13 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_13 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_13 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_13 roots_13 goal_13 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_13 goal_13 := by
    have h0 : isConstB dom_13 goal_13 = false := by decide +kernel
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

end S_13

theorem low_13 : Lower dom_13 roots_13 goal_13 4 := S_13.noCircuit

def isoMv_14 : List (Nat × Nat) := [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_14 : Lower dom_14 roots_14 goal_14 4 :=
  lower_iso isoMv_14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13

theorem low_15 : Lower dom_15 roots_15 goal_15 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa, 0, 1)] (by decide +kernel) (by decide +kernel) low_14

namespace S_23
def pairsG : List (Nat × Nat) := [(0, 1), (0, 2), (0, 4), (23, 7), (16, 17), (16, 18), (16, 20), (23, 19), (23, 21), (23, 22)]
def r1sG : List Nat := [0, 0, 0, 23, 16, 16, 16, 23, 23, 23]
def r2sG : List Nat := [1, 2, 4, 7, 17, 18, 20, 19, 21, 22]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [25387937628417]
def xsM : List Nat := roots_23.map (· &&& dom_23)
def goalM : Nat := goal_23 &&& dom_23
def NN : Nat → Nat
  | 4 => 4
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb98739f587f6a35c5f451fac435130c2
  | 5, 0 => 0xb98739f5
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff0000550055f00000f000f0cc00ccaa00aa0000ff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xcd14cd5471146884
  | 5, 0, 0 => 0xcd14
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 24 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3f81df88e2388e2007
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3f099b40d32aa6640f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_23 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_23 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_23 == dom_23) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_23 goalM u ys) : RunD dom_23 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_23 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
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
  scr dom_23 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_23 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_23 roots_23 goal_23 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_23 goal_23 := by
    have h0 : isConstB dom_23 goal_23 = false := by decide +kernel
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

end S_23

theorem low_23 : Lower dom_23 roots_23 goal_23 6 := S_23.noCircuit

theorem low_29 : Lower dom_29 roots_29 goal_29 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x33330000, 12, 28)] (by decide +kernel) (by decide +kernel) low_13

theorem low_45 : Lower dom_45 roots_45 goal_45 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x333300000000, 9, 41)] (by decide +kernel) (by decide +kernel) low_13

namespace S_51
def pairsG : List (Nat × Nat) := [(0, 1), (0, 2), (16, 17), (16, 18), (51, 19), (32, 33), (32, 34), (51, 35), (48, 49), (48, 50), (51, 49), (51, 50)]
def r1sG : List Nat := [0, 0, 16, 16, 51, 32, 32, 51, 48, 48, 51, 51]
def r2sG : List Nat := [1, 2, 17, 18, 19, 33, 34, 35, 49, 50, 49, 50]
def mpG : Nat := 0xfff
def pool6G : List Nat := [56294992052481]
def xsM : List Nat := roots_51.map (· &&& dom_51)
def goalM : Nat := goal_51 &&& dom_51
def NN : Nat → Nat
  | 3 => 4
  | 4 => 6
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x8cd0f7cb3759ed3130fc646a0e08655a
  | 4, 0 => 0x47c8ff9c4213af593ae4f3723759ed3129c5ac2a23682363
  | 5, 0 => 0x29c5ac2a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f00000000f0000000f00000000f000f000ff0000000000005000500050005c000c000c000ca000a000a000aa000000000000
  | 0, 1 => 0xc0000000c00000000f0000000f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2153421342332103
  | 4, 0, 0 => 0x729147218464214042137621476234
  | 5, 0, 0 => 0x76214
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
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
  | 0, 0 => 0xff0f9c06ff9036fc90c90c90
  | 0, 1 => 0xc90063
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe0f1c0fff00a4aada5b5500
  | 0, 1 => 0xa180e3
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 10 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 10 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 10 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 10 then wireAt i else 0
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

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_51 == dom_51) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_51 goalM u ys) : RunD dom_51 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_51 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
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

def isoMv_30 : List (Nat × Nat) := [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_30 : Lower dom_30 roots_30 goal_30 5 :=
  lower_iso isoMv_30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29

def isoMv_46 : List (Nat × Nat) := [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_46 : Lower dom_46 roots_46 goal_46 5 :=
  lower_iso isoMv_46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45

namespace S_31
def pairsG : List (Nat × Nat) := [(0, 1), (0, 2), (0, 4), (12, 4), (13, 5), (14, 6), (15, 7), (23, 7), (8, 9), (8, 10), (13, 9), (14, 10), (15, 11), (12, 28), (13, 29), (14, 30), (16, 17), (16, 18), (16, 20), (23, 19), (23, 21), (23, 22), (24, 25), (24, 26), (24, 28), (31, 27), (31, 29), (31, 30)]
def r1sG : List Nat := [0, 0, 0, 12, 13, 14, 15, 23, 8, 8, 13, 14, 15, 12, 13, 14, 16, 16, 16, 23, 23, 23, 24, 24, 24, 31, 31, 31]
def r2sG : List Nat := [1, 2, 4, 4, 5, 6, 7, 7, 9, 10, 9, 10, 11, 28, 29, 30, 17, 18, 20, 19, 21, 22, 25, 26, 28, 27, 29, 30]
def mpG : Nat := 0xfffffff
def pool6G : List Nat := [34218524606721]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 4 => 5
  | 5 => 159
  | 6 => 167
  | 7 => 22
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xccb140fc9511b8409507132563ec75bd3fbc9450
  | 5, 0 => 0x4ac2208649ecd9e54789547144b5253e435fc70c423da06241c8efa740abc017403015f93fbdc28e3f73e682398d6b41392b0e6a389622bd38474d12346f96e7346e918a316b436a3043872a2fd5c2682fd44b0c2f8b23d22d36d6a52c8adf192c183f882ae9b5832a8b57462995e29028f7e97625566b3023c760202290e4462119f7832061284f1fd210bd1f578faf1e33f1491d85073f1ae126f51a166b8119e0f1341735c9ba1634576415d708f51569d81b137692ce12eb204712b8615112a81bdc127d48790e6c83b40caec5ce0692f04e0612386104d824e80387bc95033350e5031d9c170237ba220232a61e0174bb570165b7ca00f814f700f24c71
  | 5, 1 => 0xa6f4c566a6338bdea5e159c3a57d1fdca462cc8ea29677269cf6eb539c7ede8f978cdc27970c960a95f7f40793b58aa1925d045b8acfdfff8acb0491887f5fa985841c7584728b8a842e50c98415d8818315507d82b2823180e69f6b80a2d5e27de578b17dbee1377d0bd08f7c8069747ae11e407977217375611ce674902caf73b0c00f72a599da722957d76e13755c6e106d0b6abc85f76a13a2326a10d577693899bf68afaaab67cfdd5066d7d82963debcba62ae1129623f7186623a5b1f5e202ace5afe6e37599be9b2592fd8fc57d752b656b52c0c53f9558e51e7c38650ba09094faf070a4f91b71c4f6731104eb590ae4df2a6714d103e444c06f15e
  | 5, 2 => 0xffc22d8dfb0519b7f5bdd585f372b080f022270def1030ebeea19148e180f804deae46badd1c28cbdcb01815dba6be08d8656ea2d6e18691d554551bd26f8900cd648a85cc1e6727caf4af09c6e00625c305114ec2e40980c13ad3bbba5cbb29ba1b872db9cddc46b8ecfedbb30e2fa6af462f20ab924270a8961eb0
  | 6, 0 => 0x46261df444a256be44686d6243932059435fc70c431deb014188c1e540aced3b3fd137863e9fdc7c3c94afaa3a0a7b0a39a9873237a3a632359062a93414ebf1340a5094338dc3b7333377312f8b23d22e71161b2e29f9062d2c60c42c4f21532c3561912b00d0ed29bbdef929590b1527bebc3027b9bfe125bdec56251e67732515df9721d187b421c6893b205f4d0c1fe940211e69702e1e5a47671e2551cb1d84fa5e1ceeb5ef1c2f7a671b578f6c1b2ce8521708a925162a946a14e17f6b1301e5261288ee2a117fcf9b0d59fc0a0cb5dee50ae759fb0a8a4f0e090f691807b7eebd07433e0207080969042f0bce0325436800f24c7100dfd255008e6f8b
  | 6, 1 => 0xa78f0814a2967726a25fa3a09ee863539eb86ca49e13164a9d7cd1db9d4bf3ff992a284c95464249906efd648f5b40ab8d14c11b8bf7695e8acd7796887f5fa986b522168508766b81788a917f95d5887f5cbff07f482aa17de578b17cab4ef27ac588ce7a9622557a66340b736c0bfb73571db57308fdf97151443e710c90cb6f92c96d6e13755c6d6ab4c46ac41f006808ddca66bb133662c36fa262446dd561b03f6d60815a695f9423af5e2e0e305c2e13b05b7242625b4f406c5ab570fb599be9b258af9784584d6a3b564c935655e50f0853b9c92352b9fb645171b7b94f6aa5084f6731104ee56ad34c17dab44ad7f59e49a89f2447dfadaf472e25f7
  | 6, 2 => 0xffbd0d8eff07b99cfe96cb13fda2f615fab66673f53d8cc4f4e7e3c8ef1030ebeea19148ec16e3e1eba9b53beb523aece5514195e214b9b9de666465dd1c28cbdae42676d9ccd26fd8d3f1efd36f260fcd144f15c66c9accc53c7be8bf55ea1abf431b9abc0693beb9e3b15eb8ecfedbb61e7e95b4b05ec9b41bdfa3b1391e7cb066581eb063d173ade2fa2facc34811ab856e8da9b34021a973f1b5
  | 7, 0 => 0xea902df2e269044ac66c9accb98e8086b41bdfa3aacb8ff0a78f08147f5dffb9723d966c62f72036599be9b2564c9356338dc3b72c35619121a8620b202fbf561f16380d1e29e5df14e17f6b0d59fc0a09e2bbbd090d6eb4
  | 8, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ff00ff00f0f0f0f099999999ffff0f0ff0f0f000ccccccccaaaaaaaa
  | 0, 1 => 0xffffff0fff0fff0cff0cffffff000f0f0f0f0000f0f0c3c3c3c3f0f00f0f
  | 0, 2 => 0x333333330f0fffff00ff00fffcfcfcfcf0f00000f000f0008c8c8c8cff00f000
  | 0, 3 => 0xfc00fc00fffff0f0faaaf000fffff000ffff00f0000000fffafafafaa0a0a0a0
  | 0, 4 => 0xccccfcfcffff000fffffff0fffffaaaaaaaa0000fa00fa00ffffcccccccc0000
  | 0, 5 => 0xaaaafafafcfc0000003300ff000000f00000f0000000fcfcc0c0c0c055555555
  | 0, 6 => 0xfc00fc00f000f0aaaa0a0aff03ff03fafa0000ffff0a0affaa00000000ffaa
  | 0, 7 => 0xfff00f0f0000eeeeeeee88888888dcdcdcdcfff0ff000000ff00cececece
  | 0, 8 => 0xf0fcccc0c0cffccff00fafafa00f0a0f00000ff00f005050505babababa
  | 0, 9 => 0xfff0fff0cfcfcfcf0c0c0c0c0f0f0fff11111111000f00ffffff0033ffff0505
  | 0, 10 => 0xffffffaa00330033ff0fff00fefefefeff00ff0ffff00000fffffff000000fff
  | 0, 11 => 0xf8f8f8f8ffcc000003030303ffaaffaaffccffcc50505050eaeaeaeaf0a0f0a0
  | 0, 12 => 0xfcfcf0f0ffc0ffc0ffeeffeeffffeeeeafafafafe0e0e0e0fffafffa44444444
  | 0, 13 => 0xf000fff88ff88fffffcfc0a0a0a0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x40400a40e1848040c2008040e18284406080804
  | 5, 0, 0 => 0x42150002aa789920201439f0a00ba9e204c08050e7428100a70281003d4d870a040285260401a50e18c982ea140802c554a13240402870c0088b520140801ea0c701002d438d02005a8c0e0400b5
  | 5, 0, 1 => 0xe1408058a1c9002e2d428100295a860a0402a50e514802aa182a82e3d4381502caa870c1538054c1828100a94181002d41860a00ba8744140175184c08016a90301462d4701002c7a8732880985
  | 5, 0, 2 => 0xccc08016ac8301002d419202005a8c0e1541753e140801ea182810029588602005a870a080175481490146a1828100c143054e005287020059a50c140af1ea18281502957050200aa870a0402d5
  | 5, 0, 3 => 0xe15ebc2aa30185020143860aed429e0e0808050e3828100a1dd01002d4901002c7a850201c8a50e19c0016a1c28100dd438502a1b293020059550e3828150a0c3016a2d43b40a04028728080805
  | 5, 0, 4 => 0xa4c0806ca1c2c30201438602005aa50e1408051c1498100ae8981002d4385505caa870a040425061801716a1c301310543860a0602870c0540b50c140807ea14101003d5985240402830c0403e5
  | 5, 0, 5 => 0xe380a816a149802e55430100585a86260400b506140802aa1c08016e543868c005a86020058a5061898100a1e281002d43c40a04029c0e140a850c4c0a816a1c2802e6943002e2c7a8720140a85
  | 5, 0, 6 => 0x381498100a30181002d4381002db285020079a50e1408094a1490100294805260402c90c1408050e3808016b20305020159a20a04028526480a850a480171ea18981011d428150547a8c0e00b8b5
  | 5, 0, 7 => 0xe4008016a1e7820201439424a402870d3804d50a0400f56a0c3050201430526a0ba870a0404c50a4c08094a1c305792d4601002c7aa50e0400b51c4c08016a78981005542920200b2870c154175
  | 5, 0, 8 => 0xe1493d78a14113020143d30a0402d20c0400b5063828100a1c3282e2d688704040293240400b50e14080a0a0400b2a3d43867af05a870a08080506182c600a7c29302014e0702005a8302005955
  | 5, 0, 9 => 0x400b1ee54281005452830a4808050e0808016a1ea81002d43850200d286020058f50e1aa0578a140806c3d418602005aa5061408050e149282ea38281003d4605020052873e0400b5
  | 6, 0, 0 => 0xe50f85020183c50c1408060e182d9020183860af40806481c29202018386281401760e1490100a183860b600806001dd0502014005240400f50c659850201ab870c1408060e182bd02a1800c0e0400b50e1828101599d060a4c0806
  | 6, 0, 1 => 0x1c0801655430526f408060e14080165583860a0405a60e18281017586070c140176b818293020190870c0400b69e1829302018386260400b600e8293020143db0c140a863c1c305005d8385240548060e18281516980070c140a85
  | 6, 0, 2 => 0xe1af85020180060a4c08050178305020140060a0400a50e140802a3d80078a140805481c305005d83140a0400f60e18c85020183860a0141760e1a701002d80060a4c0a850e38305020180060a00b8f5a21c305020183860a0404b6
  | 6, 0, 3 => 0xe18281c60186070a0808060f70301002d83cf0c0400b6001c705020143860b8808060f84305020183190a4c08061818281003d8607281408063c18281003d800c0e140175b778305020180060a0401650e14992020183860a054606
  | 6, 0, 4 => 0x1c301002d4386028000b60019705020143860a0400b60f943050201b2070c140806001c314520141870c1408060e18a05520180070c0540b51878385020183860a0540b60e140802e5580070a0403650e19e81002d80210c150005
  | 6, 0, 5 => 0xe1aa0502018006260400b50e182bd02618305260400b6001c29202a14386320400b60e502810055838e0c0400b60e18281011d838524f408060f98305020180070a00b9550e18080302d800c0a0400f50e14080465583860201e0b6
  | 6, 0, 6 => 0x14992020152070a0401560e1b385020180050200a8f50e64292020180070c15ebc5001c701002d43cf0c140176181c2810069838e0a0400b69f4830502018305020078a60e1490100f18f070a0401560e149014001801c0e140805
  | 6, 0, 7 => 0x3c1c305020180030c1408050c15e81003dae060a0400f60e1808017a1a7860a0400f60e18080163d83860a0808060f6c305005d83860a00c17601483050201438502a401560e18a0502a181870c0400b60e18c8502f180070c154175
  | 6, 0, 8 => 0x78313020146060a4c08063c18293020183860200b8b6001c28202014385240400f6181c2bd020180060a0400f5181ee050201b4870c140806181e7850201838526040156001c901002d6b8c0e1408060e18a0540018385240400b6
  | 6, 0, 9 => 0x1c28100694006020058f50ee8305020183850201e1560c14080163d86070c0400b63c1c301002d83860a0400a6000c301002d400c0a4c08050618281002d83857a0401560e182810069a88c0e14080600303850201400502007b95
  | 6, 0, 10 => 0x38602005be60014981005543860a0406b6181c281002d8f070a4808060fa830502018f0720140806
  | 7, 0, 0 => 0x3c1c305020183860a040176001c292020143860a0400f6001c301002d43860a0400b6001829302014386321408060e18281006183860a0403c6001c305020143860a050006001c30502a143860af408060f70305020183cf0c140806
  | 7, 0, 1 => 0x1c281005543860a4c08060030385020152070c1408060018281003d46070c140806
  | 8, 0, 0 => 0x70c140805
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff0080fc0ff78e38fcf8fff33cffff0387e38fcf8e3898e0e3854d0
  | 0, 1 => 0xff7ffc7ff7ffc0ff78ffffff81c70307000fc78fff9be7e380387
  | 0, 2 => 0x1c7671f1c7ff7f03f0087e38fcf8e380080e00fc78e3810c0fc0fc78
  | 0, 3 => 0xe00fc78ffffcf8e38fcf8ffffcf8fff00800000007e38fcf8e3854d0
  | 0, 4 => 0xe38fcf8fff0087ffffffffff54d0e380080e00fc78fff98e0e380080
  | 0, 5 => 0xe38fcf8e38008000700070000000000fc78000fc78e3898e01c7ab2f
  | 0, 6 => 0x3800800380080e380080fc7ff7fe380080fff0080ff80080000ff78
  | 0, 7 => 0xff781c70000e38dcf0e3810c0e38b8e8ff8fff8000ff78e3898e0
  | 0, 8 => 0x307e380080ff8fff8e38fcf8e38fcf803f00801c70307e3874d8
  | 0, 9 => 0xff8fff8fff9be700000001c703071c7230f0070007fff0087fff0387
  | 0, 10 => 0xffffff80070007fc7ff78e38fcf8fc0ff7fff80080ffffff80000307
  | 0, 11 => 0xe38fcf8ff800801c70307ff8fff8ff8fff8000a828e38dcf0e38fcf8
  | 0, 12 => 0xe38fcf8ff8fff8ff8fff8fffdcf0fff57d7e38dcf0ff8fff80008820
  | 0, 13 => 0x70007ff8fff8ffffcf80000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffe000fc0ff00d34e0fc30c30ccfffff03d34e000aaa9ae265955d1
  | 0, 1 => 0x1ffffcbff03fcaff02fffff002cb1f0300000fc86185e1d34ff03
  | 0, 2 => 0x555651d2cb1fff03f00fffbefafed34e000d00e00028a1ac2fc0e000
  | 0, 3 => 0xf80fa00fffe0fcf59e000fffe000fffe0fc00000fff7df5fd41040d0
  | 0, 4 => 0xaaa9afefffe003fffff03ffff5d16594000f40f500ffffae2aaa8000
  | 0, 5 => 0x65955fdfbee00001500ff00000fc00000000001afe82080e09a6aa2e
  | 0, 6 => 0x3e00fe03400fc6595501fc1ff01f7de000ffff501fd9e0000001fd1
  | 0, 7 => 0x1ffc2cb0000efbdff320810c0baebaeeff4ff000001f00aeb9fe3
  | 0, 8 => 0x1f03aaa9a02feaff00f7df500d10e00003f00fc0820a0275d75dd
  | 0, 9 => 0xff4fffcaeb9fe328a1a022cb1fff104200c00b00fffffe01dfffea02
  | 0, 10 => 0xfffffd1015001dfcbff00ffffffffc0ff03ff4e000ffffffc0001fff
  | 0, 11 => 0xf3cf0fcfeae0000410501fd9ffd1feaffe2924a02ce79d5f1d10e0d0
  | 0, 12 => 0xfbee0fcfe0ffe0ffbfff3ffffff36db5fd3c30c0f0ffdfffd8a28a22
  | 0, 13 => 0xb0003fc8ffc0ffffafe2491501
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 28 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 28 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 108 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 108 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 108 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 108 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 7 0) :: stateWiresD n (ids >>> 7)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 7 0) :: stateWiresS n (ids >>> 7)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 9 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 148
  | 6 => 163
  | 7 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x4247382a41f0a5384182401c3cf96d553a0a7b0a38da5c2638540fd837c5602337a3a63236ebd3663610233435a286133554502c338dc3b73333773132f3ca583036d4522f8df08d2e29f9062de0f8792da2906d2d6eed902c8a19b62a7db65b29590b1528febe8f27b9bfe126b54792269e8d60255006622515df97249b183d2467f93223f540642184c5d220455ce21f16380d1c2f7a6719dfac4e18afffba163975f014e17f6b144dd237128ae79712565b5611fac1c50fa97ca70f9e18eb0f5d24f80ef46d2c0dc07dda0d10eba20d0d3a280c3ac91509d43ae4090bf6f308d8769f08beeedb07b7eebd07433e0204f932e6040cdda202d88186025dc5c7
  | 5, 1 => 0xc53c7be8c36bcc95c0d32909bf55ea1abe2b1ae5bba87392ba3ae842b41bdfa3ad147481ad05ae7facc34811aacfc935a7f7a0caa6d1576fa212e1bea13f42a49cbd96539acea3769a767ce79a0787bf993f6c9793bfb64b906efd6486b522167f95d5887f482aa17e3570eb7b55cefb79e457ac7910b41473fbaf19723d966c710c90cb70e143926c6f13c16c37d5ca6a68187f6a29729869d196bb6808ddca6731870e66ac4cd95e2e0e305d45a7675be8f3495b724262595fd8e858f770b1584d6a3b554f6acd550d7fce5493a54352b9fb64513d89c05051f0284e8206b44e18b1994d067d4049a89f2448c1ab404792ebcd45d8835f44e84d3e42a184b0
  | 5, 2 => 0xff07b99cfa4328e6f763577ef6f65b19f62d466bf489cb05efcc2296ec09c67eeb3ec5c5ea902df2e9e75178e99b56ace3965bc3defa08f1dae42676d523cb02d0dce8c6cbeb4a79c7acf479c66c9acc
  | 6, 0 => 0x47e1d63d45eb01f84523fb85445b284643e31893428d03543f4a3df73e4f75373e49a4933b1e5a1b372bad46361fedb534b0cb8f34a74b0034868e8733d80d6532d3405c32a171893216e1eb315e8b563036d4522fe39c9c2eb518e42d3da6d82c56ab2726b462782610100d24daf21d21c99be521a8620b202fbf561fc3c26e1f16380d1e50a10f1e3bac671e2ba0b81e29e5df1c27b8bd1949af151773a96915fb06b4151f25271495c9761463a74f13195c25116b79041070a54c105d54730fe781f90d0d3a280cc122b10caa1e850a4d82f50a03e2b509e2bbbd0974d4bb090d6eb40752e6ef073b2f430728aace055409fa03732ac5019d2ee6001d64ce
  | 6, 1 => 0xa892e44ea252f922a18c6593a1454acba0d53b089acea376989ce8d794580ad793d58b639398e02492967d7791223d3590b3b74b8ce78f5389bf670987cc21bc87adece6863508a885a091e5839f2b3c7f5dffb97f2d989a7d2e058d7cfbddfb776eabe0770f4e3f764585d575ff193a7417bc7b723d966c6f367d346ec079dc6e312aad6d5a53076c6f13c16be43cfb6b37ad856b17bd386b14173a6add4a646ad94e75656abff26432baff63f4caac62f7203660e4e3456029e0ea5f84236f5d0a1a1c5c34cd1358e6f25c58c2679457f58c9057647bd9573d8064569c8b9056832b8c5606e48850ce08e54e94281c4c67d2ee4bb75dea4975830c49285739
  | 6, 2 => 0xfdf2ee4ffaf6726ff9818a2df2c3a399ee9983a6ee22fab7eba23326ea902df2ea5995a1ea4f2e78e67ee6c5e366aec0e269044ad5d7a2ced55cb1a2d523cb02d4876499ceef2316ce52c4face060c30cb0abafac7862215c5375be9c522e6d0c459b9f3bce62531b98e8086b53566ecb331484eb2b1ba1eae08a91fadcb392caacb8ff0aabbcf99a99b710c
  | 7, 0 => 0xd5d7a2ceceef2316569c8b9034b0cb8f
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xc0100c41000000300002c81000000006100000050a1000e100000040210000001
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x9807005059379487747765041030210
  | 5, 1 => 0x609227009b278b27aa5398a99299a49
  | 5, 2 => 0x707c9351206b8084014aa95290764c70
  | 5, 3 => 0x3080c023804502300700098835427087
  | 5, 4 => 0x800303507778800782a7
  | 6, 0 => 0x7960aaa55772a6a49797057479807270
  | 6, 1 => 0xa770760aa709797a305775aa02b05559
  | 6, 2 => 0x5742083755309777729aa2792791568
  | 6, 3 => 0x7a0a277221245a007950a77707750747
  | 6, 4 => 0x70037580807777779090777990797753
  | 6, 5 => 0x707
  | 7, 0 => 0x7777
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_23 roots_23 6 s ws hint
  | 1 => checkCutEntry dom_15 roots_15 5 s ws hint
  | 2 => checkCutEntry dom_14 roots_14 4 s ws hint
  | 3 => checkCutEntry dom_29 roots_29 5 s ws hint
  | 4 => checkCutEntry dom_13 roots_13 4 s ws hint
  | 5 => checkCutEntry dom_30 roots_30 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_14 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_31 == dom_31) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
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
private theorem z5_144 : ∀ i, 144 ≤ i → i < 159 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 144 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 159 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 z5_96) (range_split z5_112 (range_split z5_128 z5_144))))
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
private theorem z6_160 : ∀ i, 160 ≤ i → i < 167 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 160 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 167 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 22 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 22 → Z 7 i = true := (range_split z7_0 z7_16)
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

theorem low_47 : Lower dom_47 roots_47 goal_47 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa0000aaaa, 0, 1)] (by decide +kernel) (by decide +kernel) low_46

namespace S_55
def pairsG : List (Nat × Nat) := [(0, 1), (0, 2), (0, 4), (23, 7), (16, 17), (16, 18), (16, 20), (23, 19), (51, 19), (23, 21), (23, 22), (32, 33), (32, 34), (32, 36), (51, 35), (55, 39), (48, 49), (48, 50), (48, 52), (51, 49), (51, 50), (55, 53), (55, 54)]
def r1sG : List Nat := [0, 0, 0, 23, 16, 16, 16, 23, 51, 23, 23, 32, 32, 32, 51, 55, 48, 48, 48, 51, 51, 55, 55]
def r2sG : List Nat := [1, 2, 4, 7, 17, 18, 20, 19, 19, 21, 22, 33, 34, 36, 35, 39, 49, 50, 52, 49, 50, 53, 54]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [60710285541633]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 4 => 3
  | 5 => 17
  | 6 => 9
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xa923f17a52a551b02f544d5b
  | 5, 0 => 0xd9c7a2bebe053fadbb232ffc86b2ffa079d197a075f748a36e09399268111a2b5c37909258d845e656438df5473241db40952ec23ffe12901fa0885f1b036c2a046f0bf6
  | 6, 0 => 0xa3f876e66e2182752932dee32352f7d61249c6e811927a610ed4e76f0259a61c003c1023
  | 7, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc000000cc000055005500550055cc004400cc0044aa00aa00aa00aaff00ff00000000f000f000f000f0ee00ee00ee00ee88000000880000
  | 0, 1 => 0xff00ff000000ffff00ff00330033ff000000ff000033003300330033aa000000aa0000ff003300ff0033cc00cc00cc00ccff00cc00ff00cc
  | 0, 2 => 0xff00aa00ff00aaee000000ee00003300ff003300ff0000ff000000ff0000cc000000ccff00ff0055005588008800880088
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x188a64188a44188204
  | 5, 0, 0 => 0x789249a8c4925146a1118a3124d3518924928c4723146d1198b168924518927328da20c14624900af68924573444628c414ad46a1248a3408e45
  | 5, 0, 1 => 0x3155245
  | 6, 0, 0 => 0x6d1052461b44924186d1248c600c4924d46d12493600da223146d1248b600c49391476689246
  | 7, 0, 0 => 0x3689245
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 34
  | 7 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf18f101ce1dfc63c478c788fff201821a23c63c478c788
  | 0, 1 => 0xfff20fffe5dffe3fc073877f18f11ffffffc63c47fc7f8
  | 0, 2 => 0x1ff1fe3c63c407387700700e000003ffcbbf8c788
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa40b4158d19a90ad129cb99fff001929933defdd800180
  | 0, 1 => 0xfff01fffe957f83f82d2a55520721fcbfd696ad57fd7fa
  | 0, 2 => 0x1ff3fe7d83d82dfa5f01f01e03402bffe3300c188
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 23 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 23 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 23 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 23 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 23 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 23 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 24
  | 6 => 18
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xe2a8d418a5e2e6eba52812d9a0dd3c668e416875842ec11f81b750a67fe3eaac7e36a1b879ebcb457337b99372d37f0d6d4816bb6cdb5fa6674ff7545fa8ea23528ef70135c853793195a5472b9d85e011de724a099a4539062565c003322af2
  | 6, 0 => 0xd8f9f269d51ee616bef1a836ba2e0454a5e2e6eb9661eed3963660d18c2a344e82092a6e67d0cec255bbd1f43ed5279027b801ee2659db28236d2b7b10d1578a0893e0840322b61c
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x102100c41000a1018410102101801010e100c010000000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x892627058407788760543210
  | 6, 0 => 0x99099909000099099
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_23 roots_23 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_55 == dom_55) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 17 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 17 → Z 5 i = true := (range_split z5_0 z5_16)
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
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 8 := by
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

theorem low_55 : Lower dom_55 roots_55 goal_55 8 := S_55.noCircuit

namespace S_59
def pairsG : List (Nat × Nat) := [(0, 1), (0, 2), (8, 9), (8, 10), (41, 9), (42, 10), (43, 11), (16, 17), (16, 18), (51, 19), (24, 25), (24, 26), (59, 27), (32, 33), (32, 34), (41, 33), (42, 34), (43, 35), (51, 35), (41, 57), (42, 58), (48, 49), (48, 50), (51, 49), (51, 50), (56, 57), (56, 58), (59, 57), (59, 58)]
def r1sG : List Nat := [0, 0, 8, 8, 41, 42, 43, 16, 16, 51, 24, 24, 59, 32, 32, 41, 42, 43, 51, 41, 42, 48, 48, 51, 51, 56, 56, 59, 59]
def r2sG : List Nat := [1, 2, 9, 10, 9, 10, 11, 17, 18, 19, 25, 26, 27, 33, 34, 33, 34, 35, 35, 57, 58, 49, 50, 49, 50, 57, 58, 57, 58]
def mpG : Nat := 0x1fffffff
def pool6G : List Nat := [65125579030785]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 4 => 62
  | 5 => 398
  | 6 => 271
  | 7 => 22
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf5f5117fd365a977ccd3f188c674d37cbd9e01bdb8eef159b85f676cb7543863b66a991eb4bbdba3af4f58f0a8bf3170a75ba005a34fdc1ba2cc52e9a2b8bc50a24cd8a79de201d98b74b68c8373d3317e4b85667ded219c7d61e621736d4d8e7250f53271ecf02a6bb1ec906b34d846690feb186118da485fd52c425b9227ff5717609f5489e9485443e6c75231b7944e11da0e4ad99e6a4685e6a04668c5b542a0a7563ec76aba3e6906f03dc0a2a33c2251543a47310439b32eab375f698936e0a15c33dd9e5333bb6f47313d809230466ff82b70c61425911dea2373db4a22a3943419813d5a14bfcc1b0b5583be0a4b4d8f07dc9d76
  | 5, 0 => 0x2539e30e2530c32e2348de19230ab1c32246ac2a22396a8921d1a2d721b0915421982d6721013bc420eb061c20c8f27d201e6a522004ce7c1e8a8bc61e682a6a1e1d6a041e03d84a1e00ff0c1df6d4091ddbd55c1d3265f71c3734541c2b91e01a98f2ed1a8c31bf192b5528192627de18b0d9b5186170d217cbe563170f8c841634787a15bb84b614ba611612c377e1117139681145c8b110ce25fb10c9fd491073af3f0ec24c770dcc620c0d8c48d30b6e8a0f0b01684d0aaca63d0a21b20109f292d7091bc81d091b329d0898065c0886f90b07dc9d7606579a7d05bb7c08053ff4f80491ec5303f3e906038be1c9037357bc02dcf24402bdcd5e00821998
  | 5, 1 => 0x403db2ae3f4176303ecca5da3ec76aba3ea2f9b83d8a7e9e3d6799da3c9374e73bdd51a13bcc69223b5bf5a53b4174e739ce784a39665497395049f038e8c4dc38c9eb1637922834376fd858374e0be636aae5aa369e1a45365e4a3835b5dd4d359ae65f35648bdb340707d333810fa83321ba293320d0333303b3fb32f6476d329e8b68329a2e7431d95ae831a80ded305f391c300df2c52ffe3a982f61d1172f4793972e98dd2d2e0f9e092da27c472c4756df2bbc46972bb0f4872bad31792ba85aea2b49df182ac759e12a971f512a7d42be2a4b98232a3a5d15299b99fc283ff3ee28131517280ce34527882bf826931c81264be71625df79982551b650
  | 5, 2 => 0x5b97631f5b794efd5b69c4165afaa1bf5ab46acc5a92f4a0599dcdbd5942b6a657c2d48e56a2904955b8932655690733553f9f62553b426e54ed322c54c863305443e6c753dc0221535f7cfa535eedd753131e43529f4e925247928d5159cdae5142f9dd513a00a95073960e501bbd644fdb9a334ee4505b4ede100a4e9fa99d4d507cb84d30fda14d0f90e14cecac1d4c7765ce4c170be74c1250dc4b32595a4ad99e6a4ab779ef49a5ccad4834bde9480b13b747490c794681cc0645ba8d1f4590a2ec4586913d457a07fe44c40fa44451a54e44349e3343e862b943a85031438e0c004388570843838079430ffc754281d5cb4258684d424fa23940fa4233
  | 5, 3 => 0x84e5d0f28373639f82a93e6b81f7a75381d2e59e8192d85a80cea04d802e5b7a80115c127fb0ffcd7f90ab2c7f17b7687e50c0867e4b85667da522e57d8f922e7cb7e1f37bf4df697b4628ff78f78eb77766dc5d76f0939875f0510b7539f7f974f5078874e8a6877483ae9f736d5709728a884f7269fb83716c746f705c24446fe5703f6ecbae436e76d6a36e5a87dc6c7ee7946bf4ce1b6b6a66e26b62ecc66b56fe8f699167cb6922e00068e515a668a4bde0670125ba66bf75ea6617372d65d93e4a6563944464b71dab642d3d22641c84cb641c25aa637e8e4461fbab8360784b95602b92985f26cc2d5ec293d35e02de625cdbcc015c1709d45bafac8c
  | 5, 4 => 0xb6308802b581e0afb5153884b50b8a3fb508ecebb4c867cab396adb2b382fdffb0aa61b6ae9ee90dad491220acf3b6b9abb4f091aba37040aafba6e3a9d7c812a96f1a36a828d88ca8184ae2a7d46140a668c7f6a60fc5c1a59e61d9a59894f4a52a0f5aa46b5dfca441e4a1a440ff48a440a3cba2d8c315a2766ab7a1366c639fcf81cd9f7d55f99ec0be8d9e3d16699c48525f9bbc05d39a248ed698275303976bd0bb968fdcf6967b719a95dfbc93950b0f7d94d0746c9493078292faf80692cd018492949db79266482c91b5d2408f0ee7058ee0809b8e622ab68e5206b18dafcbde8c563bd48b79f1ac8928a02e8834d09886592fb58585fd3a84fa10b7
  | 5, 5 => 0xed99e532ec490353eaec3cf1e97dba26e83a4ec6e62e0954e5f13f96e5cff3aee4fac21be48857c5e3ac8f3de350eec6e2e0e954e0ff092fdf1878bede1a0e0fdb92a81cdb8bfb82d6440ce0d6146af8d5e64593d5dc3eedd5034582d4b1f410d35782aad2d4a68ad2c30b95d1a6ffc1cfcce195cf620141cd5d063ecd430eacccf96f05ccd3f188cc7e0956cc71e047ca1c9840c9ef68abc85f44c0c7790d20c72c7746c6d5942dc506f2f2c3e5d254c3a7e7a1c2b16a26c29a7ad9c24164b4c1faa31ac1b308e7c11a98cdc0ccab5abfddce8dbea8e77bbd9e01bdbc9edc84bc6de6cbbbe9a0f7badb6f9fb9495027b859a550b83e6b51b764915bb677141c
  | 5, 6 => 0xff2e20f5fd722415fd4cf349fbb51112f8b869adf7f98705f523e4a3f499c1f5f415cb65f266e35ff223f341ef5321c2ee65c844eded11d2
  | 6, 0 => 0x2c4877812c18e5692bb26c992bad960a2b7939922b11d46e2adb6a2a2a827dde29dfe903293946c127a96b3425bcafb1253f1e2e24bd8a782476f5f624076732230ac72822e0944b21c98ad12173502b1f67255c1e885fc91c69f4651c311d641c2d5a561c2b91e01c2883c71bc5544f1bad76361afd6b9b1a7060ed18b614d515ba0beb15862d3b1550288014ecd21f13d1fcd7134e83c412edf1a3125ffa721227ae88104786801036f8d60fd568ce0e6d31dd0e5af45c0e310d2b0d6ebd470bbb6049093102920911589f090c821007e169e406df6c8106c5ef2406b4a15706a72c5f0657c9850620e99a059a46bb0406a34802c3087e029e0a340062450f
  | 6, 1 => 0x53de03915366037952ce7a0d5247928d51be7225519c681a518fca9750fd74fb5096e8204fe008f64ee98b7b4db527d74d507cb84c2c264e4bc13e3c4bbcd9454b7aca9c4af2a4bb4a25c1144a002b7b49a5ccad495a244b480b13b747e10776467770444638bc0344c40fa4444636414370c8e142ab7d4b41a37f50400634443f6479383ecca5da3e7591563e70bac73dffed743de9876c3d5622633d45a29b3cd0a2043c55fb053aeb8cb53aa69dd83983e33f396d0f6e38c9eb16385ec8e5357bb43234c5507734996d143497d3753483af6e3416765833ee08643303b3fb31a80ded3060454f305ed37a2f4793972e98dd2d2da41d8f2c991a922c72e127
  | 6, 2 => 0x8c9020d68be91fc38a0c8eb3895ee1208902944a883e11d28747e9818715e09a82b7a0e181729c49805168947f95e64c7eb9f2877e50c0867e4b85667d6da2187cbd1d137b616c4d78f12a1a7753fbaf7738fc9675b96b537539f7f974e8a68774bf188e740588197216ab467010d4096f89101b6ecbae436d93b8b56d380ad06cb09a476b2baae16b26dd0e69e39a5d696d0a1368342249670c46a465cf387665639444641c84cb638b81de61acb0385f90f1ee5f5742815ebcee5f5e0ea6725dd032dd5d6d0d235d0e41fb5cf4d2525bafac8c5affdcdf5a2367df5a1c091958550ce05777458f55b89326553f9f6254a8fd25545ec2f5541ee3ac53f08e06
  | 6, 3 => 0xe35629e6e350eec6e2496314df9b2bafde1a0e0fdd9e4c51db92a81cda90f8f0d8ba77a3d7fa04c8d63311b0d5034582d43dba4ad3d117a3d35782aad2d9e1aacede23decdf7ec3ecdef792acc7e0956c84a408cc75c9e4cc4261685c3ad22c1c354cf67c1a9de74bc6de6cbbc640ccdbb341e12babdfc86b5871bcfb5238496b2fbf2ceb1cc0413b0895a51ac88a463ac705342aba704fcaa771641a828d88ca62f7472a60b8ae6a5240f61a3f04d9fa30732c0a2c942209fad33469cf27d5b9aae45cd9626aaf5944c7ddc9374a8b292cc13e3925c6e2e92590b09912c7f7390c71489903d756d8f97c61e8f8041d08eece7708ec3f0f58e622ab68d6399e4
  | 6, 4 => 0xff8a7eaffe78a72afcb1b576fb19a5fafb02aea3f33df63bf0dd32ccee82f3c0ecb908c5ec490353e63fe7e1e5f13f96e4fac21be3a77b58e3671ea8
  | 7, 0 => 0xfe4558e9ebb17d13e4fac21bdf9b2bafbc640ccdbb341e12b5f0be629374a8b29113e5437e50c0867d6da21878f12a1a7407ca1a6ecbae43638b81de5bafac8c4638bc033d562263104786800f0260ba0d6ebd47059a46bb
  | 8, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0ff0f0f000f0f0000f0f000000000000303030303030303f0f00000f0f0000f0c0f0000000000c0c0c0c0c0c0c0ca0a0a0a0a0a0a0a
  | 0, 1 => 0xf000f000f000f00a0a05050a0a0505005000f0f0f0f0f000000f0f0f0f0ff0f0f00000000000000f0f00000f0ff000f0000000000505050505050505
  | 0, 2 => 0xf0f0a0a0f0f0a0aa0a00000a0a0000f0f000000000f0f3030c0c03030c0cf0a00000f0a0000f0a0f0000000000000000f00000f0ff0f0f0f00000000
  | 0, 3 => 0xa0a0a0a05050505f000f000f0000000000f0f00000000c0c0c0c04040404f0c0f000c0c00000000f0f0f0f0000f0c000000000000f000f000c000000
  | 0, 4 => 0xc0c000000000000f0f000005050000f0f000003030000e0e0e0000000000606060606060606e0e0e0e0e0e0e0e808080808080808e0e000000000000
  | 0, 5 => 0xf0f0f0a0a0a0a0aa0a0a0000000000e000e0000000000f0f00000f0f0f0f50505050a0a0a0af0e0f0000000000f0f0f000f000000f0f0c0c0c0c0c0c
  | 0, 6 => 0xf0f0f0f0a0a0a0af080f0000000000808080800000000f0f00000c0c0000909090909090909e0e00000e0e0000f0c00000f0c0000f0f08080f0f0808
  | 0, 7 => 0xa0a0f0f00000000f0f01010f0f010100000000f0f0f0fa0a0f0f0a0a0f0f0000a0a00000a0af050f000f050f00f000f000a000a00a0a0a0a00000000
  | 0, 8 => 0xf000f000c000c00c0c0c0c000000000000f0000000f00f0a0f000f0a0f00f0f0f000f000f00f000f000f0a0f0a000000f0000000ff0f00000f0f0c0c
  | 0, 9 => 0xf0f0f000f0f0f0ff0f0f000f0f0f00f0f00000a0a00000000f0f03030f0f0000f000f000f0000f000f000f000fe0e0e0e00000000f0f0f0f0c0c0c0c
  | 0, 10 => 0xf0e0f0e00000000f0f0c0c00000000f0a000000000000f0a0f000f000f00f0f0c0c0f0f0c0cf0f00000f000000e0e0c0c0e0e0c0cc0c00000c0c0000
  | 0, 11 => 0xf0f0f0c0f0f0f0cc0c0c000c0c0c00f0c0f0c0f0c0f0c1010f0f01010f0ff0f00000f0f0505e0e0e0e0a0a0a0af000f000f0f0f0ff0f0f000f0a0f00
  | 0, 12 => 0xf0a0f000a0a0000f0f0f0f0000000fa0a02020a0a0202f0f0f000f0c0f00f0a0f0a000000000000e0e00000e0e00f000f00000000f0f0f0f0f0f0000
  | 0, 13 => 0xa0a000000000000f0f0f0f05050000000000f00000000f0f0f0f00050005000000f000f000ff0f00000f0f000ff0f00030f0f0003f0c0f000f0c0f00
  | 0, 14 => 0xf0f00000f0f0a0af000f000f0f0f00a0a0a0a0e0e0e0ee000e000e000e0030303030f0f0f0fa0a0a0a0f0f0f0f00000000a0a0a0af0c0f0c00000000
  | 0, 15 => 0xf0f0f0f05050505505050500000000e0e00000a0a0000f0f0a0a0a0a0a0a00003030000030300f000f000c000cf0f0f0f0f000f00f0f0f000a0a0a00
  | 1, 0 => 0xf0f000f0f0f0000f0f0f0f03030303f080f000f080f00f0f05050f0f0505505000005050000f0f00000f0c00000000f0f00000f0000000000e0e0e0e
  | 1, 1 => 0xf0f0f0f03030000f0f0e0e00000000c0c0c0c0e0e0e0ef0c00000f0000000000f0000000000f0f0f0f01010101f000f000f030f0300500050f0f0f0f
  | 1, 2 => 0xf000f0005000500f0f0f0f0f0f0f000000f0f00000c0c0000000050505050050f0f00050f0fa0a0e0e0a0a0e0ef0f0f0f0c0c0000101010101010101
  | 1, 3 => 0xa0a0a000a0a0a0000000000f0f0f00f0e0f000f0e0f00808000008080000f0800000f08000000e000e000e000ee0e0e000e0e0e00f0f00000e0e0000
  | 1, 4 => 0xf0a00000f0a00000000f0f0000f0f0f0f00000f0ff000f0000000f0000f000f000f000000000000f0a0f0af0f0f0c0000000010101010f0f0f0f
  | 1, 5 => 0xf000f000f000f0f3030f0f03030f0ff0e00000f0e00007070707070707070000f0f000f0f0fc000f000c000f00f0a0f0a0f0a0f0a003000f0003000f
  | 1, 6 => 0xf0e0f0e0f0e0f0e0000c0c00000c0cf080f0800000000f010f010f010f01f0f000008080000000000000000f0fd0d0d0d0d0d0d0d404040404040404
  | 1, 7 => 0xf080f080f080f08f0f0f0f0f0f0c0cf0f0f0f0f0a0f0ac0c0c0c08080808e0e0e0e0c0c0c0cc080c080c080c0800000000303030300000000c0c0c0c
  | 1, 8 => 0xf0f0c0c0f0f0000c0c0c0c0c0c0000f0f03030f0f0303202020202020202f030f030f030f03f050f050f050f05f0f0f0f0a0a0000c0c0c0c0c000c00
  | 1, 9 => 0xc0c0c0c0f0f0f0f000050500000505005000500050005f0f0f0a0f0f0f0af0f0e0e0f0f0e0ef000f0f0f000f0f303030300000000c0c08080c0c0808
  | 1, 10 => 0xf000ff0f0f0f08080808f0a0f0a0f000f00f0f0f0f0e0e0e0eb0b0b0b0b0b0b0b
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xf01001a4021901004051801004171201164150f01004100f00144121301004031200044050100114100f010e40301000d40300040c40b01080a4090108074060500044030201004
  | 4, 0, 1 => 0x10030f2340b03222140920010040302000440b01000a4051e01084051201004090100074030f011f41e01000740b01001d40b030108403091c084051b010040501000c40b0500044
  | 4, 0, 2 => 0x1000a0c4202d010040b01000740b2c010040b0308044030f012b40b030100403091c004032a01004050922214060100074290501004280927004260901084250901004032401004
  | 4, 0, 3 => 0x336010040b17011640301000c40309223540605010040b340100410030f3340b32010042a32010041201000a40b31010040b30010042f03012e4050908044
  | 5, 0, 0 => 0x104301000751003420100510030004415400f01003d5100f3201085000302010040f013f000a5103e0f010050f01080a3d517050901005100f013c3b510033a01085060b030100503390100385370b030100510310f01085
  | 5, 0, 1 => 0x100b030108510430501085104f2c01005104e0308045104d01004a5100f01004c505090100385100100074b52c01004a3d5480f46000a5030f49010854803474600510030908045100300044550344120100510340f01085
  | 5, 0, 2 => 0x30100453d503570f010051044130100556030901005102c090100510550f01005030100413d510030f08045370509010050f0100071d510034400045100554010050b530301005104e5201005100f515000505090127005
  | 5, 0, 3 => 0xb035d01005104e2c010050f4901000a5100f01005c510090100075105b0f01005030f5a01385035900043d51017440116510130f01085100900040a51058030100510033901085100f00041d5030901083d510344701005
  | 5, 0, 4 => 0xb030100085100f0100625050f00043d5030f22492150b03015000510030004615600501004a5104e0100075104e00040a5100100453b5480309460051001084a0a510030f1c085105f035e0054e0301083d5100f2232215
  | 5, 0, 5 => 0x1043030004503630f000454e0301000c5100f00040a5030f013f005104e30010054e0b0300045484e0346005030f01083d5102c0f010051005090108510050100455034401003d510050100415100b01000a50b030100215
  | 5, 0, 6 => 0x48030f46005664e030100563130f0100510093201005030f2246385104e31010052805090100510035901085103901000a5104e05010850901000a3d510030f01655106434010050f01001d3d5100f0100075430b0501005
  | 5, 0, 7 => 0x104e3401005100f200100510050f01085000b0301084104e32010050300044a3d5030100613d50309490100503090146085100544010054e01000a3d5030f01000c510530f500850b030f000451003670100510340901005
  | 5, 0, 8 => 0x100301006d56c030f01005030901000750f01000a3d5055901003d5100301006b54e034901005106a0f01005034701003d5050901002150509010008510033a0100510690f01005050901500051003680004566030f01005
  | 5, 0, 9 => 0x30f490100503120f01005100500044a51005010061548030f00735030f0172715030f22213d5105901000a500090100074700f01000a510340f01005030901006f5100f32010056e030f0108510031e00045430301003d5
  | 5, 0, 10 => 0xb01000a410280f270051017090116510260f01085100547010054e0b0501005104e0300045090146000a50305090108510250f010050f0146001d5030f01753d5104d0f010850b0301000a52c0f01083d510037401085
  | 5, 0, 11 => 0x10050f22215100f50007b5100301007a5790b0301005104e170116510780301005031e01003d510770f01005037601003d500050901084100b03010051001004a1d51043050100505630f010054f0301003d51001080a455
  | 5, 0, 12 => 0x50f01001d54e0301003d5100f01008150b0301002e510170f01165107401000a52f0b030100503090138085030f01008050501004a3d57f030f017e5100f7d01005107c0f01165600f0100075100501004b510030f00045
  | 5, 0, 13 => 0x10015000455030f01003d510520f00045100322214a5860309010050309010071510032274215100385010054e03700100510840f0183510051e01005034201003d560050f0108510820f01005050901000a510030f1c005
  | 5, 0, 14 => 0xb032201005030f08043d5102c0f000451001001d8b57f030901085031e01460055f0b0301005100359010058a030f01005104e05010054f2c01003d548340f460051003890100510060300045030f010088510870301005
  | 5, 0, 15 => 0x10030f219058f030f010051001001d4550b0301000c58e030f01005520f01003d510030f8d00510030f65045108c0f01005100f0004075600b03010056043050100510050f01005000b03010042c0901003d50f492001005
  | 5, 1, 0 => 0xf0100073d5030f01389451001000a41500051e0100403090100735100f01009352c0f01003d5100f01920a51003010011503051e0100510050f0804591050f0100503492d010050f493201005060301003d54e2c01003d5
  | 5, 1, 1 => 0x310f01003d510039701085604e0501005100308044a52c0f0100715960b03010050b03010041503092246005600509010050309010035537030f38045100f010095510060501005102c59010050509220100560051e01005
  | 5, 1, 2 => 0x340f01003d560050f0100548050f460050f3201003d503630f0108510039d0100510030f229c5109b0f01005100301009a51003990100570190f01005100301000c51003470108506030146005104401000a510980f01005
  | 5, 1, 3 => 0x100312010050b0301003d51001004a075030f01009e5430501003d505090100075100100610a5100501006b5102c01004a510030f223550b0301009f5031201001652c0f01460054e0301009e55901000a3d510035401005
  | 5, 1, 4 => 0x10a401000a510030100a352c050f01005a1030f01005030f0100a25100f225016500060501004050f490100510030100415104301000a5480346004a54e0b01000a510030f0192506030501005a14e0301005030f0100a05
  | 5, 1, 5 => 0x3090100a65000301000c41003440100503497401005103201004a5104e01001d5a50901000a5a50f01001d51032740100501004a0a3d5100b0501005170f01163d5430b03010050b0f01000a5100901001d5100f22210a5
  | 5, 1, 6 => 0x104e01000a51003092221510ad0f0100510030f22ac5100f0100ab51001aa000a5035901003d54e0501003d5100f01001d50b0301460051003a9019f510030100a85101e01000a5034901004a5050901003d5100f0100a75
  | 5, 1, 7 => 0xb050100410030f2221510b30f01005050f0100b250b030501005101701164a51043030100510030fb1b05100f01000a5100559010051003af010054e0b0301005104e032221510530f00ae5109d3201005050f01003d5
  | 5, 1, 8 => 0x3b50f01005100574010052c0f0100a65100601000a51043520100510037601005104f03010052c5901003d501000a453d5a5030901005100f08040a51003b40100566030100415037401003d5
  | 6, 0, 0 => 0x10030100384a653030f01003d610030f002104610030f000804610030f500004660104e0301006030f01460038610030f01083d6105f030f0100610030f0100b661056030f0100600104e0301005104e0322010063710050f0100610035d0f0004600100501004a5
  | 6, 0, 1 => 0x35d0f01003d637100301004a610030f01bc006030f01003da6637104d0f01006100f0100040a610030fbb010061084030f0100610030f01ba0066010030f010064810030f4600610030f0100b96030f01003db861003b70f0100610030f010883610030f2201006
  | 6, 0, 2 => 0x96104e030100610030f0100ae60010520f01005104e030100416be10030f010061028050f010061003520f01006100f01000a3d6030f0100213d60010030f08045030f0100083d6bd10030f01006035d700f01006030f0150003d648030f01460061053050f01006
  | 6, 0, 3 => 0x10030f00040a6c110030f0100610050f010021610050f010008610530301004a6030f0172003d610030f010041610050f015000610030f0016046102c030f0100610030f01c0006001006030100510055d0f0100610030f49010061003bf0f0100610030f0146086
  | 6, 0, 4 => 0x10030901003d610030f0100c461003c30f00046104e0301009f6104e030f010861030030f01006104e03010004600100f010007500100f00040a51003c20f0100610030f01006f600030f01083d500102c0f0100510030f010007610030901000469610030f01006
  | 6, 0, 5 => 0x30f01000a3d60010050f0108510030100214a610030100084a610030f01009f61017030f0108610030f010004610030150004a6104e0301003d610c5030f000461003440f010061003310f01006100f0146000a61003050f010860048030f460057910030f00046
  | 6, 0, 6 => 0x79030f01003d6001003090004510030f0138086104e0f01000a60010340f01005100f01000a3b600100f320100510030f5101006100f22320100610030f01003d6000f01000a3d51003340f0100603590f01003d610030f320100610030f01c60060010310f01005
  | 6, 0, 7 => 0x10030f01087e610170f01000a6100309014600600104e03000454e0b030f0100610030f0100b2600100301084a510170f010016610a9130f01006104303050100610050f01000a610030f010083600030f49010051003700f010061003a90f00046030f224901006
  | 6, 0, 8 => 0x4810030f0108610030f0100c96100f013c000a66010030f000460010030f000457910050f01006104e03014600610030f220004610030f01c800610c7030f0100600100b030100500104305010058610030f010061043030f0100610030f01007163710030f01086
  | 6, 0, 9 => 0x101703090100610cc4e030100610cb030f010061053030f0108637100f01000a61003050901006001001004a0a5102c0f01003d6004e0301003d50010170f0116510030f0146006100301004a0a67f10030f0108610ca0f01000a61017030f0116600030901003d5
  | 6, 0, 10 => 0x10050f220100600030901460051003050f01006107c030f0100610030f010073610030f01009c6001003590100500104e05010050003700f01005104e170301006481003470100660030f01003d6104e03050100600030f01003d50010050901005030f2201003d6
  | 6, 0, 11 => 0x1003227401006105d0f01000a637104e03010061003ca0f010062c030f01003d610030f0100ce610030f0100cd610030f013c006371003090100610030f0004c4610030f22460066010050f0100610030f01003560010050f0100500000b03010041017030f01006
  | 6, 0, 12 => 0x10034401001660000050901004001001000a4553710030f0100610030fb101086100f0100210a660100301004a6100f0150000a6000305090100510030f01d000610030fcf0100610032201004a6100301000a456100f015000166002c0f01003d560030f0146006
  | 6, 0, 13 => 0x104e030100216104e030150006a5100f01000a6104e035d0100610035901003d6100309010021610030901500060060050f0100510030f0100ac610030f01009061003d20f01006100f01000a1d6d110030f010066003050f0100610050f01006f610050f0100076
  | 6, 0, 14 => 0x10030901000a610030f01001d610030f22012160010034401005100301004a3d6d310030f01006100b030f010061043050f01006030f0146003d679100f01000a6001003010041510030f010021610030f0150006104e0b030100610050f01003d610030f0100a66
  | 6, 0, 15 => 0x104e050f01006004e0b030100579104e030100610030f01000a600050f01003d5001003010061500104e01000a5a510030f0100603050f01003d610030f2250006104e0301000a600035901003d500100901000a54e030f01003d600100f01001d510050f0146006
  | 6, 1, 0 => 0x60100309010067910520f0100610030922010066010031e0100610030501004a637030f01003d6000301004a3d510030f0100d46000b030f010050010030f2221560100f01000a6001043030100500100f01000a51003590f01006100f2201000a6
  | 7, 0, 0 => 0x10035d0f010063710030f0100600100301004a50010050f010051017030f010061003050f01006104e030f0100600030f01003d510030f01460060010030f0004510030f01003d610030f01000466010030f010060010030f0100510030f220100600104e0301005
  | 7, 0, 1 => 0x100309010057910030f0100600100f01000a510030f01000a610030f010021610030f0150006
  | 8, 0, 0 => 0x10030f01005
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 52
  | 8 => 44
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xdf6fffffe7fc3fc82400668ed9fff20fc07e7e49c332e24c198e9250
  | 0, 1 => 0xf0dce3e6655c8bc0c0db1e0006d8ffffc938006f81ffc3720e06716daf
  | 0, 2 => 0xff74fe866104803fc8241e6730de0fc20f007e7e49c0000c01fffff270
  | 0, 3 => 0xcc74feff86e71c0037c0e19971260fcfc938006fb7c3f082401e1b9070
  | 0, 4 => 0xcc209007f907e03fc83f0199f927000cc018667e49c330c24819841200
  | 0, 5 => 0xfffc938663a494303720e1fe41f8f338b0107e7e49c3fff3ce1ff71260
  | 0, 6 => 0xffff9387e7e49c330c2481fe41200ff33fe7e6104803f083c01fe61fc0
  | 0, 7 => 0xccff9387f91fe3c0001b1f99ff27f005402879ee77f3c3720e198e9250
  | 0, 8 => 0xf0dc838665c498003700f9f9f9e7cfffcf3e786e71f0000c007fe41f80
  | 0, 9 => 0xfffcffffffe7ff3fc8240001bedff00dc63e07918e0f33f24e1ffff270
  | 0, 10 => 0xfcfc9387fdc4983f082401f9f9e7cffb8ff07f90780332e24c19841200
  | 0, 11 => 0xfffcffe665c4983f3f3cf867bedffff20fc7e67e49c3c373bfffff9e7c
  | 0, 12 => 0xfcfc9387fffc9cf3192421fff9e7cfcfc938006e01c03c8c401ffffff0
  | 0, 13 => 0xcc209007fffffc0000c001ffff3f300030c1ff907e0ffc8ff07f9f9e7c
  | 0, 14 => 0xff20fc0786e77f331d24a181b907033476cfe63a7f7c0000001f9f9270
  | 0, 15 => 0xfffffff99c580833082401fee9250004700f87918803ffffcf9fff9270
  | 1, 0 => 0xff23fc07ffffffff3f3cf9ff57faf33006c07f907800037c0f80000000
  | 1, 1 => 0xffffff87ffe49c332e24c1f841e0000dc0387fffffffc373bfe0606d8f
  | 1, 2 => 0xf0dce3e7ffffff0037c0e00000d8f03df0ffe67e49c3fffe4e06606d8f
  | 1, 3 => 0xcc7492800003633f3f3cf99841200fc20f000610080333f24e1fe41200
  | 1, 4 => 0xdc03e00003603fffe4ffe1b907c0f231c000003033fff24e06606d8f
  | 1, 5 => 0xf0dce3f99efb7fff083c00679edbf00df0ffe06e41f3f3f3cf80606183
  | 1, 6 => 0xfcfcf3e004c0183f3f24e1e7bfdffff209000000003ffeeffde0110020
  | 1, 7 => 0xfcfcf3e7fffffc3ffffcf99971260ccfc938665c49800001b1e0000000
  | 1, 8 => 0xffb8ff0665c4983fd9ff3e0088010f3dfefff9eff7fffffe4e19971260
  | 1, 9 => 0xccb8ff7804580bc0c0c307fff9ffcfffcff8786ff1fccd1c0219861240
  | 1, 10 => 0x183ffff9387e7e79f3fffe4e1feeffdf
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3ffffffe07e03ff00000aa8a495ffc0fc07d600002aaeb6d4aaeb6d5
  | 0, 1 => 0xf0c0e3e2aa55aa828ffffe007ffffffc0000001f81ffc300001551492a
  | 0, 2 => 0xfff5feaaaa05a03ff000feaaf44eaf5c0f407ae0000000fc0fffffe000
  | 0, 3 => 0x55754957860700000fc001557492afac0d80001ffe03eb00001e181800
  | 0, 4 => 0xaa800007fe02403ff00901ff80000ffcf6dffffffffc00c2481ff80000
  | 0, 5 => 0xfff5b6aaaa00003c300001ff81fffaa8ab6affe00003ff03801fff5b6a
  | 0, 6 => 0xffffb6af860000000c0001ff81b0000309207fe07e03eb03e01ffe1fc0
  | 0, 7 => 0x557f0007fe07e000003ffeaaff6ff003502afd6075f3c3028a8aaea000
  | 0, 8 => 0xf0c0c34555d000000000f9eb81efcffc0e3e78607bf400fc007ff81fea
  | 0, 9 => 0xffc0fffffe07ff3ff02d00007e4ff0000e3e079f8e0ffffc001ffffb6a
  | 0, 10 => 0xffff0007ffd0003d700001eb81c7cfffaff57fe07003ffebfd55501b00
  | 0, 11 => 0xfffafff55406da3ebebefc007e07fffc0fd57fffdb57c303fffff81efc
  | 0, 12 => 0xf5c0b407fff800d5516d2bff81f7cf5f5000001f81fc3cfc001fffff80
  | 0, 13 => 0x55400007fffa40000fc001fffe102003f1c1ffe07e0fff17f03f581f7c
  | 0, 14 => 0xffc0feaf8607ff155d7fffe181c7c5545fffaabafffc0002dabf5f4000
  | 0, 15 => 0xffff49555450003ff02d01ffeb6d5000500a879f8c0bffff8f9ff816d4
  | 1, 0 => 0xfffffc07fff9257c303cf9ff95faaaa804807fe07c0000fc0f80001fff
  | 1, 1 => 0xffff2407fff8002aaebffff581c0000000007fff8003c3039fa1415fff
  | 1, 2 => 0xf0c04147ffffff000fc0d4000092a0a3f0bfaabfdbffffff6000000000
  | 1, 3 => 0x5540b6a00007ff3ff03ff80001200f0c0f00079f8e0fff03ff9ff81f80
  | 1, 4 => 0x3503e80007e03fffc0ffe18007c0f3f1c000007bf7ffe80000001fff
  | 1, 5 => 0xf0c0e3faabf93ffff03f01ff9edbf003f1ffd04061f3d7d7dfa0a7e083
  | 1, 6 => 0xfffffff801d01abc3c0001e181c7cffc0900000001feaaeb6d5551492a
  | 1, 7 => 0xf0f0f3e7fffffabffffdfb5575240ffffdb5505869a0000092a0001b6a
  | 1, 8 => 0xfffafc0555d6c03ff17f2aaa8a495f5c5e7efd6575fbfffed015575868
  | 1, 9 => 0xaabafff800500a82828205ffebffdffffffff87ff1fd55140015561b40
  | 1, 10 => 0x383ffff9207afaf1f3ffffffeaaeb6d5
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 29 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 29 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 213 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 213 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 213 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 213 then wireAt i else 0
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
  | 4 => 24
  | 5 => 121
  | 6 => 78
  | 7 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfb40d679edbc3002ed99e532ec572e9ce1c806a6d6de5e1da16a5af2a10a221197e7468197b8ab3e9626aaf591b5d2409112af7d8855f1fb864cc11256a290494c83bed34c33b6194b8906923a442d5f39047a6e38690d0f350850660136b248
  | 5, 0 => 0x6c34ad646872c81b67fe672b670c46a4665d43a6640210bd5fa284fe5e0ea6725c0768915a29449c5475dc905436961253617b6d518fca9751417a2650c12a9d50a24a915034b3544b4a60c04af2a4bb4ae701504a07aa2a49e6b49a424f3895404bd3e2400634443f7f55a33e6b297c3e10334d3d15089d39ee452d399f754036ba2bea343fded4338667e630c6c19f2f91c9742f492c732a6e3df129de22a228eead6f28b91c4728a5e31325bcafb1253c66e621c98ad11b4e7d4b1a041bdf164e919914f1c1e412f8f5201222b453110c83000f0260ba0cef0a220a11742b0970e87a0658de2f059a46bb04942e5402f57739020147a00062450f0023559f
  | 5, 1 => 0xfe4558e9fb7d65c7fb2c1455f9d48034f34fedfbf0dd32ccecc8aa08ecb908c5ec572e9cec0241b9ebbbc13de6f79830e65c2ad1dd9e4c51dbfc00f4db830d30d97fc8e3d7c127e7d43dba4ad2d7c7e7d2d3d01bd191eff4c83c15a4c3c43c5cc372770dc328cefdc217b8cdbe541c7bba35611cb94721c9b92c060fb4a26cc7b43f2a19b315219fb0153d82a80cf89fa6f5d577a3db0f5aa2ffda95a243b1889e25c2ee9626aaf5944c7ddc9113e54390c714898e23c4498bc1a5578a9ace2889ab67f77b616c4d74bf188e72d5c74e71724419710827686eca8d4e6d93b8b56d29b8a8
  | 6, 0 => 0xd0fd7416ce1d5439cc7c29d1be541c7bb8c0f885b5f0be62b31a5cbfb2a3e9edb226581ea5a38837a533b691a3954a7c949eeb849113e5438e23c449864fd87f836d2b3f8114018c771306257407ca1a730a829271f4eae16ecfc86e6dc3019c6daaec266cb2dc486872c81b68420393634ac2495fa284fe5f4ab62b5e63dae358f1d00356fd873c5475dc90523241d64d0b67864c2eb474494e4b3543cbfcf342ab3da93f6af7753ce606333a9ef4f83a63e2f4380242eb378eeb7930d9886e2d2ec19c2cc19fda28a459e9214ab403201c809d19c45e54170178b30fed498e0fb6f6d10f0260ba0a625f7c064470e204942e540447e2470387678202ba013b
  | 6, 1 => 0xff8168a2ff3497e8fe4558e9fc9147a8f9d48034f6194ea3ebb17d13e66165f1e17805f1dc013c14daf47542d7735298d6dc53aed579ca03
  | 7, 0 => 0xff8168a2771306256cb2dc4843cbfcf3
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xc010000200400000a100003104000006100000384000000000000084000084100c803880320412009031080324c8200003204032002200c80288032006200d020080048c8200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x300a94006038c06280441846010820
  | 5, 0 => 0x7956d62a105b18c714aa2ad8f2b18c735855a8a6
  | 5, 1 => 0x2b25063d8d2958f2ac452b8ae615852a9f081625
  | 5, 2 => 0x2a9850258d2b4b02b0a52c185632107bcaf614ac
  | 5, 3 => 0xc695856b0a5614a5614b02c18d7b4ac
  | 6, 0 => 0x6318c8398c8318b6316c5b14c641926318c2ad90
  | 6, 1 => 0x631ac630ac6398d631856358c630ac6318c631ac
  | 6, 2 => 0x1856318c61585631b0
  | 7, 0 => 0x6318c
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 8 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_51 roots_51 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 5 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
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
private theorem z5_384 : ∀ i, 384 ≤ i → i < 398 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 384 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 398 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split z5_144 (range_split z5_160 z5_176)))) (range_split (range_split (range_split z5_192 (range_split z5_208 z5_224)) (range_split z5_240 (range_split z5_256 z5_272))) (range_split (range_split z5_288 (range_split z5_304 z5_320)) (range_split (range_split z5_336 z5_352) (range_split z5_368 z5_384)))))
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
private theorem z6_256 : ∀ i, 256 ≤ i → i < 271 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 256 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 271 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 (range_split z6_240 z6_256)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 22 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 22 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 9 := by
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

theorem low_59 : Lower dom_59 roots_59 goal_59 9 := S_59.noCircuit

theorem low_61 : Lower dom_61 roots_61 goal_61 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3333000033330000, 12, 28)] (by decide +kernel) (by decide +kernel) low_45

def isoMv_62 : List (Nat × Nat) := [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_62 : Lower dom_62 roots_62 goal_62 6 :=
  lower_iso isoMv_62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61

namespace S_63
def pairsG : List (Nat × Nat) := [(0, 1), (0, 2), (0, 4), (12, 4), (13, 5), (14, 6), (15, 7), (23, 7), (8, 9), (8, 10), (13, 9), (41, 9), (14, 10), (42, 10), (15, 11), (43, 11), (12, 28), (13, 29), (14, 30), (16, 17), (16, 18), (16, 20), (23, 19), (51, 19), (23, 21), (23, 22), (24, 25), (24, 26), (24, 28), (31, 27), (59, 27), (31, 29), (31, 30), (32, 33), (32, 34), (32, 36), (41, 33), (42, 34), (43, 35), (51, 35), (44, 36), (45, 37), (46, 38), (47, 39), (55, 39), (41, 57), (42, 58), (44, 60), (45, 61), (46, 62), (48, 49), (48, 50), (48, 52), (51, 49), (51, 50), (55, 53), (55, 54), (56, 57), (56, 58), (56, 60), (59, 57), (59, 58), (63, 61), (63, 62)]
def r1sG : List Nat := [0, 0, 0, 12, 13, 14, 15, 23, 8, 8, 13, 41, 14, 42, 15, 43, 12, 13, 14, 16, 16, 16, 23, 51, 23, 23, 24, 24, 24, 31, 59, 31, 31, 32, 32, 32, 41, 42, 43, 51, 44, 45, 46, 47, 55, 41, 42, 44, 45, 46, 48, 48, 48, 51, 51, 55, 55, 56, 56, 56, 59, 59, 63, 63]
def r2sG : List Nat := [1, 2, 4, 4, 5, 6, 7, 7, 9, 10, 9, 9, 10, 10, 11, 11, 28, 29, 30, 17, 18, 20, 19, 19, 21, 22, 25, 26, 28, 27, 27, 29, 30, 33, 34, 36, 33, 34, 35, 35, 36, 37, 38, 39, 39, 57, 58, 60, 61, 62, 49, 50, 52, 49, 50, 53, 54, 57, 58, 60, 57, 58, 61, 62]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [69540872519937]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 12
  | 6 => 114
  | 7 => 292
  | 8 => 128
  | 9 => 12
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xfadf2db3e27c2d6bb7bad9f3b434601d99a7360692f7cc5686a701386bcedebf69a05634439760e740ba5b353384f456
  | 6, 0 => 0x6caff7586c223512686e51d9682bc6ff67d59b01661467a161a85c2561a103755f932b0a5f3c4d2a5bf0e21359a4d84b590d3b7f57c5bdb95206e64b50e44819507bdd2c4ffafba84d0bc2944accd0644963539749149a1f47478da84686f5a243a6031e42ad9c65415d05273d30014b3a4e4c7c383ef5c936e33a503637fa36362148a0358d181c2dfd06a52dd1ad8b2c9c1faf2ac6310628c4002a288d0ab425a4e4292577677c22d5a26e22540d3d212acd6b1f0b83781e2a23361af635df1a1cd763196ca7cb17ba9f93155c002a0ef542660da2053a0d213aee0be2fe130b53b53e099f228407e689bb060a0c22054c2c5804ebb28c03d88c74003e89ff
  | 6, 1 => 0xfc02cecff221ca1be80a176fe1fd7feee134da7bdd1a5b1cdc20f739d12fc961d11ae06acbb1a1bcc66735e2bff1340fbfd7345bba8ae4c5b9c8fe22b84947d8b434601db39d4d71b28503beadb0c883aa13700ea6e3d100a38d3d59a377deb5a1c700aea07b61a49ebc5f909a8a0ce598789285961759cf90e36d768f2f69968c69fd018888c9e78759faf8851ec402834ea4ee81e51e22807bacaa7cd063437b5363087b40b9687ad0e9ad782415f1764690f57330edbd722046f471eabe566ee453ac6e39d3fc
  | 7, 0 => 0x1dd645d51da185e31be72dc11bd07d241b8f4bc21ab4cb9819f1274919b9c8681954cdfe19324a8918ad96e318917f94185ae16017bc20f015b5cecc154105961425a52613cd1cc61299e3c21255565b122391de1185825a1182c6e91100bba20f8f22d10f70f7370e59e4e30dcca99c0da2053a0d4e55230d2f75e70d16ec7b0c732b090c6465da0c1b94cd0bb355150b5c18b50ab1ebd10a668a080a1e717b08ae6dda0801277907b89345074a9e19072330e4062bdb560620bd3c050cdc22044d600a043f644503fe10b503d6b1e303b92f86037feef90331cac602db817802c256eb01eb76ea01b60d1501ace790019fb52f012ae199002526510014ac10
  | 7, 1 => 0x46a5aa9345bcb31e4587ac7f424c63d0423d3c4e40ee78033ef14cd93db2a2c53d35d18c3cfa499c3cb7623b3c65eb663c43a1fe3b3a508c3a7a6f1039ecf84738f9f1d038879a0738168c59380acf4536fc90e835d968a5346473883403b3df32f5b1f632b01489327951d13107d3ae3044b9102fedd83d2f8bb0982e19d2062e00a7792d0065ab2b33ca0b2acff44c2a9e670e2a09727129c9f84527c003a92773e486271201df26ce4d00269d048525c5372925836aef2577677c256a2da72565128125613c1524bff09523b0b507231f6da02304dae022b577c8227d2b9e2240400d21cfe53d212acd6b20de48f320a99be11fbc4f8e1ed2190f1ecad99b
  | 7, 2 => 0x7b39b67e7b07922d78f708f9789627c6780e15a177c666a776abcfae75603d3474ab750f7452eaad739605b4732b86d671faf0d171e21fda71c45d7b6ee652c66dc766ec6c76a9106ba8875c6b9b78996b77d9276b6c1e076b408f3a6a41b07369ad9a5168939ee0686e51d967068df5639a5bfb6287a976615f992e600a5ee35fa2262d5f1837695cd337745c74d5a15bebd32c5b3c93485a9cf1fb5a5f46385a391c3c58c718515710d068557784d65522f610534612f9530dd69552f219fd52162d2850af841c5008758d4f6f88a34eabf50f4cd086a44cba213e4c8b75b34ae36bba49c16cfa499b5245495faea748fd01174860daab4798997146b17d45
  | 7, 3 => 0xbd189bfabcdd587fbc7607b4ba1aaad3b97a58bbb8fa157bb6bae3a2b6a6b661b41a7aaab403b48eb28503beb0ec7e09afacb969af8ad50eaee5e214ad6a663fac3bcc57a77db8c7a76199bca6c478bfa5da4240a51841d6a3b71eeaa22151bea06bbb55a03a73ba9bf290959bd8bd039b52b258976c8913974a5a3995d6492b95ce122593050cdb9274f295900c104f8ff0a8ab8fb6970b8fa1088c8f2f8aec8f295bc48e1d4b798d7869e68b90331e8b34a47b8b226ac389a6aaae88d605128833f551882c96a28507e9eb82b6236a81a296648167be34804303077f5d02fb7f21f4997eed37017eb7f9e87e151cff7ca027e27c9266867c3f68397b5f89e4
  | 7, 4 => 0xfc02cecffbe92245fbe2fabffad3ffe0f9008fb6f635a2a4f5dbf51af5afd511f3a37ee6f34bcd0cef95be8dee28865dec0546f3e9c095dde0b9caaaddf7daf6dcc2d6ebda4e3c2ad817ac8ad54ef1afd52f464ed2b65212d227a095d01d5adecff020dccf6ae6fbccea3374ccbf29a0c9f8ee7ac8c629a1c89d7b8fc7a338ecc69e7be3c66c1ee5c3f04a81becb0aa5
  | 8, 0 => 0x5111b38450c1bb7d509f8ca3470ecdb246cd9c50455fb1d043ee7c4343cfd022438c549e417604ab3d88f5423d7b1e3a3cc117773b6b92a339dbea5039983571376a4f69375c328c369a694334bca48e33e83ed8315f0dca3092a0e22ff00c9c2f8bb0982e00a7792cf45da32ceb381e26dddbc72572009524fd448624c639ab2358f6eb22b3913a220a9a9b21da3c201dbf2e791d42c60e1ab4cb9819728323194d07b4189246be17237154169f5cd9159b56a614f312d4147387c81439cce413b478a2128177ed11f546a61106cdc7108a262d106602d20eccb7400d4c5b2b0ae68dfb097037230801277907e64197058c8cb80544cdf602f5fddb00f26ece
  | 8, 1 => 0xf98cef47f8350b36f4da989ff29bf981eace13c6e76e1fb8e3cc9162d5f72ec6d111535acdc8ba32c66c1ee5c3dbec7bc3827a75c016ba9bbeb9a4c8be620e8cba2b822db5c668b8b0b06ff8ab7128a0a77db8c7a5ef21d7a37b0919a304b735a156df1298b9baf89839f57d97a2ad88967edfc895cf50569542aab18cac4f718c0b847c8b3625d8895dd9a188ac191584fccbd184689b4d82469214810644fc7f2d59fd7f1e4fa97a7938dc78e4f5a276abcfae74e1c74f739f2b396e04382c6d7b8cdc6cb455396b9b78996ad542766a20792e6a04d46d6986998d67360e8c6438425e6013f4555ebd6c475a910ab55a24f22f5547c2ff53fc1e2652b23514
  | 9, 0 => 0xf61649e1e8e0e302c43bc065ba47a138b03b1c5fa4234630448b58423e51fe3b3ba45360242a74e0196926bf167ebc1d
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccc00cccccc00aaaaaaaaaaaaaaaa00ff00ff00ff00ffffffffff00000000ffffff00ffffff00ffff0000ffff0000f0f0f0f0f0f0f0f09999999999999999
  | 0, 1 => 0xcccc3333cccc3333aaaaaa55aaaaaa55cccccccccccccccc5555aaaa5555aaaaffffffff11111111ff00ff00ff00ff006666666666666666ffff0033ffff0033
  | 0, 2 => 0xeeeeeeeeeeeeeeee55555555555555550000ffaa0000ffaa003300ff003300ff0000ffff0000ffff9999111199991111aaaa5555aaaa55553333333333333333
  | 0, 3 => 0xcccc0000ccccffffffff555500005555111155551111aaaaeeeeaaaaeeee005500ff005500ffffffccccffffcccccccc0000cccc0000ffff0055ffff0055
  | 0, 4 => 0xffffff55ffffff5500aa00ff00aa00ffffffffff00330033ffff3333ffff33333333000033330000ffffaaaaffffaaaaaaaa0000aaaa0000ccccffffccccffff
  | 0, 5 => 0xaaaa2222aaaa2222ccccccffccccccff000000cc000000ccffffffff000000ff000000ff000000ff0033003300330033ffffffff333300003333111133331111
  | 0, 6 => 0x5555dddd5555ddddffcc0000ffcc0000ffff00ccffff00ccffffffff005500ffffaaff00ffaaff000000ff000000ff000000aaaa0000aaaaffaa0000ffaa0000
  | 0, 7 => 0xffffffff000000aa3333cccc3333cccc8888000088880000ffffffff00000055ff33ff33ff33ff3388888888888888881111111111111111ffffffff00110011
  | 0, 8 => 0xff55ff00ff55ff00007700ff007700ff00005555000055552222222222222222001100ff001100ff0000eeee0000eeeeddddddddddddddddbbbbbbbbbbbbbbbb
  | 0, 9 => 0xffcc0000ffccffffffff00550055aaaaaa00aaaaaa000000005500000055ffffffff00000033ffff8888ffff888800003333000033333333ffff3333ffff
  | 0, 10 => 0xffffffaaffffffaacccceeeecccceeeeffff0011ffff00110000ffee0000ffeef0f0f0fcf0f0f0fcffaaffaaffaaffaa7777777777777777aaaa00ffaaaa00ff
  | 0, 11 => 0x5555550055555500ff88ff88ff88ff88ffff0077ffff0077ffffffff00001111ffffffff00770077aaaaaaeeaaaaaaee00cc00ff00cc00ff0000ff880000ff88
  | 0, 12 => 0xffffeeeeffffeeeeddddccccddddcccc000000aa000000aaffffffccffffffccffccff00ffccff00ffccffccffccffcc0055005500550055eeeeaaaaeeeeaaaa
  | 0, 13 => 0xaaaaaaffaaaaaaffff33ff00ff33ff00cc00ff00cc00ff00ffeeff00ffeeff005555ffff5555ffffffee0000ffee0000cccc4444cccc44445555000055550000
  | 0, 14 => 0x4444444444444444ffff4444ffff44440055ffff0055ffffff55ff55ff55ff555544554455445544aabbaabbaabbaabbffeeffeeffeeffeecccc8888cccc8888
  | 0, 15 => 0xeeee0000eeee0000ff88ff00ff88ff00ffff5555ffff55550033ffff0033ffffaaaaffffaaaaffff3333330033333300ff11ff11ff11ff11ff00ffaaff00ffaa
  | 1, 0 => 0xeeeeeecceeeeeeccffffffeeffffffee0077007700770077ffaaff88ffaaff88eeeeeeaaeeeeeeaa0000003300000033cc88cc88cc88cc88ffeeffccffeeffcc
  | 1, 1 => 0xff22ff22ff22ff22333322223333222233223322332233220000111100001111ff00ffffff00ffffffffff88ffffff88eeeeee00eeeeee00ffeeffaaffeeffaa
  | 1, 2 => 0x11001100110011ff44ff44ff44ff44ffff1111ffff1111ff880000ff880000aa88aa88aa88aa88aa22aa22aa22aa22
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x40a010013504020a01125040a011110504020a0100504010f060550402010d0e504010d0c0550b020a0100504020109055040801070650402010005504030201005
  | 6, 0, 0 => 0x25080a010d0660424010623056042201211005604012006051f604020106101b604080a010d06600040a010f0651e02010d1605604020a010d1d604010d1c0513604010d061b136041a01190614604180a010610604020a0117006040a010d161560402010610146
  | 6, 0, 1 => 0x4010d16132b60436010d062b60435010d062b604020a0117096340233010d06604010610323160430010d061b60402010d2f0560402012e062d62c02010d062b604020107062a62902010d060560b020a010d066040a010628136042718010d0660402010d06266
  | 6, 0, 2 => 0x4023301161063f02010d062b600040a01063e525020a010d166040201173d0562c020a010d1663c0302010d06604083b010d0660b020a0116106040a013a391362c0302010610604020116102b62c03010d0613638020a010d066040318010d06604020a0137106
  | 6, 0, 3 => 0x402010d064662c010d06132b604020106102b634020a010d0660b0a010d06136040a01211045604240a011623604010d062613604020a010d006040116100513604020140440560402010d0643604020a011d10604010d0632426040301161013604020a0141406
  | 6, 0, 4 => 0x4020117510560402010d065060403010d064f64e0a010d061360402010d4d4c6040a010610156040302013a3964b020a010d066044a010d062b604011906054960402012f100562c020106102b6041a01064805604024701161060b020a0106106041a0119062b6
  | 6, 0, 5 => 0x402010d061460b02010d0605604020a013d39604360a0116106040a010d06586045702014d10604020156060560b0302010d06604550a010d0660402011610326040a010d065460402530d062b625360a010d06604020a01003a6040252014d1060402013a39056
  | 6, 0, 6 => 0x4020a01513960401173a0513604011610133260004020a01095045d0a010d0665c020a010d0665b020a010d0660402010d5a2b60b020a01173a6040201173a2b63402010d061b64e0302010d066040201061059629020a01161060004020a010050b020a013a396
  | 6, 0, 7 => 0x4020a013a39604020a0100396
  | 7, 0, 0 => 0x403010d1613604034a0a010d06700040a010d064f6045702010d062b700040336010d06604020a01600610704020106104405704020a010d165f700040233010d16600042233010d21604020a010d161f704025e0a010d167040352010d0613704520a010d0615704010d0605131f704025233010d067
  | 7, 0, 1 => 0x40106101332604180a010d0661704020a010610617040201410d160570004030201161060402470a010d06704020a01660d1670402010d062b65704030252010610704020a01170610704360a010d062a7040a01560d061370464360a010d06704626336010d06704620a010d16137040a010d0661137
  | 7, 0, 2 => 0x467020a01061070402010d06102b704031a22010d0670402010d0668057041a010d060513704020a010d1c0670004010d16051360457020a010d4d70422520a010d2170401170d061332704030201170d167041a0a0117190670004080a010d0664e02520a010d0670402620a011610704670a010d06137
  | 7, 0, 3 => 0x418020a010d06704026c01170d0670402010d06211b704020a011916107040201170d16057000402010d062b604671a0a01190670004220a010d6b6046a0a01170d067041a02010610057045703010d0613700040201161005600040a010d2145604010d063a051370004020a01690660004020a0156066
  | 7, 0, 4 => 0x4020a010d720670402710a010d1670402010d700605704020a0106102b70402010d6f062b70402010d40060570004026e010610604035230010d06700046402010706604300a01170d067000b020a010d0660004010d6d061360004026201070660457030201061070004300a0106106040201063a10057
  | 7, 0, 5 => 0x40233010d0660402010d066b0570402011719060570403020117070670476020a010d167040302010d162b700040a010d067560402740a01161070457020a010d16704020a010d21397040302010d063970457220a010d21704023b010d062a70402010d2116057002c02010d062b604020a010d06737
  | 7, 0, 6 => 0x4020a01161013704030a01061013704020a0116771070402790a010d0670402330a010610704010d0610051370402010610230570402010d063905704640a010d0613704780a010d0613704023b0a010d167040a010d1677137042202010d2105704330a010d06137000403010d0613604020a010d065f7
  | 7, 0, 7 => 0x422020a011610704036702010d06704620a010d067c7040201600d0605704020a010d16497040233010d061b700040263010d166040302010d06617041a0a010d1916704020a01410639704010d7b06051370004031a011906604026352010d067004e020a010d066042402010d060570403020106107a7
  | 7, 0, 8 => 0x4028033010d06704020a01064d1070402017f0d0605700040247010d066040a01170610137000402010d1632604020a01173a397040302012e0d06704027e0a010d067046a620a010d06700041a0119060560403020a01173a70004034a010d066040a010d16131f700047d0a010d686040201170d3a057
  | 7, 0, 9 => 0x402840a010d0670b020a010d0639704640302010706704030201830d06700040a0156061360403026201070670402010d1916057041a0a010d16137040302010d0716704020a010d0682704520a010d1613700040a01173a1360402710a01810670462360a010610704020a015116107046702010d06057
  | 7, 0, 10 => 0x4020a010d061470004010d06213260467020a01173a704640302010d0670471360a010d067040201170d062b704020a010d4016704020a010d064f7040302010d1677704030233010d0670004020106102b604020a013a16107040201200d0605704020a010d068570004010d06132b62c0302010d062b7
  | 7, 0, 11 => 0x4030201890d0670402880a010d067041a630a011906704020a01170d4d70403220a010d2170402010d160513704020a0106104470402010d06212b7000433010d06136002c020a010d066045e0a010d061370402630a010610704020a010d6f0670b020a01170d06704020a01870d06704860302010d067
  | 7, 0, 12 => 0x4240201061005704026c0a010d06700046336010d0660424020a010d16704020a0106108d704020a010d068c7040301170d06137001e020a010d1660402010d063d05704028b010d062b704023301170d067040a010d161013704020a011610237048a020a010d06704020a010d1639704020a01410d777
  | 7, 0, 13 => 0x29020a010d06604031a02010d16704028f0a010d0674e020a010d066170402620a01173a704030252010d1670004027e010d066047d020a0116107041a520a01190670004030201173a60401170d06051370402010d06054570004220a012110604020a0106108e70418520a010d06700040a0120061f6
  | 7, 0, 14 => 0x403025e010d06704020a010d0639704020a010d3a39704570302010d1670004300a010d1660422010d062105704020a0106901070402010d06770570457020a0106107041a02010d160570403010d06132b7040262010d062b700040201173a05604010d06210513704710a010d0613704020a010d69167
  | 7, 0, 15 => 0x402010d06510570004020a01173d6044a02010d0605704670a017f0d0670402010d06051f704020a014016107040302010d16107045e920a010d0670402010d064d2b704020a010691107000402010d06146040a010d06134f704716a0a010d06704020a010d064272c03020a010d067040302010d065f7
  | 7, 1, 0 => 0x4010d06321f600040a01161013604025e0a01173a70402940a010d16704030271010d0670004020a01404460004026c010d0660493020a010d06704020a011610397040201170d0632700046a0a010d0660402010d06132b70403020a01161070467020a010d0670402010d161005704020a011781067
  | 7, 1, 1 => 0x4020a010d06957040a010d06134270402710a01173a70402010d063a2b7002c0302010d0660004920a010d0660486020a010d067040a010d06391370402780a010d0670004020a012f1062c020a010d062b704026e0a010610704020a0117161070462360a010d167040302010d06827042202010d062b7
  | 7, 1, 2 => 0x4020a013a39604020a01890d067048a0302010d0670004020a0117516
  | 8, 0, 0 => 0x41a020a010d16704020a010d06161080004020a010621107041a02520a010d0680403020a010d062b8000402520a010d167000004020a01173a6045722020a010d06800040a010d0621137040252300a010d0680004020a01170610704025e0a010d063a8000462360a010d067000402740a010d0670004020a010d064d700040a01170d06137
  | 8, 0, 1 => 0x41a020a0119067040271520a010d06804020a010d06104480004020a010d0648700040a01200d061370422020a010d0610800000402010d062b60004020a010d810670004020a010d3a1670004220a010d062170467020a01170d0680402520a010d063a80004020a010d0677704020a01170d0621800048b0a010d0613704020a01177f0d068
  | 8, 0, 2 => 0x4020a010d16107000402300a010d067000004030201061060402520a010d061080403020a010d190680004620a010d061370004020a010d0651700044a020a010d06700000403010d061360000040233010d0660004020a010d061f70004025e0a010d067046403020a010d068000402630a010d067000402010d0613327045702520a010d068
  | 8, 0, 3 => 0x403020a010d06138000402010d0621057000402710a010d0670004020a01190610700040201170d060570402620a010d062180402330a010d062180000040201061005600040302010d0621700047d020a010d1670403020a010d064d8000004220a010d216000004010d06051360402620a01170d0680004020a01170d2170004030201170d067
  | 8, 0, 4 => 0x4020a010d0649700047d020a010d0670004640302010d0670004220a010d0613704020a01170d061680004030262010d0670004020a010d7b06704020a01170d061380004020a01061013700040a010d0616137040322020a010d0680004020a010d166870004020a010d0623700040302010d062b70403020a010d06168000457020a010d067
  | 8, 0, 5 => 0x4020a011610600040a010d063a137000402520a010610700040233010d062170000040a010d16136000004360a010d06600040302010d064d7046722020a010d0680004020a01410d1670403020a010d063a80402620a010d19068000403020a010d1670004020a0106104470422020a01170d06800040a010d06131f70402620a010d062a8
  | 8, 0, 6 => 0x4020a01170d3a70004020a01600d06700042202010d060570004023b0a01061070004020a010d06397000402010d06160570004032202010d067000402010d06051370402710a01170d06800040302010d061670004020a010d700670402620a010d061380004020a010d4006700040302010d0613704020a01170d063a800041a020a0106107
  | 8, 0, 7 => 0x41a22020a010d06804020a01170d063980403020a01170d0680004020a010d063d70004030a010d061370402620a010d069180402620a010d061080004020a010d062b7000402010d063a0570004028b0a010d067000467020a010d06700040302010d063a70004020a017f0d067041a02620a010d068000004010d06133260004020a010d06617
  | 9, 0, 0 => 0x402010d0605600040302010d06604020a010d0621704020a01170d06700040a010d061360403020a010d06704020a010d063a70004020a010d1660402520a010d0670422020a010d06704020a010d0616704020a010d06137
  | 10, 0, 0 => 0x4020a010d066
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 44
  | 6 => 52
  | 7 => 60
  | 8 => 68
  | 9 => 60
  | 10 => 52
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf1e25ce1e3c4f0e0f1e13ad1e3c2ccd001fc108e03f80087fffffffe4080a800fffffff1fffffff8fffc1081fff80080c1839f01a34754f8fffc99cffff9c3cf
  | 0, 1 => 0xf1e1b39fe3c30f9ff1e13adfe3c2ccd7f1e25ce1e3c4f0e00e1d2a501c3acc50fffffffe5cb9ab0ffe03ef71fc07ff780003663000063c30fffc108ffff80087
  | 0, 2 => 0xf1e37ef1e3c6fcf00e1ec52e1c3d332f0003ef700007ff78001c000e003800070003ef7e0007ff7ffffc918ffff9038ff1e2d5afe3c533af0e1da31e1c3b0f1f
  | 0, 3 => 0x24c600004f060fffffffe5cb8a8000e1c810e1c39030ff1e37ef1e3c6fcf0001c000e00380007fffe5ce1fffcf0e0f1e01081e3c00080fffc108ffff80087
  | 0, 4 => 0xffffffffffffffff01e0108e03c00087fffffffe40b8a807fffdb39ffffb0f9f0e1c00001c380000fffd3ad1fffaccd0f1e01081e3c00080f1e3ffffe3c7ffff
  | 0, 5 => 0xf1e13291e3c20c90f1e25cefe3c4f0e70000000000000000fffffffe4080a8070000000e00000007001c000e00380007fffffffe5cb8a8000e1c810e1c39030f
  | 0, 6 => 0xe1ecd6e1c3df36fffe01081ffc00080fffc1081fff80080fffffffe40b8a807ffe3fff1ffc7fff80003ef700007ff7800012a500002cc50ffe01081ffc00080
  | 0, 7 => 0xfffffffe4080a8000e1e4c601c3cf060f1e01081e3c00080fffffffe4080a807fe1fef7ffc3fff7ff1e018c1e3c0c0c00e1c810e1c39030ffffffffe40b8a807
  | 0, 8 => 0xfe1fef71fc3fff78001c000e003800070002c52e0005332f0001221000020c10001c000e0038000700036e700006fc70fffeddeffffdf3effffdbbdffffbcfdf
  | 0, 9 => 0x3ef700007ff78fffffffe40b8a807f1e13ad1e3c2ccd00000000e00000007fffffffe4080a807fffc18c1fff8c0c00001a31e00030f1f0e1fef7e1c3fff7f
  | 0, 10 => 0xfffffff1fffffff8f1e37ef1e3c6fcf0fffc108ffff800870003ef700007ff78c1839f01a34754f8ffe3fff1ffc7fff80e1fe73e1c3f3f3ff1e0108fe3c00087
  | 0, 11 => 0xe1ec5201c3d3328ffe3fff1ffc7fff8fffc108ffff80087fffffffe4081ab0ffffffffe40b8a807f1e13ad1e3c2ccd001e0108e03c000870003ef700007ff78
  | 0, 12 => 0xffff7ef1fffefcf0fffe5ce1fffcf0e00000000000000000fffffff1fffffff8ffe3fff1ffc7fff8ffe3fff1ffc7fff8001c000e00380007f1e13ad1e3c2ccd0
  | 0, 13 => 0xf1e13adfe3c2ccd7fe1fef71fc3fff78f003ef71e007ff78ffe3fff1ffc7fff80e1fef7e1c3fff7fffe01081ffc00080f1e254a1e3c430a00e1c00001c380000
  | 0, 14 => 0x2442000043020fffe54a1fffc30a0001fef7e003fff7ffe1fef7ffc3fff7f0e02c5201c053328f1fd3adfe3faccd7ffe3fff1ffc7fff8f1e018c1e3c0c0c0
  | 0, 15 => 0xf1e01081e3c00080ffe3fff1ffc7fff8fffed5affffd33af001fef7e003fff7ff1e3ffffe3c7ffff0e1da3101c3b0f18fe1fef7ffc3fff7ffe03ef71fc07ff78
  | 1, 0 => 0xf1e37ef1e3c6fcf0fffffff1fffffff8001c000e00380007ffe3fff1ffc7fff8f1e37ef1e3c6fcf00000000e00000007f1e25ce1e3c4f0e0ffe3fff1ffc7fff8
  | 1, 1 => 0xfe03ef71fc07ff780e1d22101c3a0c100e01a3101c030f180000810e0001030ffe03ef7ffc07ff7ffffffff1fffffff8f1e37ef1e3c6fcf0ffe3fff1ffc7fff8
  | 1, 2 => 0x1c000e00380007fe03ef71fc07ff78fffc918ffff9038fffe01081ffc00080f1e13ad1e3c2ccd0f0012a51e002cc50
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa54a40016ad4f20052a53ad2e5cacdd101fc1ffe03f800fffffffffe00000000ffffe001ffffff00ffffe001ffff0000c9939f09932700fc081099c870e1c0cc
  | 0, 1 => 0xa54a431b6ad40d1d52a5252ce5cacd2ea54a5ce56ad4f2e2ad5adad31a35cdd1fffffffe1021000cfe03e001fc07ff00f7ef66378f1e3f33ffffe31bffff001d
  | 0, 2 => 0xf7ef7ef7efdefff3ad5ac52d1a35322e00001ad20000ffd100b41ffe012800ff00001ffe0000ffff0810810870e1000c52a5252ce5ca322e5ab5a31a952b0d1d
  | 0, 3 => 0x1ce40000f2e2ffffffff1a350000ad5ac1091a35000c52a53ef6e5cafff301581ffe023000fffffffce5fffff2e2a54a40016ad40000ffffe52dffff002e
  | 0, 4 => 0xffffe52dffffff2e00a41ffe01c800fffffffffe0128001dffffe31bffff0d1d5ab5a000952b0000fffffad3ffffcdd152a52000e5ca0000a54a5fff6ad4ffff
  | 0, 5 => 0x52a52212e5ca0d11a54a5fff6ad4f2ff00001ce4000000e2fffffffe000000ff00001ffe000000ff00b4031a0128001dfffffffe952b00005ab5a108952b000c
  | 0, 6 => 0xad5added1a35f2eeff4be001fed70000fffffce5ffff00e2fffffffe023000fffea7e001fdcfff00000000000000ff0000001ad20000cdd1fea7e001fdcf0000
  | 0, 7 => 0xfffffffe000000d15ab5bce4952bf2e20000000060c00000fffffffe0000002efeb7e31bfd2fff1d000018c060c0c0c0081081081021000cfffffffe0020000c
  | 0, 8 => 0xff5be001fe37ff0001fc1ffe033800ff0000052c0000322e52a52212850a0d1100101ffe002000ff00001ef60000fff3ad5added7af5f2ee5ab5bbdaf5ebcddd
  | 0, 9 => 0x1ce40000ffe2fffffffe0230002e52a52000e5cacd000000052c0000002efffffffe0000001dfffff8c1ffffc0c00000031a00000d1d5ab5bffe952bffff
  | 0, 10 => 0xfffffad3ffffffd1a54a5ef76ad4fff3ffffe109ffff000c00001ef60000fff3c9939fed932700fefea7fad3fdcfffd1ffffe73f9f3f3f3f52a53ffee5ca00ff
  | 0, 11 => 0xad5ac0011a353200fe03f8c1fcc7ffc0ffffe73fffff003ffffffffe0000000cfffffffe0338003f52a53ef6e5cacdf301481ffe02d000ff000018c00000ffc0
  | 0, 12 => 0xfffffef7fffffff3ad5adce57af5f2e200001ad2000000d1fffffce5ffffffe2ff4be001fed7ff00ff4bfce5fed7ffe20158052c0230002ef7ef7ad3efdecdd1
  | 0, 13 => 0x52a53ffee5cacdfffeb7e001fd2fff00a40240016804ff00ffefe001ffdfff00ad5adfff1a35ffffffefe001ffdf0000a54a44256ad43222ad5ac0011a350000
  | 0, 14 => 0xa54a44250a143222ffffe425ffff322201581ffe0230ffffff5be52dfe37ff2ead4ac4251a15322252b53bdae5eacdddffeffef7ffdffff3a54a58c16ad4c0c0
  | 0, 15 => 0xf7ef6001efde0000fe03e001fcc7ff00ffffe52dffff322e00b41ffe0128ffff52a53ffee5caffff5ab5a000952b0d00fe13e109fc27ff0cfe03fad3fc07ffd1
  | 1, 0 => 0xf7ef7ce5efdeffe2fffffef7fffffff301fc073e0338003ffea7f8c1fdcfffc0f7ef7ad3efdeffd10000031a0000001da40258c168c4f2c0ffeffce5ffdfffe2
  | 1, 1 => 0xfea7e213fd0fff115ab5a212952b0d115aa5a212950b0d11000001080000000cfe03fffffc07fffffffff8c1ffffffc0f7ef6001efdeff00ffeffad3ffdfffd1
  | 1, 2 => 0x1001080020000cff4be425fe17ff22ffffe109ffff000cfe03e001fcc70000520138c0e4c2cdc052a52212e50acd11
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 150 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 150 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 150 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 150 then wireAt i else 0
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
  | 5 => 25
  | 6 => 588
  | 7 => 1570
  | 8 => 432
  | 9 => 23
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xdd1a5b1cd7d0423891a3b17289e2f8a98066af717ea37ca477cb72c46ab05cd164cb3df6619cd1a060fcfdaa5c6aef554d0bc29447c492f23ebb23e238b6d6a13223006230bd1d0923c528b221cd72061ede97f31dbce83b11d7e6840d213aee00b63d37
  | 6, 0 => 0x13125d25129fc1fd127c991e124bc9431242351f121d415511692337110c790110b11ec710847a160ffbfffe0fb71aff0f6c05de0f39fcf40efd143c0eccb7400e9fc0db0d5c77f80d587b960cbf84090c732b090c3a67f20be6965e0b6c7c7d0b3e9c900b2bb9260af5be5a0aab05840a8538b409d61b67098a606f0966ee9e09362df7090c533e0866d17f06e40dd106ca901906b1477205fcea2e0555afeb04b6353b04adef98044d600a03fe10b503e0701903d201c103b92f8603a64c47038826150306fda902f4c43f02ef01fd02c256eb02911c0a0240226301e500b901c7ad5d019b9df000d8e5c500a88ce0007849fb003ca43e003323540021c9e6
  | 6, 1 => 0x226e3cfb2240400d223cdded21bc5a55212fa551211fde4d20a99be1209bd2e6208986201fd528dc1f9eb0ea1ed6945c1ed2190f1eaf028e1e737ab11e6fe1fb1dd8228d1dca59811dbeb0891d4b3fa91d2f3b941c8279a41c4eba051c23e8ea1bcfa8c11ba6bf1d1b84a2d31b57a3d51ad487911ab4cb981aa3b9b519fa0894198d1a3b195c86cf19364e6a18eabcae187d087a1802111c17fdcabe17ceab0c17bfd772173fcca6170926b716f83af416e7af2716bbe5b916b5472416890e5c1658ec56165701d01615b49115c2a7f615b5cecc15410596151ea65e1515303f14ef3de414baca8d1470be70146e894814237f1014230f881395010a1324e9aa
  | 6, 2 => 0x3747122337077a42369a694335ff710d35f2a6ae35b458af355ce181351ea90434ab512833d318e6339031b03374c5813347b36532951f2932603d5831c5695e31912cf631442caf313de755313138da30ad829e30729549306b6373300f0d242f9118702f8bb0982f0df2ea2f097c482ef7fad02e00a7792d77d34b2bf7603a2b86667e2af1bccb2a5cb8c42a3265fc29ddc14f29c9f84529a503c4285edda127e942252799f2d02793fa5927879055277c87dd2775ea49276130b0275511a1265e39062612a6a025a14fec258759052582335c252ad67924d774bf24ce7c8c2402d8e5231184e822e8cc8f22c3483722b577c822935b7e2285a59f227ccb26
  | 6, 3 => 0x47b8326c47ab0a8547968786474fc3054749b23f46e8b79e46d75a7646bb6076465159e346175dfc45dc222845c35efa447a2b0e44457dfc44412f4844290d3c4418a12f43cfd02243b44f4d432bb462426dfb2a42371c4f4206359b417ecd76417ae7e7415fcf03414e28f7413f5a33413858824126cadd4105534d40410a5a403af9943fd97e243fa6295d3f3e6e993ef14cd93eb4a64f3e50adb33e3d98ac3d7b1e3a3d6089e83d5352743cc117773c6b9a2c3c5f1b003c2decb83c2d61af3c151c9b3b81e8653b7415ff3ae5e9063ac3e38b3a151ed13951b0e738dce7b138d422093860a14c385c9e563852e55a384880ae383d870537946b4a3753ea79
  | 6, 4 => 0x5bce51b95b5b8b7b5a6916355a20b2e059c9c79759c9995d59b1bcd2597e680b58b5dffd58a3698a57f08be05738c896568c060d564852af5642615355b4101f552376a754abee85549d9412546acdb35431070a53fe457453ed5d7f5391b86c532cafce532792b35321809251d0477051c8cde0519c8994516ca9f850e9b62c50a8883e506d52fe504483b24faab1384fa4fd2b4f6f88a34f3974284eccc47a4ebb7b344e875dd94e838fd64e31d03c4da391574d7af3f24d65da604d1ff2134cef8cc94cd086a44ca413f14c5e2edb4a92ee044a4ad3f74a086b76496d248148fd011748e6319848e58c7a48d8f3fd48b5533e48213b17481b4fe547ee0fc8
  | 6, 5 => 0x73e28caa730b6abe729c6145728802cd7262acdf72269beb71619400706c68bf7020915d6efe35746ef797e06ea8488b6e63675c6e430c616dd9e4066d47fe956d3734606c98e3326bbd63206b8242556b794a226b347b8c6aeeaf126a9bf0846a8fc1976a6b30016a6a5b956a4a9af06a3941826a1cc2606a10d72669ddf4ba69a5f60c69904ec96960455e69112a1668eb0da367734ea96754697766ad06a5657e37b664eae01564e74e2b6462b7fe642c2d216412729763f60d3f6307a40662d82c9f62ba0831628d2ef4628562b161639770615f992e6001cd815e4de1e55e4db6bc5e177c725df604e25d8665e55ccb41d05c76fb845c609c625bebd32c
  | 6, 6 => 0x8fde8f398fa1088c8f346e288ed678558d5faf9e8d46dee18d0dd43f8cea77e38c0b847c8bd505418b53d3b78ad3dad28a18015f897c50e588ffe95d88bd619288a39e3188808739883ba60a8779fbe086c1e3f285cee7ff859c1a6f8595536c855f036e8507e9eb84fccbd184fb7b4984689b4d8427e017833bb76a825791e281eeeba88169c1c080c701ba808545537feb3d6c7fd1c8247f87b5477f5d02fb7f5676647e3217717d960d987c2cfebf7a24941979c55aac79b2d101791366f178e6d0fd78ab430c785384f0780ed73277ce439077a096e077837e86771d62df76d4ca257651df8e7606508b7599c6ae7566191c74ab750f73fef70173f8f18e
  | 6, 7 => 0xb40e271cb3a738edb33ceaa7b2831dfdb242d147b1b92d94b0e6f78eaffe35d3af4f737baed08696ae6524b7acad01afab581427ab4dc883a99b84afa9032beca8cb6c5ca8c0f50ba8a3cc06a8436620a83d560fa7d6c39da7a3fc17a79c9d6da779327ea737ee4ca716c0d0a6c2b691a5e48862a5da4240a52c1265a4d2c795a41cad35a3e8e2e4a3548f93a1d639d89f37421c9ee51bae9ed2a53b9e22ad489d2fde669d290ee49d13f6189ce633969c7f14889c6f58379c095bb79b268cb09ad6e22c9a35e86e99c37c1a98aadf4f988835839847572a96557ece95ce122595202a37949199cf94402f9e917df35290840bcd90672e7e90219f5290128b2b
  | 6, 8 => 0xf31218a6f306c916f086158fefbdb25cee39698eec395daaeb5235ffe9c095dde989b504e8e0e302e7f53a1ee5e20fb2e552c852e4db98e8e3311851e2ee1242e273aff7e0818b75e0793a9adefd2283de2a2118dde57588dccb3a10dc78dfbbdc544e25d9f9fb5ad8a9ba4dd82bc6c6d7719fa5d64bd622d620e5d9d5ede292d4c8190fd120dba9d0f9cb6bd09e2b08cf6ae6fbcd7f779bccea3374cccb882bcc09d104cab7d73dca0ae503c976245bc9025f78c901606dc89d7b8fc77d6925c6960b02c672cac1c50309b2c3932fa0c2c1f4f1c20f8903c021bcacbf5d6d86bf2f4170beee9473beb9a4c8bd0e86c7bbb6eeedbafdb843ba204ac1b42b7a78
  | 6, 9 => 0xff0d80a2fc89b454fc6c1163fad6480efad3ffe0fa4b4062f8c7834ff652342df5dedc51f52aa0fdf3a37ee6f34bcd0c
  | 7, 0 => 0x728868106e40dd106e0c14b06d41df806d1977a06c9089806c6272f06a947f10648b01b0644bf330630021d0618f4030614be9f0613f48205c6c8a205b2eac50595164b058c8cb80573298d056af0ba0567fa51055450540544cdf605406a46051fef7c0512277904ee2aff04e70ca904ddb57304cfcbb004b1bc0e03afd08103a7a7ad03819751037b834d036a90620363f2ce036321e00361e5ad034547c70303aeb602f5fddb02e42d5302999ee9029758200253480f023de7c80229321f0221091901fde65c01dfe0b301b3c5c50178a59701766d81015f4010015c99440129179e0118105d00d64fc300cb0f8c00983ee90095b9cd008025c00079882c
  | 7, 1 => 0xd3101500d2e8f990cfdf2310cf20c9c0cdeecc20cd4b9400cd247b60c9328990c7d955a0c76b2fc0c7515ce0c3de4c00c3025590c2ff16d0c1f09b30c1de1fe0c0ba82f0bfce3aa0bfacb4f0bd79f820bac83940bab8a350b53118e0b49b0210b24a2690aeb10c50abac34f0a86ba110a5db90d0a51d1c70a2d480b0a200d4a0a1267610a0f27a809f7460b0993718c098a34cd097f4255097a53e00971ca1b09691cef09646595096007a6095806c9094b711c08fbb0f208eb11d108c04d1d086df8bb0869cb9a082b9e3d08198c990812e9d207e5086e07d4482407c8d1c207b7fb5607a6f79407a09209078c5152075c90200749dc2007493bb10735b008
  | 7, 2 => 0x138bc72e1383ce79134ffb8f134a1b2e12dd98a112ca7d2a12a15cce1288b04612678564125ba4821227f09d121c8a8a11f9c970119a2057119572bc11930a70115a8b5e1150714011466a2f113c00b6112ec5f5112b6c9010f31c5810ee9665109959ad108dfb00107c28dc106e2b6110391595102f57db0fe6c67b0fcf05c80fcc143d0fc08b880fb89c5c0fb19ba80fa21c940f7d0cdf0f747f2a0f713d840f5e8c8c0f44efe30f20ffba0edc4daa0edabba70ed51c0e0ebfdadc0e7b5b730e69f5e10e68f5ce0e56b56b0e4dee2b0e481d260e4468b30e2bde830e25fc200e2540ef0e1170b10df8e8330de050250dd6cf3b0db766cd0daeef0b0d7fc1df
  | 7, 3 => 0x19728323196f6736196926bf19689e5719651664194a9f6819364e6a18e0f11418da7e6718d9d53c18acb344189eabce187627b3184e04101843d43e183e4131182077a417e17fa417d900ce17c0c8c917a485a0178a89b61788ca1b176707ad1747ce4017226842171e0abb16c7550716a0d74d167ebc1d1637db9c161b6076161a947e15e78dfc15e3d4b915cf740115b8d2ee159b56a61599514b15907a511578ae8c1551c7dd14dd730214d158c514cce29314c3783114c1c47914bb851d14b7c4bd149a4ea1147387c8145be6f1143ab589142e49d6142d93f5142c65ed1419704e14061e1d140370d213fda56313e371eb13b4922613ad7a42138eec7e
  | 7, 4 => 0x2016bee31fce16b31fcafecc1fa9b9161f72fc451f49dc541f3e23d61f2f304f1f2604611ec8714f1eb906901e85d81f1e42180b1e0c97d61dfe632c1de6cdba1dd180501dc7c5df1dbf2e791daf8ff81d90782a1d7fe65b1d64beba1d3c317c1d134ea11d0839f91cfddd5e1cbc6c011ca711891ca1fc5c1c92106b1c88066d1c3444581c166f5f1bff6b811bf541bb1bdb1f341bbd40f41ba9074c1b8f8cf31b8240731b5aa7ce1b5236211b3b1e981b23c71b1b1b19511b01564c1adb9ef91ac426e21a9d137b1a8dde0a1a7cb64b1a51c6da1a0fd8341a0a201f1a08755d1a0397ba19f944a419f656af19dee4d419d3606619c79f4419763e0f19729319
  | 7, 5 => 0x27af0de927872db92730f4cd272f0ca9272d467d26dc5f202691dff6264b5eef264570c0263d6bf3263b31e126144d36260f3a9b25d1910e25c7bf3b25c57f8825c353c4259f1f6f2572009524fd448624fce11724d5ba0324ce7c8c24cde724248e50e92485e17f245dbecd2457de7a243eccea242a74e023f8458923f80a9023e95a4623a5583523a12dde237b121b2343ced923304577232ccd7d230f5231230e242c22fce12022f2275b22f2103122a61a21228c773d22798abe226f301822272e9b221bd38f21c8f19c219084bb2171d80121701c682161cccc213b8299212bd5322125b1672118d8ca2112506520fb4f1320b14afe20814bc42070a08e
  | 7, 6 => 0x2d8a2b0a2d58ca852d528c3d2d4508312cfda1512cf45da32ceb381e2cc6b4a22c60eef42c5a83292c3db6e22c1be5ab2c002f4b2bb7e6892ba8dec92b9d09942b93415e2b77caf02b343acd2af1bccb2ae3339f2ac5b9242ac4e6222ac1bcd92abf74ef2aafe6892aa75ad22a71985b2a20277c2a1fbbbc2a0b99cb29fff3a329ebfa5729c9cb49297cc0d42963dc9e295d1d6e2935e74629286ed3290c466228f432d328f04e5128ef1db128e0b01128d7aa4728d62a6228d0b9a828c3c87b28a401c6289b7f93289b69732898a3ce286f8452285367de284cca4a2841347c283f1c4d2831857727fd7f9d27d9266427d6774d27bf8f0327b90c3e27b0b5e3
  | 7, 7 => 0x35017f8434d143a234d0c55034c7ce2534c3851934b3dda7348e20d4346c53a4344173433434cfff342f5495342730a53401e4ed33c0d8fd337098c033536a9733513a603344fbd33344a17a331102a833036e7132c69f3432c20687327cd2243276ea7c3268995b323069d831c6561f315708a13146060b311656bb3113a1c030ec4ec230d580f83092a0e2308f3f3f302a880b300fb617300e1c3e2ff39f242ff00c9c2fd90f922fb2927d2fa75c792f81fb5c2f775b232f4cd03b2f45ff362f33f4072f2664432f1c546a2ee6a1a12ee11b4d2ea07b222e9119ab2e8cc1e52e8624512e8270162e80ed852e2cb24b2e24bb0c2e1313d52e11824d2dd5e411
  | 7, 8 => 0x3bd1ee373bc2caa43bbb8b303ba453603b72e60c3b22fa393b1c19073b1437703b0bddbf3aca73853aa265f23aa0f6463a9e17353a99cd023a6c909a3a48df3c3a1fbb533a16705a3a12271c3a0506b339df800d39dbea5039ad638a397c16663977cb6c39737e133946c717393738c13924d04338c12eb93872f2083861051338495668380f69e337f723b8376a4f69375c328c37505abd37460a9037410a95374100aa3722316636936f6836817d7636607174365b88e6364f25383630c0b936202af735d7765e35c4726635ac22d835a4da963592eb57359128c1358231293572de9c355ab1d0354c0f9d3545db6c353a35b93535d36d3532e67c3516fcf1
  | 7, 9 => 0x437e915243662798435ff13d433c1b4c43174d5442e4851042d30eae4258c7cf424b72b2422508f84222f01b41c52d2841be98b941b769044197cdb141842d454183d824417ae7e7417604ab415b109441588a44411de7c540fd3d9240afe27d40a1669c409f63a540557fc2405380cd404a4d193fdd96333fdb76ab3fc6f07c3fbcee743f96f1e83f9217ce3f775e1d3f02c1643efbbcfe3ee60e733eadf8b13e63aa123e51fe3b3e50adb33e4085f23dccbcab3dc733513da22b0c3d927cff3d7fe7e23d6f2a1f3d68e4823d0e653e3cf1b7f93ce8e9cf3cad01233ca51e343c7eb0e93c625be53c5fea2a3c4e2a8a3c3c2a323c2e28d93c0964e83bd23dc4
  | 7, 10 => 0x4c6a110a4c5e2edb4c3bfec74bef9b8c4bddeb9a4bb7c0614bb6a0f34b9c124d4b766c804b4480574b0d4c074aee95694ae809a44acd49174ac694f44a6005a64a4d8f334a4cd7ba4a22dbc94a0a944549b6faac49b1cb3f49a0cb714988577f48fe15a5489926a1486b9cc5485e935b485e62ff483a13a94804f0f947c2ddf347b78d7747ae1c504798a98247730c86474faf68473a6d9246f5e80846f4d90646da15bd466217a9462101e5461df00c460067fd45de9edc45bd00e645b5059c4591ff1b458efd94457fa75645761e3b455b926b4559b20f4544d0b5451adc714517335244d5ebfc448b5842442c5ec644290d3c43e12dec43a70ae5438c549e
  | 7, 11 => 0x545424d35446565454306802542e82fd542a9fec5426b2c653fbbe5e53ed427d53e05ed253c070b153be5018538beeb7537f76e6533d603a532862f0532792b352b8d9aa52b2351452a95e5d52996d67525ccee8524b30b6523c8439521c2316520a8f835206046451e1ba9751cea8ce519c8994512fe88d50fece0850fc017750ebe3bd50d06add50c083ea50b9f53e509f8ca350903fbe508bf31550871a39508168075067d0f3504b97f0503e3f225013ea854f5a6fd74f469df04ef8dc934ee29ddf4ed052bc4eccc47a4ebdb7684e7a72fa4e5727984dd9ec3c4d678b1c4d4015444d194e6b4d10dd8a4ced57874cb2d9fd4caa099a4ca0b7c64c8b8f13
  | 7, 12 => 0x5c7c04cf5c47f1045c46f4815c46243c5b96d7675b791fcb5b7034a45b6d297d5b4c7f215b3ade7c5b10def85b0631845aef23a75accf53e5aca5d735a910ab55a79a54a5a757c235a64b4d15a4eb54a5a4238f35a3cffa55a364b5e5a24f22f59d397da59cb15b4598f6cca5943b16558fc5c9c58a40ae158871ddb5874c9ef580fa51b580aba22580558f457e0996b57b0cc4c571941545718f8f75708418656f51c3656d3c2555695158656853fd15675d74f5664f51c5638135155f4ccc555eaa36555dcb79c5593c9de5586c77d5582580355784b9c555672e15547c2ff5539a68b5529dc49550d954955073dee54faefe554efd2d1548cc5b55469c3a6
  | 7, 13 => 0x64b7656c649ecde5647c4de66438425e6412729763e43a6763965c286388fa426354dce76347ee95633cbe4b632a33a462bc2e5c6291c0fa628562b1627d29de6245d479622d0e0961db2acb61d9161e61c98fa761bfce0461b1a3f561597ca761413016613e6a716130f73c61170055610981d060feacb060dd8b7660b6159e608f820d605cf992602bde88601d50b96013f4556006ceba5ff7d54a5fdec53c5fc7fb7a5f83829a5f63a4c65f6173f35f4c913f5f0b51575eb0a15f5e02f9755dfc82eb5de69a595db26f455da0cdef5d77cc6b5d529b5b5d470a605d4631575d34178c5d2de73a5d0c7e285d03b9ec5d0385705ce4938d5cd935075c870447
  | 7, 14 => 0x6bae951d6bab9a0f6ba935146ba70ca76b9ca6a46b9b9cb66b794a226b78b4ba6b52356d6b3017626b298e046accd4e26ac5e7666ac4e77d6aaaafcd6a90ffc86a697e6b6a4b76f66a38ec4f6a19fa6c6a03c48169fccf4469f45ddb69b624ad69b46fdc69aad33969904ec96986998d697e6e45697c5b60697828dc69548d24691de153691370b868bee2ec68b557e768a4a5e5689eda76688509b6684c91f4683c236c6821e50d67e36ec267d6a2c8676bb23d676ae4a9672836b9670425a966f41fba66c18c796678e4496658320f6602341965f1537665dc67c365af630c659781606584b432657bce9e6564da55655258d6652bc5bd64d9641d64c5c0a5
  | 7, 15 => 0x75d13e9275c905bf7590c5d17585cefb74cc570674c4f4bc74653a04745d9d98743b6ebe74252e827404923d73d2f705739f2b39739d6ef2738b1b16736f7e65735fe3877334bc7272ba3b1172b6cac772ab5f4f728802cd725c5d4b71ec8dba71d3a02871c5b78b7152b6dd714ceead71155ac471045df270cd5ae470ac39d1704b18026fef05cc6fc727d96fc2e55f6fc2e2136f93c2616f74ddbb6f6ddda66f6d0f5f6f508a4a6f2eb18f6f0638176ee55b736edf7c9c6ebe587b6e9f61156e9604b16e927cbe6e805e106e7696f56deba20f6dc5812b6da035b16d694bbc6d4190ff6cdc10756cd1684b6cba08316cb455396c453e1d6bc738476bb6c94b
  | 7, 16 => 0x808d6ce08086b7e68084d4d280458e7c803070bd7fd996ed7f89bf0c7f7fdc607f79ee287f2e03877f2d59fd7f1dbf9e7e5eb0787e5acc3f7e3df9a07e2cecd07df4c6537dc0d44a7d908acf7d80ec7b7d4a419d7c6ce8657c2e85b57bac4d1a7b8055d47b38ee6a7b2108ee7b103aa87afe8e727af139557ac9b1e87aba2e2f7a9eb29b7a372d217a02aabd79fc07f679f15f8f79ef6f1079c382167976ef1679716f92795752d27953cadf78f9477078e3a51a78de9bf378d0df787877a19e786dfc597862d689782d5275780ed7327806e964780521f677d9cbd577af4c9f77540ede773d6e7877323623771e7005771e3820769ada32765f42f57603a2dd
  | 7, 17 => 0x8b792e568b6a2f168b5cebb78b3b80918b33bd8c8b2f2b7f8b1b39fd8b04dcb88afb28808ab8da6e8a3722348a201d6f8a1656d289c7447a89c21aea89bec86f896dabdf8928487388ea7e1b88ac191588a972778826a034882173db87886c4b8778745f873771588662b58b8623d3ad861a5c81860c2be685fefde185c1934085940efa8574e552855f036e8515b8cd84fb3b228498ca8e8495622f84689b4d8444c2a6841cbaf983f73f8a83ea46fa83b377ea83afd67083a7f6e483a20274838cae8a833c7e948302b3d6828ac9e382469214821db3a2821875ff8200dc4781ac81698168cc8a8147aab08119fa0280fac72880d4780580c701ba80b8c97c
  | 7, 18 => 0x979e957997956ff4977cddc1973b0d5497173fd79709d55196fce5c6967edfc896305e1095d3addd95cf505695c7433b95a9808f94f20c5594ebeadf94e87956949410e39486a72a941fa7229418d2ec9400e2b093c41c0193b3d8f59370241693593a8c934f2dc492a41e069281b4d3925aa1b39231a2e691cac90e91950952915985fb91355c8991248d7d911fadd990f916c99071a97c90503754902ab44c8fa77c5c8f98755c8f7bf8f38f6f7fe28f69047f8f4ddcde8f375ab48edf64cb8eaa626e8ea38c208e902fad8e7124918e625b0d8e1d627c8db99b488db35bec8da0b6888d9225708d227ba88d0437758cb5433f8c86319f8bf16b828ba1dbf2
  | 7, 19 => 0xa4234630a3d38329a3a3d1d9a35a5a1da30914bca304b735a2dee76ea2785d63a214873fa1e53f60a1c22db6a166b8f8a15def42a14b3eada13bd84ba10922f3a0f982e0a0cfbfc5a0a58af5a07e65709f75beff9f4d1d919f37421c9f31eb719f2debc79e71a95d9df4f9a79d185a189d14bd429cebfdea9caed7489ca0aa3d9c926e6c9c6cacbb9c5909559c0945a09c02ad709be2b91f9be284ee9bd8f2ff9b9c0f759b65def89b3cd8b89adb35989a9a44729a4707359a35e86e9a1dcd2a9a1904f599b8363499b4ae41993548b0991a12f198f5fe4c98c3175c98b9baf898aadf4f989a6e7d9839f57d9836ef2697fd6b5a97e2daf797d861f897b23759
  | 7, 20 => 0xb2a1ce99b2831dfdb274a0a9b2466a4cb1a60c98b177d426b176d427b16daea2b146b474b12e1caeb03b1c5faff56afdafe3351bafbb9781afb5dacfafa76697afa392a4af40a0d5aed207f3aeb1faadae45eeb5ae368c74addc392fadbb0c5bad444677ad1760b6ad125b55ad09eef0acf9bbbcacf6fa26accfe86cac77f2fbac44f1dcabee24d7abd61055ab7128a0aad1b77aaa631bb8aa4f8b80a97fbb0aa927f774a917ebcda8869285a86f31f2a8214de1a8047d68a7ec13cca7ba6418a78974f5a778c454a76b4f4da75d1072a7352dc1a672bf8ba65571c8a632cacda5f87e3ba5ef21d7a5e2742fa5dbc247a5cc6a95a57de989a498c4b8a4426d47
  | 7, 21 => 0xc3077362c29fa425c1ce592cc1438dfbc1009540c0aa5d7fbff1fad5bec8c63dbeb9a4c8be937088be54e56bbe1aabf5bdc5a021bda123c0bd4a1200bce0ee17bc4e049dbbecc5edbbd5d798bbbb2494bb9554cdbb6bf353bb5f66ffbb49c479bb35131dbb07baebbb067030bac6d6c8ba47a138ba1ac1e3b9f78960b9713336b96b3271b95bf854b954afd2b9238bb6b7c51bbdb79ae05fb791368db70c5231b6af85aab66db2f5b63e8ff7b62da85bb5ca4c10b5c668b8b5b94823b5902909b58c339ab58b1f69b5692611b53d2ecbb5151766b49e1f0cb484ec52b4728320b46a87eeb4603763b42b7a78b40e271cb35f22cfb341a868b3129c5ab2dfd59f
  | 7, 22 => 0xd588a78ad57f7a4cd556d9bcd54e59b6d52c7513d5220327d4e7b833d4aee5e5d466f399d44c5213d40ba59bd3f88ffed3f580b8d3d3e2c2d3a8e0f7d3900776d36d52f2d323f9c6d30ee451d2d200f6d2ca2b1fd22df939d1c7e360d1bce9e0d0f3126dcf9d6ffdcf0d0abbcec333d3ceb64581ce6d09dece6b659dce46d685cdc8ba32cd359d45cd197cd1cd18a10acb5012d4cb199ae2caa5a3aaca7b84e0ca17292dc9a3c0f6c966dd57c928a34fc9025f78c8f15faac8c9026fc8144c74c80ecb22c77496fac72fa268c716eb34c6d9a3e1c6c3291fc6a09950c637ec13c4cf2a05c4aa4648c4927c81c43bc065c3d9842fc3827a75c35a0575c34759aa
  | 7, 23 => 0xee33f0d4ee2cc9b6ed34212bed105b43ecf0c9eaecc5cb2aecaefd5dec87d0bfec309f4aec15bfe8ebc159e9eb4b89a9eb124f7fea4e9f6fea4bd33bea159cccea080100e9840b59e9060583e8e0e302e777ce96e71e5c90e67043e3e660d2fee6341ff9e522c0f5e4db98e8e4a07e89e37cbfd9e2a3a791e283c095e25586e3e244b55ee1410c7ae0a57a9ee08278e7e010dfbadfdaf464df90644bdf68a2a3df5269e0defb386bde9849e3de49630fde020722ddfbf711dd9fe76fdd95649fdd4d1724dd29ad5edd28cce4dd2587bbdbebff0fdbb4b841dba270bddb818df6d9ca3983d8b7b395d7db0a89d6e2b88bd6827ea1d64c4e03d5cf0959d59f3e98
  | 7, 24 => 0xffc98605fea4321afd682a30fbe7fc61fba57992fb6f852efb50f6a5f9f779d9f9963cc4f99310e1f94c9c2ff91dd435f821a1bdf8037aa5f7fdd440f7f54a0af7ce2a05f751e86df6b5bc52f67e2edef61649e1f5ed84a4f5e05daef4ad3575f42bd9dcf3bd3f44f39639ddf2efbf72f280ddebf1784439f1649c4df153f5cfeebe71dfee7012b3
  | 8, 0 => 0x168319a4167ebc1d167506e11658ec56155b070714c25be714445611141f8fdd1387a9d512fd05a512c7ac7e126f593f126ac74e11c9fc59116093e1111d5c6110dfc44d10bcd6ce10af5719108a8de80f970d4b0f52f7e70f49ff2f0f1faec60f1c517e0edbf9e70ecd7e060eb2ba8a0e62c7b30e50224f0de1f81f0db6ae630db3a33c0d359d660d2e3d660cda57470cd4669f0c7cc51d0c0c577e0c041eab0b8daa5b0af1fed60aeb16150a5133e109efeca509d69a7108cb2a3507a389060790ca2a07540f0806d33f7405c078cc04be9b5d0499b2c10426a5410306fda902c7e1c60253480f020fff7e01c0cf2f019bcd0d01737d88011dc737002f4827
  | 8, 1 => 0x31c32ec330b17a1b30a9414830a6803d2ff1212a2f21b87a2f1583e82ee5f83b2d6782ad2c9d909e2c33b3742a9cb8fe29ac8396292c0d9728ca102528a5bcb427a4a978259565192547379b24f1d90e24ce7c8c24ba3ed6248349f2241a19e723fc0e4423937e8522f2b390226d9e5f21f40ce021d460ea21b447422136416c212bd53220bd10b42085ba6f204508b520321bce1feab86f1fbe639e1f505e561d0c61251cf1298c1c91f0b51c8d2d2f1c7f660e1c1160c61b9b06e31b36540e1ae554351ad3e37a1a52295d1a44266019edd2a919e4b47719b22bfc19b15e68196926bf18ed5c081803566017c2485d17c028151773f9151742223f16c885cc
  | 8, 2 => 0x4cae6cf64c8d80f44c50a0f34b550f714a93910d4a258bc549e5240849dfd61948be36e948a30f48482cc71147e5621747c656fb47aec13b477294e64749554c46e757da465969df45db64094541e8484488eff6434d744142de074341cd32dd414c6349412582f0409e34a43ff1a89f3fd89f2f3fd242ec3f7906173f643da43eca17bc3e0800243da3a9703d9cd9ed3d99f5103d41059b3d0508da3ce7d84a3c79d3023bcc4b8e3b6da8693aa5adab3a9cdd1a3a1a9e38392a1219380b1a5e37a1d1e43749f8bd36aa157736209e1535a83339352b3a5934bd92e333c0c90033ac49493357dd273354954533513a6032db8bcc327c9e7a3265f7993263f9b8
  | 8, 3 => 0x6af4746f6a866f276a0e5a806999900369904ec9690b8184690b0d3968f8c50e685bd80f68273a5d679b211f6716b47367108e5267103ec5664b1a33655e0be16543574164ede01564d6e24c64bb1a6863e020e461ede056619f6a456131850560f5b64260c081b7608a602b603fd0126001d5a75faaa4325e4f53365e471a635dfdbd4f5bcd8fcd5b1760205ab5abb15a44828159bf3e1359428c4e58652e3d56cff38d5619d07f560409b255fdc57d55e7a0d6555e780a54bb11625400b90d53ebb6ee53e9ff7853ad13b65391b86c538b1ad852d41b9452c6dafb526f455b52377d0751529dc4506e3a1a4f85907a4f4e6d214f1c75a54dcff4e94d476b1d
  | 8, 4 => 0x8f0252678ef8c9ee8ed4acb68dbf9f568d8425078d4f66ca8c53b6888b9a7c8c8b659dc48b1d15ca88f2ca4188c3fb8588a3b6dc868acfaf8646d6de861a5c8184135e9583b31a7d825791e281a2fbbd816c4ed88128f3f38124f5e77fbb0c1d7f82a65d7ed5e67c7de7aeeb7c3a52057ac297f57ab727867a98c06579ff8fe979fc07f678ba6f2e780ed732779b444e773a3b4c76e1ad9c76b73a477663a7c675a337077584e273752fd4817414985b740279ad73f742fa73793d2472f58c2c7278be20724ff73c712a2db97082196870227bd6700149d46f36b6b86f1f7e7a6ee55b736ea16f056d6359866d16df326c96dad26bf5ec266bf2d3266afb3f02
  | 8, 5 => 0xc629ebaac492f2f4c2157f87c0edcc81c08ae272bfd6d0e9bebd2cbbbe769f18bd95ab3dbcc844cbbc58e120bc41653bb9ed7153b93140c9b7f96484b7acf0edb4e018a8b25ec8e9b19f34c8b158ad0fb14a7c74b141b29aaf359018ae6ff2a8ae08364cab858806a92e1f67a8aceb64a6ea9da8a6bea662a5dd0329a57263d1a558841ea3dc3944a203df1fa185d949a184c90da08ce91fa022680c9f36c9de9ee8568d9deb9d439b237b579b0132a19a7af97c99f9d8c3999e3acc98c8770b98a79c4a97de4ccf97b3be839790a9e097181da996f519d99660873495cb9afe95a70165959b5dd2956af0e494dbd1b492e1305c91ffdd0790970119903af60b
  | 8, 6 => 0xfabb6945fab21684f8437cc5f8037aa5f78cfa2ef71c65bbf6b00b97f452118af3c7c4c5f29f8f19f28c5bebf179c596efb5a3deee9a4055ed6973f8ec58a0dbebf3dd49ebeba476e9f6ba3be50d18f3e0b0bd65e03fa7b4ddf5fcc6dde38353dcf66048db7c6105db1e2406d9e2caf7d992242bd6a4388cd5549debd4b4a79ed3f12e28d3d6fe7ad35f5289d23eabb7d118e234cdef810bcd9702facbbcb7cecab0ad57ca8c625dc98e47ffc90dcec6c88323f1c7bf284bc753aa54c6457565
  | 9, 0 => 0xfe971ab2ee12c54de5f2c308d43a869fc708d5a6c68acfd0c02871debc1d1430b40748eeb158ad0f8ff96af68f8b65ae8d2c30e48302b3d677cbd18269904ec94e31041e46d9577144efaef63d084ce7358f846f1957081117a485a0
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x100c4000000000310400006ca88869808000000000001002320b19260400000d5018800000022a0310000041100123010000c0b21a6020043406048c04000c8a809180800004540e200001280a01c60400464d4018c08006ca00031808018935081302001300a81c6040000000000017b28202c82a00f610105900401003086a804601d8104161010040000000000030018035406300ec8800b082803d931016315008000000000001f644005841402ec1820b18080400104d4100c000000000000027604105840402
  | 1 => 0x228a098a6020036514100c0400000000000380002058c9302000828688060200000c5310800008aa2803180800001540e200001b04080460400001150088000080a0003180800c4058c53020000c070246020010440038c08002a8a8091808000035402200001280301c60400250c4038c0800209aa201808018535500301000006201c4000031544434c0400c6a286298080119350023020018a0b1886040000016300800002a81c091808000000000000003006a80c6040010440028c08006282c86980800001500e200
  | 2 => 0x18a8680c6020060115018c040020880071808004005841302000006000c40000000c00088000086804091808004105840302000006098040000000d4014800000d12a6218100115450c5301001820300460200264c4038c08000702c64981000d8054123010021a6282460200000c0038800000018801100000d531500301000046a02460200000d4018800000002c62900800150500e302001aa02a086020036095100c0800209a820181000000590d201003086a8046040030402048c0400001a8209000019443441301
  | 3 => 0x182600146040036095104c0800c2a02031808004100812301001b2800246020036416214c08008c18a02980800062500e302000346a10a6040032406008c08004c98007181001191041230100230608046020050416434c04006292a62181000c90080e302003284281c60400404c5400c040060992601810001503812301001926a10a60400264c0008c08006a208091808018d450c1301001824a9806040043406008c04006a08209180800000180e200000000001c20000264c4018c08006c82c40981000000080e200
  | 4 => 0xc0501c60400460c5008c04006c102031810010535504301000b20a02460200000000084000020a28201808010143500301001b28a0826020036441048c04004a0a8071810009935006302000000000a20e006050d048c0400ca01407181000c0058c13020000c0101c6040036504018c04000ca8886980800020180a302002320b1826020036440008c04000a82803181000590500e30200082030046020060505410c04004c9a8209810001a355043010000c0b1926040000016310800006ca0809180800020280e302
  | 5 => 0x120000000000020008c82c429810000010440200001a82a0246020036514018c04008c28a6098080006008123010020a86a0860200354c5410c04000a82803180800000180220000132a019260400264d4008c080080a00071808018d40402301000346a10260400460d5104c040001128071810018d40500301001b24a01c6040035006048c0400caa1a209808001a450c5301000000000c20000464c5048c0400001a82010000185304063010028aa2192604006050d018c04004c0aa0718100085510c9302
  | 6 => 0x6200c40000250c0038c08000008260100000000500e200002320b0826040046441100c0400ca18a091808010d450c53010029a86a0a6020010016104c04002082c20180800d543441301002306a8806020010402038c04000102c86980801191040e301001280101c6040041016414c04006280409180800c53100a302001aa6488060400104d4048c04006a9a8011810010d104023010020a0b2086020041405410c04000000000001001415010d3010022a868826020016414018c04004c98801181000c5324c4302
  | 7 => 0x6a10a404000010d048804000018a09100800003240e202000000b082402001040e048c04000902c86980800d5434403010021a8a1826020043441048c04008aa1a201808018143402301000820b21a60200464c1018c0400ca182091808011935012301001326a0806040036540434c04002099220181000c130006302001b22002460200624d4214c08008698a01180800c5415043010028aa221a6020046416204c08008c182031808019543440301003280702460200104c1100c04006c88220180800020180e301
  | 8 => 0x80024402000001632480800001aa82100800000080a2020000060824402000014043480400000aa0910080000450c5201000000b1884040000144324808000000062880000003240620200000608144040000041100804000018001101000005150d201000008698a40200000c50088040000192011010000045002201000000a00c4040000144304808000021a0310080000454062010000002808402000000203880400000aa01100800001540e202000004a98040400000020388080000000600800000005406202
  | 9 => 0x6488040400000c13008080000208031008000040006201000008098a40200000c930480800000a8011010000030406201000006a10240400000953108080000014071010000010440202000008281c402000009503880800001020710100000154c0202000000301c40400000950188080000000200800000035500201000000b1804040000104038804000020a0910080000008122010000080a004020000005310808000001c091008000001802202000008a182402000010d008804000020a821008000000041100
  | 10 => 0x2001440400000d4008808000002a03100800000540e202000000018220000000000104000000004031010000035406202000006a8824020000004018804000018a071010000035040202000004a01c4040000016010808000002803100800000140420200000629884040000041008804000010203101000000180a202000006a00c4040000016104808000021a821008000035012201000008280c4020000006008804000002c429010000035485202000000301c40200000400488040000200011008000001406201
  | 11 => 0x80824402000004100880800001aa201008000001406200000000b10240400001053148040000188031010000025402202000006a80c402000010d4048040000192429010000045440201000006080440200001403248080000028031000000032481202000000b2004020000041038808000018807101000003000e2020000002a084020000140314808000002c60901000001040e200000008a98240200000c5018804000002a621010000000041107000006280c40400001444048040000182011010000010002202
  | 12 => 0x80804402000000401880000002884090100000504c920200000a098a4020000054008804000002a821008000001006202000006200440400000c500880800001aa01100800001000e200000008a8824020000101038804000002a0910080000150122010000020004402000014d4048040000080071010000035441202000004080440400000c5010804000020a0110080000350412020000003024402000010d30480400000a807101000004500620100000a299240400000050188080000180031010000021402202
  | 13 => 0x2098040400000c91048080000208091008000010412201000006498840400000c50288080000192601010000005904201000002001c40200000850388080000182801008000005840202000006a880404000010400880400001aa09100800004344120100000a0a1a4020000015038800000000002880000002544020200000a018a40200000c9314808000020007100800003040620000000a221a40200000c1104804000021a201008000045041201000006081c4000000014038808000002c609008000043500201
  | 14 => 0x21a20200000004044040000000648810000000006101000000b20a40200000c10088000000202209008000005406200000006a0044000000140214808000022a01100800001040e20100000a2a024020000144304804000018a029008000035402202000002a80440400000c10388080000182821008000005901201000000100c4020000114100804000012a2090100000058402010000020a0040200001153148040000008071010000030406202000002081440400000c40288080000180051010000021406202
  | 15 => 0xa20400000003144040000000070808000000004102000000018220400000000284080000000200810000000104101000000018a20400000000084080000000208810000000040101000000018020400000002044080000000800808000000085102000000000c204000000041440400000006088080000000c4102000000001c20400000000084040000000208808000000012101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0xe0203414010601816030501c0a09000200e05030140a04018080200
  | 6, 0 => 0x138984a1d1208c4409108080a200a07c3c1d02870361a0706430170b054281309044200f
  | 6, 1 => 0x1e0ec40241d00472011c0dc6c35048d066320288c6230178b81205168b0562a008045228
  | 6, 2 => 0x278f49c4d209309601251249047230588a440e0040230218387a4202904803f1f0047a36
  | 6, 3 => 0x804c229071803c5f2f174b8012d968b2582b9580a052a870a853220f4a405049440250
  | 6, 4 => 0x3a18ce601390f40a71381bc7645371b4d86b351a4d06733014ca2432134026300988383e
  | 6, 5 => 0x3021106823985102803f81424053f1f4b47c041ecf479028bc02780a144ee573b1d40a3d
  | 6, 6 => 0x30255289302a4922264823cae80472340a8c45878283b45224868843a180211130150a01
  | 6, 7 => 0x1222d4aa40f814c81c4a15d46a250a800a241827c7a9e4ea7136054d2653097028040296
  | 6, 8 => 0xd0e84e1c00ac9080f008396212222c15eae40ab558ab2d2a9520502aa14e3d1ea98ba3d
  | 6, 9 => 0x5e069383c4e01576ba5cab89cb85b8d13001209611c235b2396a1c5a2acc81b04acd2e82
  | 6, 10 => 0x4cb14020100804025c2c0f5880e61b080a0500af182630aa4580bf0d9208c0b5f2f40a05
  | 6, 11 => 0x8ac87a6402815a0cf67334e06f359780a146632c7aca31b24023d02b200a0502b1c74c6
  | 6, 12 => 0x10069aed64429510286a98c4080028f52e326a19074cf69b48027841014ec20570f4b6d1
  | 6, 13 => 0x3303968dd4a3707aa347b6d402b6d2741c0502b65b024268b80a1d4887900513b8251844
  | 6, 14 => 0x7005cae471b89c2016c005c00122015be311eaad36b3029d536120e015b84e100d836de
  | 6, 15 => 0x7832ddeee64bb5b65c193b150eb2d911825a6b015d43b07015d2d5102e9d0e7731685466
  | 6, 16 => 0x286c7a0504bd47af42887178377809082f3443c87a3a412f0640978888f01c738505444
  | 6, 17 => 0x72250ad3029f80a097d091daf97c070020e7abdc8a1b070700a3d7b0607a09528f4aabc
  | 6, 18 => 0x7d89038f9073bdda8f7608836a5
  | 7, 0 => 0x88c421f0e86806190b7e4061509840920f0682c10021c818720501800f402ff7f0f5fafc
  | 7, 1 => 0x8f47638248dc6813198c07049178b45625148a3fd349a3183935131ec4003121d2680b05
  | 7, 2 => 0x8a090480e62ca24ea762c0207260283a31259248d8b223002600091ec24492122472411f
  | 7, 3 => 0x85cb2664481bfa34249929e633097cb8120586804392396c04832c95bf00a05954307b29
  | 7, 4 => 0x8a83a8541908924140910263d029398e7e1c7e4fa6d3d7fcf276449d02673389bcda6b34
  | 7, 5 => 0xa75347a0100d32594b8dc8a95498a314031404bf29001a38067c1e8e51a8a249ac8a8943
  | 7, 6 => 0x9354e01124e4c7238a54c1d521ed200a9aa8c0a6512868e83cfe90bfea12f848f69e9a
  | 7, 7 => 0xad3fe05011ed6603019f0381d58070143c0e9ad5c0a3d120141c64a64747b56aacd6a92e
  | 7, 8 => 0xb0039f95f62c6ab32300c4e3309af48abb5c93c3642c57f53e4a058103a3a0ead83a70fd
  | 7, 9 => 0x810f47a9a12561ff4c81d300b35b20900aa7a418c7b639b5060d2204cd039624d18d3561
  | 7, 10 => 0x2c8ed94fae5ac483d8a3fad463b4c401366b449dfd2f964724b67124ba87241e816cd65
  | 7, 11 => 0x91c96e601028f6e40980d21fd1c7e004037102dc03d53b7d404801b703a5e0eb6da47a05
  | 7, 12 => 0xbfa9efd53bedf1ff7bbd47af378848381cc5008265f55bbc3a1b275e406ed75ba53c9d37
  | 7, 13 => 0xac61a6e0112616b55bc260c7ac57d98e1f82028040a6300c344801946047b06c04b2120e
  | 7, 14 => 0x938141d2200c64497702e2e03631ec4402fe0e01600051ecfa478a9fdb3138804cde1187
  | 7, 15 => 0x94560033494647218f028063063c58724b8e1248e6a60c6a9c7a1e844d245091e98f1901
  | 7, 16 => 0x124c94f2480e58120ea18040395ca006c5098d4047b0400e4f031ca78f69d8731cd32405
  | 7, 17 => 0xa74debf3100cbea663072698b9bcd29d4b995a3ff310d048054e01a7cd07b391265e6585
  | 7, 18 => 0xcf814038602d0e4f07a5c0a3c1c8e3f03805aa6780b9dbb583389a0e18e498481cfa2146
  | 7, 19 => 0xd50e5948076847a01b6c894e1e8264e43790f2681d044d47afb1e8f0f4131b0f18f4191
  | 7, 20 => 0x1e8243901a7c72cb4fc3b141307008acc805d1cd87b178f3165970d14531a0e12539683d
  | 7, 21 => 0x220934e051ece67c01b5e1f0d934d59e03a6ab824480102bf80b0531d4f0f90d2e23483d
  | 7, 22 => 0xd86be13aed6e158bacc3c635605d141b540e804744860d0d4ee405868f752dfa7d9b501c
  | 7, 23 => 0xdabec39b4c6646070304d4f61b31226a64fc1d56e1bb20e6c6034f0e1100224818921728
  | 7, 24 => 0xc1d187aff0d489b805a251579af070f438fc810076efc04bf1ff1ec48f4c939db45a5f03
  | 7, 25 => 0xdd07b72018cd294f874d6e2735997892dd5e22470126304872283da98047b120e0704902
  | 7, 26 => 0x97cd41c01810900b1c7fc900a240e072963d8f457411ddfe965b54df6f70fbc8a6ef0314
  | 7, 27 => 0x31cda912fa04fac2010482685359add8c66394006cf8202e5631128a6aa473e00c047b37
  | 7, 28 => 0x8f0240a019a4bc7b0104cf84864a6567732483c087b580e26b352c3198f81341e9103805
  | 7, 29 => 0x1e98e7e0eb7314c601b92687409e2496f205e1d5a99c21e8f54f16b4a098a3d62f041d46
  | 7, 30 => 0xd25e325b1940278a4462bfa302453e6a915a4d016914c84cb2e522224847afc0744a689a
  | 7, 31 => 0x80c06d920938801dc1e4e6366c5c2b158a0591e4c4801c129c123da1da8131ee471f8d46
  | 7, 32 => 0x83039fc637dcd58b3404d6c0b868f57e2b2c9472c8953628f6311e318143dca070161263
  | 7, 33 => 0x960041d3984038490980e901d32cb014895e7e52c0a01c0016192881642878b00eec139b
  | 7, 34 => 0x62ef23c019640c0a1e7f676c10902c0b101ee64f84958b9005fc1c6ec81fd0e00cb220bc
  | 7, 35 => 0x9603a020997cd25a9a81d207a0ee5e540b4be683aa7039e70a2a0e8d72c7afc8e4181310
  | 7, 36 => 0x1218c494304883a136a9c02035c8fc9706dfe7bf8c7ce1ee3402a7bacbeb8fea1bf049cb
  | 7, 37 => 0xc2eb3a3858f0900209815247b02d82f003732b8062a24d08f77fbe9ac49ff9904d4d3534
  | 7, 38 => 0x9446803b6a40734b2502dbb6991d9c91f99aa9cb40b148dec4030d81a9c13899a8141d5e
  | 7, 39 => 0x8f4d03948954d7a8feacf3e6303125980bd2318f78753e9814886362b17a46393a69f93e
  | 7, 40 => 0xbf00b2e7fc0c1d4831edc1d8102bfc02248751e6bd5de03a8409ad472e52cd6ad203be
  | 7, 41 => 0x124b24932bff0f217d0f75a6afe02c7a6b24810171aa7946e40bbc90df40344a68701d37
  | 7, 42 => 0x7e4d00b35d63140a0ecb6c40209de01646640e0269153e43fc6174ae09088fe0298faf22
  | 7, 43 => 0x81cde25250098e3c1c31c4a5bb01edd812bc9472e14058970449c900c0439d8b7402472d
  | 7, 44 => 0x3198c893eea529f844808e80b697f014c724d048c0b3ae4cfe6b14a5c79f96c8a0f535bc
  | 7, 45 => 0x2273aa8fe02d5c480eedc4f7d5f26ad3b503a672b6057ce8f66a63ecb165c0502c36f005
  | 7, 46 => 0x9a70eae0e126c1fd5b7f6968d85d2838c63d8f00731200f006381e220926b05a37181cc5
  | 7, 47 => 0xc7a07d4b94966925dbc48883d126c6ec24c651a491e9fe218bb031d4c39b4124924b53
  | 7, 48 => 0xabd4fa801c9cd0391e318932135224965b539247a6a1fc6d7e4117ea0040a019944889b0
  | 7, 49 => 0x25afc
  | 8, 0 => 0xf078fc1e2f0f760301077980be2f0773bde5f218fc7e2f0f70481cf009241dceff7bbbdc
  | 8, 1 => 0xf878c7a1cf4773cfedeef9c3ddcf7fbb5be8f6a9fd1ec00873bbebf5777bbe953fa3ce24
  | 8, 2 => 0x127cbbbe5effd3c9e4f9f90380ef97cbc5e9f1fafdea700b17e5eef7797e2c5f0f8bdbe9
  | 8, 3 => 0xf109049f031f9bcbebfaf8e41eef47b3e9dff777849ed1278fcbf5f279bc5f1f3fb3d3eb
  | 8, 4 => 0xf0f9c135beffdbdde3f1f73bfeceff8fba01f5f77dbe702fdbc1ddf3f7fe6244d093e7e6
  | 8, 5 => 0xf97bbcfe3f9fcfefeaf4fd7ec24f9fa3e3dcf3f7fbbe3f38040224f478fd7dcf1fbbbbee
  | 8, 6 => 0x96873d4c507073d71504f718be00e7a18a3dfb77fc61cee817e21c127c83deef6fbbc00e
  | 8, 7 => 0xf8fc7c3ef62f83e5ee907c7c5e8ee787d4a7eefbfdbeef17bbd49af07cbc3e0f07b0c663
  | 8, 8 => 0x31b1449dd1278bbdeef1457be0ef4f83c7e5f94047a9aeffbbec1c53f7bbfe31278ab7de
  | 8, 9 => 0xf607be7edf079e5be3f27cbc9dff3893c29af778fbfdeeff8fe7e8ee817bbe0f98f7ea24
  | 8, 10 => 0xf7893d9f1f4fcc480ef0f8be3e0fb7700224effabd7e1f6093bfeefbfa535e0f1f8fbbe9
  | 8, 11 => 0xef98febf10e78449e312093bbe0effcfbbe9eff7413f2faf87e3eef2f8c0bdef0317ebed
  | 8, 12 => 0x12093c624f698fe1edf5893be01f8f8fbbe4ef78feb5b02fb81de596f77e5ecf6f77e3e0
  | 8, 13 => 0xeef83c663f6777bfecf04b7ba051277fc6c5
  | 9, 0 => 0x31438c5628718ac50e07048c562b1448c56287038c5628703824
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_55 roots_55 8 s ws hint
  | 1 => checkCutEntry dom_31 roots_31 9 s ws hint
  | 2 => checkCutEntry dom_59 roots_59 9 s ws hint
  | 3 => checkCutEntry dom_46 roots_46 5 s ws hint
  | 4 => checkCutEntry dom_45 roots_45 5 s ws hint
  | 5 => checkCutEntry dom_62 roots_62 6 s ws hint
  | 6 => checkCutEntry dom_61 roots_61 6 s ws hint
  | 7 => checkCutEntry dom_47 roots_47 6 s ws hint
  | 8 => checkCutEntry dom_15 roots_15 5 s ws hint
  | 9 => checkCutEntry dom_14 roots_14 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_14 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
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
private theorem z6_112 : ∀ i, 112 ≤ i → i < 114 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 112 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 114 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112)))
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
private theorem z7_288 : ∀ i, 288 ≤ i → i < 292 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 288 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 292 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 (range_split z7_192 z7_208))) (range_split (range_split z7_224 z7_240) (range_split z7_256 (range_split z7_272 z7_288)))))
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
private theorem z8 : ∀ i, 0 ≤ i → i < 128 → Z 8 i = true := (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112)))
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

def target (x : Fin 6 → Bool) : Bool := (8536011236771237630 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.not, [4]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [5, 2]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [9, 12]⟩, ⟨.not, [13]⟩, ⟨.or, [11, 2]⟩, ⟨.and, [14, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_130348__k11_aux

theorem PEqualNP.Outside.V_meta_130348__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8536011236771237630 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8536011236771237630 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130348__k11_aux.upper, PEqualNP.Outside.V_meta_130348__k11_aux.lower⟩
