import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_102834__k11_aux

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

def dom_109 : Nat := 0x3333000033330000333300003333
def goal_109 : Nat := 0xfffafffaff00ff00a000a000a000a000fffafffaff00ff00a000a000a000a000
def roots_109 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfffffff0ff00ff00ffff0000f0000000fffffff0ff00ff00ffff0000f0000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xfffefffeffccffcca000a000a000a000fffefffeffccffcca000a000a000a000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffffffaff00ff00ffffa000f000a000fffffffaff00ff00ffffa000f000a000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffffcffccffccffff0000f0000000fffffffcffccffccffff0000f0000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffeffccffccffffa000f000a000fffffffeffccffccffffa000f000a000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_109
def pairsG : List (Nat × Nat) := [(5, 13), (8, 72), (9, 13), (9, 73), (12, 13), (12, 76), (33, 97), (36, 100), (37, 45), (37, 101), (40, 104), (41, 45), (41, 105), (44, 45), (44, 108), (64, 72), (65, 73), (65, 97), (68, 76), (68, 100), (69, 77), (69, 101), (96, 97), (96, 100), (96, 104)]
def r1sG : List Nat := [5, 8, 9, 9, 12, 12, 33, 36, 37, 37, 40, 41, 41, 44, 44, 64, 65, 65, 68, 68, 69, 69, 96, 96, 96]
def r2sG : List Nat := [13, 72, 13, 73, 13, 76, 97, 100, 45, 101, 104, 45, 105, 45, 108, 72, 73, 97, 76, 100, 77, 101, 97, 100, 104]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [48556222472461, 10192581124424, 105712718792804, 105712769124449]
def xsM : List Nat := roots_109.map (· &&& dom_109)
def goalM : Nat := goal_109 &&& dom_109
def NN : Nat → Nat
  | 4 => 1
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x7098a618
  | 5, 0 => 0xd880a343ce061594bab1f136857ef07774434ece6f2d88bc25001bc8
  | 6, 0 => 0xce061594
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc000000000000cccc0000000111100001111000011110000111100000000cccc000000000000cccf333000033330000000000000000cc000000cc000000cc000000cc03030000030300000303000003030888800008888000088880000888b333000033000000000000000000
  | 0, 1 => 0xcccc000000000000000000000000000000000000000333300003333cccc0000cc000000cccc0000cc00033000000330000003300000033
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x3214b5732145a73215932145721845732645321545
  | 6, 0, 0 => 0x732145
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 110 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe03fe073392c87f007fff8000003e1f0f18ec466369bc00000
  | 0, 1 => 0xe00000001ffff80fffdff83c1
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf53fe063312882b007fffd6ea8afe9faf1aed4e676bbffd6ea
  | 0, 1 => 0xf52b60000a457fffffeea02c0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 12 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 12 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 12 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 12 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_109 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_109 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_109 == dom_109) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_109 goalM u ys) : RunD dom_109 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_109 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_109 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_109 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_109 roots_109 goal_109 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_109 goal_109 := by
    have h0 : isConstB dom_109 goal_109 = false := by decide +kernel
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

end S_109

theorem low_109 : Lower dom_109 roots_109 goal_109 7 := S_109.noCircuit

namespace S_124
def pairsG : List (Nat × Nat) := [(8, 72), (12, 28), (12, 76), (16, 48), (20, 28), (20, 52), (24, 28), (24, 56), (24, 88), (32, 48), (36, 52), (36, 100), (40, 56), (40, 104), (44, 60), (44, 108), (64, 72), (68, 76), (68, 100), (80, 88), (80, 112), (84, 92), (84, 116), (96, 100), (96, 104), (96, 112)]
def r1sG : List Nat := [8, 12, 12, 16, 20, 20, 24, 24, 24, 32, 36, 36, 40, 40, 44, 44, 64, 68, 68, 80, 80, 84, 84, 96, 96, 96]
def r2sG : List Nat := [72, 28, 76, 48, 28, 52, 28, 56, 88, 48, 52, 100, 56, 104, 60, 108, 72, 76, 100, 88, 112, 92, 116, 100, 104, 112]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [92549570637852, 92548362678372, 26475795597340, 26441435852828]
def xsM : List Nat := roots_124.map (· &&& dom_124)
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
  | 5 => 3
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xb29681246946ba640db77178
  | 6, 0 => 0xdb77178
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x40404040404040404040404040404040220022002200220022002200220023111111100000000111111110000000088880000888800008888000088880004400440044004400440044004400440202020202020202020202020202020211111111111111110000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x11ac163342c6885
  | 6, 0, 0 => 0x46885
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
  | 0, 0 => 0x39933c9ffc38e380fe001e007e000f1c719b30dbff0000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3193389b5038a3d4fea89e15fe92bf1d739b31dbffa905
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_124 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_124 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)]]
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

theorem low_111 : Lower dom_111 roots_111 goal_111 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccc0000cccc0000cccc0000cccc, 64, 66)] (by decide +kernel) (by decide +kernel) low_109

namespace S_125
def pairsG : List (Nat × Nat) := [(5, 13), (8, 72), (9, 13), (9, 73), (12, 13), (12, 28), (12, 76), (16, 48), (17, 49), (20, 28), (20, 52), (21, 29), (21, 53), (24, 28), (24, 56), (24, 88), (25, 29), (25, 57), (25, 89), (32, 48), (33, 49), (33, 97), (36, 52), (36, 100), (37, 45), (37, 53), (37, 101), (40, 56), (40, 104), (41, 45), (41, 57), (41, 105), (44, 45), (44, 60), (44, 108), (64, 72), (65, 73), (65, 97), (68, 76), (68, 100), (69, 77), (69, 101), (80, 88), (80, 112), (81, 89), (81, 113), (84, 92), (84, 116), (85, 93), (85, 117), (96, 97), (96, 100), (96, 104), (96, 112)]
def r1sG : List Nat := [5, 8, 9, 9, 12, 12, 12, 16, 17, 20, 20, 21, 21, 24, 24, 24, 25, 25, 25, 32, 33, 33, 36, 36, 37, 37, 37, 40, 40, 41, 41, 41, 44, 44, 44, 64, 65, 65, 68, 68, 69, 69, 80, 80, 81, 81, 84, 84, 85, 85, 96, 96, 96, 96]
def r2sG : List Nat := [13, 72, 13, 73, 13, 28, 76, 48, 49, 28, 52, 29, 53, 28, 56, 88, 29, 57, 89, 48, 49, 97, 52, 100, 45, 53, 101, 56, 104, 45, 57, 105, 45, 60, 108, 72, 73, 97, 76, 100, 77, 101, 88, 112, 89, 113, 92, 116, 93, 117, 97, 100, 104, 112]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [105712769124449, 48486574534684, 13303130906893, 41047426609249, 48744205463580, 48745200830477]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 5 => 1
  | 6 => 23
  | 7 => 20
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xa242bc2
  | 6, 0 => 0xe88cdf7de6ec9396b5cae217b3e63dff9cc79a97959baac0876613cf81c111388086ccfa7df7bdbe7d33b5df731587a75b719aa5586217563b42634e34311f753178ef1d2c07dfb3251607302253daa812cda1631018761304958a0f
  | 7, 0 => 0xf36265a2ce189fc0cccb0285bdf27411bcf88b7eab927ca7a916c3b29b78a8688b6345508b1f343273bf584e7225d74b68cbee9b66f7d17c5d899d495588ceb1459f7b623012a4f719fc30e913fcf838
  | 8, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc0000cccc0000cccc0000cccc00030303030000000003030303000000000cccccccccccccccc00000000000000033333333000000003333333300000000ccccc0c0ccccc0c0cccc0000cccc00033003300330033003300330033003300ccccccccccccccccc0c0c0c0c0c0c0c22222222222222222222222222222222
  | 0, 1 => 0xcccccccc0000000000000000000000030303030303030300000000000000000cccccccccccccccccc00cc00cc00cc033003300330033000000000000000000cccccc00cccccc00cccc0000cccc00030303030303030303030303030303030c8c8c8c8c8c8c8c8888888888888888b3333333303030303333333330303030
  | 0, 2 => 0xcccccccccccccccf33333333000300033333333300030000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0330033003300330033003300330033cccccccccc00cc0000000000000000033303330333033303330333033303330c000c000c000c000c000c000c000c0033333333333333333333333300000000
  | 0, 3 => 0xcc00cc00cc00cc00c000c000c000c0033223322332233222222222222222222c0c0c0c0c000c000c0c0c0c0c000c0033333333330033003333333300000000cccccccccc00cc00cccccccccc00cc03300330000000000330033000000000000000000cccccccc00000000cccccccf0303030303030303000300030003000
  | 0, 4 => 0x33303330333033303030303030303030
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x40c20405
  | 6, 0, 0 => 0x6c768a005610308a00561c2015645610709800565c41ca01465c41c2015658708a0056107015505610708a0136107491005640708a00f610708100e610734a00c610b08a005610708a24562070860056
  | 6, 0, 1 => 0x1070a0005610729f00565c708a019610708a785610709d00561ca014645670708a0056
  | 7, 0, 0 => 0x5c41c228015c05c41c2280610708128015c41c228014e70041ca01415841c228064570041c2015158810708a005710708a0053dc41d208a005710708a18015d010708a005710708a00531c41c268a005710708a44015db10708a0057
  | 7, 0, 1 => 0x10734228015c01c2280645610708a01415c41c22805457
  | 8, 0, 0 => 0x10708a0056
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 34
  | 6 => 40
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff000001ffe000000707c00000ffffe000000003c0007fff800000fff00001ffe0000007f807e07efffffc1f0079c433330e737190d
  | 0, 1 => 0xf00000000000003c3c000000000ffffffe01f81f800000000000000ff000001ffe003c3c707c01e710fcfc39cdc6437fc3c7fff81e71
  | 0, 2 => 0x1fffffffffc0007fff80070f0f0e3e0ff863bffff807f81f81f00000000000003c3c7ffc7fe7f00001c000001c3ffffffff80000
  | 0, 3 => 0x1c000001c033330e737190d00001c1f0001c3c0007fff80000f0001fffff81f800007f80000000fffe0001ffffc3c3c700000070
  | 0, 4 => 0x3c3c707c01e71
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x8ff009297ffe80a828727c01400fffff25292012beaaa7fffa5580afff193b7fff811555ff907ea7ffffffedf96f9fc73331e737191d
  | 0, 1 => 0xfaaa9252800000bc3c404800040fffffff69fa9fd1555c9004804acff57b697fffa8bc3c727c13e753fcfd79edc6577febe7fffb7ff5
  | 0, 2 => 0xdad6dfed7febe7fffb7ff5d0f0e360fb062aeaaa006f81580fffff252920129bd7dfffc7fe7f05051c8404a9d7ffffffffed5ca
  | 0, 3 => 0x45557ec416a9fd7777df737995f2f0f1c9f04f9d7ffffffffed5cafffffffffffffd00007f90240000555600016a9fcbc3c725812a75
  | 0, 4 => 0x1bd7dfb7c5be7f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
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
  | 6 => 19
  | 7 => 24
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xfd5160f5fa0dd59ee269e89ce04a872ddd22299ec57e3c9cc3e03a50bdc46414b598b56b9d952cbd85f13fbb746d3b227151dd3856afb06e46e102343cc3300e1fd7840e1a3d0cf512a98a23
  | 7, 0 => 0xfe062aa8f2c48082f0d71c25f0619e8fd61221bdd19c27b9cdd223a0c3e03a50a3933c6a90b8d5e99041d7e28bf79fb687b8ef6b82fe92577f48a6dc62c57de850560ced4962669d3979f2f7328aca9e2b929a811a9e14f3159f1e9e0fb02c82
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xc20021009080a8404c202000170803840642000000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 17 (i % 32)
def CV : Nat → Nat → Nat
  | 6, 0 => 0x7982650706504403210
  | 7, 0 => 0x4440404400040404004040
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 7 s ws hint
  | 1 => checkCutEntry dom_109 roots_109 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_109 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 23 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 23 → Z 6 i = true := (range_split z6_0 z6_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 20 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 20 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 9 := by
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

theorem low_125 : Lower dom_125 roots_125 goal_125 9 := S_125.noCircuit

theorem low_126 : Lower dom_126 roots_126 goal_126 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x44444444444444444444444444444444, 64, 66)] (by decide +kernel) (by decide +kernel) low_124

namespace S_127
def pairsG : List (Nat × Nat) := [(2, 66), (3, 67), (5, 13), (6, 70), (7, 15), (7, 71), (8, 72), (9, 13), (9, 73), (10, 74), (11, 15), (11, 75), (12, 13), (12, 28), (12, 76), (14, 15), (14, 30), (14, 78), (16, 48), (17, 49), (18, 50), (18, 82), (19, 51), (19, 83), (20, 28), (20, 52), (21, 29), (21, 53), (22, 30), (22, 54), (22, 86), (23, 31), (23, 55), (23, 87), (24, 28), (24, 56), (24, 88), (25, 29), (25, 57), (25, 89), (26, 30), (26, 58), (26, 90), (27, 31), (27, 59), (27, 91), (32, 48), (33, 49), (33, 97), (34, 50), (34, 98), (35, 51), (35, 99), (36, 52), (36, 100), (37, 45), (37, 53), (37, 101), (38, 54), (38, 102), (39, 47), (39, 55), (39, 103), (40, 56), (40, 104), (41, 45), (41, 57), (41, 105), (42, 58), (42, 106), (43, 47), (43, 59), (43, 107), (44, 45), (44, 60), (44, 108), (46, 47), (46, 62), (46, 110), (64, 66), (64, 72), (65, 67), (65, 73), (65, 97), (68, 70), (68, 76), (68, 100), (69, 71), (69, 77), (69, 101), (80, 82), (80, 88), (80, 112), (81, 83), (81, 89), (81, 113), (84, 86), (84, 92), (84, 116), (85, 87), (85, 93), (85, 117), (96, 97), (96, 98), (96, 100), (96, 104), (96, 112)]
def r1sG : List Nat := [2, 3, 5, 6, 7, 7, 8, 9, 9, 10, 11, 11, 12, 12, 12, 14, 14, 14, 16, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 22, 23, 23, 23, 24, 24, 24, 25, 25, 25, 26, 26, 26, 27, 27, 27, 32, 33, 33, 34, 34, 35, 35, 36, 36, 37, 37, 37, 38, 38, 39, 39, 39, 40, 40, 41, 41, 41, 42, 42, 43, 43, 43, 44, 44, 44, 46, 46, 46, 64, 64, 65, 65, 65, 68, 68, 68, 69, 69, 69, 80, 80, 80, 81, 81, 81, 84, 84, 84, 85, 85, 85, 96, 96, 96, 96, 96]
def r2sG : List Nat := [66, 67, 13, 70, 15, 71, 72, 13, 73, 74, 15, 75, 13, 28, 76, 15, 30, 78, 48, 49, 50, 82, 51, 83, 28, 52, 29, 53, 30, 54, 86, 31, 55, 87, 28, 56, 88, 29, 57, 89, 30, 58, 90, 31, 59, 91, 48, 49, 97, 50, 98, 51, 99, 52, 100, 45, 53, 101, 54, 102, 47, 55, 103, 56, 104, 45, 57, 105, 58, 106, 47, 59, 107, 45, 60, 108, 47, 62, 110, 66, 72, 67, 73, 97, 70, 76, 100, 71, 77, 101, 82, 88, 112, 83, 89, 113, 86, 92, 116, 87, 93, 117, 97, 98, 100, 104, 112]
def mpG : Nat := 0x7ffffffffffffffffffffffffff
def pool6G : List Nat := [93626382365025, 50763835662605, 50676974301212, 27853249790536, 105918642335844, 93657673844749, 50694221279260, 93656447070308, 93626449801313, 50746655590413, 41047391617633, 93643827135048, 50695116173340, 43049235538992, 15510744097037, 42998534785037, 48487502995725, 89245515920481, 76034197303393, 93643629277281, 25388982487088, 93574842944840, 92419496545608]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 1
  | 5 => 8
  | 6 => 80
  | 7 => 627
  | 8 => 486
  | 9 => 33
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd27a07a8
  | 5, 0 => 0xf2991153d3657302c2e01b898d7629806f34132a4c066c0b45514c4304d0b81c
  | 6, 0 => 0xd3f39af5d32140b8d14db55fd12d4ba0cd662263c3cb86e3bffd8066bfccd9f4b96108cfb855f8e4b5e0c637b36cc8c7ad95332ba7aafd88a70fded79b393542970ae4668366e71883431eca8324308182d24c7d81fdc71c80a051e97ddc3d617bbff6f67a4c0b7b76b15a327488861a6225c36e60752b2659842031594311d4591270ca58317c1d55d7322355bf1f7051ad9ff14a722e714a219f0049a795604904bac5411595783e2052593b9fd0633b96d9bc386e5ce62f26441e2d2b1b5128b15ff624efc1c7236b710521609a261fc4ce791c4bd78419d0365e17f6bf5a133958aa110782ce0f8107280c338a1f0b9aff0c05437d3702d3d6a202693827
  | 6, 1 => 0xfb50f414f7f07004f536cbfdf1e46dd4f1d294afea85c2f9e7ac0757e56bfc5ce4dbb4d9e2ff2534df4548b4da99e5c6d9dfdbb4d7534a16d6e2333dd57b8ab2
  | 7, 0 => 0x19574436191773d718c949bb1874ded01823ad1117bbf6e5172df792166030cc15c96317158626651555d5a81515ef10146ac20b137d159a132f3bae12ff122812b0971f124f981e1224450011a7f5891164664f10f78126106f59aa101329a210048b0e0f5ad0bb0f4dab8f0eda3acc0e150fb00dac57240d69f8b30cd464e30cd142340c18f2de0b37ca880aec1de60a16031a09928d3a0975d7d20929abb708d25643089a90f10891d3ec06e6a5af06c3818c069311150585680904d04f7504c8ed3704c274a2043d1c7b04311bd203e2399003d71d2a03afe77802f837d302f1115b02d6b59702af43b601f65bcb01db18260187ef960078e0bf0016ae53
  | 7, 1 => 0x31db9e16317ba9593171993f30c187482f8cd8d72f1cdf502edc79862e2d98992dfeff862de73c532dd66be52dcef4e22d9ef2452d7556fd2ce16d0d2cc663a72c2916912bc41b672bba257a2bba08b72b7c21eb2a84f43529e34875293cc1c12912a4eb28727a44282aaa3b27de9f9a278b7ca52757fe68274327e3267858ab265d7657263cde682634f4c425c1039624f50c1d241e76af23e7ab3f23daaaca23c9f22123693f0e226f8be62069bfbf203dc7d22039438d2014f6c6200418631f435fe11f4122561e502afe1e2d3a7e1e21ba521d912f321d79596f1d29b4671ce915e71c8e841f1c71e4881c6a61181c1b4f211bf5e1041bcad37019765125
  | 7, 2 => 0x48471d1647eab36b47e966d446dbfe3246cafe814519501c443f9e3a4410d9a14405252043ed5e4243c39038439c06ff4359180c434e2aa44345d1d14345535f43354fbe42d14849428bfec1427d6d00427afdc5424d1e51422a4e4241eff810419e24cc417fc094417fa3d1415def3f4141bd05406732c93efdd7d53e02b9c43df1af803c58ab683c3132a73bd71f803bb7bdcc3b9a69de3b869eb03af7f12a3a6769953a6728ad39f0b0df39cae2fd398ac868395d73d238b4604b36ae2358364a855435a094a8353190ad352a871634fd8f9434f5a8ff34dbcbf6348dc0ab347ab70e33c7430733a2557d33a1d4ea32ef4f81328181fc3233e70f31e86e6d
  | 7, 3 => 0x64e4a61b64d9e3af643bda1563d6c6fd62d1bbfe629bae856227006461d9f3b861b2090b614341506105ed175ff310fc5f8e52905f57bf115f310cdd5ee5f0345ea09d295e9d093c5e84028c5e21f32a5e0501665d81b6995d448e255c8581a55bbeda0e5b72c7095b6606e45a5319465a0910cb59e4753359cac03a5843081a582aee2057efe95c57896fd0573d22f156d087e5567196f856202a8c55fa010c54e2d8f75476faa35430fa3953b74a9a52bede4352b0354c528bd74f510967b8508220dd507303e04ff0fb434fbbe0534f902fbe4f27baa24dc8b1cc4d3e1ed84cdeec904b5bdbda4b49022a4add0e754aa167104a80de3d4a2d75e249839efb
  | 7, 4 => 0x7f2ca99f7ebd748f7eb7a5447e69d7817e36f1407e0913087cb06cc97c909a017bf5e21c7b3cfa317a1948d079945916798cf91f7907e91678c7fc7178975718783c078d77befed67721c073770b5dba7708dc6a7703b2f776faa742768628ac7646d89f75b65fd37446a19b74379a207431651f73ec8ea573e68f5273803e2a737288607322e949723db8eb722e46e57203e08170833a4e7062dcde7058a8d5703d20ac6f6568216f61bd9c6f5f5f496e3170506e026f156df680d76cf2dada6cf2899a6c8eccdd6c6df3a36c6033e76bdbbe3f6b12ba756a58b33e6a10c0776884795d679e9220679d2e7c673ef01566496a6c6613f98e65b6965d65a0927a
  | 7, 5 => 0x9d1992669d12b76f9cee39879c8b4a339c2486ca9bdf00a19b9765a39abf43489a71029c998ff0809969f8b998df513a985f9923979656a29757991a97457b0a9743c19997047a5c9650510e9596f35594b0783d93e5cbe99360934e92cbdb9a929de29c91bbdcff90fc68cc90faa97290b7a4a5908c724c901717e18f6c11a78f6af2bc8e8f709d8d4c72af8d2d98b38d1a424e8ab5742a8ab0e49f89e0aa1889b5f810880cee8687c77d85875bae1686d2dcde8698f6258676cf7185c8c271852758b6847892e483fff40483bdb7d783af9dc38395fa128303c5de82b097ff82483f678225cf01815085ef80945194809434d180564e057fefb15a7f79c024
  | 7, 6 => 0xb528fcf1b4beab55b4b86120b472fd5db30c7f63b2df2d80b2ab907ab25f9167b1fb5945b144e0aeb032edd5aff6235bafbdde2cafbc9eafafae72acaf7c2f46af2f93d3ae5f719fad6f768bad5428b2ad49e388ad3a037dace08facac8755a3ac65e7a8abed989daafa63baaabf6592aa8b77f5aa8645b2aa85986ba8ba78a9a84b7043a7aafd88a71d0a4ba6b6a45ca6a2b598a5fb676fa5f12649a500c3e0a500a71da4e4364da4cde5cda4cb275da4c2c051a49cd7efa3cef1eca35b88a7a3120dc9a2f15628a2d4b0bba1bba7cca0f4b989a03607f49f07a1fc9eddb0b79e9a6f8f9e5a14da9e522e459e17c8699dfb63cf9dfb470c9db3b2ca9d3b690a
  | 7, 7 => 0xc992ca3bc952a32ec94fc850c945605bc93799a9c88d9223c863d337c861f688c85e1addc748471ec72848b4c6ecea6bc5e19e93c5d24de4c5bbbe75c5964ff1c5173d81c5001c98c4a27a40c47d0c9cc47709d4c43ee5bfc43be9b6c42598aac393c34cc3875499c2aac395c25b691bc1ef4465c1b73a56c18604b2c1609695c13f4979c13a6001bf0253c8be32d5b9bdcc3644bd67066dbd4bc386bcd43f59bcd10156bcb84041bcb499b3bc59c526bbd88bbfbbc40b66bb70eca8bb623642bb3418a8bace1b3bba80a4a1b9279b05b9012b50b8a17599b89a4bd5b8292939b80414e0b7abe818b78e6097b745e89db7305d33b72f2cf1b6a0808bb5a4d64f
  | 7, 8 => 0xe83190e8e7fc2df1e7e1bd1ee6ac7296e618b202e5fd3d0de5cf861ae5abbc3ae5a6d24de5840e29e5661d35e53031e4e485ba91e43165f4e3e75bade3988f19e371d35de35afae6e329c42fe2e37376e238a890e2269ec9e1a2fbf1e05786c3e03cf6cae01fcb77dfebe39fdfc005fcdf90994cdf6498f4df56673fdedfcd84dec90c15dea3d2bbdea1723cde789783dd8dea65dd6ea5dadc3e0878dc185a64da89dfb6d9c529f5d9bfef42d8196692d74b9fccd72631afd4fca1f7d46ed0e4d4305454d3984e2ad3847fa5d15ac8aad0f9b3c2d0942b99d0463fbbd02cc86acf73381ccf007eb0cd955fcccd88a925cc9c318dcc057ca9ca7772ebc9f7080b
  | 7, 9 => 0xff27f417ff0e5f39fc792c06fc6a6169fbccd141fbb3eaeffad5b815fa4d8e88fa4c12d7fa157eacf9ff19d6f992519bf9867827f9573119f906bdb1f905cab7f87c35dcf85763bff7c9170cf7aedcd5f7a652a3f7481018f6ee1d63f6598d22f59fceb1f5708b31f55b6da7f48dc47df430bb52f3ff4328f3e928d1f3e56980f2456f8af1353b58ef4b4c25eee682d4ee9f484bee893859ee84adb0ee5c41c7ee587d50ee4424d3edb1d2a7edad30f2ed10be9eebb707f5eb9112ffeb9028f0e95de944e8a85c02e85f66cf
  | 8, 0 => 0x1f233dd11f1de2f31e7b260f1dedaf2f1d6cc1251d29cf891cb620801c92f1f71bcad3701b5837d81b2c93f61a8a871e1a69146e1a19358c19adf713198c7073194af0fa18d249fc18c949bb1884162217beeb92179e925315ecdf7b155b1ffe14e4c638143b447a13e03d4013b9b29913a622901363b45d13172ba7127e08431203cd3d1147512f10fb98ac10cf47f70f4b63b70e0815b50dac57240d82bce40d35e4690cd5cba30c96cc030ab35a530a7b81a90a6e173a0a1fa6d609362f25090539cd07e8d25007db97c805dedabf04c0635403b7b65303adfa42039fa6b50335e21d033360f9031a46c5019055c0012c952501203cb5009a68d500274461
  | 8, 1 => 0x454ab35b451c491b44fac7644464ac9d43007ac44273a13c41cdcf1041bf3ebf4129e34b40cb005240bb73744005044c3ff68f7c3f6bf1183ea9d6383e95daab3e8e344a3e70b6583ceb48163c82caf53c1a0eb13bef7fd43b6409d33b20111c39a40a083958a0f3392c4c5d38b59803379bce5137839df33758d8c136703f89360b2631351f28e73517af4534fd8f9434f24128340a2dc332a3cb59322fe9df31579351307e3de22f6adf782f407caf2ee480802de250752b7606152b61d0852adb030f294fefd2292cd5a028e43b1e263c19f42629e4ba2603f20d24582c84242898c823c8f7f12227758f21fceae320d53b2f20d44a151f6c42e51f598dcd
  | 8, 2 => 0x698745fb6905f1de686b79bd67fe436467fd978d67c38335679d2e7c6722695266ef426166e9ba7566a00faf6633c4bb65a3f96a6589e6d0657e3cb1648b31c76256236e619d587e61437d3a612176f45ffebdc45fe8db155fcb7c025ec4e5225e10b92b5dfdfb1f5d220a4f5d16d8ca5ccd19515b8996975b104e755b0a368f5abc8ed05ab1743c5a659f5158d9d41758afec95582b812f5709eed656f6dacc56bc14ea561caa3e535bbafb52f4ce405259d3f651fdb13b51b693ab5169f3c24fd860234f3dc68f4f23b3f54ef8d9b44ea4dd984beff0934b7de2204982a83a48c49ed0485d335647e83f4847aa86504747e7a8460f732745d30e8d455186bb
  | 8, 3 => 0x887fc317878f7c00873a781286df1b5f85d3cf8785618e7785096e75848e733984554d618379858d8335bccb831979238245fc6c81a96b4a80bf2f297f4e6f717e29b6107dc3de7e7dbe67387d4fed507c6652a27c493b477be06ce07b6994847b4f81ea7b0410d47a72d59579fe75a079eac4a4796de2c7781bbe88781b5a2d77a9b5ef7761408c775fe21d7703944876ce82737656ba3b75ae762f75a33844757c98e97551ef977506df3b74a06e047433b9e77432ac4a73f2d57473d65445726882b671ed8a39705be07b6ffb47d66fe334a96efb5b9c6ecbe70b6ebce14c6e9f6f316def1a866ddf391b6dc9ac696d7021b16ce1db266c21c35c6bdfc991
  | 8, 4 => 0xafe6373aae5f719fadeac070adb40031aba938e9ab8343f3a86d7689a85197c3a787170ba7451c10a7325707a6c36e48a6b6a45ca69ea38aa641cd3da6132c8fa2dc573ea23a47c4a22ad984a1227608a0580e3aa02f27bea01ea3699fdffdca9f7083209f665d639e7fde839d7dd3be9d74f3089b2729919b2579739af4a6149a24df759a1ae87b99563c299953801d98a02c33986b230f980b9786973ed5bb971b78fa95f617029575775e946101d89422854893ef512a9315886a92271bc392251e76919acc22916cbbed913ca0a890f3b9b090bb5efa9016997d8f7e85b78f7e68f48e158a828ca08ee28b313f378abc432d8a59084f8a31c075891d8b73
  | 8, 5 => 0xcf7e006ace88a557cdfdc547cd75390eccaea0ebcb1b126ccb0bf4d2caada87dcaa8a944ca5fb61ac992ca3bc95ae30ec93813c2c8056c20c78ef939c74fc98cc5d12534c5c05a0ac5abd254c4c3a943c3c94e1ec397ce49c2797b39c24a4dcbc2054b3fc1162fb5c01f313fbffa6377bf45b7d7bf043721be9151c1be3cff8dbdbf2075bd29a123bceb6dddbcd86f7ebca76cc7bc493651bb3c7291bac7e909ba7e2584ba6412eaba193071b917cd8fb91526ddb873dd03b7f3667ab78bf1b0b7304f88b6e81122b6b87180b6ad522db63c66bbb5f3d32ab5c96880b3a73663b36f1e86b359fd8cb2eae545b270e6dfb1b9b89cb1835a13b12b8a76b0ba412e
  | 8, 6 => 0xe9b49d18e98d012ee955a311e90c618ae7b46f4be7489cb8e6c9add1e6b6c017e646e807e5b3348ae548998ee5439b84e4ee52bee4a76f22e48b24f7e3db6be9e25122e0e1b418c1e144e1cae02ff8c6dff6d8e6dfdc66f4dfdbee33dfb16006df3590d5df333469deea97d0ded08536de2301cddd836026dcdb46dbdbfc84aadba22175db9cc1d4db9620ccdb6181a4da67937eda3f81b9da3bba91d92f797bd909a4cbd8a058a1d8233b4ed8231e8bd7e537bfd7db7475d7cb2525d7575791d7202886d64c5e49d5785759d548069cd49761c3d4029aa7d3261dd9d303e22ad2ef3c3dd2353266d22a196ad220727dd2093797d134612bd0a04b2cd051f780
  | 8, 7 => 0xff27f417ff1600c5fea82cddfe1aa226fd6c77f0fc9a46a4fc5a1117fba678c4fb8c9ad2f7e43a7df7c4f1aef7a2ccccf7705476f6ba45b7f6968bb6f5fca222f5d284e5f589f083f4eb2b32f4a87c20f4985f28f4873ac1f43ab31cf2d80fa1f16dda4df1585dc2f06e3af4f06af465efced22eeee682d4ee5c5056ee4e9137edc89cd9ec49cb77ec02065ceb6e52dfea5ac554e9c11186
  | 9, 0 => 0xf7e6f7f4f1b3c92fd54d50f2d292fa8ecd3d5fe9cbc2a3a1b777c4cfac905a35aa83b7faa11191f4904481bd7be7163e6aa615616992b6f75c4f4d0e4d8b8bdc475dbbe83dd5d1c13d421e4436c21e2331caa44b30be63352eaf12402a92cbe429b9032419d9378514675938120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfafafafafafafafaaaaaaaaaaaaaaaaaffff0000ffff0000ffff0000ffff0000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffffff00000000ffff000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000f000f000f000f000f000f000f000ffccffccffccffcc0000000000000000
  | 0, 1 => 0xff00ff00ff00ff00ff00ff00ff00ff00fffff0f0fffff0f0ffff0000ffff0000ffffffffffccffccffffffff00000000ffffffccffffffccffff0000ffff0000ffffffffffffffffff00ff00ff00ff00ffffffff00000000ffffffff00000000ffccffccffccffccffccffccffccffccfffffffffffffffff000f000f000f000
  | 0, 2 => 0xff00ff00ff00ff00ff00ff00ff00ffcccccccccccccccccccccccccccccccc00000000ffffffff0000fffffffffffff0f0f0f0f000f000f000f000f000f000ffffffffffffffffffff0000ffff0000f0f0f0f0f0f0f0f0f000f000f000f000aaaaaaaaaaaaaaaaaa00aa00aa00aa00ffffffffffffffff0000000000000000
  | 0, 3 => 0xffffffffff00ff00ffffffff00000000ffffff00ffffff00ffff0000ffff0000ff00ff0000ff00ffff00ff0000ff00ff0ff00ff00ff00ff00ff00ff00ff00ff00000000000000000ffffffffffffffffffffaaaa00000000ffffaaaa00000000ff00aa00ff00aa00ff00aa00ff00aa00ffeeffeeffeeffeeaaaaaaaaaaaaaaaa
  | 0, 4 => 0xff00ff00ff00ffff00ff00ff00ff00f0f0f0f00f0f0f0ff0f0f0f00f0f0f0fffccffccffccffccf000f000f000f000ffffffffffffffffffffffff00000000fffcfffcffccffccff00ff00ff00ff000f0f0f0ff0f0f0f00f0f0f0ff0f0f0f0ff00ff00ff00ff00f000f000f000f000ffff0000f0000000ffff0000f0000000
  | 0, 5 => 0xfcfcfcfcccccccccfcfcfcfccccccccc00000000ffffffff00000000ffffffff555555555555555555555555555555550f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000ffffffffffffffff00000000f00ff00ff00ff00ff00ff00ff00ff00f0000ffff0000ffff0000ffff0000fffffffcfffcfffcfffcf0f0f0f0f0f0f0f0
  | 0, 6 => 0xffff0000f0f00000ffff0000f0f00000f0f0f0f000000000f0f0f0f000000000aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a00f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0fffcfffcffccffccfffcfffcffccffccfffffffff000f000fffffffff000f000f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a000005555000055550000555500005555
  | 0, 7 => 0xffffaaaaf0f0a0a0ffffaaaaf0f0a0a00f0f0f0f0f0f0f0f0fff0fff0fff0fffffffffffff00ff00ff00ff00ff00ff00ffffaaaaffffaaaaff00aa00ff00aa0000330033003300330033003300330033f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f00000000000000000ff00ff00ff00ff0000ff00ff00ff00ff
  | 0, 8 => 0xffffeeeeccccccccffffeeeecccccccc000000000000000000ff00ff00ff00ffffccffccffccffccccccccccccccccccfffffafa00000000fffffafa00000000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a000ff00ffff00ff0000ff00ffff00ff000033003300330033ffffffffffffffffffffffff0000000000000000ffffffff
  | 0, 9 => 0xfff0fff0fff0fff0f0f0f0f0f0f0f0f0ff0fff0fff0fff0fff0fff0fff0fff0fff00ff00ffffffff00000000ffffffffffaaffaaffaaffaaffaaffaaffaaffaaff00ff00ff00ff00aa00aa00aa00aa00ffccffccccccccccffccffccccccccccff00ff00ff00ff000000000000000000fffff0f0ffff0000ffff0000ffff0000
  | 0, 10 => 0xfafafafafafafafafafafafafafafafaaaaaaaaaafafafafaaaaaaaaafafafafffffffff00000000ffffffff0000ffffaaaaaaaaaa00aa00aaaaaaaaaa00aa00fffffafafffffafaaaaaaaaaaaaaaaaaffff0000ff000000ffff0000ff000000afaaafaaafaaafaaafaaafaaafaaafaafffffffffffffffff0f0f0f0f0f0f0f0
  | 0, 11 => 0xf0f0f0f0f0f0f0fffffffffffffffffffccfcccffccfcccffccfcccffccfcccffffffaaffffffaaffffffaaffffffaaccccccccccccccccccccccccffffffffccccccccccccccccffffffffccccccccccccccccccccccccfffffffffffffffff0f0f0f0f0f0f000f0f0f0f0f0f0f000fffafffafffafffaaaaaaaaaaaaaaaaa
  | 0, 12 => 0xfffff0f0fffff0f0fffff0f0fffff0f0ffaaffaaffaaffaaaaaaaaaaaaaaaaaaf0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0ffffff00ffffff00ffffff00ffffff00ff00ff00ff00ff00ff000000ff000000ffffffaaffffffaaaaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaaaaaaaaaaffaaffaaffaaffaa0000000000000000
  | 0, 13 => 0xfffffffffffffffffffffffffff0fff0fff0fff0fff0fff0fff0fff0fffffffff0f0f0f0fffffffff0f0f0f00fff0fff0fff0fff0fff0fff0fff0ffff0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f0ffffffff000000000000000000000000ffffffffff00ff000000000000000000
  | 0, 14 => 0xaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0a03330333033303330333033303330333ffffffff00000000ffffff0000000000fffffafafffffafaffffaaaaffffaaaaffccffccffccffccffcc0000ffcc0000fcfcfcfccccccccc0000000000000000ff00ff00ff00ff00ff00aa00ff00aa00ffff0000ffff00ffffff0000ffff00ff
  | 0, 15 => 0xf0f00000f0f0000ffff0000ffff0000ffff0000ff000000ffff0000ff00ffffffffff00ff00ffffffffff00ff00ff00ff0000000000ff00ff0000000000f0f0f0f0f000f000f0f0f0f0f000f000f0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0ffffffff00000000ffffaaaa00000000
  | 1, 0 => 0xccccccccffccffccccccccccffccffccffffaaaaff00aa00ffffaaaaff00aa00ffccffccffccffccffffffffffffffff55555555505050505555555550505050fcccfcccfcccfcccfcccfcccfcccfcccfffff0f0fffff0f00000000000000000fffcfffcfffcfffcfffcfffcfffcfffcf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0
  | 1, 1 => 0xffffaaaaffffaaaa00000000000000005555555555555555550055005500550055555555550055005555555555005500fffffafafffffafafffffafafffffafaffccffcceecceeccffccffcceecceeccfffff000fffff000ffff0000ffff0000ffffff00ffff0000ffff0000ffff0000ff00ff00f000f000ff00ff00f000f000
  | 1, 2 => 0xfff0fff0fff0fff00000000000000000ffccffccccccccccccccccccccccccccffff0000ffff0f0fffff0000ffff0f0f00000000ffffffff00000000ffff0000ccccccccccccccccccccffffccccffff00550055005500555555555555555555ffcceeccffcceeccffcceeccffcceeccccccccccccccccccfcfcfcfcfcfcfcfc
  | 1, 3 => 0xaaaaaaaaa000a000aaaaaaaaa000a000feccfeccfeccfeccfeccfeccfeccfeccfffffcfcccccccccfffffcfcccccccccffffffffff00ff00fffffffff000f000ffffffaaffffffaaffffaaaaffffaaaaccccccccccccccccffccffccffccffcc00ff00ff00ff00ff0fff0fff0fff0fffaaaaaaaaaaaaaaaaaaffaaffaaffaaff
  | 1, 4 => 0xfff0fff0ff00ff00fff0fff0ff00ff00000f000f000f000f0f0f0f0f0f0f0f0ffaaafaaafaaafaaaaaaaaaaaaaaaaaaafafafafafafafafafafaaaaafafaaaaa00ff00ffffffffff00ff00ffffffffffffff000000000000ffff0000ffff0000ffffff0000000000ffffff0000000000ffff00ff00000000ffff00ff00000000
  | 1, 5 => 0xccccccccccccccccccffccffccffccfff0f0f0f0f0f0f0f0f0f0f000f0f0f000ffffffffffffffff00ff00ff00ff00ffffaaffaaaaaaaaaaaaaaaaaaaaaaaaaafffffffff000f000f000f000f000f000ffccffccffccffccffccffcc000000000000000000000000ff00ff00ff00ff00aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0
  | 1, 6 => 0xf0f0f0f0fffffffff0f0f0f0f0f0f0f0ffccffccffccffccffccffcccccccccc0f0f0f0f0f0f0f0f0f000f000f000f00ffffffffffffffffffccffccffccffccfcfcfcfccccccccccccccccccccccccc000000000000000000000000fffffffff0f0f0f0f0f0f0f0f0f00000f0f00000f0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0
  | 1, 7 => 0xffffffffffccffccffffffffffccffccffccffcc00000000ffccffcc000000000000ffff0000f0f00000ffff0000f0f000330033333333330033003333333333ffffff00ffffff000000000000000000ffccffccffccffccaa88aa88aa88aa88f0f0f0f000000000f0f0f0f0f0f0f0f0ffccffccffccffccffccccccffcccccc
  | 1, 8 => 0xfafafafafafafafa0000000000000000ffffffccccccccccffffffcccccccccc00330033003300333333333333333333ffff0000ffffffffffff0000fffffffffff0fff0fff0fff0ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f000f000fcccfcccccccccccfcccfcccccccccccf0f0f0f0f0fff0fff0f0f0f0f0fff0ff
  | 1, 9 => 0xfffffafafffffafaf0f0f0f0f0f0f0f0fefefefeccccccccfefefefecccccccc0f0f0f0f0f000f000f0f0f0f0f000f00ff0fff0fff0fff0f0f0f0f0f0f0f0f0ffffffff0fffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fff0fff0fff0ffcfcccfcccfcccfcccfcccfcccfcccfcc00ff00ff00ff00ffffffffffffffffff
  | 1, 10 => 0xffccffccffccccccffccffccffccccccfff0fff0ff00ff00ff00ff00ff00ff00ffccffccffccffccfcccfcccfcccfcccffffffffffccffcc000000000000000005050505050505055555555555555555ffffffffffffffffffffaaaaffffaaaa000000000f0f0f0f000000000f0f0f0ffcfcfcfcfcccfcccfcfcfcfcfcccfccc
  | 1, 11 => 0xaafaaafaaafaaafaaafaaafaaafaaafafffffafafffffafaffff0000ffff0000ffffffff00000000fffff0f000000000ffffffffffff0000ffff0000ffff0000a0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aafffffff0fffffff0ffff0000ffff0000ffccffcccccccccc0000000000000000ff00f000ff00f000ff00f000ff00f000
  | 1, 12 => 0xffaaffaaffaaffaaffaaaaaaffaaaaaa5555555555555555505050505050505000f000f000f000f0f0f0f0f0f0f0f0f0ffeeffeeccccccccffeeffeeccccccccffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000ffccffccffccffccf0c0f0c0f0c0f0c0f0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c0
  | 1, 13 => 0xfffcfffcccccccccfffcfffcccccccccff00ff00ff00ff00ff00f000ff00f000ff00ff00ff00ff00ff00ff0000000000cccccccccccccccccfcfcfcfcfcfcfcf00ff00ff00ff00ff0000000000000000fffff0f000000000fffff0f0000000000000000000ff00ff00000000ffffffffccccccccccccccccdddddddddddddddd
  | 1, 14 => 0xaaaaaaaaffffffffaaaaaaaaaaaaaaaa000f000f000f000f000f000f000f000fffccffccfcccfcccffccffccfcccfcccffffaaaaffffaaaaf0f0a0a0f0f0a0a0f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0ffff0000ffffffffffff0000ffff0000ff00ff00ff00ff00ffffffffffffffff000000ff000000ff0000ffff0000ffff
  | 1, 15 => 0xff00ff00ff00ff00ff0fff0fff0fff0ffffafffafffafffaf0f0f0f0f0f0f0f0ffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f0f000000000f0f0f0f00000000fcccfcccfcccfccc0000000000000000fffffffff000f000ffffffff00000000ffffffffaaaaaaaaffffffffaaaaaaaaf000f000fffffffff000f000ffffffff
  | 2, 0 => 0xfff0fff000000000fff0fff00000000f0f0f0f0fffffffff0f0f0f0ffffffff00000000f0f0f0f000000000f0f0f0f00f0f0f0fffffffff0f0f0f0fffffffff00000000000000000000ffff0000ffff00000000000000000f0f0f0f0f0f0f0ffff0fff0f0f0f0f0f0f0f0f0f0f0f0f00f000f000f000f000f000f000f000f00
  | 2, 1 => 0xf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaaafafafafafafafafffffffffffffaaaaffffffffffffaaaaff00ff00ff00ff00fa00fa00fa00fa000000000000ff00ff0000000000ff00ffffffffaaffffffaaffff0000ffff00000f0f0f0f0fff0fff0f0f0f0f0fff0ffffa00fa00fa00fa00fa00fa00fa00fa00
  | 2, 2 => 0xfcccfcccfcccfccccccccccccccccccc00330033003300330000000000000000fffff000fffff000fffff000fffff000ff00ff00ff00ff00ff00ff00f000f000ffffffff00ff00ffffffffff00ff00ff00ff00ff0000000000ff00ff0000000000ff00ff00000000ffffffff0000000003030303333333330303030333333333
  | 2, 3 => 0xaaaaaaaaaaffaaffaaaaaaaaaaffaaffaaaaaaaa00000000aaaaaaaaaaaaaaaaffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0000000000000000ff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000ff00ff00000000000fff0fff000000000fff0fffffccffccffccffcceecceecceecceecc
  | 2, 4 => 0xffffffffaaaaaaaa0000000000000000fafafafaaaaaaaaafafafafaaaaaaaaaffeeffeeffeeffeeffeeffeeffeeffee00ff00ff00ff00ff00f000f000f000f0ffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000f0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0fafafafaaaaaaaaaaaaaaaaaaaaaaaaa
  | 2, 5 => 0xaaaaaaaaffffffffaaaaaaaafffffffffaaafaaafaaafaaafaaafaaafaaafaaa00000000555555550000000055555555ffffffffffff0000000000000000000000000000000000005555555555555555afafafafafafafafafafafafafafafafffffffff00000000ff00ff0000000000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0
  | 2, 6 => 0xf000f00000000000f000f00000000000f0f0f0f0f0f0f0f0f0f0f0f000000000ffffff00ffff0000ffffff00ffff0000fff0fff0f0f0f0f0fff0fff0f0f0f0f000000f0f00000f0f00000f0f00000f0faaaaaaaaaaaaaaaaffffffffffffffffffff0000ffff0000ffffffffffffffffffffffffffff0000ffffffffffff0000
  | 2, 7 => 0xffffffffffffffffffffffffff00ff0005050505050505050505050505050505000000000000ffff000000000000fffffffffffffffffffffafafafafafafafaf0f0f000f0f0f000f0f0f000f0f0f000fffffffff0f0f0f0f0f0f0f0f0f0f0f0f000f000f000f0000000000000000000fffffffffff0fff0fffffffffff0fff0
  | 2, 8 => 0xffaaffaaaaaaaaaaffaaffaaaaaaaaaaffff0f0fffff0f0fffff0f0fffff0f0f000000ff000000ff000000ff000000ffffff00ffffff00ffffff00ffffff00fffffff0f0ffff0000fffff0f0ffff0000ffffffff00000000f0f0f0f000000000ffffffffffffffffff00ff0000000000fffffffffffffffffffffffff0f0f0f0
  | 2, 9 => 0x550055005500550055005500550055ffffffffffaaffaaffffffffffaaffaafffffffffafafafafffffffffafafafaffffffffffffffffffaaffaaffaaffaaff00ff00aa00aa00ff00ff00aa00aa00fff0fff000000000fff0fff000000000f0f0f0f0f0f00000f0f0f0f0f0f00000fafafafa00000000fafafafa00000000
  | 2, 10 => 0xffffffffffffffffffffffffffff0000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0f0f0f0000000000000000000000000fffffffffffffffffffff0f0fffff0f0fffffff0fffffff0fffffff0fffffff0ffffffffffffff00ffffffffffffff00aaffaaffaaffaaffaaffaaffaaffaaffffffffffffffffffffffffffaaaaaaaa
  | 2, 11 => 0xff00ff00ff000000ff00ff00ff000000ff00ff00000000000000000000000000ffffffff00000000aaaaaaaa00000000ffffffccffffffccffffffccffffffccffffffffaaaaaaaaaaaaaaaaaaaaaaaafffffffffffffffffff0fff0fff0fff0fffffffffffffffff0f0f0f000000000fffffffff0f0f0f00000000000000000
  | 2, 12 => 0xffffffffffffffffffffff00ffffff00fffffffff0f0f0f0ffffffff00000000fffffffffffff0f0fffffffffffff0f0ffaaffaa00000000ffaaffaa00000000fffafffafffafffafffafffafffafffa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x40180802005
  | 5, 0, 0 => 0x50102602008018000a03048220050200c120200841800040183c04005000281c09040154000d0602c04055000280c090401d40c03010040a006
  | 6, 0, 0 => 0x280c0b0901400c0a09818040102801c000d0603c040508300036040183c04166000280c210b01c20c0a10024040102841c001f0f02c041602b0000c1d010580a106000280c160287020c000d8280c09090158141a030243202083800140605808300060001006020b05c20c00050181e080b01d80004078082c150830001406048500a106
  | 6, 0, 1 => 0x280c2a0b01420c00050100c09090418000a048480a290830001a060780830106000280c0b1401400c00050184e020b01580006078982c05083000140e108580a106000340c0b0101400c000501816020880181406078084a0508380048040183c04166000280c230101420c000303c2c05110418000a0703c101602b0001406010200a006
  | 6, 0, 2 => 0x280c330081420c0005038120102841864060480810050838280c02128040a1070200c1e020085820e3210024040102841c001a0303c621608300008030483c041060000c1e020b0c020c00050182405080018000a030bc42050830000c09090145c106000280c0b010b400c000200c1e16160418000a0302402070830005606078082c056
  | 6, 0, 3 => 0x280c091e00820c000502c0405148018000a030480a3b0830001406078580a3a6000280c0b028b000c00050181212088418000a0302410051cb0000c03078080a006000280c020b01470c000501804250284180037078d82c350830001406078d02c0560002808130780800c000501812120284186406010040a100038001a06078a00a106
  | 6, 0, 4 => 0x280c020291800c000501824450284180c0304808020508382808060100420007000181602028b800c00220181e430b04180006010580a42083000820a0302c04056000280c09090b420c0a0204c120200841c0006078082c052030007e06078d82c10600028180b0101400c000501812051f0418000a030f4040500300014040302c04006
  | 7, 0, 0 => 0x280c0f01058a2107000280c500b0142e397000280c09058080a007000280c0b278580a4970002808060780876107000280c092701458107000181e020b0149a107000280c4c0105896107000280c4a078085a107000280c0b0b01458497000280c020b0d42e107000283c020b0142e1070001804210b0145c107000281e02028ec5210700028900f010580a107000288e040303c04107
  | 7, 0, 1 => 0xc80c0f1b0580a10700028ba060c8082c107000280c0f011700a107000280806058082c4970016c1406078080a10700168360a0303c0a2c7000280c0f2c8580a107000280c0f01058b0107000280c0f2b90c2c107000280c0f01058ac1070002816020b01452497001540c0f010580a107000c80c0f010585a107000181e020b1505c107000280c0f01058a610700028a40f0b01458107
  | 7, 0, 2 => 0x181e2f010145c107000280c0b01058cc497000280c0f328580a10700168360a020181e02700028c863010580a107000280c0907808301070002808060b0b02e1070006c3e06078082c057000280c0f01058c4107000280c09078b45810700168360a078080a297000280c0f01058c2607000282c051605c52107000280c0f278580a1070017c1406079402c057000280c5e078080a107
  | 7, 0, 3 => 0x280c4a010142e107000280c09058480a107000281c0f010580a1070006c1406078082c357000280806078482c1070006c141e078082c057000280c090081458107000181e16168b05c107000281e120b01452107000280c0901014d81070504c0c09010040a10800028120f010b452107000280c6b0b014d4107000900c0f010585a697000900c0f010580a687000c8ce06078580a107
  | 7, 0, 4 => 0x280806048080210700028e80e078082c107001b40806078d82c107000280c73078080a107000280c0f0101420727000280c09010200a107000280806388082c107000c80c020b0142e107000281202008145210700028e00f010580a107001bc4806078082c057000c80c6e008580a1070003c0416168a45c107001b41e360b01452107000280c0f01058cc107000280c0f008580e107
  | 7, 0, 5 => 0x1e81406079e42c05700010f006078082c1070006c14040303c2c2c7000280c09028b02e107000001406058080a006000280c0f0b1dc58107000280c0f01014ec1070006c140f0b01458297000280c0f279140a107000281c0f280580a107000280c0f2281458107000340c0f0101420007000280c09058080a497000181e02028ec5c1070006c1406370042c057001d40c0f010580a107
  | 7, 0, 6 => 0x280c8107a000a107000286e0f010585a107000280c020b05c60107000280813010582e1070002812020285c52107000280806078088a107000900c020b0142e697001481e020b0145c107000280c0f1401420007000280c0f0b04458107000281e022281452107000281e020b014fe10700018060f010585a107000281e020b014fc1070001816020b0145c497001f40c7c3d8580a107
  | 7, 0, 7 => 0x29120f010580a107000280c090580822107001f40c88010580a107000280c020b0148c497000280c0f0121c0a1070006c14062503c04057000290c06078082c107000281e020b04452107001683606078080a2e7002141406078080a107000280806048082e107000280c0f0105908107000280c0f418085a107000280c09078480a107000280c0f280580a827000182c051605c5c107
  | 7, 0, 8 => 0x280c0f010591a1070002918060790c2c107000280c8b078080a107000181e020b0142a107000280c02108580a107001681406078085a107000100c020b05c5c10700029140f010580a107000181e120b0145c10700018120f010b45c107001f40c7c0b01458107001b40c09078d80a1070006c6406078082c057000082c050b8a45c10700028a40f01058a8107000280c0f01114cc107
  | 7, 0, 9 => 0x1806020b0142e107000280c0f3d8585a107000280c0f280580e3970519c260f008580a108001f408063e0082c107000181202008145c1070006c14060483c0a2c7000280c0f0124c0a107000280c0f01059241070002808064883c041070006c140607a4004057000286e0f010586a107000280c0f010b420007001f4f8020b01452107000280c0f01058c28f7000280c0f010591c107
  | 7, 0, 10 => 0x190181e02040580a108000280c6e108580a1070006c0c0f0b014582e7000280c020b01c2e107000280c0f012580a107000292a0f010580a107000286e020b0142e107190801e02008580a1083e8280c09010040a1080006c1406078082c3070006c14040983c04167000280c0200814200070006c1409078080a297000181e020b01528107000280c0b0101476107001100c0f010580a107
  | 7, 0, 11 => 0x6c1e020b014522e7000280c0f4f0080a107000280c09010480a107000181e02228145c107000293a06078080a10700028260f010580a8f7002700c02108580a107000293606078082c107000280c83010142e107000280c9a078080a107000280c020b015321070006c1404030241e027000281c0f008580a107000280c0f0105930107000280c6e418040a107000280c010b01420977
  | 7, 0, 12 => 0x7c0c0f278580a107000280c0f179400a107000280c020285c20007001b40c0f178d80a107000288e06078080a1070007c0c0f0b01458107000340c09078080a107001f54206010580a107000181e020b0445c107001681406010142e107000280c4c0c8082c107000280c0f278585a1070006c0806078082c2e7002800c0f010580a1070001812020285c5c107000c80c0f010593e107
  | 7, 0, 13 => 0x283c0f278580a1070006c1437078082c057000280c0f0b0d4581070007c0806078082c107000283c0f0b01458107000280c09078a00a107000c80c0f418080a107000281c0f010585a1070007c1e020b01452107001f40c020b015461070006c14a2078082c0570006c0c03078082c057000280c7b0b0142e107000280c4f008580a107000280c09058085a107001f40c093e0080a107
  | 7, 0, 14 => 0x7c0c0f01058cc107000102603078082c107000287e06078082c107000280c0b090580a4970006c1406010585a177000280c6e0b014d8107000281e020b0d452107000280c0f28059503970009014040983c04167000280ca7008580a107000280c09270080a107000280c0f0b0154c107000280c0f010594a107000280c0f520082c1070006c140607a0c040570006c1406078082c077
  | 7, 0, 15 => 0x28dc010b01452107000c80c0f3d8580a107050100c0f0101420008000280c09010155a107000280c020b2a02e107000280c02040580a497000280c0f0105958107050181e02558580a108000280806079402c397000280c4f0b0142e107001f40c7c01058a81070006c0c09078080a2e7000280caa078080a107000281e500b01452397000280c09548080a10700028081e078082c107
  | 7, 1, 0 => 0x181e020b015646970007c0c09078080a10700028ce0f588580a107000281c020b0142e107000280c0f580580a107000280c0f012bc0a10700028e806078082c107050181e83010200a1080006c1406079ec2c057000280c0f570580a107000280c0f090580a107000280806370042c107000283c0f01058cc107000281c0f280580a3970006c1406078080a007000280c0b011140a107
  | 7, 1, 1 => 0x6cb60a0303c04057002700c0f010580a1070002808060486404107000280c02108585a107000c80c0f0b01458107000280c0b011140a497000280c0f178040a107000280cb6078080a107000280c0f0b0156a107000280cb4078080a007000280c020b1982e10700010060f010580a107000280c4a0781458107000280c0f012cc0a107000900c03078082c057000280c71010580a107
  | 7, 1, 2 => 0x280c36108580a107000c81e020b01452107000c8400f010580a10700028260f010580abb70006c14060793c2c057000280c09079400a397000280c81048040a107000280c0b01058224970002808062503c04107001e00c0f010580a107000280c0f0101574107000283c09078080a107000280c0f5c8580a10700028940f0101452107000280cb8078080a107000181eb70b0145c107
  | 7, 1, 3 => 0x280803078082c107000900c0f0b014586970006c14060482c0405700028ce06108580a107000280c0f610580a107000181e500b0145c397000280c0f608080a107000280c6e048040a107000181e020b0d45c107000781e020b0145c107000c80806078082c107000280c0f600580a107002fc0cbe078080a107000281e020b0157a107000280c0f01015781070006c1406078082ca87
  | 7, 1, 4 => 0x6c1406078082c667000901e020b01452697000280c0f010158a107000280c0f0905822107001f4a47c010580a10700018dc010b0145c107000280c0f178085a1070002808060483c58107000280c50108580a3970006c140e078082c05700011880f010585c107000280c0f0b0b060107000280813078585810700028120f028b052107000280c0f040580a397000280c09618080a107
  | 7, 1, 5 => 0xc80c09078080a10700029361e078082c107000280c020b1502e107000280c57108580a107000280c0f0b0159a107000280c0f0b01598107000280c0f658580a107000280c91078080a107000100c0f0b0b05c107000280c0f650580a107000280c0f64814581070003c2c05160a45c107000900806078082c697003201406058082c057000280c0f01058c2c77000298c06078080a107
  | 7, 1, 6 => 0x214360a0303c04057000286e0f0b01458107000280cd7078080a107000280cd6010580a107000280cd5010840a107000280c0f1e0082c107000280c09078080ad4700018060f0b0145810700018940f010145c107000280c0f01059a610700029a406078082c8f7000181e360b015a2107000280c0f681ec0a107000280c0f010b47610700028080607b3c2c107000280c0f670080a107
  | 7, 1, 7 => 0x280c16168b02e107000281e020b01c5210700029b40f010580a107000280c0f0101420d97000900c09078080a69700028260f0105860107190280c09010040a108000280c096c0080a107000280c210b0142039700028a40f010585a107000280c2f010142e107000280c0f4181458107000280c020081476107000280c0b010585a497000280c0f0b01c58107000280c0f0b0147c107
  | 7, 1, 8 => 0x6c1406078082c54705010260f010042c1080002804161685c52107003740c0f010580a10700028080607a0c04107001681406078145810700018120f028b05c1070002808dc078082c107000281e8301014521070006c1406010842c05700168360a0303c042d7002800c020b0142e107000280c0907808601070002808130483c04107000280c020b36c2e1070007c0c0b010580a497
  | 7, 1, 9 => 0x16814040303c04107000001406048480a106000100c09078085c1070007c0c0f010580a107000280c0f5b8580a107000280c0f01059be10700168140f0101452107000181e020b0c05c10700010260f010585c107000283c0b010580a497000280c0f090585a107000280c0f028b020007000241e02028a45c10700029bc0f010580a107000281c0f010580e10705018120f010200a108
  | 7, 1, 10 => 0x6c1406078bc04057000283c0f010580a107000280c0f728580a107000281e7b0b014521070006c14064d03c04057000280c0f0b144581070002808060780820007000280ce4078080a107000181e020b015c6e27000280c09010045a107001b40c0f1b0585a107000280c0b078080a007000280c0f013840a107000281e02028a420007000280806078c42c107000280c0907b800a107
  | 7, 1, 11 => 0x300c1e02008580a108000280c09078080e10700168360a030080a1770002808c4078082c107001b5d406078580a1070006c1406078585a2c7000181e020b015d2107000280c0f013a00a107000280c091b0040a10700028180f0101420007000180609078080a10700028a4020b0142e107000280ce7078082c107000280c120b01420497000280806079ec2c107000280c0f01059cc107
  | 7, 1, 12 => 0x280c120b0142e107003c41406548082c057000280c09010b42e107000281e020b015e0107001b40c0f1b0586a107000280cef078080a1070006c140f010585a29700028ce06048040a107000000803078082c106000280c0f0b2a058107000280cee010580a107001f40ced010580a107053a80c0f008580a108000280c0f011145a107000280c0f013b00a107000280c020b0155aeb7
  | 7, 1, 13 => 0x280cf5078080a107000281c0f0b01458107000280c02009140a1070002808060793c2c107000280c090581458107000281e020b2a052107000181e83010145c1070007c0c0f011140a107001041406078080a1070006c1406078080a3b7000280c0f013d02c107000280c0907bcc0a107000281e4f0b01452107000181e020b01c5c107000dc1e020b0145c107003c81e020b0145c107
  | 7, 1, 14 => 0x280c0901014d4107000280c09079ec0a107001680c0f010145c107000283c0f011140a107003e43406078082c107000181e027c0580a107000280c0f0b19858107000181e020b3dc5c107000280c0f6a8080a10700028120b0101452107000280806079942c107000280c0f0a0580a107000280c010b015ec107000280c090c8080a1070001804161685c5c107001b40c360b0142e107
  | 7, 1, 15 => 0xc80c0f010580a107003f40c0f0b015f810700028080e078082c1070006c14060b01458177000181e02028b8200070006c140604aa404057000280c0f0101420fb7001f40c7c010585a107003e80c0f010580a107000280c091e8080a107050181e020081420008000280c092b8040a1070002808060482c04107001b40c0f3d8580a1070006c1452078082c057000280c0f27858cc107
  | 7, 2, 0 => 0x280c090081420397000280c020b0442e107000280c090793c0a1070006c1404030082c1770006c1406078482c057000280c0f480080a1070006c14060483c042d7000280c0f808580a107050680c0f0c8082c1080006c14020b0142e297000280c02228142e107000280c4e0b01600107000280cff010580a107000181e7b0b0145c107000280c0f7f0580a107000281e020b19852107
  | 7, 2, 1 => 0x280c4f108580a107000281809078080a107000281c09078080a10700028080f0105a061070006c140607ae42c057000280c210b01458107050801e02008580a108000181e020b2a05c107000181e4f0b0145c107000280c0f0b01604397000280c0f280580ac770006c140604808020570006c0c0f010585a2e70006cda06078d82c057000280c0f3d858a8107000c80c09010040a107
  | 7, 2, 2 => 0x2a140f010580a1070006c1406078088a0570002804210b01452107000280c0f0b0161210700018120b010145c107000280c0f0b15058107000280c0907808cc107000280c021085950107000280c09840080a107000181e020b0160e107000282606078080a007000181f060b0160a107000280c0f678580a1070501034060483c04108000280c0f013240a107001b40c0f0b01608107
  | 7, 2, 3 => 0x280c0f0101620107000280c0b0101420007000281e020b150521070006c1406048080a177000280c0f280580a97700028260f010580a827000280c0f2b85a1e107000280c0f0105a1c107000381e020b0145c107000280806010842c107004343406078082c107000280d0c010580a10700018f8020b01616107000280cc3008580a1070007c0c0f010585a107000280c0f0106020007
  | 7, 2, 4 => 0x280c0f010580e107000280d14010580a107001100806078082c10700029e40f010580a107000280c0f280585a3970044c0c020b01624107000280c0f17814581070006c0c020b0142e2e7004440c0f010580a107001f40c4a3e0080a107000280c09010148c107000280c09440080a107000283c0f010585a1070006c1406078082c117000181e020b1985c107050181202040040a108
  | 7, 2, 5 => 0x281e16168b05210700028a40f3d8580a107000280c0f01059ee107000280c0f014600a107000280806078bc04107000280813078082c8f7000280c0f680080a107000280c0f0145c0a1070006cfa063e0082c057000280c0f0101421167000281e2f0101452107000280c6e008585a1070002a2a04078082c107000280c33078080a1070007c3c0f010580a107000280c0f01014d2007
  | 7, 2, 6 => 0x181e02438145c107000280c0f028b076107000280c0f908580a107000280c09010840a1070007c0c020b0142e107001f46e0f010580a107000280c0f0105a40107000280c0f188580a107000280c020b37c2e107000280c0f280580e107000280c0f0105a3e1070006c1406078082d1e7000280c0f0b0163b1c7001b46e0f1b0580a1070001a36020b01634107000181e020b01632107
  | 7, 2, 7 => 0x280c0f3d8580a107000280c020b016481070048e4406078082c057
  | 8, 0, 0 => 0x280c0f948082c050840017e0a030241e02028420000a0303c04120b01421000050181e02588580a108000280c0f2b8580a2c08400014060780a501602842000f905018120f01014210003e8181e020b0145c108000280c0f010580a1093c00014060483c0480028420000a030241e020285c2107d050181e02008580a109000280c0f930082c050840001406078082c05718420000a03494120f0101421000050180416028b02e108
  | 8, 0, 1 => 0x280c0f0b01458101cc00014670983c0416028420007d0303cf8020b01421000050181e020b016061080043414040303c0416084000da06078086c160284200000050181e4f0b01420e00050181e020b4a80a108000280c09078086c0508400014040303cae020b0420007d050181e020b150210007c8181e020b0145c108000281e57010580a29084000001b050181e020b0b5c0006078082c050b8b821000050181e020b01624108
  | 8, 0, 2 => 0x280c0f358082c05084000144c078082c051484200000050381e020b01420e00050100c0f0110c2c108000281e020b01452101cc0001406078082c05084b20001b050181e020b01459000000280c09058080a107000280c0f010580ad10840000c0f010d82c05170420001b120280c0f010580b000050181e020b01656108000280c0f2b8082c610840001467030241e02028420000a031301e16028b02100005018160f010585a108
  | 8, 0, 3 => 0x280c0f548082c050840001406078082c057e0420000a0703c041602840730007e8280c0f0b01458108000280c0b010580a1024c0001406078082c057b0420000a0303e5c020b0142100005018dc0f280580a108000001406078082c6608380014062703c0416028420000a02018980f0105821000050181e020b014206080019c0c0f010580a2e08400014040303c0416080e60000a0303c041602cb421000050103406078082c108
  | 8, 0, 4 => 0x29a406078082c050840001406078bc043602842000060795c0416028b8210000501816020b0142e1080002a2a06078082c05084000140601058c2050b8420001b054880c0f010580b000980280c0f0b0145810800168360a0303c04050840001406078082c05568420000a030241e57010142100005018980f01058c2108001e81406078082c05084000001b0501804160285dc000a0303c04169781421000050100c020b0142e108
  | 8, 0, 5 => 0x6c140607808f21602c000360a020181e020b0160000a0303c0416168b821000000280c02108580a107001b41406078d82c05084002641b050181e020b0160000a030241e02028ec21000050100c0f0c8082c108000280c0f768082c050840001406049301e02028420000a030241e0202840730003e828a40f010580a108001b41406078082c2d084002460a0303c0416028420000a2e8181e020b014210009886c1406078082c058
  | 8, 0, 6 => 0x280c0f010580a1075c000360a078082c05148420006d050181e020b0d42100005018dc0f008580a108000280c0f010580b00084000360a0303c0416308160000a9a8181e020b0142100036828ce06078580a1080002918040303c04160840001406078082c05258420000a034d01e020b014210000d8280c0f0b01458108000280c0f010580b330840000c4c078082c05170420000a0303c041602c08210000303c0416028b820398
  | 8, 0, 7 => 0x1b41406010580a17084000140607ce80416028420000a0303c041602c3c21000050181e020b014208f8000280c0f010580a109cc0001406079f00416168420000a030257c0f0101421000980280c09078080a108000280c0f010580ab2084000360a020181e020b04200138050181e020b01421000050100c0f0105860108000280c0f014dc2c0508400014066183c0416028420001b05018160f010580b000050181e029b0580a108
  | 8, 0, 8 => 0x5001406078082c05084000000a078082c2d14841c000a031b81e020b0b4210009f8280c0f010580a108000280c0f010580b3e0840001406079400416168420000a030082c050b8b821000000280c0f0b0b458107004c00c0f010580a2e084001e20a0303c0416028420000a0303c044502840930000504c0c0f010585a108000280c0f010580b3d084000140607cf004160284200000050181e2f0101420e00050181e029d8580a108
  | 8, 0, 9 => 0x281e020b0145829084000140607b60041602842000000501816020b01492e0005018f8020b0142e10800090140f010580a2908400014670303ca016028420000a0303c041616840d300005018dc02008580a108000280c0f010580a10344000360a030241e020284200000050181e02028ec20e00120280c0f0b01458108001f414063e0082c050840001406079406c16028420000a0303e82020b01421000050181e50010580a398
  | 8, 0, 10 => 0x280c50010580a1708400014060780a8416028420001b050181e020b0145d00000168360a0303c04057001bc1406078082c05084000000a030580a2c0b841c000a032d0120f0101421000868280c0f010580a108000282606010580a17084001900a0303c0416028420001b0303c0416028b821000050100c0f0105858108000280c020b0142f120840c81406078080216028424001b368280c0f010580b000120280806078082c108
  | 8, 0, 11 => 0x280c0f0b01458108e4000141a0303c0416028420000aa30181e16028b021000000280806010582e107000280c0f0110c2c0508400014640303c04161684200000050181e120b01420e0005018940f3e0080a108000280c0f2b9402c05084000000a030241e0216841c000a0303c041602d14210000303c0416028b820e280000014020b0142e290838001406370082c050b8420000aa20181e020b014210000550c0c0f010580a108
  | 8, 0, 12 => 0x280c09078080a2c0840001406078d80216028420002405018120f01014210000501a940f010580a108000280c0f015242c050840001406078082c2d081260000a0303e90020b01421000000280c09010040a1070006c1406079f0041602c0000006078082c2d17041c001f050181e020b01421000001b40c0f1b0580a107000280c020b0142e1034c0001406358082c050b8420000a0351c1e020b01421000050181e02008585a108
  | 8, 0, 13 => 0x1f41464030082c050840004806078082c05170420000a030082c055685c21000a68280c0f010580a108000280c02008580a1024c0001406078082c05082ee000000d8280c0f0b01458e000501a980f010580a108003f41406078082c050840901406078080216028424000a0303e96020b014210000f8181e020b01420498000280806078580a2c0840001406079402c05080e60007d050181e020b0b4210000d8282606078082c058
  | 8, 0, 14 => 0x28c806010580a17084000001b050100c0f01059c000a0302c1e16028b021000000280c09010142e107001b41437078082c05084000141e078082c05081260000a0303c041602d3c210000006c140f010580a2970006c14063703c041602c000140607858c205160420000a0303c04161685c21000000280c0f011140a107005381406078082c050840000c0f010580a2c170420001b050181e50010580b0000519c0c0f008580a108
  | 8, 0, 15 => 0x6c140607aa4041602c002a00a0303c0416028420000a030f41e020b01421000050181e57008580a1080002808060583c04160840001406010580a17081260000a0303c0416029a821000050181e021b0585a108000000c020b0142e2e083800140b078082c05148420001b050181e020b014d3000050100c0f01058c2108000280c02008580a170840001406078640416028420000a078082c61028a4210000346c1e020b0145c108
  | 8, 1, 0 => 0x280c020b0142e1075c0001404030241e0202842000f90501804160285c21000050780c0f010580a1080004c0c03078082c05084000640a0303c0416028420000a0303c041602c2c21000050181e020b01460108000280813078082c05084000480a098181e020b0160000a750181e020b01421000001f40c7c010580a10700028ce06078082c2d084000fa0a030082c050b8420007a0d8280c0f010580b000052300c0f010580a108
  | 8, 1, 1 => 0x1b41406078580a2c084000001b0303c0416028b9c000a0303c041602841c5000120181e020b01420698000100c0f010580a2e08400014060483c0461028420001b050181e02008580b0009186c1406078082c058005481406078082c05084002260a0303c0416028420000a0303c0416a881421000190181e02008580a108000280c0f008580a101cc000360a320181e020b016000000d8280c09078080ae00050181e020b01420c78
  | 8, 1, 2 => 0x2aa606078082c05084000da0a020181e020b042000060583c0416028b8210000519c0c020b0142e108000280c0f0b014582e084000140607c200416028420001b3e8280c0f010580b000368281e020b01452108000181e020b1840a2e084000140607808f616028420000a0303c0416028412f0000303c0416028ba0a108000901406078082c0534c000360a0303c0416029260000a03024160f01014210000501804360b0142e108
  | 8, 1, 3 => 0x280c57010580a17084000000a0f03c041602841c000a0303c9e020b01421000050181e7c0b01458108000280c0f010580a46084000140607a200416028420000a020181e020b0b82100a0303c0408008580a109000280c0f0b0163a2c0840000c0f830082c05170420001b7c8280c0f010580b000050181e020b0b420398000003e06078082c05083800360a0303c04160285e0000a0303c041603814210000503c0416028a45c108
  | 8, 1, 4 => 0x280c0f280580a2c084000360a338181e020b0160000005018dc010b01420e00050194e0f010580a108001f44806078082c0508400014060785a5405160420000a020181e7c0105821000620181e020b0145c108000281e7c010580a2908400014060798c0416028420000a098181e16028b0210000501a360f010580a108003c4360a0303c041602c00014060183c04160284200000050181e500b01472e000d8280c0f010d82c058
  | 8, 1, 5 => 0x280c09078080a2e0840001406010580a17080e60000a079400416028a42100000028080607858581070002a4406078082c050840001406078082c05085560000a0303d06020081421000050181e02108580a10800000140f0b014582908380014063703c2c05160420000a0303ca0020b2a021000980280c0f010585a1080002a8806010580a170840001406078082c05820420000aaa0181e020b01421000368280c09078080a108
  | 8, 1, 6 => 0x17c1406078082c05084000000a031281e0202841c001b050181e57010580b000ab8280c0f010580a108000280c4e078580a2c0840000c0f010580a2e8d0420000a02018dc0f0105821000050181e16028b020698004c41406078082c050840001406078082c05084720000a3703c0416028a421000055180c0f010580a10800028080607940041608400014060780aac16028420006d0303c0416028b8210000501898020b0142e108
  | 8, 1, 7 => 0x4c01406010580a170840001406078082c055184200006078082c05718b8210000d8280c0f010585a108000280c0f011e42c0508400014060483cf802028420000a0303c0416ad81421000990280c0f010580a108000280d5a078082c0508400014040303c0416081a600000190181e020b01420e00050181e02ac8580a108000280c0f010580a10ac4000140f010580a29081a60000a0303c2c05163f021000052840c0f010580a108
  | 8, 1, 8 => 0x280c0f008580a2c08400000240303c0416029a5c000a0303c0416029b02100a098181e02008580a109000280c09079400405084000360a031301e020b0160000a0303c04163301421000051900c0f0b014581080006c1406078082c051cc0001406408241e02028420000005018120f028b020e000303cf8020b0145c108001f41406079ec2c0508400014dc0303c0416028420000a0303c041602c14210000504c0c09078080a108
  | 8, 1, 9 => 0x280c09078080a100040000c0f280082c05170420000a0303c9e160284093000053480806078082c108000280c0f830082c05084000000a02018120f01041c000a0303c2c051604093000000181e16028b05c107000280c0b078482c050840001406010580a173504200000050181e020b0c020e00000280813078082c107000001409078080a29083800155c030241e02028420000a031b8120f0101421000098181e020b0145c108
  | 8, 1, 10 => 0x280806078082c1024c000140607d7c04160284200000020181e020b0b820e0005018160f010580a498000281e020b014521024c0001406078082c050857a0000a0314004210b0142100005018120f0101420698000280806078080216084000fa0a0303c2c051604200000078082c05148b820e00031b81e020b0145c108000280c0f010580b5d0840001406078081016028420000a078080216028a421000051740806078082c108
  | 8, 1, 11 => 0x280c0f01058cc1024c002260a030082c050b8420000a035801e020b01421000050180416a88142e108000901406078082c2d084000fa0a020181e020b0420000a620181e020b014210000303c0416028b820698003e41406078580a2c0840001406078580a2c0b8420000a0303c041602841050000dcc01406078082c058001f4140f010580a290840280c0f010042c05081a64000a0303c2c0516400210000d8280c020b0142e108
  | 8, 1, 12 => 0x58c1406078082c05084002c40a0303c0416028420000a0302c1e020b044210000501ac20f010580a10800000140607a0c04050838001464030241e02028420000a0303c6c16028b021000000280c0f010580e107003e414040303c041608400014640983c0416028420000a020181e020b05c210000303c0416978145c108003e4140f010580a29084000140f010580a1714842000000300c1e020b01420e00050181e020b0b458108
  | 8, 1, 13 => 0x1406078080a10003800140e0303c04160284200006078080216028b821000050100c0f010d82c10800000b40a0303c040508380014060483c040508126000640303c0416028b821000050181e020b01634108000000c09078080a2e08380014670303c2c05160420000ab20181e020b014210000503c04360b01452108000280806078082c1047c000000a030082c2d0b841c000a0303c0416038407300005018120f010040a108
  | 8, 1, 14 => 0x50181e7b0b01420e00050181e020b0163a108000181e020b0145c1024c000480a030082c050b8420007d368181e020b014210003e8280c09078080a108
  | 9, 0, 0 => 0x7c8280c0f010580a108050181e020b0142e1083e8280c0f010580a108050181e020b01420498000181e020b0145c107050181e02008580a108051900c0f010580a108000280c09078080a107050181e020b01420698000280806078082c107000281e020b0145210705018dc0f010580a108050181e50010580a108000280c0f0b014581070504c0c0f010580a108050181e7c010580a108
  | 9, 0, 1 => 0x368280c0f010580a10805018160f010580a108050181e020b1840a1080006c1406078082c057050100c0f010580a108000280c020b0142e107050181e020b01458108120280c0f010580a108000280c0f010585a1070d8280c0f010580a108980280c0f010580a10805018980f010580a108050181e020b01420398050181e57010580a1080519c0c0f010580a108050181e021b0580a108
  | 9, 0, 2 => 0x50181e020b0145c108
  | 10, 0, 0 => 0x280c0f010580a107
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 49
  | 5 => 58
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
  | 0, 0 => 0x7fc7fc039ce73371c719901b6c0fff00000000000fffffff000001c71c700e739ccdc71c66406db03fff8e01ce7399bffffffc0db6f800000000000000000000000000fc0fc1f801ff80000ffc0fc0f00000003f00000000000001f800000000000000000000000000000
  | 0, 1 => 0xffff00007ff80007ff800ffffc000000000fffffff00003e000003fffffffe0000000000003ffc00000000003ffffffc0000fffffffffff00007ff80007ff81f000001ffffffff0000000000000000003ffffe0f1ffff879fffdffffffffe00000000000003f000
  | 0, 2 => 0xfffffff0000ffff8007fff8007e0000001c7c1f078fc0fc3ce38ec1fffffffffffffffffffffffff80000007e00000000000003f000fffffff000000007ffffff800000fc0fc1f80000000000000fc0001c71c700e700001c70000006c07ffffff80000000000000000000
  | 0, 3 => 0xf800000ffffffff8000000000000fff00000000000fffffff000001fffffffffc0000001fffe001f83f03f001ffffe03fffff000ffc0000000fffffffffffffffffffe00000000739ce6600000000000000000000e700001ffe000006c0038e38e01ce7399b8e38cc80db6
  | 0, 4 => 0xfffffffffff00007ff80007ff80003f03ff801ff80fff003f03f0c0000003f00000000000001f8007ffffffffffffffc000000000000000000ffff00007ff80007ff81ffc0fc007fe007f000ffc0fc0f00000003f00000000000001f800000000000000000000000000000
  | 0, 5 => 0xffe0fffc7e07e1e71c760fffffe00000000ffffffffffffe38e38ff18c633238e399bf924fc0fc0f81ff801ffffc00fc0fc307fffffffffffff800000000001f03f03ff800007f000003ffc00fe001ffffffffffe0000001ffff83f03f07e007fe00003ff03f03c
  | 0, 6 => 0x7e0000000000000007fe0000000000001f801ff800000000000001c01c000e739ccc001c600001a7c0fc0ffe007fe00003ff03f03c0000000fffffffc7fffe1e7fff7f000001ffffffff0000000fc0001f81c03f003ff00001ff80001a7c00071fe318c6640000003f249
  | 0, 7 => 0x7e0700039ce7330007fe000069f03f03e07fffffffffffff03fffe000003fffc0001ffe0001ffe003fff8e01ce00003ffc00000d80fffffff000007c380001e1800080fc0fc007fe007ffff003f03f0c1f81f800000000000000000000000000000007fffc003fffc003f
  | 0, 8 => 0xe3fcff3f7e07e1e71c7600000000001ffff000ffff000fc00000038f83e0f1f81f879c71d80000007fce7ff980000000000007e07000000e7000007fe000069f0000000001fffffff0000fff03fffffffffffffffffffffffffffc00000000000003fffffffffff
  | 0, 9 => 0x7e07e0fc00ffc00007fe07e079f03f03ffffe007ffff003ffff0c1fffffc00000001fffffffffff838e38e7ffff399bfff8ccbfff60000000039c000071c000001b000000001fffff078fc0fc3ce38ec0000000000000000000000000003ffc00000000003ffffffc0000
  | 0, 10 => 0x7fc7fcff9cfff371c7ff97fb7c0e3fe3e0739ce66fffe33f03fdfe000003fffffffe0000001ffff800000001ce7399b8e000000d8007ffffc039ce73371c719901b6c000000000000000fff0000000001c71c700fff9ccdfffc66407fb7fffffffe007fe00003ff03f03c
  | 0, 11 => 0xf81f81ffffffffffffffffffffe0000001ffc1f078ffffc3cff8ec1fffc73ffff9ccdffffffffffb000000071f07c1e3fffffffffff0000000fffffffffe07e1e71c760000001fffffffffffffffffffc1f80003f003ff00001ff81f80003fe3fe01ce7399b8e38cc80db6
  | 0, 12 => 0x7fffe0fc00ffc07fffffffe0780e38e380739ce66e38e332036d81f81f8000039c00001ff80001a03ffc007fff80003fffffffffc00000000000000007ff8000000000fffe380739ce66e38e332036dbffffffc0e739ccdc71c66406db038e38e00000000000000000000
  | 0, 13 => 0x7ffffffffffffffffffffffffe0fc0fc1ffffff80fffffc0ffff3ff81f83fffffffe001ff81f81e7ffffff81fffffffffffffc0fffffffffffc00ffff8007ffffe07e0fc0fc00001ff80000ffc0000f3e00000000000000000000000007c0000000000000000000000000
  | 0, 14 => 0x1c01c039c003371c001901b05ffffffe003e0f8703f03c300713e000003fffc00000000000000003ffffe01ce7399bffffffc0db60000000000000007fffe1e0000000000000000000000000000000000000000e700001ffe000006c003fffff800000003ffffffc003f
  | 0, 15 => 0xf80001fffffffff80000007fffff000001ffffffff0000000fff03e000003ffffffffffe0001ffe000000007fff80000000000000000000000fc00ffc000000007e0000fc0fc1fffffffffffffffffffc0000003f003ff00001ff81f81e7c0000001ce7399800000000000
  | 1, 0 => 0xe3e0f83c7fffe1e7fff600000000739ce66fff0000036000000003ffffffffffffffffffffc700707e318c6640007303f0080000000ffe0f83c7e07e1e7fc760ffffc0000000000000000000001f81f83fffffff1ffffff9ffff80000007e007c000003f003f038
  | 1, 1 => 0x7fff1c00000000000000000001f1c71c7f8c600001c70000fc903e000003f18c633238e0001f92003ffffe7fce7ff9bffffffffdbe0000000fffff83c7fc7e1e71f760fff00000000000fffffff000001ffe00000000001ffffffe000000000007fff800000000003f000
  | 1, 2 => 0x7e07e0000000000000000000000000001c7c1f078fc0fc3ce38ec1ffe07c00000001ffffffe07e183fffff800000003ffffffc00000000000fffffffffe07e1e7fffff1c71c7f8c631991c71ccdfc92400000038ff3e0f1ffff879c7dd80000007ff07ffe3f03fff3fe3f
  | 1, 3 => 0x39ce7330000000000000000001fff9f078ff8fc3cffeec0000003ff83fff1f81f879c71dfc000007fffffffc0000003f00007fff1c039ce7337ffffff81b6c0000001fffff078ffffc3cfffefffffffc0fffffffffffffe07ff838e38e01ce7ffff8e3fffc0dbf
  | 1, 4 => 0xffffffc07ff80007ff81f03f03e07fe007ffff003f03f0c1c71c700e739ccdc71c66406db03fe3fe01ce7399b8e3ffc80db6fffffff0000fffffffffffffffe000000000000000fffffff000000000003fffc0000000000000007c0000000007fffc00000000000
  | 1, 5 => 0xe3e0fffffe07ffff1c7e0fc0fc1f8000000000ffc0fc003ffffffc0003fffe001fffe001f838e38e01ce7399b8e38cc80db6f800000fc00000000000007e0000000001fffff0780000000000000000003fffc0001ffe0001ffe0038e38e0000738000038c000034
  | 1, 6 => 0x7ffffffc00ffc00007fe07e0780000001fffff078fc0fc3ce38efe07e07c0ffc0001ffe000007e07fffffffffffc1e3ffff0f3fffb0000000e3e0f83c7e07e1e71c76000000000000000fffffffffffc1f81f8000000000001ff80000003803807e007fe000038c03f034
  | 1, 7 => 0xf800000ffffffffffffe1e7fff60000001fffff078000000000003e001f83fffffffe0000001f81e7ffffff800003e1c0fc0f0c71c407ff8000000000000000000000000000000739c060e38e030036c80000003f003ff00001ff81f81e000000071f07c1e3ffff0f38e3b
  | 1, 8 => 0x7fc7fc000000000000000000000000001fffff078fc0fc3ce38efffffffc707c1f0e07e078638e203fffff800000003fffffffffff07e07e0ffff00007ff80007ff800fc0fc1f801ff800000000fc0000000003ff83e0f1f81f879c71d83ffffffe007fe00003fffff03f
  | 1, 9 => 0x7ffffcfc00ffc00007fe07e0780000001fff9fffefc0fc3ce38efe0000000ffc00ffffe000007e07c0fc0f81ff801ffffc00fc0fc307fffe0fc00ffc00007fe07e0780fc0fc1f801ffff000fffffc0fc00000038fffe0f1ffff879c7fdfffffffffffffffffffffffffff
  | 1, 10 => 0xfffff83c7fffe1e71c760000001fffe0000fff0000fff000000003ff83e0f1f81f879ff1dfc0000000000000000000000000f803803fc6318cc8e38e66fe493ffffffe0739ce66fffffff036d8007e07c00000001ffe007e07e180000007ff07ffe3f03f0f3fe3b
  | 1, 11 => 0x7fc7fc039cfff371c7ff901b7c0fffff800000000fffffff00003e000003f003ff00000000000007fffc00000000003ffffffc0000071c71c0000e73300071990006c0ffffc000000000fffffff000000000000000000000000000000000000007e0000003ffc0003f000
  | 1, 12 => 0x71c71c039ce7337fff19901b6df1c71c7f80031800001cc0fc0201f81f83f003ff00001ff81f81e00000007fffff9fbf03f0f38e3bfffffff000000007ffffffffffe0fffffe000000000000000000000000003f003e000001f801f81c00000007e007fe00003f003f038
  | 1, 13 => 0xfffffffc7e07e1e71c760000001f8000000fff0000fc0000000003fffc000000000000000000000071fffc1ffffff0ff8ffbfffffff000000000000000000000000001f801ff800000000000001fffffc00000001fffffffffff80000007ff1fc7e7f1ff3f7fe7b
  | 1, 14 => 0x7fffff039ce73371c719901b6df03f03e0000007f000003f0000c0000003ffffe0f1f81f879ff1d83fff8e000073800003ff00003407e07e0fc00f8000007e007e0700fffffe00000000fffffff000000000003ffffffffffffffffffffc003ffffffffffc0000003ffff
  | 1, 15 => 0xffff003ffff801ffff860ff8ff9f801ff80000ffc0fc0f3e07e07fffffffffffe007e07e1fc0000001ff801fc00000000000000000000000000000000000001f000001ffffffff000000000003fc71c73ffffffffc71c66406db03ffffffe0000003fffffffffff
  | 2, 0 => 0xf80000003ffffff8000000000000fffffff801ff80fffffffffffc1f81f8000000000001ff81f81e7ffffff81ff801fffffffffffff0000000ffffffff80000007fffe000000007fe007ffff003f03f0c1f81f83f003ff00001ff81f81e000000001ff80003ffc00000fc0
  | 2, 1 => 0x7e07e00000e7000007180000680e38e3807ffce7ffffe33f03fdfffffc73ffffffffffffffe06db00000007fce000038e00003fd8007fffff000000000007fff8007e0fffe3800000000fffffff00003ffffffc0ffc00ffffffffe07ff80000007fce000038e00003fd80
  | 2, 2 => 0xe3e0f83c7e07e1e71c77ffffffe000000000000000000001ffe003f0000001ffffffff80000000007fff800000000003f000fffffffffffffff8007fff8007ff0000000001ffff000000000003e000003fffffffe000000000007ffffff800f8001c0fc0f0c71c4
  | 2, 3 => 0x7fffff039ce73371c7fff81b7e00000000739ce66e38e332036dbffffffc0ffc00ffffe007e07e1fc0fc0f8000000000000000000007fffffffff00007ffffffffffe000000000000000fff0000fff001fffffc00000001ffffffe07ff800000071fe7c1e3fe3f0f38fbb
  | 2, 4 => 0xff1c71c000000000000000000000e38e39ff39ffe6e38e332036d81c71c73fffffcfdffffe7dfffffffffff80007fe00003ff00003cf800000fffffffffffffffffffe0000001ffffffff0000000000001f81f83f0039c00001c601f81a038e38e01ce7399b8e38cc80db6
  | 2, 5 => 0x7fffff039ce7337ffffffffffe0e38e39ff39ce66e38e332ff6d8038e38c0000000038e399bf924ffffc00000000000000000000000000000fc6318cc8e38e66fe493fe3fe3e07ffce7ffffe33f03fdfe000003fffc00000000000000003803807e007fe000038c000034
  | 2, 6 => 0xfc0000000000000000000fc0fc1f801ff800000000000001ffe003fffc0001ffffffe000003f03f07fffffe00003ff03f03cf80001f03ff003f800000001f860e38e39fffffffffffffffffffc1ffe003fffffffffffffffffffffffc007ffffffffffffffc0000
  | 2, 7 => 0xffffffffffffffffff80007ff81f00700600c600191c7000d009040001ffc000000000000001fffffffffffffce7ff9b8e3ffcbfdbe07e0000fc0000000007fe07e001ffc0fc1f801ff80000ffc0fc0f0000000000000000000000000007ff03f07fffffffffffff03fffc
  | 2, 8 => 0x71c71cffffe73371c719901b6dffff03e07fe007ffffffff03f0fe001ffc0003fffe0000000001ffffffff80007ffffffffffc003f07ff800fc00ffc07ffffff80001f000001f801ff80000000000003ffffffffffc0000000000000007ffffffffffffffc003ff03f03c
  | 2, 9 => 0xf8e38e3000018cc8000e6680013fe38e39fffffffffffe332fffdbfff1ff3ffffffffc71ffe5fedf7fffffffffff399bfff8ccbfff60000000ffff000071c000001b000000001ffffff800000000000001f80003f003ff00001ff80000000000007fce7ff9800000000000
  | 2, 10 => 0xffffffffffffffffffffff800000e00e01f801ce00000e300fc0d0000000000000000000000000007fffffffe007fe03ffffffff03c07fffe0ffffffc07ffffffffff9ffff001ffffffffffffffffff03ffffffc0e73ffffc71fffe06dfffffffffffffffff8e38cc80db6
  | 2, 11 => 0xffff00007ff800000000000000000000000000000000003e0000000e739ccc0000000000003ffc007ffffc1e3ffffffffffbff1c71c039ce73371c719901b6dfffffffffffff80fffffc0ffff3ffffffff003ff00000000000007ff03f000000000000000000000
  | 2, 12 => 0x7ffffffffff80003fffffffffc0ffe07e0ffffffff800000000001fffffc1ffffffffffffffffc0f00000003ffff9ccc0000000000003fe3fe7ffffff9bfffffcbfffe
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2ffc7fcb79cf7b371c79995bb7d0fff000925294abfffffff480003c71c709e739ccdc71c6644edb47fff8e37def7bbfffffffdbdb6fc92490db7bdeffa49254b800004fc0fc1f909ff80249ffc0fd2f00900903f21084004924a81fa4a29b6db7c9294814249240a24b6b
  | 0, 1 => 0x424924affff21007ff92a07ffa94ffffc1b253bdabfffffffd80a3fffffffffffffffb6db57f25b5ebffdb7edbded3effffffff6b6bfffffffffffb5aa7ffdab47fffff924921ffffffff4924a97000014db6dbfffffe4f1ffffaf9fffffffffffff6b5ad52db6d5a3ffff
  | 0, 2 => 0xbdb6db50000deff8006d5f80056224924bc7c1f078fc0fc3ce38ec0db6dbc921084016db6ad1ffff93603607e425ac009249503f494fffffffdb7bdefffffffffed6d64fc0fc1f9096b00249b540fd2f03c71c709e729489c7142404edb7ffffffc9294a55249240a24b6b
  | 0, 3 => 0xfedb6daffffffffedb254bc96818fff495b6f694abfffffffdad010492497fffc840092520500015b2d4ad501bdef6036db6a000b6800000006dad6b55b6db7ebb69291924820df7bdeef4924a97000000924821bef48401ffe4a80deca2fbefbfdbef7b9dbcf3cceadfff
  | 0, 4 => 0xbdb6db56dadb5aa36ddab43697e491b91ff909ff809244aa802d0d4db6dbffb5ac4a16db6ad1ffffffffffffffffffff6db6afe4b6b77edfefffffb5a87ffdab47ffffb6e46e006f6007f6dbb557fd2f1092492bfb5884016da4a81ffea43690002494a52adb6dbf5d2000
  | 0, 5 => 0x35a4da5ffe4fffc7e07f5e71c7606db6de00000000b6db568fffffc38e38f618c633238e399bb124ec0fc0f81bd801ff6d800fc0b43036db6f6dad6b55edb6d5fc96d734ad4abf908427f249257ffd25de001ffedb5ad6a800000016fffbbf6ff7ff6b7ff42db7ffa3ffff
  | 0, 6 => 0x87f200049294a55b6dffeba40004900901f909ff800004a80000003c41c409e739cccc31c6244a5a6c0fc0fb76b35b52db5bfa1bfd777edfeffffffffc7fffffe7fffffda4da1ffffffff6db6fd7fd2509f81e03f213ff00493ff80da5a3800071c8210844000000024249
  | 0, 7 => 0x8ff27106fbdef77b6dffebb6969b03f03e06f694ffdb64abf02d0ffb6db6bfffed6a9ffe4a81ffea47fff8e37ded2913ffed5a1bdb6ac92490000006c38000141800004fc0fc12253292b4929017900a09f81f82400252000012001201421249254929252ae4912a5e4b40
  | 0, 8 => 0x9db6d35effdff7ffe97f5ff1c760000000000094ab0004a97000014db6dbfcfcbe0f1fc9f879e7bdd6492487fdefffbd2492a5c000007e07006c84ef40124ffe0369697db6db40001bdffb6d6fd7fff52b249241b6b5bf5edb6dfaeda4a7e4924849294a5509249501b494
  | 0, 9 => 0x67e97eafed6ffc05b6ffe07fff9b4bf4bffffe427ffff257ffff5d0db6dbe494800016db6ad1ffffa7aebaf7ffff399bfff9dcbfff6424924ab7de210079e10805bfa8a24924bfffff278fd2fc3ce38ed092492a49480001248000125a053ffe406c94ef6afffffffd2000
  | 0, 10 => 0x2ffc7fcff9cfff373cfff97fb7c1e3be3e4f39ce66f3ce33a27fdff249243fffffffe924952e4a4a070c30c13ce7399b8e18c489d94afffffcb79cf7b379e799d5bb7d0db6000925294abfff6fd7480013c75c789fff9ccdf7dc6644ffb7ffffffff6b7ff52db7ffa3ffff
  | 0, 11 => 0xd81f81f6fff6b7ffffb7ffb7fae26db6cbffdbf278ffffd7cffaff3fffd7bffffbddfffffffffffb0892492f1f07c1e3f27f5f3bebf1124925efedfb7dfe97f5ff1c76224924bdfdbf6fbfdbffffefafc9f81b03f213ff00493ff81fa4a37febff5bef7bd9bcf3cccadffe
  | 0, 12 => 0xa7fffe0fdadffd5ffffffffe9789ebaebd6fbdce66f3ce332b7fd89f81f83f213ff00493ff81fa5e63ffd257fffb5aaffffffffffd4424924adb7b00007ff92a06d6819fffebd6fbdce66f3cf33ab7fdbffffffedf7bdeede79e6756fffa7aebaf49294211249200824b62
  | 0, 13 => 0x36db6f6dad6b55fffffffffffecfd2fd5ffffff80fffffc0ffff3ffc9fc3fffffffedb7ffaffa5e7edfedf81bdef7ff6db6afc0b6bbff6ff5fc84ffff924fffffe97e4b40b400001bd80000da80000a3f249242494a52a8000000000007f6db6d49294a55249000024b40
  | 0, 14 => 0xa1c21c279c213371c109913b2dd93693400360d87036028300503f249243fffffffe924952e000057ffffe7fdefffbfffffffffdbe536db6fdb7bd83c7fffebe6d6d66b49b4b248129509009028828ad092492bfffc8401ffe4a81ffea43ffc92a494a52afffffffd202b
  | 0, 15 => 0x580001f26d6212a000000013faef000db56dad6b540000000b7f53fb6db6bffffffffffedfafffea20000007fff908012480000000026c06c0fc84ffc0124b7e07e9284fc0fc1fb5bffab6dbffd7fd2f00000001b211ad00492df80da4a7e492487fffffffd2492a5c0000
  | 1, 0 => 0x136db6fe3e0f83c7f6febe7ffff1db6c30df7bdeeffff6fd76f6514db6dbfffffedf7ffffffffffff8710706c318c66430c731760081364b65ffe4f93c7e4febe7fd7f4ffffc1200129009249028900a1dfb7fbffffffff1ffffff9ffff81b01b07e427c800927f503f4bc
  | 1, 1 => 0x8ffff1c02108422492481401245e1c71c7b0c621101c71448d8927c30c30b618c633238e198bb12057ffffe7fdefffbfffffffffdbe532cb2dfffff93c7fd7e9e73f7f0fff481b25294abfffffffd80031ffe0036ded2957ffffffe900021201207fff90801b6c9503f494
  | 1, 2 => 0x67e97ea925294804924800496d0a24924be7e5f078fc0fc3ce38ee1ffe03d24a52957ffffffe95a181b6db7800000002db6d5a36b6b1124925e7e4f93c7e07e1e73d7f6145142904231990c31ccd480244db6cb7bff7e4f1ffffaf9dfdf8892492f7f27dbe3f27fff3bebf
  | 1, 3 => 0xe10610279ce73330c31891292826d96dbfff9f278ff9fd7cffefed6db697ffb7fff7fa5fd7fc71dff6db6d7ffffffffffdbf5fffd4cffff5effffef77ffffffffffec224924bdfdbf278fdbfd7cefafef6db6d404a77bfe925b57e0015878e38e13ce77bbf8e3aedc9db6
  | 1, 4 => 0x66c96caffffffc07ffb7e07ffa9302d02a0252007f492003f0000c3d71d72de739ccdc71c6656edb17fe3fe7fce7ff9b9e7ffcbfdbebffffff0000deffdb6fffffffff0924000925294ab6db6fd7480031248003fffdad56924952e00005e492482494ef7fd2492a5c0000
  | 1, 5 => 0x1124925e3e0fa7dfe07f5ff1c764fc0fc1f909ff80249ffc0fd2f3ffffffe494b7bff249b57f25b5a78e38e5bef7399b8e38cc89db6fed26d0fed6b5aa12492a07e928a6db6dffffff278db6d83c92dac0000001b6b48400db64a80da4a078e38e134a739128a38c809db6
  | 1, 6 => 0x27edfeffc84ffc05b6fff47fffea6db6dffffff278ff6fc3cf3def607e07c0dec00a9b6c005005a1ffffffffffffedf3ffff5f3ffff35a4da5f3e0fcbc7e07e1e71c7600000000000000024925406d2509f81f8360037b00493ff81b01413e03e07e427fe00927bf03f4b4
  | 1, 7 => 0xffffffffffffffffffffffffffea000001fffff278492481400001e001fc2db5ad6a800000016a5e576db6d00000361c0b40f0c71c4c7ffa4a92520000492481449680a6db6df6fbde270f3cf138b7ffc9201203f213ff00492df80da4a29b6db7fdfdfc1e3ffff5f3ef7b
  | 1, 8 => 0x2ffc7fc921094a2410481049255ab6d24bfffff6fbfd2febfe38eeb24924030341f0e0360786184243ffdb7a494a52affffffffffff67e97eaffffb5807ffdaa07fff84fc0fc1f909ff80249ffc0fd2f04492497ff93e4f1f81f879c71d93f27f2fe427fe00927ffa3f4bf
  | 1, 9 => 0xafffffcfe94ffe25b6fff47fb7c7b69b6bfff9fffefd0febee38ef606c0680dec00ffb6c002e05a06d2fd2fc9bd801ff6d800fe4b43e7fffeafed6ffc05b6fff47fff84fc0fc1f909ffab249ffd7fd2f144b64bf8fefe0f1fedf879c7bddedb6dab6d6ffffdb6ffffdb4bf
  | 1, 10 => 0x536d925fffff93c7fffebe75c76cd92d95ffff6b00fff2540fff514db6dbfffdbe4f1fdbfaf9fffffffffffc9294a55249240a24b6bd0038034863084c8e38666a4483ffffffffffffffffffffffffffc003603c00000001248005005a19bf27f2fff27ffe3f27fff3febf
  | 1, 11 => 0x2fbc7bc279cfff371c7dd913b7d5fffff9b673bdeffffffffda4abf249243fffffffe924952e00007fffe486dbdef7ffffffffd20000f147142484e73310471991296dcffffd5b6f7bdabfffffffdada14492496494a40a12012051051581249207ed690803ffc9503f494
  | 1, 12 => 0x4f5d75effffe7337fff3b97ffede1c71c7b08431901451cc8d89249681681b213ff00493ff80da5e2e9a69affffff9fbf4bf8fb8e3bfffffff925294aa5b6dab47fffe06db6de00000000924902892dad4db6dbffb5be4a16dbfad1ffff93f03f07e427fe00927ff03f4bc
  | 1, 13 => 0x75a4da5fffffffc7e97f5e71c768492495fffe4200fff2540fff51092492bfffc8401b6c000125a00892492f1f4fc1eff4bf0ff8e3bbdb6db5000094aa0004814000574924901fb5bffab4924a97000000492494000000004936ad0da5f8892492f5f0fc3e7f0ff3f7ae3b
  | 1, 14 => 0xf7df7f279ce73379e799d5bfff302d02a0000007f000003f0000d4d92d97ffffe4f1fb7faf9ff5fc7fff8e374a77b12db7ffa1bdb627e07e0fc84fd80124fea07e9790fff6de925294abfffffffdadad092492bfffdad57ffedfafffea1c002da92425ad50000000094bf
  | 1, 15 => 0x424924affff2115fff92abfffa8dffaffdfdadffc4b6dffe0ffffbf27f27fffffffffb6c957e05a1ec0900801bd801fd248005c00001364b6592409028480481449457fda4da1ffffffff4924a9790003fe79e73ffffffffd75d76e4edb01b6db7fe4210802db6d5a3ffff
  | 2, 0 => 0xfc92490037bdeffa49254b800004fdbfdff909ff80b6dffe8ffffc0d80d80000000004936a81fa5e6dbfdbf81bd801ffffed5ffffff00000002484210000000001292800000000252002b4920017000019f81f83fb5bff00493ff81fa5e200480501bd800036d800000b40
  | 2, 1 => 0x27e07e0b484f78010479805a9781e38e384f7bce6febae337276dbffffe73ffffffffffffffededb21249257fef10803df49503ffd40124925000000000004814000579fffebdb6f79ceffffffffdad8b64fe4fc0dec00ffb6d207e05b581241247fce108039e49503fd94
  | 2, 2 => 0x1364b65f3e0f83c7e07e1e79c775924920000009040000000000021ffe903f6b5ad57ffffffffa4a21249257fff90803ffc9503ffd4fdb6db5ffffffffa496d5f8005779249200001bdff0004a9700002f249241b6b7fffe924952e0000652d92d000d8001c0fc050c71c4
  | 2, 3 => 0xf3cf3d279ce73371c799d13b7e18208204f39ce66618631225253ffffffe4dee52ffb6d207f25b5ec0fc0f81290015249000a00b43436db6fffff21007ffdab47fffe049249400000000b6d2540fff5004b64bc00000001249205005b5a9b6db7fbff7c9e3ff3f4f3dfff
  | 2, 4 => 0xff9e79c925294aa4104010012445f38f39ff39ffe6e38ebb2276d97df7dfffffffcfdffffefdffffdedb6da80006f7500036aa0002bfc92490ffffffffb6db7ebb69280000000db5ad6ab4924a97000009f81f83f213de00493ee81fa5e17ce3ce5bce7bd9b8e38cc89db6
  | 2, 5 => 0xf7df7f279ce7337befbbd7fffe1eb8eb9ff39ce66e79e772ff6d8018618c0000000028a2891b124ffffe4849294a55249240a000000000000482108448618662a4001be3fe3e4fffce7ffbee33f27fdff249243fffed6a89240000000013c03c07e427fe00823ae0094b4
  | 2, 6 => 0xfc8421000000000000004fc0fc1f909ff80000da80900a31ffe003fffdad57ffffffe900033f03f07fffffe01b6fff03f4bc580001f0252002a0000000016861e38e38df7bdeefefbeff76f6da1ffe001b6b5ad57ffffffeda4a7fffe487ffffffffffffffd2000
  | 2, 7 => 0xfffffffffffffffffffffffffffa00700600c60019186000d009040000dbc0000000000000016ffffffffffffef7ffdbdf7ffebffff07e0240fc846b40124ffe07e929ffe4fe1fdadffd4249ffc0fd2f0090090240000000000000120007ffdbfd7fffffffffffff5ffffc
  | 2, 8 => 0x4f1c71cffffe73375d719913b6dbfff03e96f694fffffffff4ad0ce0016d4000252a800000000015dfffedaa494ef7ffffffffd202ba7ffc80fdadffd5fffffffa4001f924921fdadffd40004a8000003ffffffffffed6a9b6d205125b5fffffffffffffffffffffffffff
  | 2, 9 => 0xb0a28a1000018cc8000c4680013ffbefbdfffffffffffeff7fffdbfff9ff3ffffffffdf7ffeffedf7fffffffffffbddbfffddebffff4208208ffff210075d108013b28c900901ffffff804924a80000009f81203f213ff00493ff80900016482487fce7ff990412a480000
  | 2, 10 => 0xffffffffffffffffffffffed6d60e80e81f909ce00249e740fd2d0920120240025200000000000007ffffffffffffffffffffffffffe7fffeaffffffd5fffffffffff9ffffdb5ffffffffffffffffff52fefbef49e73ffffc71f77e4edfffffffffffffffffefbeefedfff
  | 2, 11 => 0x4249000ffff21007ff92a024000800000124a40000000000000003f249242df7bdeec820842400006bffdb7fffffdbeffffffffffffff9e79cb7def7bb71c719913b6dfffffffffffffd4fffffe8fffffffffffffb5bffa9249b55125b5fff93f849294a55000240024028
  | 2, 12 => 0x7fffffffffffffffffffffffffffff27f0ffffffffa496d4bc8051fffffe1ffffffffffffffffd2f13041043ffff9ccc9248424000037febff7ffffff9bfffffcbfffe
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 107 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 107 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 357 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 357 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 357 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 357 then wireAt i else 0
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
  | 6 => 24
  | 7 => 367
  | 8 => 446
  | 9 => 27
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xee77ded4e926fd90e56aa9b7d42d5e0dcca927b9b80414e0b24832499b7d85ca9a55794e95f1284c9396de528ddbbffd79d3d45177f9a63e4ec72efd4db3735c3df1603f24f50c1d229b61082231dcab12233d8b097a585f07bbcfab018b3312
  | 7, 0 => 0x2bf013192b6264c42b2ee6b12b0f830c2a9d141729ce02d529b90324296ceded28e7344627daf61927dad9562773b8db2690bff92604191425b09a14254d36b02490f636223761b0222cbc9921b89a8620ae5540201c7a391ebb6f221ea2922f1e4bb9171d8b96251caf01861c4848351c355ec21be5404a1a82b8fc194a85061935201219011df918277459179f56e016d9da46168d29e0162a77ff146759381266300812344f22120d0f3e11d316a8116fd0db110d860010cb24df0ffd77280dd4f20b0ce5b7c40c902a490c51f0e90b5267ab0a35e04f06840e8106702c4b061fa53005f4b6be0285c8da01d9bbc601c0a2e7012a4f3300e34541002483ea
  | 7, 1 => 0x56d7200656b3e7e05679a7a255e5f96d5584b287545d613753da855c51b27c0b51b227f44f9b58fd4f794c924ee0995c4edfaee24e04f6154d00fea84bf172314bb054c54a77870c4a1cc89e494aa0a148eba98648d1af47483e998a4763d51246a7880d46250cd245d98c7f45c7f05645553f88446036eb4238d4a8406ff8b64062af313f939def3ed82e5f3e9e3d9f3e06d4c33da1925e3d6d90453d3953f53af99c2c3a12801f39a231d33912956737ffac03377e35a0369c324d3668303434b1ebf2347febe233444f003315346132607e9c30fc9c9530ea050630cc821c30be63352fbed9f72f996bda2ea2529b2e51cea52e17c79a2d5eedfb2d3c4e34
  | 7, 2 => 0x83d55b4e830c633482f8317e82649a20800a23d07f7740317f7147447f6643967f16c98d7ea82eef7d31c4957c97a87a7c4de4f57bad60697b205a2c788830f1776d562d74f0820b7318b35072fb49e772397c5b71e38252708c04e0702f31106fdf32616ebce14c6e872d706e295eb96e1c139a6ce793366b828e3b6b7f01cc6b35032c6b04a4196a77f3216a7398016a71d7506a24140c688663cd6881048667bc2ba9676adaf165f834e665a550f963e0daa3630f399962ccf2c46212cd8d612176f46107235260b4ef9f5ec9502f5e5e75555d7f07b35d6411ef5c6f06355beaa7ec5bd7019d5b6fb6be5b5bdba75af9d14a5a25d20559c0a23559a76ea1
  | 7, 3 => 0xaa1d5a1ca84df81ca7d3d57ba6f2a527a55672b6a54d5282a53e5d47a454e127a314a13ba294f7bea1b94fa8a11191f4a0ba5741a00a0aa49f19e2ab9f0c4dd99ef5815a9ee8402f9d693aad9d46d0fb9cde526c9c5a2de29c542b6c9b86401d9aff38ec9ae143e99a9a9c9d9a552cae99f2fabf99f2ddfc993a63059886f9ef981c1dba9818afe997cdc9ed97b27a7e97b148d09753c80896dbb83891a1805b90a17f218faa386b8f7116658f4736618f0d1f5a8e9086588e1b7a948da15e9c8d32f1478b6289ac8b09eb378a9398608a11c34589a81592898c180c886bb65487ef607b87e64047868e9052864f6fe98645f25585325e8684b54a5f848f9194
  | 7, 4 => 0xd9ec8cf9d969bdaed79fc674d77898e0d654ba97d512fa53d4a27a0dd40d082cd008803ecf7c1695cdd4363ecd9d19fccd7b9949cd3d5fe9cc478247cc3dd6abcb214f4fc946e21fc799ca83c76058dbc6ebced0c639282cc56630fac53386e3c4b2ba15c45af3f8c21e179cc1b2fdc6c11c134cc11ae565c10ff2eac0f7b388c03691f8bfee87bcbe3c2c7cbe0edd4dbda6d551bd816734bd343ab3bd0f724ab9eb58bbb7b5fe2fb777c4cfb754e947b6c80653b6783b91b5f12616b55bb435b46b8c97b2de4f3db1227ec1b0b64245b03607c1afa095e0ae6a0fc8adf88a58adc0bf04ac9d4b7eac5bd2c7ac52b293ac2a84c5ab4ccaebab4a57d0aa5056b2
  | 7, 5 => 0xffd52eb8ff8e117aff8db104fee3b517fe172c6afde39133fd3b8b21fc5a1117fc5978d2f9fe0467f8cfcea7f88a04c2f7c4f1aef6d0cfe9f6cd4f05f66e5f27f55246cef4628877f43eadc1f264f621f0b3f493f0af8180f01e2c64ec1a55b1eb7388ebeb5b6847ead474f3eab87239ea72a264ea5ac554e9d2a346e6bd7ad1e5d3c32de56aa9b7e4d7559fe438694de3d1af63e2a40986e123dac1dea0d563dd9a92e1dc9f5b07db640746db126aabdae8fa02da99092cda208f12
  | 8, 0 => 0x299e18fb298a64c92946da27281f543527700177254a64ef25050bbd247c3e7f2406283b23d66c01224ab559213adaef209f67772073dbac1e4504de1e1f0c7f1cf51ab41cca14431c4f9d401bfa5e071b7a5e6c1afe2ed51aea0a4d19cec22119056fde1795e897168f19c1165c071913d5d67113741cbf12034bf411aa665d1134d98b11337061100673930fd78a7a0fc3b1df0f5b4b4d0f3fa5900f3ad1d20f0eb80d0c773f860c5d09e50c0d30c80bfe0a830b0609310a39349c09de22d1092d7b5908f35af2089092cb07c4f17b072f7f9a069910f8068a022604d92638029f3d030207384501dbcf08011ae94c00e490f200e34df100ddf2a30028e6e6
  | 8, 1 => 0x4b8bd0864a558d764881287348729a8748262bfc47fcc98a479eb2bf477d573b4729fcca4719203d46710d2044e8ce4a44bce07c42a966054210a9cf41bedf38416d3a76416b83fa41579f7d40fbaa51404f1c0b3f3c68383ef803273db6d5af3d4653de3d421e443cecc7523ac240543a93fdb639b58883394fb8b438e13390375cae6736b8da2f36749073367039433665029135758c3a3415ef493380ffa732f7a62632ebe777326090e2321af59831e4c1ee31cd2cc2316461b030f8a7682ecb0af82ecb07db2e5ad0f42e4d59812dbc729b2d9c2f0a2c75d4d22c6d94d32c54b4db2c1b908a2b6edaf12b6276682a709c152a4383fa2a134ad929c14690
  | 8, 2 => 0x6fdeeb236e99fac66e6019a66e1c139a6ddf9bf86c7230226c53776b6c3fb0cc6c2af9786be59fe46b6945db6aad1ab569a020e96990f250696c7d4d68f2e2c168cac957687be4eb670c27f9668492776673a3f3661c891c653f8376650d0185641f140363e0daa36379968f62e4a82462e1516561c4ca0961aab76f611f4c9560de9ed75faa0f485f42f66a5f0070025e76f40d5e46c38d5d9313835c5f392f5c09abb45b642e405a9e160e5a3189ca586cdc5d57fb0ff157b36da456e8bb2354faa4b6547a381d53a138d5536d36bc52d9dbb352c743405288adbf528778155214412e51e8ca484fb656414f47666b4d654bd94d1f0d0a4c976bcf4c197ce3
  | 8, 3 => 0x8e6174548e53f6198dc667328d9263128d8d8c8c8cf9d90f8bfe1f158bd5dd3d8af104c38a80765f890870db88d05816882cc92987d44ae6878bfb77873abcfc86ca8c4986b3f4e8869920c38679d8ee863e8dca84515c6282bdd06b82912c5381825f1680f8674380761e008059a252800163fe7fd0a08c7f3218677e66cd0b7e439ce07df89e587d8efbe07cd1c3137c5139427be224367ba151157b34b1e67b0689127a915ed17a73dcc57a4a86af79eed83c79478440789c2ad676f5200b769239d87610422375f504477583527675799391756a51b373f5bfea73e2a59b73c806ee739aba4d737eae2a716e180b712eded370c409cc709007b36ff842d2
  | 8, 4 => 0xb9b6b765b94a71c2b8d96746b8a6039ab54ee1f2b38388a0b288bb04b1c7f7b8b1c03c6db07988ffaf890e33af18598aae42d19aad2b887fac905a35ac857047ac36fad4ac0707d9ac03c689aba72f48aaab0016aa8f5ebaaa0ea173a9dcb0daa9167427a87d0737a854886da7d6ccb2a7b45779a570bcdca4a1cf37a4219285a2856c09a1f93924a1893cd79ea809f79e2ebeaa9ddc40279d99e6009d5b548d9d4346a79c702a6a9c2db84899f3538199e605dd9980045f988a940b9856c76d971d1063971576b396d0746a96bfd52d95a5e4029462b9ff936e5d7d92b76c1d924c0e4490a17f219089b001904481bd903cbd4f8fd5b8278f50254b8f0d1f5a
  | 8, 5 => 0xdb22e5a3db194a79da3e4308d980a4dad94d664ed8bf007fd85ec19bd85dc771d76b586dd744e4e4d70629ebd6d9413cd63718a9d56e1b5dd3dcceafd3c2bc15d3360f72d2ffd68cd2ef6187d170931fd08ef8b3cf2bfc21cee4c0d7ceb0de56ce21b05acc498e70cbf8a2e1cb9ed109cb56f0a8caea6e3dcacc134fca6f605dca247a61c88e04d1c7b2b977c749d4ecc712a95cc6961c3bc665ab70c65c11b6c401c7bcc3fbbc62c35c2706c31a71ffc30c1d85c2938dd3c28895cfc2838668c25b793ec1c961a3c1c7c6d9c1b2fdc6c1a17268bf932072bf203be4beaa9bedbe46a967bd343ab3bc61b383bbe65413bb004d94baf6b536bac266c8ba5dd02c
  | 8, 6 => 0xffa59132ff42f187ff11ddb5fe120a71fdae81a5fcfd74c7fc481500fbd7cab9fbb7c077fb7f6cb6fad91c3efa8ae9a3fa3b72c5f891dd94f8213c27f7e6f7f4f6b1a46cf65a6128f4ea3e47f4e5aef1f4d53b27f3f7ad9df3af6996f39a63bcf28e22a6f2721ab8f1551f9cf110d2ecf0cb414af0c94cbff07ed1b1efa70086ef56e089ef463ff4ee936416ed4cb68cec628b55eb9a0147ea52f08fe8518078e7919837e7484ecae682d354e5b9d19ce4f1973be4c3df4fe2b31bb3e2699555e18cd7c5e11b01c6e052c65fdffc3c88df80c0bcdf7e4a35df752a01df632782df3041e7dd4e61d9dd2676c2dcae7700dbadbba2dba8f6f6
  | 9, 0 => 0xfbb07c3ff98822def4ea3e47dec9a6b6ddcd7784cd087d4bc56e85b2c2f82f95be137c31b398956eb2f317faaa179779a31aba409222e77085e9baae7b9511f563e0daa3586cdc5d4328eb013f2081f1343d60ba2efa422725b09a14227957f715d5932113753dcd12859ef0
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x3040620000018122000000806200000180e2000021484200000540a200000000e102004540a200000000e10100000161010015454200000000a1010061095200000000000000064942000000114101000489420000314c8201003649420000304942000003894200000189420000058942000000000001003140c20100254942000000894200d91545430000164942000046494200c1460d53000060095200
  | 1 => 0x30455200001540e2000000812200004150420000600552000015406200000580a20000068c120000304d5200000001610200000121010000000004000000a1000045514200003040a20000254022000000002101000280e2000005815200003640a200004648420000000061020005915200000180a200003041220000000000020003812200006500a200000080e200000000a102000001610000000c5101
  | 2 => 0x3540a20000000841000065412200003645420000304152000035402200000540e2000030515200004540e200000581220000000c810100054062000005802200000009510000454062000065109200002605520000154122000061109200004250820000058952000000000003000080a200003041620000064542000000012102000580e200000281220000460d520000058062000000081102002540a200
  | 3 => 0x4110000000c110000000c9100000010110000000c510000000851000000104100000000210000000121000065406200003541220000058552000045402200004640a200000640a200001540a20000058c1200003540620000654c1200001640a2000015402200006540a200000000c1010025412200000010d10100000941000030495200002540e20000058d5200002540620000054122000045412200
  | 4 => 0xd51000000108100000011510000001091000000105100000010d100000000e100000000610000000551000000081100000005410000000151000000114100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 40 (i % 32)
def CV : Nat → Nat → Nat
  | 6, 0 => 0x713121011100f0e0d0c0b0a010109080706050403020100
  | 7, 0 => 0x2a14262912281727262625240823222120081f1e1d1c101b1a19121817161514
  | 7, 1 => 0x16363a39223112131e38372e3632122a353433283226083130202f2e062d2c2b
  | 7, 2 => 0x3648084712463545444308140842412040193f1712273e12253d3c25263b0812
  | 7, 3 => 0x52512035502f4f12084e12204d084c12084b26083636080808444a0835492608
  | 7, 4 => 0x121412122628025c2626102a125b2608215a5958263503575612552254530808
  | 7, 5 => 0x2a410816082a1061121f4a4f1c26601b5f4a14153108390d2e5e122f125d1108
  | 7, 6 => 0x32370808346612650826356421441219632b124146266220142a222f10194f17
  | 7, 7 => 0x6081233204108142712263d2512081223262608416736201e10461638371d10
  | 7, 8 => 0x266b126a3d3c2626263144134f49192e34461b472a2869682f17354643491743
  | 7, 9 => 0x16140639704a464415030e416f566e534512126d122f422112226c331213164d
  | 7, 10 => 0x22276121675222674732608127210564a1612131726391971111726264c5c36
  | 7, 11 => 0x46084a490d6900663516411221204f
  | 8, 0 => 0x2112777c267b122619367a127708785e79261226331933127877087726262a2f
  | 8, 1 => 0x82608262146527e2a1281813380417f2126212f7e7826083312170808217d33
  | 8, 2 => 0x2678267e212686162626172f0826330821528578268483081626088246810819
  | 8, 3 => 0x2a411746160877332185128a262689084188088519082687123312832a263578
  | 8, 4 => 0x872f79468416260885857e8c784108268b2226083377855221862f330833087f
  | 8, 5 => 0x267e851285088a867808147b0880224108262285261726217e127e2178867a86
  | 8, 6 => 0x84267e36781608862621087d0833217712177e268581127e1486087808260846
  | 8, 7 => 0x267e557e7c330816770808205e33121478088c8985261233668677782677365e
  | 8, 8 => 0x8858c12268221147b081252772685215279263312816633770884215e350821
  | 8, 9 => 0x7782120808881210265e2026122685217e7f223577087e860821362686082085
  | 8, 10 => 0x87712088b26772619267e780808122608363533191226262a26172a08142083
  | 8, 11 => 0x33082a3341081220858826267e77867a2608260884227767858c12870814268c
  | 8, 12 => 0x5e7e352108867d85262085781222367e4686261246217e0826358b1286854180
  | 8, 13 => 0x7c333308338a8577083612128a8908772208868a26267e66772686260878
  | 9, 0 => 0x121208081212120812121212262612261226121212121208262608
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_125 roots_125 9 s ws hint
  | 1 => checkCutEntry dom_111 roots_111 8 s ws hint
  | 2 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 3 => checkCutEntry dom_124 roots_124 7 s ws hint
  | 4 => checkCutEntry dom_109 roots_109 7 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_109 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 8 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 0 = true)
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
private theorem z6 : ∀ i, 0 ≤ i → i < 80 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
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
private theorem z7_624 : ∀ i, 624 ≤ i → i < 627 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 3 624 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 627 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 z7_256) (range_split z7_272 (range_split z7_288 z7_304))))) (range_split (range_split (range_split (range_split z7_320 z7_336) (range_split z7_352 (range_split z7_368 z7_384))) (range_split (range_split z7_400 z7_416) (range_split z7_432 (range_split z7_448 z7_464)))) (range_split (range_split (range_split z7_480 z7_496) (range_split z7_512 (range_split z7_528 z7_544))) (range_split (range_split z7_560 z7_576) (range_split z7_592 (range_split z7_608 z7_624))))))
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
private theorem z8_480 : ∀ i, 480 ≤ i → i < 486 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 480 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 486 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split (range_split z8_112 z8_128) (range_split z8_144 z8_160)) (range_split (range_split z8_176 z8_192) (range_split z8_208 z8_224)))) (range_split (range_split (range_split (range_split z8_240 z8_256) (range_split z8_272 z8_288)) (range_split (range_split z8_304 z8_320) (range_split z8_336 z8_352))) (range_split (range_split (range_split z8_368 z8_384) (range_split z8_400 z8_416)) (range_split (range_split z8_432 z8_448) (range_split z8_464 z8_480)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 33 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 33 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282366841648644791525870442037420032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 0]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [4, 0]⟩, ⟨.and, [2, 11]⟩, ⟨.or, [6, 12]⟩, ⟨.and, [3, 13]⟩, ⟨.or, [10, 14]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [15, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_102834__k11_aux

theorem PEqualNP.Outside.V_meta_102834__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366841648644791525870442037420032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366841648644791525870442037420032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_102834__k11_aux.upper, PEqualNP.Outside.V_meta_102834__k11_aux.lower⟩
