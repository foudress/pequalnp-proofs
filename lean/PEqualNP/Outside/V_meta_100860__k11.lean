import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_100860__k11_aux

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
def goal_116 : Nat := 0xfffffffff0f00000f0f0f0f000000000fffffffff0f00000f0f0f0f000000000
def roots_116 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_117 : Nat := 0x330033003300330033003300330033
def goal_117 : Nat := 0xfffffffffafa0000f0f0f0f000000000fffffffffafa0000f0f0f0f000000000
def roots_117 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_118 : Nat := 0x550055005500550055005500550055
def goal_118 : Nat := 0xfffffffffcfcccccf0f0f0f000000000fffffffffcfcccccf0f0f0f000000000
def roots_118 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_121 : Nat := 0x3030303030303030303030303030303
def goal_121 : Nat := 0xffffffffffaa0000ff00aa00ff000000ffffffffffaa0000ff00aa00ff000000
def roots_121 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfffffffffff00000fff0f0f0ff000000fffffffffff00000fff0f0f0ff000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xfffffffffefeccccf0f0f0f000000000fffffffffefeccccf0f0f0f000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffffffffeeccccff00aa00ff000000ffffffffffeeccccff00aa00ff000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffffffffffa0000fff0faf0ff000000fffffffffffa0000fff0faf0ff000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffffffffcccccfff0f0f0ff000000fffffffffffcccccfff0f0f0ff000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffffffeccccfff0faf0ff000000fffffffffffeccccfff0faf0ff000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_116
def pairsG : List (Nat × Nat) := [(4, 36), (20, 52), (20, 84), (32, 36), (32, 96), (48, 52), (48, 112), (64, 96), (68, 84), (68, 100), (80, 84), (80, 112)]
def r1sG : List Nat := [4, 20, 20, 32, 32, 48, 48, 64, 68, 68, 80, 80]
def r2sG : List Nat := [36, 52, 84, 36, 96, 52, 112, 96, 84, 100, 84, 112]
def mpG : Nat := 0xfff
def pool6G : List Nat := [52863805186084, 74973290177632]
def xsM : List Nat := roots_116.map (· &&& dom_116)
def goalM : Nat := goal_116 &&& dom_116
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xaa8f48d2
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x880088000000000088008800000004400000044000000440000004400020002000200020002000200020002110011001100110000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 117 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x78c66307f80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xafbd6672ffd4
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_116 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_116 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_116 == dom_116) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_116 goalM u ys) : RunD dom_116 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_116 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

theorem low_117 : Lower dom_117 roots_117 goal_117 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x220022002200220022002200220022, 80, 81)] (by decide +kernel) (by decide +kernel) low_116

theorem low_118 : Lower dom_118 roots_118 goal_118 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x440044004400440044004400440044, 64, 66)] (by decide +kernel) (by decide +kernel) low_116

namespace S_121
def pairsG : List (Nat × Nat) := [(8, 24), (9, 25), (9, 41), (16, 24), (17, 25), (17, 81), (32, 96), (33, 41), (33, 97), (40, 41), (40, 56), (40, 104), (48, 56), (48, 112), (49, 57), (49, 113), (64, 96), (65, 81), (65, 97), (72, 88), (72, 104), (73, 89), (73, 105), (80, 81), (80, 88), (80, 112)]
def r1sG : List Nat := [8, 9, 9, 16, 17, 17, 32, 33, 33, 40, 40, 40, 48, 48, 49, 49, 64, 65, 65, 72, 72, 73, 73, 80, 80, 80]
def r2sG : List Nat := [24, 25, 41, 24, 25, 81, 96, 41, 97, 41, 56, 104, 56, 112, 57, 113, 96, 81, 97, 88, 104, 89, 105, 81, 88, 112]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [80476150700073]
def xsM : List Nat := roots_121.map (· &&& dom_121)
def goalM : Nat := goal_121 &&& dom_121
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xd5ba44c8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3030303000000000303030300000000c0c00000c0c00000c0c00000c0c0003000300030003000300030003000300808080808080808080808080808080b030303030303030000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 122 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc0e03c0e0780e0719b06dbff0000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x255ffc4eabd0ed785e9f39b0edbffa960
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_121 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_121 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_121 == dom_121) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_121 goalM u ys) : RunD dom_121 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_121 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_121 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_121 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_121 roots_121 goal_121 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_121 goal_121 := by
    have h0 : isConstB dom_121 goal_121 = false := by decide +kernel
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

end S_121

theorem low_121 : Lower dom_121 roots_121 goal_121 6 := S_121.noCircuit

theorem low_124 : Lower dom_124 roots_124 goal_124 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x11001100110011001100110011001100, 16, 24)] (by decide +kernel) (by decide +kernel) low_116

theorem low_119 : Lower dom_119 roots_119 goal_119 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa00aa00aa00aa00aa00aa00aa, 80, 81)] (by decide +kernel) (by decide +kernel) low_118

namespace S_123
def pairsG : List (Nat × Nat) := [(2, 66), (3, 67), (8, 24), (9, 25), (9, 41), (10, 26), (10, 74), (11, 27), (11, 43), (11, 75), (16, 24), (17, 25), (17, 81), (18, 26), (18, 82), (19, 27), (19, 83), (32, 96), (33, 41), (33, 97), (34, 98), (35, 43), (35, 99), (40, 41), (40, 56), (40, 104), (42, 43), (42, 58), (42, 106), (48, 56), (48, 112), (49, 57), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (64, 66), (64, 96), (65, 67), (65, 81), (65, 97), (72, 74), (72, 88), (72, 104), (73, 75), (73, 89), (73, 105), (80, 81), (80, 82), (80, 88), (80, 112)]
def r1sG : List Nat := [2, 3, 8, 9, 9, 10, 10, 11, 11, 11, 16, 17, 17, 18, 18, 19, 19, 32, 33, 33, 34, 35, 35, 40, 40, 40, 42, 42, 42, 48, 48, 49, 49, 50, 50, 51, 51, 64, 64, 65, 65, 65, 72, 72, 72, 73, 73, 73, 80, 80, 80, 80]
def r2sG : List Nat := [66, 67, 24, 25, 41, 26, 74, 27, 43, 75, 24, 25, 81, 26, 82, 27, 83, 96, 41, 97, 98, 43, 99, 41, 56, 104, 43, 58, 106, 56, 112, 57, 113, 58, 114, 59, 115, 66, 96, 67, 81, 97, 74, 88, 104, 75, 89, 105, 81, 82, 88, 112]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [80483581040721, 46399879190569, 80474989609568, 79345414777184]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 6 => 6
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xe8ecd955d717d1f4cd1a06917dacd9be569c0c2d41e4e9c0
  | 7, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f000f000f000f000f000f000f0000000000f0f0f0f000000000f0f0f0ff0f0f0f000000000f0f0f0f00000000f0f00000f0f00000f0f00000f0f0000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ca0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a00f000f000f000f000f000f000f000ff0f0f0f0f0f0f0f0000000000000000
  | 0, 1 => 0xf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0000000000000000f0f0f0f0f0f0f0f0000f0f00000f0f00000f0f00000f0f5050505050505050505050505050505
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0xb547206a5473265732906547380647326065432106
  | 7, 0, 0 => 0x5473206
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xfc001f8003fcfffe00001ffff0001ffffe0000f001fe001fc000001e1c71e3e30e399806d9b9af03ffe07ffc03fffe000000000
  | 0, 1 => 0x1fffffe3e30001fffffffff0ffe01ffe03fff1c667f926465
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x4fc0abfa4affc76da00001feef8925ffffe0110f491fe901fcac224be1c71e3e31e39984ed9b9ab03f5405b5003ffff5525b5243
  | 0, 1 => 0xab6ffffffe3f30000aada4adbc0b6e016fe0353e1c667b126465
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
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
  | 6 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xc71ce7d460d528e820203355
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_121 roots_121 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_123 goalM u ys) : RunD dom_123 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_123 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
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
def pairsG : List (Nat × Nat) := [(4, 36), (5, 37), (8, 24), (9, 25), (9, 41), (12, 28), (12, 44), (13, 29), (13, 45), (16, 24), (17, 25), (17, 81), (20, 28), (20, 52), (20, 84), (21, 29), (21, 53), (21, 85), (32, 36), (32, 96), (33, 37), (33, 41), (33, 97), (40, 41), (40, 44), (40, 56), (40, 104), (48, 52), (48, 56), (48, 112), (49, 53), (49, 57), (49, 113), (64, 96), (65, 81), (65, 97), (68, 84), (68, 100), (69, 85), (69, 101), (72, 88), (72, 104), (73, 89), (73, 105), (76, 92), (76, 108), (77, 93), (77, 109), (80, 81), (80, 84), (80, 88), (80, 112)]
def r1sG : List Nat := [4, 5, 8, 9, 9, 12, 12, 13, 13, 16, 17, 17, 20, 20, 20, 21, 21, 21, 32, 32, 33, 33, 33, 40, 40, 40, 40, 48, 48, 48, 49, 49, 49, 64, 65, 65, 68, 68, 69, 69, 72, 72, 73, 73, 76, 76, 77, 77, 80, 80, 80, 80]
def r2sG : List Nat := [36, 37, 24, 25, 41, 28, 44, 29, 45, 24, 25, 81, 28, 52, 84, 29, 53, 85, 36, 96, 37, 41, 97, 41, 44, 56, 104, 52, 56, 112, 53, 57, 113, 96, 81, 97, 84, 100, 85, 101, 88, 104, 89, 105, 92, 108, 93, 109, 81, 84, 88, 112]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [54207136929833, 88292316485713, 88171741258848, 54208129949732, 23421134051409, 44192266000425, 88051951936596]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 6 => 34
  | 7 => 28
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xe269e89ce04a872ddad52ea2d87c20aed7ca5fdad61221bdcf57856ece189fc0c600064cbdc46414b5cae217b1657212ab927ca79d952cbd965d2e78959baac085f13fbb7df7bdbe731587a7663b838f5b719aa5530e53734faa9a7c47b1187f44bcb20b3cc3300e3beb15943b42634e2c07dfb328894ab4252af5661a3d0cf51835ab3a04fbbe0f
  | 7, 0 => 0xf36265a2f2c48082f0d71c25f0619e8fd61221bdce189fc0cdd223a0c3e03a50bcf88b7eab927ca7a916c3b2a3933c6a8b6345508b1f343282fe92577f48a6dc73bf584e7225d74b68cbee9b66f7d17c62c57de85588ceb150560ced4962669d3d78b30f328aca9e1a9e14f313fcf838
  | 8, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc00cc00cc00cc00cc00cc00cc022222222222222222222222222222222cccccccc00000000cccccccc000000033330000333300003333000033330000c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8cb030303030303030303030303030303000cc00cc00cc00cc00cc00cc00cc00cf3333333333333330000000000000000
  | 0, 1 => 0xcccccccc8888888888888888888888883030303030303030303030303030303cccccccccccccccccccccccc000000033333333000000000000000000000000cccccccccccc000000000000000000000000000000000003333333333333333444444444444444444444444444444473333333333300003333000033330000
  | 0, 2 => 0xcccc0000cccc0000cc000000cc0000033333333330033003300330033003300ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc33333333333300003333333333330000cccc000000000000cccc00000000000010101010101010101010101010101010000cccc0000cccc0000cccc0000cccc0000000333333330000000033333333
  | 0, 3 => 0xccccccccc0c0c0c0ccccccccc0c0c0c33333333222222223333333322222222cccccccccc00cc00cccccccccc00cc033333333303030303030303030303030ccccccccccccccccc0c0c0c0c0c0c0c33333333333333333333000033330000cccc0000cccc000000000000000000033332222222222223333222222222222
  | 0, 4 => 0x33333333333333333300330033003300cccc8888cccc8888cccc8888cccc888b3333300333333003333330033333300ccccc0c0ccccc0c0ccccc0c0ccccc0c33333333333333332222222222222222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x28510218165131c2180628510718e61441c248061470c244061070c24006147089440610708940061441c23c0614418e04063441c218c61441c218b62851070c2628510708961481c218061440c20406
  | 6, 0, 1 => 0x1441dc18061441c36c0615a1c219961470864406158107080610708640061475c218062851c219162841c219061445821806285107086614218144061445470c06102181400614718e440610718e4006
  | 6, 0, 2 => 0x1441c938061c21914006
  | 7, 0, 0 => 0x51021810185107086400750510708601c51070a0180700510718e019f1441c218071441c218031c51151c218071441c219101cd1441c2180778510708601c510708601970051070c201801441c224061441c308601dd1441c21807
  | 7, 0, 1 => 0x14490708601c58c41c218071444c708601c56841c218070051c21910180107086400616210708601c01441c2180628510708601c028510708661441db08601c58441c21807
  | 8, 0, 0 => 0x1441c21806
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xff00078001fc0cccdc0738d9a00001fffc0000f0001f803fe000fcfdc073fdfb0f0f00003f1e3f00fff87ffe03ffffe00000000
  | 0, 1 => 0xcccdc0738d9af0f0ffffc0e1cffffffffc00000000000000000f00000000000000001fffffffff33323f8c7265f0001f803fe00
  | 0, 2 => 0xf0000000000000ff00078001fc0fff00783f1fff0001fffffe0000001f8000000f03023f8c02040fffe07fc01ffffffe0003ffff
  | 0, 3 => 0xf0f1fffff1e30cccdffff8d9a0ff01fffc01fc0f0f00003f1e3ffffe0003f1e3ffffff803fe00f0000000000000cccdf8738d9a
  | 0, 4 => 0xffffe078001fcfcccdf873ff9afff01ff83fffcff0f1f803ffe3fffffc0738d9a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x4ff0097a097fc1cccdc0f38d9a8aaabfffd2153f5555fa03feac3fcfdc9f7fdfb2f0f04917f1e3b00ff685f6803fffff244a4800
  | 0, 1 => 0x9eeefe4fb8d9ad0f0fb6e80e1cfffffffff69538aaab24480000fffff244a480000000dbb5b7ffe33323f0c7265ffffffe4bfeac
  | 0, 2 => 0xf5555b202deaccffabb7e897fc6fff0dfb7f7fffffffffffffff80001fa012000c0302360802040aaaa05fc0153755540002deac
  | 0, 3 => 0xafafbfffff1f39eeefffffaddbcffabfffdb7ffafafb6d5ff1e3fffff6d5ff9e3ffffffe4bfeacf5555200248009cccdfaf3ad9a
  | 0, 4 => 0xfffffb7eadffcfddddfaf3ffbefff55ffa3fffcff5f5fb17ffeffffffe4fbcd9a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 37 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 37 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 37 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 37 then wireAt i else 0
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
  | 6 => 29
  | 7 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xfa0dd59eed57d10ddbd7da04cc8fa5d9c3e03a50c3c59946b71e4c679e5154bd96a7afdc954d41448ceefa458b63455081c111387e417bfd7d9a8d12746d3b2273bf584e6f40ec783fe498da3d78b30f397ce6d2345f24ad328aca9e3178ef1d251607302253daa80656eec804b6b3e704958a0f
  | 7, 0 => 0xfe062aa8d19c27b9cccb0285bdf274119b78a86890b8d5e99041d7e28bf79fb687b8ef6b5d899d49459f7b623979f2f73012a4f72b929a8119fc30e90fb02c82
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x384002522998a4a
  | 7, 0 => 0xc6902468
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 1 => checkCutEntry dom_117 roots_117 6 s ws hint
  | 2 => checkCutEntry dom_121 roots_121 6 s ws hint
  | 3 => checkCutEntry dom_116 roots_116 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 2 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_116 _ hc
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
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 34 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 32 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 34 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 28 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 12 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 28 → Z 7 i = true := (range_split z7_0 z7_16)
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

namespace S_126
def pairsG : List (Nat × Nat) := [(2, 66), (4, 36), (6, 38), (6, 70), (8, 24), (10, 26), (10, 74), (12, 28), (12, 44), (14, 30), (14, 46), (14, 78), (16, 24), (18, 26), (18, 82), (20, 28), (20, 52), (20, 84), (22, 30), (22, 54), (22, 86), (32, 36), (32, 96), (34, 38), (34, 98), (40, 44), (40, 56), (40, 104), (42, 46), (42, 58), (42, 106), (48, 52), (48, 56), (48, 112), (50, 54), (50, 58), (50, 114), (64, 66), (64, 96), (68, 70), (68, 84), (68, 100), (72, 74), (72, 88), (72, 104), (76, 78), (76, 92), (76, 108), (80, 82), (80, 84), (80, 88), (80, 112)]
def r1sG : List Nat := [2, 4, 6, 6, 8, 10, 10, 12, 12, 14, 14, 14, 16, 18, 18, 20, 20, 20, 22, 22, 22, 32, 32, 34, 34, 40, 40, 40, 42, 42, 42, 48, 48, 48, 50, 50, 50, 64, 64, 68, 68, 68, 72, 72, 72, 76, 76, 76, 80, 80, 80, 80]
def r2sG : List Nat := [66, 36, 38, 70, 24, 26, 74, 28, 44, 30, 46, 78, 24, 26, 82, 28, 52, 84, 30, 54, 86, 36, 96, 38, 98, 44, 56, 104, 46, 58, 106, 52, 56, 112, 54, 58, 114, 66, 96, 70, 84, 100, 74, 88, 104, 78, 92, 108, 82, 84, 88, 112]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [83743511553120, 88288054745172, 55071418376228, 83657612204116, 44308230332452, 88056128480340]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 6 => 5
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xef1d8f74c9dcc0d1ade52d5477c76deb4900c2cb
  | 7, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaa00000000aaaaaaab555555555555555400000000000000000000000000000002aaaaaaaaaaaaaaad5555555000000005555555500000000aaaa0000aaaa0000aaaa0000aaaa000154015401540154015401540154015402828282828282828282828282828282844444444444444444444444444444444
  | 0, 1 => 0x155540001555400015554000155542828282828282828282828282828282d5555555444444445555555544444444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x4210a664320966843216632107665432106
  | 7, 0, 0 => 0x4321066
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffe0001ffffffffe0000000000001fffffffff0001fffe00000f001f801ff0000fc007e000ff00e380001f8f8e0001c719c6e6d
  | 0, 1 => 0xffe07fe00ffff1c7fffe070710001ffffc6e6d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x76da00016faf9ffff2495248490000db6adb7b68925fffe90506f491fa41ff2b04fc097e04bff02e38492bf8f8e124bc719c6e6d
  | 0, 1 => 0xb6e05be00d4fd1c7b6d4070719b6fffffd6f6f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 11 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 11 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 11 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 11 then wireAt i else 0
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
  | 6 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xfb022fced37497c9a2731a4e74fd958214e06d24
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0xd
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 1 => checkCutEntry dom_124 roots_124 6 s ws hint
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
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 5 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 0 = true)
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
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 8 := by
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

theorem low_126 : Lower dom_126 roots_126 goal_126 8 := S_126.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(2, 66), (3, 67), (4, 36), (5, 37), (6, 38), (6, 70), (7, 39), (7, 71), (8, 24), (9, 25), (9, 41), (10, 26), (10, 74), (11, 27), (11, 43), (11, 75), (12, 28), (12, 44), (13, 29), (13, 45), (14, 30), (14, 46), (14, 78), (15, 31), (15, 47), (15, 79), (16, 24), (17, 25), (17, 81), (18, 26), (18, 82), (19, 27), (19, 83), (20, 28), (20, 52), (20, 84), (21, 29), (21, 53), (21, 85), (22, 30), (22, 54), (22, 86), (23, 31), (23, 55), (23, 87), (32, 36), (32, 96), (33, 37), (33, 41), (33, 97), (34, 38), (34, 98), (35, 39), (35, 43), (35, 99), (40, 41), (40, 44), (40, 56), (40, 104), (42, 43), (42, 46), (42, 58), (42, 106), (48, 52), (48, 56), (48, 112), (49, 53), (49, 57), (49, 113), (50, 54), (50, 58), (50, 114), (51, 55), (51, 59), (51, 115), (64, 66), (64, 96), (65, 67), (65, 81), (65, 97), (68, 70), (68, 84), (68, 100), (69, 71), (69, 85), (69, 101), (72, 74), (72, 88), (72, 104), (73, 75), (73, 89), (73, 105), (76, 78), (76, 92), (76, 108), (77, 79), (77, 93), (77, 109), (80, 81), (80, 82), (80, 84), (80, 88), (80, 112)]
def r1sG : List Nat := [2, 3, 4, 5, 6, 6, 7, 7, 8, 9, 9, 10, 10, 11, 11, 11, 12, 12, 13, 13, 14, 14, 14, 15, 15, 15, 16, 17, 17, 18, 18, 19, 19, 20, 20, 20, 21, 21, 21, 22, 22, 22, 23, 23, 23, 32, 32, 33, 33, 33, 34, 34, 35, 35, 35, 40, 40, 40, 40, 42, 42, 42, 42, 48, 48, 48, 49, 49, 49, 50, 50, 50, 51, 51, 51, 64, 64, 65, 65, 65, 68, 68, 68, 69, 69, 69, 72, 72, 72, 73, 73, 73, 76, 76, 76, 77, 77, 77, 80, 80, 80, 80, 80]
def r2sG : List Nat := [66, 67, 36, 37, 38, 70, 39, 71, 24, 25, 41, 26, 74, 27, 43, 75, 28, 44, 29, 45, 30, 46, 78, 31, 47, 79, 24, 25, 81, 26, 82, 27, 83, 28, 52, 84, 29, 53, 85, 30, 54, 86, 31, 55, 87, 36, 96, 37, 41, 97, 38, 98, 39, 43, 99, 41, 44, 56, 104, 43, 46, 58, 106, 52, 56, 112, 53, 57, 113, 54, 58, 114, 55, 59, 115, 66, 96, 67, 81, 97, 70, 84, 100, 71, 85, 101, 74, 88, 104, 75, 89, 105, 78, 92, 108, 79, 93, 109, 81, 82, 84, 88, 112]
def mpG : Nat := 0x7fffffffffffffffffffffffff
def pool6G : List Nat := [56139905833257, 88180680901201, 46510456841312, 88060575425620, 88292350040145, 84761435576401, 46331159713833, 54208129949732, 88180363764848, 84882787145769, 46245260386345, 88060574442580, 53967611781156, 54207170615849, 84761890527313, 84882147645521, 36614850364000, 46398919940137, 25387804923928, 80483648414816, 84881695188064]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 1
  | 5 => 6
  | 6 => 59
  | 7 => 566
  | 8 => 435
  | 9 => 33
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x42b837bc
  | 5, 0 => 0xe983f7dce3d41acbd5aa87b86b405f77213291f209961036
  | 6, 0 => 0xf5d78a13f0abee71f0006166ebc75e12e704dad0e2163070df4548b4da82143cd282ff30d1fa9a7ac7fe5212c41be161c161c0ccbee53df8b9653da6b96108cfb424e1eeb40999b9aecd38b3a96ec9c59faf9add96be5bd8965bd35191c534ff8e11b4398d2aeb258cdb9e198861d728805dd33c79670ed577a2824870d8afef7009635a6bec2911662ee1fc64bf6b2e5b6d7d37594311d4593531405930edb754b5594551ed85954d22e97248599ce03701c371357b273a35175eab2f5c40562796f7b62312cafb1e67fbb01d91556117f6bf5a12799d0e10f35785068b6eee04741fbf03376a10020a7749
  | 7, 0 => 0x1c1b4f211ad3174419011df918f07d3e188ddd57185335d217f82e6017c28e8f175f864b1749637516f4d725166030cc160fd86c15e1007b1513d52b13b0aa69137d159a13502338113ef71310d0e74110d0068c10c2f5050f4dab8f0f4c529b0e9ae28d0e3a65150e150fb00d1c85c60cd582ae0b8b2b4e0b37ca880a91bd830a5779500a16031a0a15f3e70a106d0709e8b8d709928d3a0929abb70891d3ec0822785407f0224907b3f6a507a8ba9d076cf04a076ca8b507392e7e06eb86ba06d3820c06a58873065ea586045ad59203d63cb3036ac1880350ee2d032ae22402d6b59702bd11b1029be8b602721734026759ff01701e9d00b2724200a61875
  | 7, 1 => 0x3ac20c3b399419c3395d73d23927368d390150a338d819b03752719f371bbcba36ae23583674f554365c1b033652973f34f5a8ff34ceb49e33d4889233a2557d33754981332fb37b33153461328181fc323d5847318250eb31081e6730d43d8030c187482f6a5a242f54374e2f1cdf502e2d98992dfeff862cc663a72cb0f75e2c46766c2b87e9732b57f9062ae907422a79db8b2a5c92ff29e3487529018c1128c747de28799b5228727a4428453d97279c0d67274327e327085b02268b58172525f79c23daaaca233bb589214d3cad209172371ffdbfd21f83d1e61f72cf5a1e78be8a1e6a217b1e107f421e0eed781d73a4101caf01861c71e4881c2440a0
  | 7, 2 => 0x54adaf95541c01f053ab03fa536a91e2530a146a52c314aa528bda6c5229e09251faa84251bd31125172d670510e3f3a4f902fbe4ee0a3f94ebf7f264e13becf4daf738d4d974eeb4d9065bf4d6c88044cdeec904c83a5fa4c1f5fb94b5bdbda4b4d97c54afb74aa4af7ca6349f24be449ddea4d49dd75b7498de1cf494aa0a148fb6fdc48471d16483633aa4819dac648171bd14800f8fb46cafe8146457efc459860934575c7ca45553f884434ab2043fcd507434e2aa4428bfec14283469f426d23c94234e402420c42fc41ee1c4e40a8b003407d2a903f70eb983f66c3a93f61959f3ea0d5ee3dbcd7213d9c9b3a3d6d90453cf239d73cc63f523af7f12a
  | 7, 3 => 0x7372886072e9199272dac8d272cd55e772562a0c721be5d9720bcf6a71bb686171a4de58713c407e706079156fc74e8e6f0d31046e3170506e295eb96dd475796cf2899a6c996e436c8c0e6f6c1996f76c11d7556b7f01cc6b7d67fa6b47c2456b34f9f16b12ba756acca3e36a5d6d8d694baf0068f20d4768d7f7bc68c8a28a68a99dbe6834ef7c6747949565ef7d296546d6d4653b971b6526cf0a64271bc16403b65763f6989a63e896a26275014361e7721760f3eff560c2b5c85f2e7e875e7a70745e0501665dc02c935bce6d9b5abb34795a9addfb5a5319465a0cd13059a76ea1593190ac57b3b768577b60b0566e4b1d55ca1a565596417f54ff3522
  | 7, 4 => 0x9191ea2f917a4b4e912a35408f6c11a78ef38f198d44168d8cea8bc68be6761c8a55d22689f3052f892ffc6e88dc4f828876fd14880948ff87ef607b875bae1686eb2a1086c23900867e3c678676cf71861c2e0f85c8c2718597b3f0852758b684f4cfc88491ce27848f9194847892e482eb2aae82d337da82649a208259ad8b823e0c458218446382156b2880d961577fa543ec7f570ff07f0fd0997ebd748f7e44617c7dd0fff87d0d2faf7d0061bb7cf068a87c71808a7bf4613e7b3c52347b2246947b0c71ee7a9af9cf79bc33b4796f777579166a9a78dd57c778c5b32378a437e778804a337708dc6a7567283f74ffc07c7487145073ec8ea573dba243
  | 7, 5 => 0xac65e7a8ac5bd2c7ab53a18eab192b4baa0b4670a9e134e3a93de178a92d2baba8069e47a6f92080a6d67604a6b7216ca6b712faa69833a6a5f12649a586cc79a544fc09a53e5d47a51d4be4a4dddfcfa4d55030a49337c9a450281ba407827ea2d4b0bba2836283a2349ef6a21406eba1e98882a08d7b9ca03607f49fb7ebb69f8d98769e69d8349e522e459e2701e89d1992669cfce74e9cc20a7c9cbdc6f39cbc98229c8253ef9bb68a249bab27c59b78c7539b7673659b3dfa729b096bbb9a552cae99d39a8b98d5b2ae975b89c197558bde97332a1496c8486895ec23b4953adc2e94d56bb3948e1dc3946084ed93ce17f7929de29c9248a43491a06b6c
  | 7, 6 => 0xc77a0287c71ad989c6d5c3b3c6380503c5a4f629c5687563c55a2346c5464492c537b917c53154c8c4c30ea2c4a27a40c47e3942c47709d4c43be9b6c3eaac78c38757b6c37688c2c352c8ffc21f11bec1dcdf04c18604b2c0c41093bfdc2143bf9f4a40bf6b2baebf57f4fcbea16afebe8be309bdfe8e3fbdcc3961bc7cbc86bc21c0afbbd88bbfbb34bab4bb08f23ebace1b3bba98be81ba2102eeb9ef4e69b8d0c4b4b8adcae5b8a17599b89a4bd5b6d3c395b6a0808bb60cddb8b530286ab50cda0bb4b86120b465892bb2df2d80b25f9167b2115aa0b1a32fb5b13fee63afa7a811af9c5338af750a15adc1bc9cadac9645ad49e388ad3ce00bac9d4b7e
  | 7, 7 => 0xe776c717e702f557e6753491e668c321e618b202e5f107d1e5eb0704e5d3c32de5b6ddc2e485ba91e33c7419e2a5312be238abade20e9720e08e32fbdf75648adf675661de50faa1dd777b33dd3d3700dc08d4c8dba22632db8828b0db2e107ddb18d9e7daa84752da89dfb6da6eb927da6769d9da010b13d9ec8cf9d9bfef42d9a51b08d969bdaed9653f2fd8465216d82d9777d74b9fccd70669b1d3e9fcb3d3e17c61d39f0defd39c51fed3641df7d34f0269d07f39a9cf311314cf007eb0ce4da72fcd2dcdf1cc88d239cc731093cc5c9d4fcc446739caf61bb6ca3cff01c9f7080bc945605bc8d006c4c8bc9a67c825cba5c81f2730c7d6f5bac7adb006
  | 7, 8 => 0xffdea565ff3a73d5fedb5971fe5dc396fe39f8d2fd9c6aa0fc792c06fc5978d2fb0291e7fae57e8cfaa106b5f9f3480af9dc8960f9665743f94e73fef93ef24ef8d54773f874c9fbf85763bff84907b6f7b1bb2af7aedcd5f79672f5f78595cbf5e99d22f48dc47df4216b0bf2aeff2cf2536c16f2366f09f1ee5b8bf1d8c3c8f10f8f43f0f07649f0bad013f0934123efd50b66efc1157eeed4678eeeceda20ee573222ee0d9087edb1d2a7ed5c2079ed4a3ecaed0991efecfba301eba62559eae07d5be95de944e8a85c02e87e4c4ee878d51fe7d97a98
  | 8, 0 => 0x2603f20d24582c84242898c822643afd21fceae3211ed87820d53b2f20d44a151fdcceb81f6c42e51f62a8161f598dcd1d6cc1251d6b14241d29cf891c92f1f71bfa5e071bcad3701b2c93f61ab0bdc01a69146e19cec22119adf713191da05118d249fc179e9253168f19c1166078f4155b231b14e4c63813e066d313e03d4013d5d67113b9b29913b0aa6913a622901398ef5013172ba71297dbf8127e084311afeca810cf47f7105fae6e0e5087eb0dac57240cd5cba30b15f2c70b0609310ab35a530a7b81a90a6e173a0a1fa6d609362f25090539cd0703f3cf0455b239040b5797039fa6b50335e21d01dbcf0801701e9d01203cb500ebb0330028e6e6
  | 8, 1 => 0x4b7de2204982a83a48c49ed048812873485d335648262bfc47aeab8247aa86504747e7a8465611ed462e36a1460f7327454ab35b451c491b451b37f944cc33124464ac9d431145a441bedf3841579f7d4129e34b40bb73744004bb263fa2db913f3c68383ea9d6383e8e344a3e70b6583d0801793bef7fd43b6409d33acd677c39d18c61394fb8b4392c4c5d38fa1ff638b59803379bce5137839df33758d8c135fd6649351f28e73517af45340a2dc33380ffa7326090e2321af59830f8a7682ee480802de250752c54b4db2c05ae5b2b78e66d2b7606152b61d0852adb030f2a68cb132a23fcd82a134ad9299e18fb292cd5a028e43b1e26e769e82629e4ba
  | 8, 2 => 0x6a2305c369a020e96905f1de68cac95767c3833566ef426166a00faf6633c4bb65a3f96a6589e6d063c0dad36256236e61f6fab7619d587e61437d3a612176f45ffebdc45fe8db155f09e6af5ed814615ec4e5225e7a70745e46c38d5e10b92b5d220a4f5cd9d4965ccd19515c99a7b05be9bf4c5b5f44915b104e755aec5f875ad63cb15aa362225a659f515a2ad2705a10bfd659f643b958afec9557f54dac5709eed656dcfc7456bc14ea5648323b55802c59555817c9546fb41b53af9a6d5398c6f2536d36bc5320374052f4ce40529792315259d3f651b693ab4fd860234f3dc68f4f23b3f54ef8d9b44ea4dd984d60ad1d4beff0934bb054c54b8cf701
  | 8, 3 => 0x8a80765f8a59084f8a31c0758a2e6d01891d8b73887fc317879fc4ff878f7c00873abcfc873a781287229b2985f394f3855fe17684554d618379858d8335bccb82b4986e80bf2f297f4e6f717ee8f9c37edfe1557e5546467e29b6107dbe67387be224367ba151157b71e4607b6994847b4f81ea7b0410d479eed83c79eac4a479e8677d78dc266778684b4e781bbe8877d546257761408c770394487656ba3b75ae762f75a338447433b9e773f2d57473effae773d65445733d97b772ddcc4d72b08f1671d18b37712eded371246430709007b36ffb47d66f7703606ecbe70b6e9f6f316def1a866ddf391b6d7021b16c7230226ba5f3e66ba28d866b6945db
  | 8, 4 => 0xb2c7bb5ab2c3d893b270e6dfb1b9b89cb1835a13afe6373aafdf0f0daf93f7f8adeac070adb40031abb93d63aba938e9aba72f48aa913bfaaa8f5ebaa9167427a8fc6209a7451c10a7325707a69ea38aa6132c8fa5efcd55a53e5d47a4dddfcfa46d1040a44f8f04a2dc573ea2856c09a22ad984a1227608a0580e3aa01ea3699fdffdca9f7083209ee876949e7fde839d74f3089d5b548d9c702a6a9b2729919a1ae87b99563c299953801d98a02c339749932f973ed5bb971b78fa95a94f0e93ef512a925af4c59250f5f592271bc392251e76916cbbed913ca0a89016997d8fd5b8278fb8059a8f7e85b78cf5db518ca08ee28bfe1f158b313f378abc432d
  | 8, 5 => 0xde2301cddb9cc1d4da67937eda3bba91d92f797bd8bf007fd86244efd7575791d64c5e49d4029aa7d33a43c5d303e22ad2e7ae7fd220727dd170931fd157a9bfd134612bcfe6e6c3cf7e006acdfdc547cd75390ecb0bf4d2caada87dcaa8a944ca78034cca30b375ca247a61c9a9074bc93813c2c8056c20c74fc98cc749d4ecc5c05a0ac5abd254c4c3a943c404d970c397ce49c25b793ec24a4dcbc2054b3fc1c7c6d9c0b1d38bc01f313fbe9151c1bcfc50b1bcfa3e40bceb6dddbcb47917bca76cc7bc61b383baf6b536ba7e2584b917cd8fb8df237ab8a6039ab816bc4ab7f3667ab7687b7fb6e81122b54ee1f2b3a73663b36f1e86b3294770b2eae545
  | 8, 6 => 0xff958801fea82cddfe27bbcafe1aa226fe02d276fd95197efc53be82fbdf11d5fbb7c077faea3f8cf88aecd1f8213c27f7c4f1aef7705476f5d284e5f52ca743f4a87c20f2d80fa1f2a17b2cf16dda4dee5c5056ee573222ee43f5cfed11c5d7ec49cb77ec02065ceb96dffceb6e52dfe955a311e92f5526e7b46f4be7ab06f8e7a23e5ee6c9add1e6b6c017e646e807e60659a2e5b3348ae548998ee5439b84e4fa4eb6e4ee52bee3db6be9e28d7487e1424fc0dff6d8e6df7e4a35df632782df333469deea97d0ded08536
  | 9, 0 => 0xf7e6f7f4f4ea3e47f1b3c92fdec9a6b6d54d50f2d292fa8ecd3d5fe9cbc2a3a1c2f82f95b777c4cfabfe9dd5aa83b7faa4f402a5a11191f4904481bd7be7163e6aa615615c4f4d0e4d8b8bdc3dd5d1c13d421e4436c21e2331caa44b30be63352a92cbe419d9378512859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffffffffccccffff0000ffff0000ffffffffffccffccff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffff0000ffff0000ffff0000ffff0000ff00ff00ff00ff00ff00ff00ff00ff00fafafafafafafafafafafafa00000000ffffffffccccccccf0f0f0f0c0c0c0c0
  | 0, 1 => 0xf0f0f0f0f0f0f0f0f0f0f0f000000000aaaaaaaaaaaaaaaaaaaaaaaa00000000ffffffffcccccccc0000000000000000ffffffffccccccccffffffffccccccccfffffffffffffffff0f0f0f0f0f0f0f0fffffffffcfcfcfcf0f0f0f0f0f0f0f0fafafafafafafafafafafafafafafafaffffffffffffffffffffffff00000000
  | 0, 2 => 0xffffffffffff0000ffffffff00000000fffffffff0f0f0f0f0f0f0f0f0f0f0f0ffffffffccccccccccccccccccccccccfefeccccfefeccccfefeccccfefeccccfafafafa00000000fafafafa00000000ffffffffffffffff0000000000000000ffffffff00000000ffffffff00000000ffff0000ffff0000ff000000ff000000
  | 0, 3 => 0xfff0fff0fff0fff0fff0fff0fff0fff0fafafafafafafafafaf0faf0faf0faf0000000000000000000000000ffffffffff00ff0000ff00ffff00ff0000ff00ffffffffffff00ff00fff0fff0ff00ff00ff000000ff000000ff000000ff000000fafafa00fafafa00fafafa00fafafa00cccccccccccccccccccccccccccccccc
  | 0, 4 => 0xfffafffafffafffaff00ff00ff00ff00ffffffffffff0000ffff0000ffff0000ffffffffff00ff00ff00ff00ff00ff00ffff0000ffff00000000ffff0000ffffffffffffeeeeeeeeaaaaaaaaaaaaaaaa0000ffff0000ffff0000ffff0000ffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffffffff000000ffffffffff000000
  | 0, 5 => 0xfafa0000fafa0000fafa0000fafa0000faf0faf0fafafafafaf0faf0fafafafa00000000ffffffff00000000ffffffff0000ffffffff00000000ffffffff0000ffffffff00000000fff0fff000000000ffffffffffffffffff000000ff00000000000000ffffffffffffffff000000000000000033333333ffffffffffffffff
  | 0, 6 => 0xff00ff00ff00ff0000ff00ff00ff00ffffffffffff00ff00ffffffffff00ff00fffa0000fffa0000fffa0000fffa0000fa00fa00fa00fa00fa00fa00fa00fa00fff0fff000000000fff0fff0000000000000000000000000ffffffffffffffffffff00000000ffffffff00000000ffffff00aa00ff00aa00ff00aa00ff00aa00
  | 0, 7 => 0xffff0000ffffffff0000ffff0000ff0000ffff0000ffff0000ffff0000fffafafafafafafafafa00fa00fa00fa00ffffffff0000000000000000ffffffff00ff00ff00ff00ff00ff00ff00ff00ff55555555555555555555555555555555ffffffff00000000f0f0f0f000000000ff00fa00ff00fa00ff00fa00ff00fa00
  | 0, 8 => 0xf0f0f000f0f0f000f0f0f000f0f0ffffffffffafafafafffffffffafafafaffffffffffccccccffffffffffccccccffffffffffffffffff00ff00ff00ff00ff00ff00ff00ff000000000000000000ffffffffccccccccffffffffffffffffffffffff00000000fafafafa0000000005050505050505050505050505050505
  | 0, 9 => 0xccccccccccccccccfffffffffffffffffffafffafffafffaaaaaaaaaaaaaaaaafffffafaaaaaaaaafffffafaaaaaaaaaffaaffaaffaaffaaaaaaaaaaaaaaaaaafffffffffafafafafafafafafafafafaffccffccccccccccffccffccccccccccfffffafafffffafafffffafafffffafaff00ff00ff000000ff00ff00ff000000
  | 0, 10 => 0xf0f0f0f0f0f00000f0f0f0f0f0f00000ccccccccccccccccccccccccffffffffffffffffffff0000ffffffffffff0000ffff000000000000ffff000000000000aaaaaaaaaaaa0000aaaaaaaaaaaa0000ccccccccccccccccffffffffccccccccfffafafafffafafafffafafafffafafaaaaaaaaaffaaffaaaaaaaaaaffaaffaa
  | 0, 11 => 0xff00ffffff00ffffff00ff00ff00ff000f0f0f0f0f0f0f0f0f0f0f0f00000000ffffffffaaaaaaaaaaaaaaaaaaaaaaaaf0f0fffff0f0fffff0f0f0f0f0f0f0f0fffffffff0f0f0f00000000000000000ffffffff000000000000000000000000fff0f0f0fff0f0f0fff0f0f0fff0f0f0ffffaaaaaaaaaaaaffffaaaaaaaaaaaa
  | 0, 12 => 0xffff0000ffff0000000000000000000000000000fffffffffffffffffffffffffafafafafafafafa0000000000000000ffffff00ffffff00ffffff00ffffff00ffaaaaaaffaaaaaaffaaaaaaffaaaaaaffffffffffffffffffff0000ffff0000ffffffffffff00000000000000000000fafafafafafa0000fafafafafafa0000
  | 0, 13 => 0xaaaaaaaaaaaaaaaaaa00aa00aa00aa00ff00ff00ff00cc00ff00ff00ff00cc00aaaaaa00aaaaaa00aaaaaa00aaaaaa00fffffffffff0fff0f0f0f0f0f0f0f0f0ffffffff00000000ffff000000000000ffffccccfcfcccccffffccccfcfcccccffffffffaaaaaaaaffffffffaaaaaaaaffffccccffccccccffffccccffcccccc
  | 0, 14 => 0xff00ff0000000000ff00ff0000000000fffffffffafafafaaaaaaaaaaaaaaaaafffafffafffafffafafafafafafafafaccccccccccccccccffffccccffffcccc000000000000000000ff00ff00ff00ffffffffffccccccccaaaaaaaa88888888ffff0000ffff0000fff00000fff0000000000000333333330000000000000000
  | 0, 15 => 0xffffffff00000000ccccccccccccccccccccffffccccffffffffffff00000000aaaaaaaa00000000aaaaaaaaaaaaaaaa0000aaaa0000aaaaf0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c055555555555555555500550055005500aaffaaffaaaaaaaaaaffaaffaaaaaaaaffffffffffffcccc0000000000000000
  | 1, 0 => 0xf0f0f0f0fffffffff0f0f0f0fffffffffffffcfcccccccccfffffcfcccccccccffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000aaaaaaaaaaaaaaaaaaffaaffaaffaaff000000000f0f0f0f0f0f0f0f0f0f0f0fff00ff00ff00ffffff00ff00ff00ffff0f0f0f0f0f0f00000f0f0f0f0f0f0000
  | 1, 1 => 0xffffffffaaaaaaaafafafafaaaaaaaaa00000000555555555555555555555555000000000000ffff0000ffff0000ffffff000000ffff0000ff000000ffff0000ffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000ffffaaaaffffaaaaffffaaaaffffaaaaaaaaaaaaaaaa8888aaaaaaaaaaaa8888
  | 1, 2 => 0xfffcccccfffcccccfffcccccfffccccc00000000ffff0000ffff0000ffff0000ccccffffccccccccccccffffccccccccffffeeeeccccccccffffeeeecccccccc00000000333333330000000033333333fff0fff0fff0fff0f0f0f0f0f0f0f0f00000000000ff00ff00ff00ff00ff00ffffffccccccccccccffffcccccccccccc
  | 1, 3 => 0xffffff0000000000ffffff000f000f000f000f0f0f0f0f0f0f0f0fffff0000aaaa0000ffff0000aaaa0000aaaaaaaaaaaaaaaaffffaaaaffffaaaaffffffffffffccccffffffffffffccccffff0000cccc0000ffff0000cccc0000ccffccffccccccccccffccffccccccccffccccccffccccccffccccccffcccccc
  | 1, 4 => 0xccccccccccccccccccffccffccffccffff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00fffffffffafafafaf0f0f0f0f0f0f0f0ff000000ff000000ffffffffffffffffffffcccccccccccc0000000000000000ffffffffffaaffaaaaaaaaaaaaaaaaaaffffffff0000ffff0000ffff0000ffff
  | 1, 5 => 0xff00aa00ff00aa00ff00aa00ff00aa0000ffff0000ffff0000ff000000ff00fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffffffafa0000fffffffffafa0000f0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0ffff0000ffff0000ffff0000ff000000fffffffffffffffffff0fff0fff0fff0ff00ff55ff00ff55ff00ff55ff00ff55
  | 1, 6 => 0xffffffffffffffff00000000ffffffffffffffffff00ff000000000000000000ffff00ffffff0000ffff00ffffff00000000333333333333000033333333333355555555555500005555555555550000ffffffffccccccccffccffccccccccccfffffffffff0fff0ff00ff00ff00ff00aaaaaaffaaaaaaffaaaaaaffaaaaaaff
  | 1, 7 => 0xffffffffffffffffaaaaaaaaaaaaaaaaffffffccccccccccffffffccccccccccffffaaaaeeeeaaaaffffaaaaeeeeaaaafffffafaffff0000fffffafaffff0000ffffffffffff0000fffff0f0ffff0000ffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000ffffaaaafafaaaaaffffaaaafafaaaaa
  | 1, 8 => 0xfefefefeccccccccfefefefeccccccccffffffff00000000ff00ff0000000000ffff0000ffff0000ffaa0000ffaa0000fffaaaaafffaaaaafffaaaaafffaaaaaffffffffccccccccfcfcfcfcccccccccffff0000ffff0000ffff00ffffff00fffffff0f0fffff0f0f0f0f0f0f0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0
  | 1, 9 => 0xf0f0f0f0fff0fff0f0f0f0f0fff0fff0aaaaaaaaaaaaaaaaaaaaaaaa88888888ffffff00ffffff00ff00ff00ff00ff00ffffffffffffffffffffffffccccccccffffffffcccccccceeeeeeeeccccccccaaaaffffaaaaffffaaaaaaaaaaaaaaaaf0f00000f0f00000f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffff0f0f0f0f0f0ffff
  | 1, 10 => 0xcccccccccccccccccfcfcfcfcfcfcfcfccccccccccccccccddddddddddddddddccccccccccccccccffccffccffccffccffff0000ff000000ffff0000ff000000000000ff000000ff000000ff000000ff00000000ffffffff0000000000000000ffffcccceeeeccccffffcccceeeeccccffffaaaaffaaaaaaffffaaaaffaaaaaa
  | 1, 11 => 0xffffaaaa00000000ffffaaaa00000000ff000000ffffffffff000000ffffffffffffffffccccccccffffccccccccccccffffffffccccccccffff0000cccc0000000f000f000f000f000f000f000f000fff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00fffcfffcccccccccfffcfffccccccccc
  | 1, 12 => 0xf0f0f0f0f0f0f0f0f0f0f0f0ffffffff55555555555555555555555500000000000000000000000000ffffff00fffffffff0fff0fff0fff00000000000000000fffffffffffffffffa00fa00fa00fa00aaaaaaaaaaaaffffaaaaaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaa00005555555555550000555555555555
  | 1, 13 => 0xaaaaaaaaaaaaaaaaaaaaaaaaffffffff00ff00ff00ff000000ff00ff00ff0000fff0fff0f0f0f0f0fff0fff0f0f0f0f0ffffffffffccffccffffffffffccffccff00ff00cc00cc00ff00ff00cc00cc0000000000000000000f0f0f0f0f0f0f0fffffffffaaaaaaaaffffaaaaaaaaaaaa0000ffff0000ffffffffffffffffffff
  | 1, 14 => 0xffffffffffaaffaaff00ff00ff00ff00aa00aa00aaaaaaaaaa00aa00aaaaaaaafffafffafffafffafffafffafffafffa000000003333333333333333333333330000ffffffffffff0000ffffffffffff00000000000000000000ffff0000ffff0000000000ff00ff0000000000ff00ff0000ffff0000ffff00ffffff00ffffff
  | 1, 15 => 0xffffffffaaaaaaaa0000000000000000ffffccccccccccccccccccccccccccccffffff00ff00ff00ff00ff00ff00ff00ffffffffffff0000ffffaaaaffff0000fffff0f0fffff0f0fffff0f0fffff0f0fff00000fff00000fff00000fff00000fffffafafafafafafffffafafafafafaffffffffff00ff00ffffffff00000000
  | 2, 0 => 0xffff000000000000ffff55555500555555005555550055555500fffff0f000000000fffff0f000000000fffffffffffffffffafafafafafafafaffffffffccccccccff00ff00cc00cc00ff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000ff00ff00aaaa0000aaaa0000aaaaaaaaaaaaaaaa
  | 2, 1 => 0x5555555555555555ffaaffaaffaaffaaffaaffaaffaaffaa00ff00ff0000000000ff00ff00000000aaaaffffaaaaffffaaaaffffaaaaffffff000000ff000000ff00ff00ff00ff00ffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000000000000000ffffffff00000000ffffffffffffffff
  | 2, 2 => 0xffffffaaffffffaaffffffaaffffffaaffffffffffffffffffffaaaaffffaaaaf0f0f0f0f0f0f0f0ffffffffffffffffaaaaaaaaffffffffaaaaaaaafffffffffffffffffcfcfcfcfffffffffcfcfcfcf0f0fffff0f0fffff0f0fffff0f0ffff00000000555555550000000055555555000000000f0f0f0f000000000f0f0f0f
  | 2, 3 => 0xffffaaaaffffaaaa0000000000000000ffffffffffffffffffff000000000000ffff0000ffff0000f0f00000f0f00000fffffffffff0fff0fffffffffff0fff000ff00ff00ff00ff0000000000000000ffffff00ffff0000ffffff00ffff000000000f0f00000f0f00000f0f00000f0faaaaaaaaaaaaaaaaffffffffffffffff
  | 2, 4 => 0xffffffffffffffffffaaffaaffaaffaaffff0000ffff0000ffff00000000000000ff000000ff000000ff000000ff0000ffffffffffffaaaaffffffffffffaaaaffffffffeeeeeeeeffffffffeeeeeeeeffffffffffffffffff00ff0000000000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00
  | 2, 5 => 0xffff0000000000000000000000000000fffffff0fffffff0fffffff0fffffff0ffffffffffffff00ffffffffffffff00ffffff00ffffff00ffff0000ffff000000005555000055550000555500005555ffffffffffffffffffffffffaaaaaaaaffffffffffaaffaaffffffffffaaffaaffffff00ffffff000000000000000000
  | 2, 6 => 0xfffff0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0fffff0f00000000000000000ffff0000f0f00000ffff0000f0f00000ffffff0000000000ffffff0000000000ffffffffffffffffffffffffffff0000fffffffffffffffffffff0f0fffff0f0ffff0000ffff0000aaaa0000aaaa0000ffffff00ff00ff00ffffff00ff00ff00
  | 2, 7 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x180802004
  | 5, 0, 0 => 0x602008141aa030103c1c0d50600c040105a8200e0205011410030102400a08038180a045
  | 6, 0, 0 => 0x204c250286008c00088080a180209180011038080a23093000100202810440d6000200602020841ac000887c20090c049800200187c1218093000220208078301260000c0405020741ac00018700a1802049800110186c1218093000221a0c814301260005c0602028101ac000400c04160a81182203010502605093800220208014080d6
  | 6, 0, 1 => 0x3006020783824c000400c04050001180011180bc0a180930000602170605a126000200606028101ac00010143004160498000c0880c041e093000062b01024301260004406020480024c000880c3e2a0486180029018080a180230005008018080a0460002006020288c1ac000880c040105861822031384c0a1809380022070301408126
  | 6, 0, 2 => 0x200602028e81ac000400c040f02035800080180812390c3000223817814301260004406050c0106ec000602006020482d8000c0400c040a023000220701028081260003010030105808c000401c04050203580036018cc121809300022351a014301260003006330102424c000600c040102849800320880c041e0c300062020286008126
  | 6, 0, 3 => 0x88fc04050c0118000301078302d0930001003010141c0d6000204c020b06008c00088f80a1802049800110187c7a18093000060202860083c6000200605020ec1ac000400c040a02035800110107830220930001003010240a0d6
  | 7, 0, 0 => 0x44064a010240a127000449202178143012700044061f04860761270004406480c010421270004406020c0108e1270011806020981430127001142203010140812700044060905860761270004406440c0104243700108220301014081270003022020208444127000440602048e4301270008006020c0104212700044062502860081270000c04092081430127000c822030101430407
  | 7, 0, 1 => 0xc04050c14c5a12700148220301014081270004490050c0104412700044065101014301270000c04050c1405a1270013c64110180808217000440602028609c1270004488050c010444370008004050c01044127000449a030101430127000c822030103c30047000440602028e8240d70004406440286098127000440602078601c12700044060225814301270004404100c01042127
  | 7, 0, 2 => 0x20060202860745a70003010030102c0a0470004406022e0600812700044060205860085b7000440633010243012700020060207860085a70013c64110101408227000c822032c80830047000c82258018080a187000c822030105830047000443004108ec4412700044060200814301270004406022b8607412700044060204814240d7000440602029580812700154a80202860a6127
  | 7, 0, 3 => 0x80a181d0885a1270004406020482c3065700044c81a0c01042127000c8220301024161870000cc602028605a12700044c402028600861700044060230014301270003022030115c0812700020060204814305a70002006020b060085a700044be050c010441270000c04181d0845a12700044060205010240d70004406020c010bc127000302203010141c12700044060202860ba127
  | 7, 0, 4 => 0x4406023606008127000c822020c010422270004406570c01076127000300602020845a12700044c40204814306770000812050c0885a12700154d602028600812700044d4030101408127001a42203180143012700030100301014085a7000200602028e430047000440605020ec240d700044d003010140812700044c40202860746770019810030101430047000c822030f80812187
  | 7, 0, 5 => 0x4404050c1b444127000444c0202860741270000820050c0105a12700044e2020286008127000440602028102470700044042a02860086770002006050c010765a700154a84802860081270000c90050c0105a12700020220301058300470004406020c1bc42127000302203370140812700030226201014086770000c88050c0105a437000300405020885a1270004406020c1b442127
  | 7, 0, 6 => 0x44060202860ec127000202203010241618700044c4050c010766770001430041d8885a1270004406023a81430127000c82274018080a04700154223002860081270003006020484c0a1270004406050c010e6437000444c020481430127000444c020b06008127000c82203250080a0470004404050c1bc441270013c640301014082d70000c3004108ec5a12700044060202810e4127
  | 7, 0, 7 => 0x4406021506008217001a4060202860fa127000d8ee050c010441270004404050c088f8127000c822030115c300470013c2203010240a1270004406632201430127000302203011ec0812700044060202860f4127000302226010140812700044060202860f2127000c8220301014300e70013c220301014741270003022030101408787000c8220301014080d7000d806770c01042127
  | 7, 0, 8 => 0x4406250b060081270004406020c0110412700044c4020801430047000444c050c01076127000302203048147612700044042a028600822700044062704814301270004406810286008127000200602028601c5a700044062502860741270004406020c0110012700030fe0301014081270019034050c0105a1270004406300481430127000302203028e876127000440602029f808127
  | 7, 0, 9 => 0x3022030101510127000c804050c010442d700044060225858301270000c0409438605a127000440602048142a1270004406020b05408127000450c0301014081270604406440d0140812800080064402860081270004404050c100441270021404050c01108127000440602028547412700030220318014081270004406020286106127000c806020c010422d70004406250481430127
  | 7, 0, 10 => 0x44b00301060421270004406050c01122127000452003010147412700044060247814301270000c04050c1bc5a12700044040f0c010441270004406512c808301270013c22030281076127000440602028611c1270004404050c0111a1270000c04050c1b45a12700020060202810240d70000918050c0105a1270022c04050c0111412700030220312814081270004512021781430127
  | 7, 0, 11 => 0x4406020b060ba12700044b2020c01044127000440698010240a12700044b00202860441270004404160c010441270004406020481526127000c81811018080a3a70004406970101408127000452c020286008127000452058018080a127000452003010240a12700044060202a54081270004528030101408127000440602028e92612700044060204a483012700020220301014080d7
  | 7, 0, 12 => 0x4404100286008127000c8220302860743b7000440409058604412700030220301014ba1270000c04050c0113e1270004406050a810761270004406020c0113c1270004406021e8143012700045129d0101430127000c8229c018080a187000c8222601014300470026c229a0101408127000c818110180812057000302203012480812700044060202a64081270004488100286008437
  | 7, 0, 13 => 0x30100301014741270028c220301014300470004406050c174761270003010030103c08127000440605020ed26127000c8220318014300470004406020281024a270000c04050c1005a1270004406020286142127000452003028107612700030220301014981270004404050c01140127000c8220304814303b7000443e020486044127000204c0202860085a70000c042a02860082d7
  | 7, 0, 14 => 0xc04050c0103a5a75604406020286008128000301003010240a127001086411018080a047000302203012ac0812700045540202860081270004406a901024301270004406a802860081270000c040f0c0105a12700044060202a9c08127000c822031281430047000454c050c0114a12700044061f048d030127000c8181101814083b7000440602520600812700044065f0286008127
  | 7, 0, 15 => 0xc8a411018080a04700044060202084240d70004406b102860081270000cb2020c0105a12700154b0540101430127001600602028605a12700154a80204814301270000c04160c0105a12700044061b02860081270004406020286160127000c82203010142a0470004406050c0115e1270004404050c0115c12700044064a010104212700154a80202860741270004406025686008127
  | 7, 1, 0 => 0x4404050c03844127000c82203010140893700044041002860de127000c82290018080a04700020060202854085a7001541854010140812700044064401014080d7000456a02028600812700044040502088240d70004406020281168127000c8220301248300470004406020c0384212700044060202861661270004406b20101408127000449402028104412700020062502860085a7
  | 7, 1, 1 => 0x80061f02860081270004570030101430127000300602028116e12700154226301014301270000c3e02048605a1270004406440286008b6700030100302810761270002006020c010425a700030220301014461270004404570c01044127000c8220301014305d700044048c028600812700044063804814301270000c0409058605a127000c822034c0080a04700044060204a1c30127
  | 7, 1, 2 => 0x100301014080d6000443e1002860081270002006020285408127000440602028617e65700020060202860ba5a7000457c03010140812700030220301014a6127000c8220301014304c70003022bd018080a127000457802028600812700154a8050c010761270002004050c010445a706044061f0d014081280004576020286008127002e822b90101430047000440602028101a677
  | 7, 1, 3 => 0x4406592206008127000444c02028540812700020060202811261270004406026381408127000d806c60286008127000458a02028600812700044042a0801430047000444c2502860081270004406c401014301270004406050c1e4761270004406026181408127000458402028600812700044060204b04301270030006021c8600812700044c4020c01042677000083004108885a127
  | 7, 1, 4 => 0xc8aa5401014300470000c04050c0385a1270880c661a0286008128000302202028e8441270000c0405020b4240d7000446a020286008127000444c020c0104212700030220303014081270004406440107830127000c81808018080a047000301003010141c127000c822030132430047000302203318080a1270000c9402028105a1270004406026406008127000302203010e842127
  | 7, 1, 5 => 0x440410048143012700044061f22024301270013c6411018080a3a7000444c0202860ba1270004406181d084761270004406480481430127000a0220301014081270004406020288c240d700154a8022b860081270000c04570c0105a1270604406020d0240a128000440410028607412700044064404814304370004404050c3284412700030220204814441270008006020481430127
  | 7, 1, 6 => 0x302203010159c12700044b003010143012700044061f01060801270004406020b06008127000459a1a028600812700044062502854081270004406300c010421270003022032401408127000440a181d0ec4412700030220322014084370013c641101808120570008018030101408127000440602058608012700330220301014080d70013c2203010104212700044060202b2c08127
  | 7, 1, 7 => 0xc04050c0116ed270018804050c0105a67700045a2030101408127000302e0301014081270004460050c010441270004406250c010421270004406022b860a61270004406054c810761270003022030208476127000c8187f018080a047000c8220301014305370004412050c0ec4412700045a003010143012700030220208014081270013c220202810441270000c04cf0c0105a127
  | 7, 1, 8 => 0xc82203318080a1870013c641101814083b700044060602810240d7000c82203010607421700044060202b58081270004420050c0107612700044c81a048143012700044062502860ba1270004406020a01408127000444a050c010441270004406020a81042127000302205020ec441275604406020481430128000c822036a8080a04700155a80202860081270004434050c011a6127
  | 7, 1, 9 => 0x4406020c174421270004404920c010441270009804050c0105a12700044069801010421270036822036c8143004700044061f15014300470004406020208526127000300602048145a12700045200301010421270003022640d014081270004406d80101408127000c82202028607422700044060202854ba12700044060202b5c08127000300602028e85a1270004404050a81044127
  | 7, 1, 10 => 0xc8181101014082270000c04de0286008127000c840030101430047000300602028103a1270004404050c174441270000c0a181d0ec5a127000453002028104412700044040502089261270000c0441028600812700044045c0c0104412700045ba0301014081270004406dc0101408127000452002028104412700044060204861b6127000c818110180808217000c822020481430227
  | 7, 1, 11 => 0x154220215014300470004406440286008e470880c0409718143012800030220301014da12700045780204814301270000c12050c0ec5a1270000c56020286008127000c82203240143004700044060202861c412700044060202861c212700030220701014081270013c0602028105a12700044060202861c0127001a5be0301014301270004406020c130421270004406020280008127
  | 7, 1, 12 => 0xc4a050c0105a127000440602738600812700044060202861cc127000300605020ec5a127000456a050c01076127000d8067704814301270004406020c81430127001a4060209814301270004404050c13044127000c822030c010423b70004406020286008e570000c60050c0105a12700044e803010140812700030220301014de127000c8220208014300470004406482b86008127
  | 7, 1, 13 => 0x301002028104412700154a8020c01042127003b022037581408127000446a02048143012700044060204861d4127000c8060202860742d700155be02028600812700030100301010421270000c04050a8105a12700045d2030101430127003a022620101430047000440602150240a187000d818033b81408127000440602638240a1270880c04131781430128000c822050c01076227
  | 7, 1, 14 => 0x302203010148012700044060202861de1270015520540101408127002400602028105a1270004406023aa483012700044061f0d024301270004406020786074127000c8060204814302d700154225901060081270004406050c011dc1270000c04920c0105a127000302203010a80a04700154225801014301270004406ed0102430127000c822640d014300470004406020586008657
  | 7, 1, 15 => 0xc8220301014306d700044065901024301270003022030103c081270015404050c011e61270004406020586008e4700044060204858301270004406020c14c421270004404050c011e46770880c041302860246580000cee050c011e2127000440e0202810240d70004404050c011e0127000c8180301014082d70004406020b060741270000c04050c1745a1270000d3002028105a127
  | 7, 2, 0 => 0x31f00301014081270004406f70286008127000444c0202860081270003022032c80808127000c806050c010762d7000302258018080a12700044060202861941270000c04050c3d85a12700030220301058081270004404050c14c441270004406050c10076127000c8220301014306f70000c04050c1305a1270004406f51a0143012700030100301014080d700044060202811e8127
  | 7, 2, 1 => 0x3022030102808127000440602028617eff7000d806330286008127000c86c033b81430047000440663010604212706044041a028102467800044060202bf8081270004406fd028600812700044060f0c0107612700045f802028600812700045f6fa010600812700030063301014081270004406020a0240a12700045f203010143012700045380301014301270003006020981408127
  | 7, 2, 2 => 0x420fe0301014300470015004050c0120e127000440602028620c1270003022030f80812127001560a020286008127000440602820143065700044c602028604412700114400301014081270004406444906008127000440602818140812700044b00302860761270004406160c010761270000e04050c01202127000c82203010143100700030220301024161270004404181d08444127
  | 7, 2, 3 => 0xd822030f824301270004404054a81044127000c822038581430047000440627028600812700044069822014081270004404050c01215097
  | 8, 0, 0 => 0x3480c04050c0105a1280880812050c01044128000c8220301014303a7018080a18020ec5a1280880c04050c0121a1280880c04c60286008128000440602028540812708960065401014301280880ca80204814301281b00c04050c0105a1280880c04050c01024ff8088080a18860104412800044062502860081270880c04050c0116e1282a845120202860081280880ca8020286074128
  | 8, 0, 1 => 0x2a80ca80202860081280880c04050c0121e12800044060202860ba1270880c0409028617e128040440602028601c1280880e1c020c0104212800044069801014081270880c8802028607412800044060202811261270880c04050c011e41280004520030101408127000c82203010240a187000440602490600812708a24060204814301280604406540101408128088080a180208914128
  | 8, 0, 2 => 0x880c04050c0e824678000440602028609812708a24070e010143012806044060202afc081287d80c04050c0105a1280880a24050c010441280880c04050c012221280880c04050c0121412808c3804050c010441280880c04050c010246180880ca8050c010761280880c88020481430128000c81811018080a0470880c04050c0122012806045120301014081281902022030101430048
  | 8, 0, 3 => 0x19044fe0301014300482a84406020c01042128278c8220301014081281b044064402860081280880e1c02028617e12810044060202860081288a84406020286008128000c8220302860083b70880c040902860246780880c04050c45008128898302203010140812808a2406050c010761280880c88050c0102443806044064401014081280880c04050c011b61280880c3e020586008128
  | 8, 0, 4 => 0x60044060202860741288404406020286008128190440654010143004806044060202810240d8000301003010140812708c5c060202860081285d0c82203010143004808c58060202860081280880dea0204814301280b844060202860081282a84404050c0104412808a9804050c010441280180812050c0105a1280880c88050c0107612806044060202810246780880c0a185f81076128
  | 8, 0, 5 => 0x6003022030101408128018080a18020b5081280880dda0202860081280880c0409028605a1281904406020c010421280880c04050c0123212801c3804050c0105a1280880c04050c011d41280880c0409028604412819045120301014300480880c04050c0e85a1288c0c8220301014300481904406b901014300480880c0a18020ec246780880c04050c0e84412800154a8020286008127
  | 8, 0, 6 => 0x880c04050c010251f80880e3c0202860081280880c04058e860081280880c041002860081280880c04050c0103a1288e04406020286008128060440602028105a1282a844c40202860081280880da802028600812819044064401014300480880c04050c010251b81904404050c010441280604406020281044128190440602028617e04808c68060202860081280880c3e1a0286008128
  | 8, 0, 7 => 0x880c0a18020ec5a1280004406020c0e8421272a80c04050c0105a1280880c0a18020ec441286d0440602028600812819044060202860086782a844041a028600812808988060202860741280880c04050c0120e1280880c047704814301280880cb20202860081280880c050402860081286004406050c010761280880c04160286008128660302203010140812808990060202860da128
  | 8, 0, 8 => 0x880c041a048143012808990061a028600812800044040902860441270404406020c0104212806044c40301014081281b044067702860081280880c0522028600812890844060202860081280004404050c0e8441270880c3e02028607412890044060202860081280880c04050c010801280604406023b814081280880c040b028607412800044066301014301270898806020481430128
  | 8, 0, 9 => 0x880c04160c010245a80604406020d014081280004406440286008437000302202028104412706044061f010140812800080060202860081270404404050c0104412891830220301014081280880c04050c0e8245a806044060205814081280880c04050c01024b680880e1c4402860081282a844060202860a61280880c042a028600812800030220301010421270880c04050c43008128
  | 8, 0, 10 => 0x330440602028600812800044061802084761271b044061f02860081280880d9a0202860081289204406020286008128000440410028600812719044060202860082280898806050c010761281900c04050c0105a1280880c04050c011141280880c0a18020ee1a1280896006020286008128000440648028600812708bec061f010600812819300220301014300480880c040902860245a8
  | 8, 0, 11 => 0x880c3e020486008128088080a18020894a12808b7c060202860081280880c04050c0124a12808990060202860741280880c040905860081280880c04050c011a6128018080a18020b424d28000440a18020ec441270880c3e050c0107612808a24063002860081280880c16050c0107612806044060202810245a80880c04051c8600812819044060202860082d80013c6411018080a047
  | 8, 0, 12 => 0x6044c80301014081280000c0409028605a1270880e4c0202860081280895004050c0104412800044c81a02860081270880c6602028600812808a40065401014081280880c041302860081281904406023b814300480000c04050c0e85a1277c044060202860081280880c0a18020ec245a80880c04050c0110812808990060204814301280880c051202860081280880ca8020c01042128
  | 8, 0, 13 => 0x604406020281024438000300602028105a1270880c04050c011e612819044060205814300481b044060204814301280400c04050c0105a12823044060202860081280880c04050c01025288000c8220301060082170880e4e02028600812808a2406020c010421281b044060202860741282a8440648028600812819044c403010143004806044060202811261280880c04090286024438
  | 8, 0, 14 => 0x2a845f6020286008128088080a185f8104412801c0804050c0105a12834844060204814301281b030220301014081280880c040902860761280899006050c010761280880c88020c010421281904406020d014300480880c042f02860081280880d4c020286008128000c82202028600822719044061f01014300480880c04185f8104212808a2404050c010441289484406020286008128
  | 8, 0, 15 => 0x880df40202860081281b04406050c010761288a8c822030101430048760302203010140812808924060202860081281904406026c814300482a8d80602028600812895044060202860081280880c041802084246780880c4a0202860081280880c05040481430128061a42203010140812806044060202810761280000c0a18020ec5a1270891004050c0104412819044060202860085a8
  | 8, 1, 0 => 0x19044c8030101430048040440602058143004800044060215014300470880c04050c010246580880c0a18020ec251b83484406050c0107612808cb0060202860081280880c04050c011e21280195004050c0105a1280880c040902860801280880c04050c01256128088080a18020882467808c14060202860081280880d3a020286008128000d80677028600812708bec06020286074128
  | 8, 1, 1 => 0x6004404050c01044128018080a185f8105a12806044069a01014081280880c04050c01024e4804044060202860085a80880c04180208444128088080a1802088250981904406020286008438000c8060202860082d70880c04050c01024d280400c04050c010245a84480c04050c0105a1280004406020286080127840c822030101430048968440602028600812806045f6030101408128
  | 8, 1, 2 => 0x4d83022030101408128018090e050c0105a128191a42203010143004819044060202860083b8088080a18020885a128000440659010600812700044b00301014301270004406020b0600812706044060204814081280889804050c010245a808cb8060202860081280898804050c010246780191004050c0105a12808bec06050c010761280880c0418020845a128190d822030101430048
  | 8, 1, 3 => 0x44061f010243012706044070e01014081280880e040202860081286d0c8220301014300480880cd60202860081280880c12050c010761280880c040909814301280004406020482c301270880c049202860081280880c04770c010421280880e1c0204814301280880c04050c010e6128018080a18020b4246780880834050c010246780880c04050c010252f84584404050c01044128
  | 8, 1, 4 => 0x89fc060202860081280880c0a18020ee4a1280880c041a0c0104212800044041802084441272a8440602028607412808988064401014300480898804050c01044128230440602048143012808cc8060202860081280880c4a050c010245a819045f60301014300480880c04050c012621284280c04050c0105a12808808ee050c0104412808cc0060202860081280898806020c01042128
  | 8, 1, 5 => 0x44064a0101408127190440602048143004899844060202860081282a83022030101408128018080a18020b60212808988060202860086780880c041802084245a85d04406020286008128018080a18020885a1280880834050c010441280887c04050c010441286000c04050c0105a1280880c04050a810245a82a844060204814301280880816050c010441280880c04091781430128
  | 8, 1, 6 => 0x88980602028600812808910041002860081282a84406050c01076128018080a18022dc5a12819044060202860741280880c04050c174081288c044060202860081280880d5202028600812800044060202810240d708924060204814301280880d720202860081280880c04050c174245a80880c04050c010245b8088080a1802088245a808cd006020286008128088080a180242844128
  | 8, 1, 7 => 0x880c04050c010fa1280180816050c0105a1280880c048702860081280880c041802084244380000c0418020845a1270899004050c0104412819030220301014081283100c04050c0105a12800020060202860085a719044070e01014300480880c040902860246580899006020c01042128740440602028600812801808ee050c0105a1280880e6a0202860081281904406020481430128
  | 8, 1, 8 => 0x3484406020c0104212808cdc060202860081280880c041802084761280880c04050c01025368191542203010143004804044060207860081281b04404050c010441281904406050c0107612806044060275814081280880c04091a01430128088080a18020882443800044c40202860086770180834050c0105a1281b04406020c01042128000080a18020885a1270187c04050c0105a128
  | 8, 1, 9 => 0x880c880202860de1283484512030101430128000444c0202860081270880c04050c01025098000302203010240a127018080a188a0105a1283484404050c010441280404406020481430128088080a18020ec441280880dea020286008128000302203010147412704044060202860741282a84406022b860081280880c04c1028600812808a1406020286008128018080a18020b4245a8
  | 8, 1, 10 => 0x404406050c010761280880c04050c4e8081280880c3e4402860081286004406020586008128000440630028600812708bec04050c01044128458440602028600812800044060902860761272a844a80202860081280013c220301014081273200c04050c0105a12808ce406020286008128348440602028617e1280004406050c0e8761279c044060202860081280602022030101408128
  | 8, 1, 11 => 0x3022030281076127018080a18020b4244380880c881a0286008128
  | 9, 0, 0 => 0x880c0409028600812808bec0602028600812834844060202860081280880c04050c010761281b044060202860081280880c04050c010244380000c04050c0105a12708990060202860081280880c04050c010245a80880c041a02860081280004404050c010441270880c3e0202860081280880c040b02860081280004406020c0104212708988060202860081280880c04770286008128
  | 9, 0, 1 => 0x880c04050c0104412860044060202860081280880c04050c010246780880c880202860081280880c04050c2fc08128000c82203010143004708a24060202860081280880ca80202860081280004406050c01076127000302203010140812704044060202860081280004406020481430127000440602028607412719044060202860081282a844060202860081280880e1c020286008128
  | 9, 0, 2 => 0x880c04050c0105a128
  | 10, 0, 0 => 0x4406020286008127
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 49
  | 6 => 67
  | 7 => 76
  | 8 => 76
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
  | 0, 0 => 0xf800000fff00003ffff80000000fff000001fe0000000ffffc001f81f800000000fff01ff807e038e38e71c00739c719b8ce6caf800000fff00003ffff80000000fff000001fe0000000ffffc001ff1ff38e0039c00000000000000000000000001f8003f000f0
  | 0, 1 => 0x7e07e000000000000000000000e38e39c7001ce000000000000000000000000000000000000000000007ffffffff81e3f0f8f3fffffff00000003ffc07fe01f80fc0fc000000007ff80ffc03f01ff1ff38e0039cfffcdfff37f7fffffffffffffe00000000000
  | 0, 2 => 0xf800000fffffffc000000000000fc0fc000000007ff80ffc03f00000003f03c3e0fc0f1f87c7980000007fc787c1ffffbf0f8f30000000e3800e7000000000001ffffffe00000000000000000000000003fffffff000000000007c000000000000000000000000
  | 0, 3 => 0x7fffe0000ff003ffc07fffff80ff8ff800000007ff80fff9bf000000000000000ffffffffffffc003ff8007f801ffffc0000ff07ff800000ff00000007fffe00000000000000000000000000001ff00038e00000fffcdfff30000000007e0787c1f81e3f0f8f3
  | 0, 4 => 0x7ffffc000ff00000007fffe01f000001ffe00007ffff00000001ffe000003fc0000001ffff807c000000007fffe00003ffffff071c71ce3800e738e33719cd940fffffe001ffff80000fffffffe07e07ffffffff000fe007f8180000007ffffffe00000000000
  | 0, 5 => 0xe3800003fff300000000ff8ff800000007ffe6fff9bfbffffffc0000000ffffffffffffc000000007ffffffffc0000000000000000ff00000000000001ffffffe0000000000000000003ffffffffffffff000000000007fffffffffffffffffffffffff
  | 0, 6 => 0x7ff800fff00fffffff80001fe0fff001fffffff80000ffffc0000000038e00000fffcc00000003fe0000000000000003ffe6000000000000ff000000000000000000001ffffffffffffffffffc1ffffffffc000000001ffffff838e00000000000000038ce600
  | 0, 7 => 0x7ffffffff00003ffff80000000000ffe00001ff8000000003fc1ff1ff0000000000001fff300000000000000001ffffffffffff8007fffff00fffffff80001fff1c71c638ffe318e3991cc64d4000000000000000000000000003fe0000000000000003ffe600
  | 0, 8 => 0xf81f81ffffffffc003f801fe060ff8ff9ffffffffffe6fff9bf80000003ffffffffc0f1f87c79fffffff8007f80000003ffff0007ff80000000000000000000000000001ffffffffffffffffffc00000038e0039c000000000007c01c018e3ff8c600064001901
  | 0, 9 => 0xffffffffffffffffffe0fffff9c7001ce71c66e339b281c71c73ffc039ce38cdc6736503fff8e71c00739c719b8ce6ca07fc7fce3800e73fff37ffcdfc0000001f81fff07e078fc3e3cffff1ff3ffc039cffffffff37f00000000007f80000000000000
  | 0, 10 => 0x3ffc000000000000001f81e1f07fffffffffffe000003fffffffffffe00000000000007ff80000000000000000000000e3800e738e3300000000000001ffffffffe078fc3e3cc1ff1ff38e0039cfffcdfff37f03fff8e71c00739c719bffffca
  | 0, 11 => 0x7fffff000ff00000007fffe01f03f03ffffffff8000000000001c71c738e0039ce38cdc6736503fffff80000001ffe03ff00fc07e07e00000000000000000000000000000000000000000000001f81f800000000fff01ff807e038e38e7ff80739c719b8ce6ca
  | 0, 12 => 0xf8000000000000000000000001fffffffffffffffffffffffffc1ff1ff00000000000000000007fffc007ffff801fffffffff00071c71ce3800e738e33719cd95fffffffffe00007ffff0000003e000000000000000000000000000000071c00739fff98000000
  | 0, 13 => 0x71c71c000000000000719cc000000000001fe0000000fc3e0001c700038e00000e38cdc6730003ffff000000001ffe03ff00fc0000000fff00000000000000000000001fffe1f07fff8fc3e3cc1c71c73fffffffe38cdc6736500000007fff87c1f81e3f0f8f3
  | 0, 14 => 0xff000000000000000ff8ff9c7001ce71c66e339b281fffff38e0039cfffcdfff37f00000007fff87c1ffffff0f8f30000000fff00fffffff80001fe0000001c7001ce70060e03830be0000000000000fff000000007ffffff8000000000000000000
  | 0, 15 => 0xfffffffc000000000000000001f81fffffe078ffffffc00000038e0039c00000000000038e38e00000738000038ce6ca07e07e000000003f0007e001e1f1c71c6001fe00000001cc64001c71c73ffc03ffe38cdc673657c000000000000000000000000
  | 1, 0 => 0xfffffff00000003ffffffffffe0000001fffe1f07e078fc3e3cffffffffffc0000ffffffffffffc0000000000001ffffc000000071c71cfff00ffffffff19cdfff03f03ffffffff8007f003fc0c1fffffc003fc0000001fffffffc000007ffffffe001fc000000
  | 1, 1 => 0x71c71ce3800e738e33719cd95f1c71c638ffe318e3991cc64d41fffffc003ffff00001fffffffc0000000000001ffffc00000007ffffffffffffc00007fffffe0000000001ffff800000000003fc71c73ffc039cfffffc67365000000071c00739c719b80e0c2
  | 1, 2 => 0xfc0f0f83fffc7e1f1e7f000001ffe00007ffff00000000000003f03fffffc0f1f87c7980000007fff87f9f81e3f0f8f3fffffff000000000fc381e0e180ffffc000000007ff80ffc03f3e001fffffc03ffffffe00007f80000007fff87c1f81e3f0f8f3
  | 1, 3 => 0xfffffff00000003ffffffffffff00003ffffffff8007f003fc0c0000003ffc0000e38cc000000038e38e7ff80739fffff8ce6caf800000fffffffffffffe1f1e60000001ffe00007e07800000000000003fffc3fffc0f1f87c7980000007e0787c1f81e3f0f8f3
  | 1, 4 => 0xffff0ffffffffe1f1fe0fffffe001ffff80000ffffffc1ffe000003fc0000001ffff8003fe3fe00000001ffe03ff00fc0000000ffffffffffffffffffe000000000000000000000000001fffc738e0039ce38cdc6736503fffff8007fffe00003ffffff
  | 1, 5 => 0xf80071cfff00e73ffff80001940fffffe001fe0000000ffffc001f81f800000000fff01ff807e00000007ffffffffff98000000000000000000003ffc07e001e1f000001ffe0000000000000003ffffffc003fc00fff01fffffe03ffc718007f8c600003ffff35
  | 1, 6 => 0xfffffff00000003ffffffffffe0fff0000000000000000000003e000003ffc03ffffffe0000007ffffff8000783e07e1c0f070cf8000001c7ff18c71cc80000000000001f81fff07e078fc3e3cc1ffff80003fc0000001ffff80038e3fff1c007ffc719b8ce6ff
  | 1, 7 => 0xfffffffe3800e738e33719cd940000001ffffff07e078fc3e3cc1c71c73ffc039cff8fdc673657c000007ff80739ffffc000000f800000fff00003ffff8000001f000001ffffffffffffffffffc0000003ffc0000ffffe000000038e38e7ff80739fff9b8ce6ca
  | 1, 8 => 0xff8f0ff3f03c7e1f1e60000000001fe00000000000003e0000038e00000e38cc000000038e38e71c00739fff9b8ce6ca0000000fc0f0f83f03c7e1f1e7f000001ffe01fffffff00003ffff81f800000000fff01ff807e03f03f07fffffffffe03ff00fc
  | 1, 9 => 0x7fffe000000003ffc07fffff80e38e39c7001ce70060e03830bfffe000003fc0000001ffff807fffffffffffffff81e3f0f8f30000000ff8f0ff3f03c7e1f1e60ffffffc7001ce71c66e339b2800000000000000fff01ff807e03fffff80000001ffe03ffffff
  | 1, 10 => 0xfffffffff03ffe1ffe60000001f8ffff1fe3f9fcfe7dc0000003f03ffe0fc0f1fffff980000007ff800000000000000000007ff00000ffc000000001ffffffffe00000000000000000000000003fffc3e0ff8fdf87c79838e38e7ff80739c719b8ce6ca
  | 1, 11 => 0xfff00e7000000000001ffffffe00000007ffffffffffc0000003fffc3e0fc0f1f87c7980000007ff80001f81e0000000f80001ffff00ffc003f80000060fff001ffffffffffffffffffc0000000003fc0000001ffff8000000007e07ffc1f81e3f0f8f3
  | 1, 12 => 0x7e07e000000003ffffffffffff1c71c638ffe318000000000000000003ffffffffffffffffff83ffff00000000000000000000fffffff0000000000007ffcc000ffffffc7001ce71c66ffffffc1c71c738e0039ce38cdc673657c71c718007f8c638e64731935
  | 1, 13 => 0x71c71ce3800e73ffffffffffff000001ffe01fffffff00000001f81f80003fc00fff01ff807e03ffc007ffffffff81e3fffff30000000000ff00000007e1f0000000001fffffff8007f003fc0c1c71c73ffc039ce38cdc6736503ffffffffffffffffffffffff
  | 1, 14 => 0x7fff1c000ff00000007fffe000e38e38000000071c66e339b281fffff38e3ff9cfffcdffffff7ffffff81f8783e07e1c0f070cfffffff000fffffffffffffffe0000000001ffff80000fffffffe001ffc0000000ffffe00007f83ffffffffffffffffffffffff
  | 1, 15 => 0x71c71c00000000000000000000000001f81e1f07e078fc3e3cc1ffe000003fc0000001ffff807c000007ff80739ffffc000000ffe07e0fff00003ffffffe01f8000000000000007ff8000000001ff1ff3ffc039cfffcdfff37f03ffc007ffffffe00000000000
  | 2, 0 => 0x7fffff0000000000007fffffff1c700038ffe000e3991cc64000000003ffc0000000000000007fffffff1c00739fff9bffe6fe0000000000ff00000007e1f001ffffffe001fe007ffffffffffc1ffe000000000000001ffff80000000071c00739c719b8ce6ca
  | 2, 1 => 0x1c7ff18c71cc8e6326a0fffe39c71ffce71c66fffff280000003ffc03ff0000000000003ffffff1c7ffffc719bffffff0000000000ff00000007fffe01ffffffe001ffff80000ffffffc1fffffc00000000000000000000000007ffffffffffffffffff
  | 2, 2 => 0xfffff1cfffffe73fffffffff95fffffffffe01ce7ffffe339b281f81f83ffffffffffffffffffffffffff1c00739fffffffffff07e07e0fffffffffffc7fff1fe0fffffe001fffffff80fffffffe38e38c00000001c732398c9afc0fc0f80000000001fc00ff03
  | 2, 3 => 0xff1c71c0000000000000000001fffffffffe0000000000000003e0000000000000fff0000000003ffff07fffffffffe03fffffcf8007ff0000000000000000001f000001ffffe007ffff0000000007e07c003ffff00000007f81838e38e7ffffffffffffffffff
  | 2, 4 => 0xfffffffe38ffe738e337ffff95f000001ffe0000000000000003e000003ffc0000ffffe0000007f8e38e7ffffffffffff8ce6ca071c71cfffffffffe3f7f9fdf7ffffffe001fe00000000000003fffffffffffffffff01ff807e7fffffffffffffe00003ffff00
  | 2, 5 => 0x1fffffc1ffffe007ffffffffff3fffe003ffffffffffffffff807fffc007ff80001ffffc00000000e38e3000ff18c00000e6326bfffffffffffffff1c66e339b281fffc73fffffffe38cdffffe57fffc000000000000000000000
  | 2, 6 => 0x7e07e0fff00003ffc07fe01f9ffc0fc000000000000000000000000003ffc0000fff0000000000000007ffff80000000000000fffffffffffffffffff8000001fffffffffe00007ffffffc03f3e0000038e00000e38cc00000003ffc007ffff80000003ffff00
  | 2, 7 => 0x1fe38e39c7001ce71c66e339b2bfffffffffffc00fffffffff807ff03f07ffffffffffffff00fc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffffffffcc94bffffdab7747afffb6fb6dffad5a4fbffffe8c9f81f8092488a5fff01ff807e078e38e71c08f39c719b8ce6cafa49248fff44003ffff92a56008fff000925fe84124abffffc00bff1ff39e4cfbddb689b5627f4adb6dbdb6d55effa543fa90ff
  | 0, 1 => 0x27e07e0249222976d806d401f81e38e39c7023ce61844c23132a56db6de4922252900a1204851cadb6dbfffffffffa5e3fafcfffffffffb6daabdfffea7ff21ff6fedfef6db557bfffd0ffe43fcbff1ff39e4cfbdfffcdfff37f7ffffffffffffffb6d536ad4ff
  | 0, 2 => 0xfedb6daffffffff6daa25488b94fe4fe56db557bfff80ffc03f256db6dff93e3f2fc0f1f87c799db65b6ffcf87c1ffffbf5faf30490490e7933ef5248025488b9fffffff249112949254902428e124924bfffffff4920095222e7d249246db220016dbfc952b00
  | 0, 3 => 0x67fffe06dbff6b7ffd5ffffff85ff8ff9cf267defffe6fff9bf800000000000000249564a95801e491b6a497fa11249512a44a3c7ffc92fffffffdb6d5ffffeb884920009248800124ab254ac00bff09239e4cd08fffcdfff3000892492fe0787c1f81e3f0f8f3
  | 0, 4 => 0x6fffffccb2ffc62db77fffff45fdb6db5fff99297ffff254ac031fff24b6dbff5a24957ffff807d2492449219b5b249512a445c9fbefbff3c99f7bce3b799edd60b6db6e00177ff80000dab53ff607e07f6db775a000fe007f81e36da497ffffffedb6adbf6f5c
  | 0, 5 => 0x2a48248e7900003fff312a44005ff8fd8cb266d6fffe6fff9bf9edb6db40000000b6dff6addd1bf6db6d0005dfff6dbfdbf6f5c8492492fffffffd248025488b9fffffffb6d99295b6ffb56ee8dedb6db5b6dddaddb6a9b56a7fb52492436dbbb5adfebdbf6f5c
  | 0, 6 => 0x47ff80024988295248048120b98fff925fffffffb6dabffffd71a924923bed1000fffde4a958003fe00020819a104928bffe60004924806dbff6b5248025488b80000000db6eed6b6dab6fdbd720492497ffd100049201204851a3ae8002492aa10492af9def00
  | 0, 7 => 0x5b6db76dbcc949b6d5dab77468492b6e924897b924ab254affcbff1ff30c0cf18b6dcdfff3514249249492444a4492ac952b00b8007ffb6d00bdf6daa00001ffe1c71c638fdc318e3991cc64d6124924adb6aaf74920095002e23fe8002493ba10492afffef00
  | 0, 8 => 0x981681f92499d68002a001a8075ffcffdffffffffffe6fff9bfb5fff6dfffffffffdbf7fffffffffffffedb7feb56dbffffffa347ff80000088000000048120012b6db6fffffffffedfbffffffe124924bdf6efff4920095222e6801c018c36608400064001901
  | 0, 9 => 0x1124925fdbf7fb7f6fdffffffedfffff9c7133ce79e66f33dbaa3e71e73ffddfbdebacdd7736f27fff8e71c4cf39c719bccf6caaffe7fef7dbbffffff37ffcdfc2b6d24bfa5fff47e078febf3cffff5ff3ffddfbdffffffff7ff236d8002497fa10492adbf6f00
  | 0, 10 => 0x26c06c024922297ffc037e00b8224924bf81e1f07e4fbfd7efcffb6db6bfffffffffffedfb7ae40000007ffa2000924000000000e18618e3811e738e33318cc90224924bfb7eff6fe978febf3fdbff5ff3beddfbdfffdffff7ff27bef8e71c08f39cf3bfddffca
  | 0, 11 => 0x47ffdb7492ffd689255fffff47b03f03fb6dbbad00054003500e3e79e7bcf267dee38cdc6736513fb7fb924d55efffe03ff90ffa7f27f29248894a49004800141092492524911290000000000019fa5f81b6d98a5fff57ff95fe478e38e7ffaaf39d759b8ce6ca
  | 0, 12 => 0xfa4924892400002492a0000000f6db6dadb6eed6fffffffffffcbff1ff20800210924892040517fffd247ffffa11fffffffff004f5d71ceba55e739e77f3bdf95ffffffffff99297ffffb56ee8ffb6db6a4922252924a8000000176c36c73c99f7bfff99bf665c
  | 0, 13 => 0xf1c71cc3011c628a33719cd048fff000925fe84124abffffc003c708238e04508e38cdc6730073ffff95b6d55efffe03ff90fc8492492fffcc9492480000000166c96cbfffe9f07fff8fd7e3ce3e79e7bfffffffebacdd7736f69b6c92ffffa7c1fb7eff5fbf3
  | 0, 14 => 0x492000492ff420000025488015ffcffde7933ef79e66f339ba9bfffff39e6efbdfffcdfffb7f0892492fedfa7c1fb7eff5fbf3000000024900295248000000b92b6db6fe7933ef78870f23d3afe924923ffd1000ffffe4a958035249240000000004810000000
  | 0, 15 => 0x6db776b5248025488b8224924bf81e7f6fe078febf3fe124924bcf267de41000842224078e38e41008f390411308c4ca27e07e024922297fd807f401f9e1c71c630ddc210a2991cc64863c71e7bdf447ffebacdc6736f7ffffffc92444a5249524090a3
  | 1, 0 => 0x7fedfed24922297fffffff77ff2b49b4bfffedf2fe978febe3ffedb6db7ffd1000fffff6addd1bd24924000000016dbfc952b000f1c71ce7911ef7aeb3719cdbcb01b01a924aa840007f003fc0d1ffe49524bfd0824957ffffd1ec0d80d6db6eeb4001fc006f00
  | 1, 1 => 0x8f9e79ef7dbbfffaeb375dcdbce0c30c2186cc108e3991cc64d40492494000cdad00001b56a7fbd24924249220016dbfc952b0085b6db7fffffffd24806d5a9fe092492400177ff800004a91173fd75d73ffd579cfffffcef7e5078e38e71c08f39c719b8ce6ca
  | 1, 2 => 0x736db65fdbf4f83fffdfebf7e6f492490db688007ffff254ac0056db6dff03effffc0f1fd7e7fca9a69affffaff9fa5e3f8fcfb6a49248000000000b4380a0600cffffc04935452fff80ffe43f0e000db492400a5db6a800007fc892492ffffa7c1fa5e3f0f8f3
  | 1, 3 => 0x3924b6d00000002492a4812147300003fb6cabad0007f001bc0e2820823ffd1000ebacc421100078e38e77daaf39df7bf9defcaffffffffffffffffffffffffff2000001ffe88007e978240a00244936dffb7c3f7fd2f1f87c7fa9b6c92fe97a7c1f93eff5fbf3
  | 1, 4 => 0x1124925fc9f0f97f4bc7e1f1fe8fffb6e925ffff924abffffffc16da000002ed0800001b56a0057ff3ff5b6d55effff13ff80fe42490006db776b5b6d5b7edeb9224924b249012048050902428f3fffe7bcf267dee38cde67b6542db6dbc925dffe000036ad4ff
  | 1, 5 => 0xb80075cb6d00a536daa00001940b6db6e00177ad00000dab528e9f81f82db488a5fff01ff807e576d36d7ffffffffff99bf665c27e07e024922297ffc07fe01f9f492491ffe88007ffff254ac03fffffffffffffffffffffffffa3ffc51a497fad6492afffff35
  | 1, 6 => 0xfffffff9248894adb7fdab77478fff9252491129000009024003e925b6bffd12f7ffffe4a95ae376db6d0000583e05a1c0f070cf0c30c21c7ee18c71cc86612292b6db6ffedfffd7e078febf3cf9ffffcb6dbff5ab6d57ffffd0078e3dff1c08fffc719b8ce6ff
  | 1, 7 => 0xffffffff3c99f7bcf3b799edd72b6d24bffffff47e978febf3ce7c71c73ffd579cffafdce77657f6cb6c7ffbbf7bffffdbf6f5cfedb6dafffeebdfffffb7e56b9f492491ffeeed6fffff6fdbd700000001b6d10006db564a958057ae3ae7ffaaf39fff9b9de6ca
  | 1, 8 => 0x15b4db5ff9f3ff7f4bc7f5f9ff0924925b6dffad000004a91003e924923ef91000f7dfe4a958037aebae77daaf39fffbf9defca95b6db7fedfafdff4bc7f5f1fff492491ffe8852fffff254ad73ffa5fa2db488a5fffa9ff807e53f93f97fffffffffe03ff44fc
  | 1, 9 => 0x67edfe024922297ffd5fff77f81e38e39c7023ce71864e23932bfffe9236dbfd08b6dffffff807fffffffffffffffedf3fafcff95b6db7ffcf9ffbf43c7f1f9f61f7df7fc7133ef71c66f33dbac890090092488a5fff00df802e13f27f29249114bffe03ff90ff
  | 1, 10 => 0x1124925fd2f5fa3f03dfe1ffe6224924bf87edf0fe1f9fcfe7dc4492497f4bdfe8fc9f7fffff9e1248007ffa2000db6ac952b0000005b700000bdc000000001fef6db6da000000049254902428e6cb2cb7fffd3e0ffafdfa7d79e7aeb8e7ffaaf39df7bf9defca
  | 1, 11 => 0x8410410fff55e7124802108890f6db6da92488005b6ffb56ee8e56db6dfffff3f2fd2f1f87c79cadb6dbfffe64a5fa5e2d0b8a3980001f92400948002a00000068fff000db7fed6b6dabffffd700000001249dd0824956dfb7800adb6d2fedfffdbfa5e3fafcff
  | 1, 12 => 0x27e07e024922297ffd5ffe57f9e1c71c638fdc318c31018840d40000000924cdad4920095222e33ffff000044001248024090a0fffffffd34bbd6adb7b7ffed461e79e7bc7023ce71c66f33dbae3c71c73cf0479ce38cdc673653871c71800550c628a64731935
  | 1, 13 => 0xf1c71ce3811e739e77f3bdf957000db56da017bedb5400001709fc9f81b6ffdadfff01ffa27e6bffedbfffffffffb7efffffff05b6800492ff42090147f5f8000000000924aa840002b001bc023e79e7bfff77deebacdc6736502db6dbb6dffffedb6afffffff
  | 1, 14 => 0xcffff9edb6ffd6a9a77fffff041e38618820228451466e339a09bfffff3befffbdfffdfffffff352492400d8381a07e1c0f070c7ffffff000bbffedb7fffffffe000000000066d6800004a91170e000db40000000924a800005182db6db924ddffe924036ad4ff
  | 1, 15 => 0x8f9e79e9248894a08224010105224924bfc9e1f07e078fc3e3cf1ffe0036dbfd0824957ffff807f6db6d7ffeefbdffffd9d6f48ffe97e8fff66297ffffffe57f8c492480db688007ffab254ac02bff1ff3ffddfbdfffcdfff37f63ffe497ffffffe924036ad45c
  | 2, 0 => 0x1249250000000000004812147e1c708038fdc000e3991cc64021201203ffd98a54920095002e7fffffffbeddffffffdbfff6ff95b6db7db6ffd6ad03c7f5f946ffff6da925fe845b6ffffffe8d0db60000000000249576add80050410471c08b19c71998c6648
  | 2, 1 => 0xc36608430c486612289fffe39d75ffce73ceffffff2a000124adb402f74920000002e07df7dff1c5dfffc719beef6ff4249000492774209255b7ede01fffffff24977ffc9254dab53fc16db6dc002225200001204851c2492497ffffffedb6adbf6f5c
  | 2, 2 => 0xfffff5cfffffe73fffffffff95ffffffffffbbef7fffff77ffac9f81f81b6dddadfff57ffb7fe3fbefbef1c08f39efbffddffebb7f6ff7fffffffffffc7fff9fe4fedfee49377fffff80fff53fdc186184000000014532288c90ac06c0680000000001fc00bb03
  | 2, 3 => 0xff5d75c92400842492a4010105ffffffffff99296db54902428fe924922db40000fffa84a800073ffff97fffffffffeaffffffcb8007ff9240094a492a0000147fdb6491ffffe847ffff6fdbc00005a05c002675a00000006a01878e38e77dbbf7bdf7bfbfefde
  | 2, 4 => 0xffffffffbefff7bdf7ffffffd7f492491ffe88006db540000002e000922db40000db6a80000007fefbef7ffffffffffffbfefde9fbefbffffffffffebf7fdfdfffffffffb6dffad49254dab528ffffffffffffffffffa9ffea7fffffffffffffffffffffffffff
  | 2, 5 => 0x80000009240000000000000001fffffd1ffffed6fffffffffff3ffffb6bffffffffffffffffae7fffd247ffe6001ffffed5bb0000a28a3000aa18c00000c4206bfffffffffffffffdf76fbbdbff3fffe7bfffffffefbdfffffef7fffd244924400124952409000
  | 2, 6 => 0xa7e07e0fff66297ffc07fe01f9ffd2fd124800004925490002828900903ffd1000fff004a800042490007ffffa10924012a4400ffffffffffffffffffffffffffffffffffffdd7bfffffffeefffe924923cf00000f3cec42110063ffc007ffffa10db6afffff00
  | 2, 7 => 0x1febaeb9e7823ce79e76e339b2bffffffffffff5afffffffffd1fffdbfd7ffffffffffffff6ffc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 103 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 103 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 315 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 315 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 315 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 315 then wireAt i else 0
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
  | 6 => 22
  | 7 => 435
  | 8 => 501
  | 9 => 27
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xfe82c5f8f8c7a7a3f817119bd1b7b76eb9b316a3b96bc8b3a7287ff0a3ed7b89a1088d029bee667d9169b95f8d8748ae8acd281986eb2a10691b022a5056915d3a44173c2a009c0323ce65df229c55041a532a8d06358de7
  | 7, 0 => 0x208cfc25204a2fe5202c095d201c7a392014f6c61f4709081f3d62c71f23ed1d1e7de7211e4bb9171db97ebd1c355ec21bf5e1041be5404a1bcad3701bc6032a1a42a17d19f6988819574436193520121931313f18fa936918734bb3179f56e0177f261c175808f016d9da4616672ff014eff6b112f79db5124f981e12344f221218da5a120d0f3e110d860010b7f35f0ffd77280f951dac0eda3acc0dac57240d8014360c51f0e90b5267ab0ae507220ac65b250a35e04f0975d7d208d2564308c240fe0653c13a061fa530060df97304c274a204311bd204164350039d8bc802f837d302f1115b0285c8da027f762501d9bbc601c0a2e700fc454700173993
  | 7, 1 => 0x4842a79c46250cd2453b51c8446036eb4325822442d1484942b7951a4062af31403b1c193fbaa9753e0eeced3e06d4c33da1925e3d3953f53bdd40a63bc964ca3a67699539a231d339367677393070e1390fc92638460891377e35a036e9b4de3582d56734b1ebf2347febe233a14aa832607e9c325fc72430ea050630e2f8b830cc821c30be6335308c6c3030503dd03033d2f02fbed9f72f3605002ea2529b2d3c4e342cd3970b2c51623f2b6264c42b03ffa72a9d1417296063cd28e73446287f38ec283886fe2792ed332773b8db276fbca326cf67d3265d76572604191425de2d2b25b09a14255ab8c6254d36b0231151c2222e29c821b89a8620ae5540
  | 7, 2 => 0x6a09992e69cebe9e69944ca767bf8cc667a26e0d676adaf1670e1cb866ad9f4066a570c9662ec624655ad61764e9940364e4a61b646f49c663e0daa363686534621a7d2a61434150612fa23b612176f46107235260b4ef9f5fd8f5d75f57bf115e0842b65d6411ef5c75eba05c6f06355beaa7ec5be9bf4c5bd7019d5b5bdba75af9d14a5a25d20559f643b9591952a0587d3034585f81d556b3e7e055e5f96d5476faa35420b56653f4d42851ff286251b27c0b518effe45127d9685056915d5025c54b4fe2b4ad4fc893494f9b58fd4f794c924deb8f024d00fea84bb054c54b96cca04b49022a4add0e754a77870c4a1e2fb049d14abc48eba98648d1af47
  | 7, 3 => 0x91607a009110daea90faa9728fe4f7088f4736618f0d1f5a8eec82708e5935b78da15e9c8d32f1478cc75b0d8c3f7de58afb01f28ac96ee18ab5742a8a6c67b389a81592898c180c8985c13e87e640478698f625868e9052862eae2a85325e86842f35f48418d0d183bda70983b60a8a8395fa1281ae02be816145a2814e341380b06233809a22397f7740317f6643967f19fcc57f16c98d7ed72b9e7e36f1407e0913087c4de4f57b205a2c7b1569587975175778c7fc71776d562d768628ac7679e2cb76382ba3758df98c74977acb7318b350719f94327163b769708c04e06f61bd9c6df22b9e6d835fa16cf2dada6ce793366b828e3b6b00bbd16a2a681b
  | 7, 4 => 0xb6c19e31b678c9cab6783b91b5f12616b5e76f9bb5a4d64fb55bb435b5100330b2de4f3db29efa65b1e43c6cb03607c1b026f193afa095e0ae322b3fadf88a58adc0bf04ad8d2de5ac52b293abfe9dd5aba17a17aafa63baaa9ffc77aa7b3ef3aa1d5a1ca9adfe84a95aa311a8dbced6a6f4aca9a5efcd55a4f402a5a48c7509a2d7f20ba28cf627a14e09a6a11191f4a0fc0317a0ba5741a00a0aa49f73db939f473ef19f0023059ef5815a9eb668fa9d693aad9d4cdf899d2c109c9cb6c4159c8b4a339c542b6c9b680f909aff38ec9a9a9c9d993a6305991a769d981c1dba979656a29791c1349726fb0a96f96eb4965eaf399582dc1d957ed42b9250f5f5
  | 7, 5 => 0xde8d753add9a92e1dc9f5b07dbf4f892dbb49797db57c61adb126aabdae8fa02da880b28da208f12d9c529f5d79fc674d72631afd6dfe4e7d6724d8dd654ba97d58069dad4d97a80d4a27a0dd40fa247d40d082cd3984e2ad202a09cd1b12bfdd126340dd10f2d3ad05da1e3d020475ccf81ad46cf7c1695ce98c8f3ce70edc0cdd53e1bcd3d5fe9cc478247cc3dd6abcbc0b069cb214f4fca78034cca5f237fc861f688c639282cc56630fac53386e3c45af3f8c412c2bac33fde0ec27e8ab3c1ef4465c1894602c1609695c11c134cc047c27ec03691f8bfee87bcbebb03bdbdaed146bda6d551bbfe3380ba5aac42b9a197a3b9113bbdb8e1ccfeb777c4cf
  | 7, 6 => 0xffd52eb8ff8e117aff4bb2c3fed634b2fd3b8b21fd115b82fb914d86fb7b65c8f9ff19d6f986b781f9494da8f92eead1f7c4f1aef5a78820f55cc17ef4f61812f4959a9af4182a96f3e928d1f39be306f2c866d9f264f621f0b3f493f0980234efc08131ef55f99cef20aaeeeee682d4ee5c41c7ee587d50ed10be9eec1a55b1eb7388ebeb5b6847eab87239e9d2a346e8b96856e8327a9ee75ca57ce7014dfae5e7e021e5cf861ae3ae8bf7e32084a6e2bad37ce2a40986e208b0c0e123dac1dfcc4edcdfc005fcdf6a9961
  | 8, 0 => 0x22e2f89f224ab559213adaef209f67772073dbac1f233dd11ee09f861e1f0c7f1dedaf2f1cf51ab41cca14431c4f9d401b7a5e6c1afe2ed51aea0a4d1a8a871e194af0fa19056fde17beeb921795e897165c071915ecdf7b143b447a13741cbf12afea6012034bf411aa665d1134d98b1133706110fb98ac100673930fd78a7a0fc3b1df0f5b4b4d0f3fa5900f0eb80d0e1ba54d0e0815b50c773f860c5d09e50c0d30c80bfe0a830a39349c08f35af2089b0806089092cb07db97c807c4f17b072f7f9a069910f8068a02260681adb405dedabf04d9263804c0635403b7b653030b9f2e029f3d0302364b0c02073845011ae94c00e34df100ddf2a300274461
  | 8, 1 => 0x43007ac44273a13c4210a9cf416b83fa40fbaa5140f5ba42404f1c0b3ff68f7c3ef803273eaffdf93e95daab3db6d5af3d79f0be3d4653de3d421e443cecc7523cc3a4413c82caf53bec44403ac240543a9b4ae03958a0f3393070e138e13390386f3fd6378e462f375cae6736b8da2f36703f8936650291360b263135758c3a34f241283415ef4932f7a62632c6f13131e4c1ee316461b0315793512ecb0af82ecb07db2e8161812e4d59812e1d54c32dbc729b2d9c2f0a2d194d4a2c75d4d22c07c3d52b6edaf12a709c152a4383fa29cf964b29c14690298a64c92946da2728d33cda281f543527700177254a64ef25050bbd2406283b23d66c0123c8f7f1
  | 8, 2 => 0x650d018563e0daa3638c7ff96341849a62e4a82462e15165623d59bb61c4ca0961aab76f611f4c9560e2837260de9ed75faa0f485f0070025e76f40d5dfdfb1f5df356535d9313835c09abb45b9300ff5b642e405abc8ed05ab1743c5a718fc25a3189ca58d9d417586cdc5d5843cc1456f6dacc56e8bb235531749d54faa4b6549491a2548865cf547a381d53a138d5530624a652d9dbb352c743405288adbf528778155214412e51e8ca485169f3c25146eedb4fd261444fb656414f47666b4d654bd94d6518eb4d1f0d0a4c976bcf4c197ce34b8bd08648729a87479eb2bf4729fcca4719203d46710d20455186bb44fac76444e8ce4a44bce07c44a1f912
  | 8, 3 => 0x7f3218677e439ce07e1a41d17df89e587cd1c3137c5139427be06ce07b34b1e67b0689127a915ed17a73dcc57a72d5957a4a86af796de2c779478440789c2ad6775fe21d76f5200b76ccd572769239d8761042237583527675799391756a51b3755088bc7506df3b7432ac4a73f5bfea73c806ee739aba4d716e180b70c409cc700d6a296ff842d26fe334a96fc23a426efb5b9c6e99fac66ddf9bf86dc9ac696d097f346ce1db266c53776b6c3fb0cc6c2af9786c21c35c6be59fe46bdfc9916aad1ab56a971b296990f250698745fb696c7d4d687be4eb686b79bd67fd978d67226952670c27f966c3c216668492776673a3f3661c891c657e3cb1653f8376
  | 8, 4 => 0x9f665d639e6b37349e57715f9e2ebeaa9d99e6009d7dd3be9d4346a79c2db8489af4a6149a24df7599f3538199e605dd9980045f9856c76d980b9786971d106396d0746a96bfd52d95f6170295a5e4029575775e9462b9ff936e5d7d92b76c1d924c0e449089b001904481bd8f7b7f1a8f0d1f5a8e9eb3de8e6174548d9263128d8d8c8c8d2ca4e58cf9d90f8bf9ac1f8bd5dd3d8af104c3890870db8870e3ea87d44ae6878bfb7786ca8c49869920c38679d8ee863e8dca85618e7785096e7584c7ef06848e733984515c62843c13038326c83f82bdd06b82912c538245fc6c81a96b4a81825f1680f8674380761e008059a2528033a9f3800163fe7fd0a08c
  | 8, 5 => 0xc401c7bcc3fbbc62c3c94e1ec3b2d527c35c2706c31a71ffc2838668c1c961a3c1a17268c13ca045bf932072bf203be4bf043721beaa9bedbe46a967be3cff8dbd29a123bca839f7bc493651bbfe3380bbec2fc5bbe65413bb73ec4ebac7e909ba6412eaba5dd02cb9b6b765b91526ddb7304f88b6b9fdb8b6b87180b5f3d32ab38388a0b359fd8cb288bb04b1c03c6db1b07a29b12b8a76b0ba412eaec60e88ae42d19aad2b887fac905a35ac857047ac0707d9ac03c689ab8343f3aaab0016aaa5def9a9dcb0daa9950cc8a87d0737a854886da7d6ccb2a7b45779a787170ba6c36e48a3bc95ada1f93924a1893cd7a0996627a08a9f8fa02f27be9f8dc507
  | 8, 6 => 0xe682d354e5b9d19ce4f1973be48b24f7e42de242e2b31bb3e2699555e1b418c1e11b01c6e052c65fe02ff8c6dffc3c88dfdc66f4df752a01df3041e7dd4e61d9dd2676c2dcdb46dbdcae7700dba8f6f6db9620ccdb22e5a3da40aaa2da3e4308d9ce1a0cd980a4dad8a178c2d8a058a1d76b586dd744e4e4d70629ebd6d9413cd56e1b5dd4555e61d3dcceafd3c2bc15d3360f72d3261dd9d2ef6187d2ef3c3dd2cc32a8d0a58c92d0a04b2cd08ef8b3cfa4cb5dcf2bfc21cee4c0d7ce88a557ce21b05accf611f9ccaea0ebcc498e70cbf8a2e1cb9ed109caff024acacc134fca6f605dc88e04d1c7b2b977c78ef939c712a95cc6fce2b0c6961c3bc665ab70
  | 8, 7 => 0xffa59132ff4ee851ff42f187ff26a433ff11ddb5fdae81a5fcfd74c7fbd7cab9fb8c9ad2fb7f6cb6fad91c3efa8ae9a3fa551912fa3b72c5f891dd94f7e6f7f4f6ba45b7f6b1a46cf65a6128f5fca222f589f083f4ea3e47f4e5aef1f4d53b27f4ae1d67f4abbd70f4063ffcf3f7ad9df39a63bcf28e22a6f2721ab8f1585dc2f1551f9cf110d2ecf0cb414af0c94cbfef56e089ef463ff4ef20aaeeeda38237ed4cb68cec628b55eb9a0147eb387d72eb2abf7bea52f08fe9c11186e9b49d18e98d012ee90c618ae8327a9ee7919837e7484eca
  | 9, 0 => 0xfbb07c3ff98822deddcd7784cd087d4bc56e85b2be137c31b398956eb2f317faac905a35aa179779a31aba409222e77085e9baae7b9511f56992b6f763e0daa3586cdc5d475dbbe84328eb013f2081f1343d60ba2efa42272eaf124025b09a14227957f715d5932113753dcd
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x22a071000045406200ba4a12a600000000000402280b10000601152000000000002000a450802eb004a9800016514200008a882400000245080003088a9000045514200006ca28400000000000001328a1000000000002000000000600194508000000000011d25095300
  | 7, 0 => 0xca024400000e0588000004071000000000001000002c2000012028800000000001000000000400c0990400000602880000040310000000000000000000000000e018800000000000800000000100001902060000000004002a051000000012103000001420200000000100000828808000000000000000000800000000080000000000010485200008a81440000000000100000000018000101103
  | 7, 1 => 0x400d82548000000000018000000003000002c20200000000100000000008000101103000000000000022548000310869000025095200000001c202001605480000000000200464c820000000242020000000010000000002000000610300000000020000000004000000001804541620000000000000180454800000000000006510d200002081c400000000000c0000000020000000003
  | 7, 2 => 0x1205880000000000180001051010020824400000204880001a86a900000480e2000000000000000000001000040910000000161030000000002000002840c032a64100000480620000000000000000000010000080881800380a2000000000002000000000c00000b08080455142000000000002000000000000240b1000000006103000001c2020041254800000c051000045514200
  | 7, 3 => 0x208144000012028800000000000000080a2000000000004000000001000240510000000161030000000002000000840401b28a100000000000000000242060016038800000000002000000a10100000000040000000004032a64100000000000300001902060000000014002c0310000000000030000000004000a2548000000070818010412200000000000000c832480000aa071000000000001
  | 7, 4 => 0xa80c40000020588000000000020006841200000902c4000000000010022a0310000000121010000000008019532080000000000180000000040000000000000005840401328a10000000000000000000004000040440c000000001001541220000000000000000000010021284100000000000400c4182400000000001000000000100058952000000000008000000000400000b0818000016103
  | 7, 5 => 0x4c824400000000001001b20910000614c82000000000008000000000c03028610000165142000000000008000000001000000000080104d5200000001c2020012018800000000000000651420000000000080000000010000000001800001610000011aa4000015038800000000000800000e101002082c4000059250800000000000004540e200000b0244000000000010000000000000000a103
  | 7, 6 => 0x86a184000000000010000003081800541220000ca882400000000000000000000180000000010000024202000e018800022a0910000001011030000014202000000001401aa051000000000002000001420200190488000000000020010485200000001c202000000000c00822a900000580a20000000000080000000004000000000800000000400ca8244000019250800000082880800480e200
  | 7, 7 => 0x600000000080000090808000000001000712a40000000584000000000018000000004000001c206001635480000000508180000161010000000006000000000800000000080000000030000000006009501880000000000000000061030000000008000002840c000000000800000e103000002420000000000000000640818000006103000002420200000000040000000020000101103
  | 7, 8 => 0x2081c400000005840c01a86a90000008122000000014202001203880000000000000350d52000000000008000000001000040710000620c1200000000000600120388000000000000000000000000000000a000005840c0302641000004806200000002420600020188000000000010045514200000000000400120188000000000010000115100000001c20200004144040000000020000000004
  | 7, 9 => 0x2c202000003840c000405100000000e103000020a2020000000010001c051000000012101000002420600000000100000000000000006103006ca28400000602880001b04a900000489520000000000040000000010000009081800000000000c421a40000000084040000000018000000000004a12a40001193208000000000000000000002000000000400000000100082051000000000001
  | 7, 10 => 0x8001205880001aa0310000008162000000000006000e05880000008a080000000000300000000040000008404002c0310000000161000000014206000000000c01328a10000000000030000014202004104880000000508080000000000064192400000000000c00042a900000000000100c41824000002048800000009080001040a20000000000020195038800000080881800180a200
  | 7, 11 => 0x2420000192508000000050808000000004006c12a400000000001000000000180425082000000004202000005840c00000b0808025095200000002c2020000058404000000000801540a200000ca28400000041440400000908180000000030009014400000000000801aa071000000000002000020a202000003840400008a0800010416200000000000400592508000000000028010455200
  | 7, 12 => 0xa882400010d43080000000b080803541220000000000080000048404022a209000000000000000000000200000084040000000020000000004000b0aa40001150088000000000018000000000000902c4000184454800000000000800000e103000d0824000000000010000000000800000000400000000040000000010002c0510000654c8200000001c206000000000c0000090808000000001
  | 7, 13 => 0x4840c0000000010010455200000020a2020180254800008209100000000e10100000000020000000004000000002000010510100010244000000058400030a64100001641220000c0a1840000594508000000640818000002101
  | 8, 0 => 0x60000314400000000000000000e1030000082200000000000400000b08180000851000000000000000004840000000108000000000030000000008000000000000000000080000000030000014200000003840c00000508000000411000000000002000000000000000000080000000010000000004000000840000000000000000121000000024200000000000c000003081800000a101
  | 8, 1 => 0x2000005440000000a880000000a100000022820000000000100000208800000041100000000000200000584000000000018000016100000018220000000084000000000018000000002000000000800000284000000070808000000000000000000200000584040000090808000016100000021820000003244000000050800000016100000000000000000000100000090800000101100
  | 8, 2 => 0x200000384000000000018000000001000000000400000284000000000020000016100000012a200000035040000000108000000000040000000006000015440000000000080000811000000190200000000001000000908180000151000000218200000003840c000000001800000000100001a8200000000000c00000b0800000012103000012a200000001840c0000000000000000004
  | 8, 3 => 0x200000000080000848800000105100000000c200000000001000000708180000000010000000006000032040c000000000800010d1000000000006000000000000000508000000000000000082200000000000400002088000000811000000082200000000001000000000180000021000000000006000000000000000000180000021000000024202000005840000000b0808000000003
  | 8, 4 => 0x8000000000c0000050818000000003000000000200000284000000090800000006100000012a20000000584000000070800000000001000001c2060000000004000000001000000a10000000000080000000004000005080000000e1010000082200000001840c0000090818000012100000002c2000000018400000000000000000000100000000020000454400000000001800000e100
  | 8, 5 => 0x2c20000000000000000000008000105101000002c2000000008400000064080000000e100000010a2000000038400000000001800010d1000000004202000004840c00002a88000000000040000202206000000000c0000030800000101103000000c2000000038404000000002000000000300001aa2000000000010000001080000000e1000000000002000000000c0000000008000108100
  | 8, 6 => 0x82200000004840c00000000080000000010000000004000030440000000308000000000010000202206000000001000008a880000000e100000000420000000000080000000008000002101000018a200000041440400008a08000000000010000014206000000000c00000000080000000010000000008000002840c0000208800000006100000000000600000000100000000020000000003
  | 8, 7 => 0x2c20600001544000000000018000000003000002c2060000008400000000001000000e1000000000006000005840000000000080000000020000192200000004840400000508000000161000000000008000004840000008288080000000000000014202000000000c0000030800000015100000008220000000000100000000008000000000000000000200000384000000010800000000003
  | 8, 8 => 0x2022000000104400000005080000000e100000002c202000004840000000000080000000010000014200000000000000000108000000d510000002122000000018400000000002000000000100002182000000008404000000001800004110000000242000000000000000005080000000a101000000000800002504000000070800000012100000000420000001044000000000018000012100
  | 8, 9 => 0x200000000040000000008000000003000002c200000004840400006288000000000000000014202000000000400004a88000000121000000000006000005840000000b08080000951000000000006000002840000000000200000000000000000008000005440000004a080000000a1000000024200000015440000000b0800000105101000002c200000000000400000000180000c1100
  | 8, 10 => 0x20a20000000000100000000000000000003000020a202000000000400000b08080000000030000000000000000000c00000308000000161000000082200000002840c0000000020000012100000000000200000384000000640800000016100000002c206000000000c00000708000000000010000004202000003840000000308000000d510000001a8200000040440c0000000020000000001
  | 8, 11 => 0x1c206000000000c0000000008000101103000018220000000084000000000018000016103000001c206000000001000000000000000000030000000002000000000c00000308180000000020000014202000000000c00000000080000121000000000008000001840c0000000020000000004000000000200002044000000090800000000004000000000200000384000000000008000000001
  | 8, 12 => 0x24200000032040000000708000000851000000000006000000000800000000180000161010000000000000003840400000000080000551000000000002000002840c0000090800000000004000000c200000000000c00000000080000d510000000000000000434400000000001800000000300001aa20000000484000000000000000000001000021020000001044000000000018000012100
  | 8, 13 => 0x2840c00000b08180000000010000000006000004840c00000708000000000040000000000000004840c00000000200000161000000000008000000000c0000840800000000000000001c2000000038404000003080000011410000000000080000028400000080881800000610300000000060000028400000000001800000a101000000c20000004144000000000018000000003
  | 8, 14 => 0x1c200000045440000000000180001051010000082200000010440000000000180000941000000024200000000000c000000001000000e100000000000600000000040000010800000012101000002c2000000000000000000000800000e100000019220000000184000000808818000041100000000000600000084040000000020000000004000000000800000000040000030800000002100
  | 8, 15 => 0x10110000000000000000028400000020880000000a100000001420000004544000000090800000012101000002c20600000000000000000000000000004000022a2000000424400000009080000000000400000142060000000010000000000800000e101
  | 9, 0 => 0x400000000000000000030000000006000000000000000000180000000010000000000000000000c0000000008000000000000000000000000000000000000000000000001000000000000000000040000000018000000003
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_125 roots_125 9 s ws hint
  | 1 => checkCutEntry dom_123 roots_123 8 s ws hint
  | 2 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 3 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 4 => checkCutEntry dom_119 roots_119 7 s ws hint
  | 5 => checkCutEntry dom_117 roots_117 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 39 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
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
private theorem z7_560 : ∀ i, 560 ≤ i → i < 566 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 560 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 566 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)) (range_split (range_split z7_208 z7_224) (range_split z7_240 (range_split z7_256 z7_272))))) (range_split (range_split (range_split (range_split z7_288 z7_304) (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 (range_split z7_400 z7_416)))) (range_split (range_split (range_split z7_432 z7_448) (range_split z7_464 z7_480)) (range_split (range_split z7_496 z7_512) (range_split z7_528 (range_split z7_544 z7_560))))))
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
private theorem z8_432 : ∀ i, 432 ≤ i → i < 435 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 3 432 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 435 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split z8_112 (range_split z8_128 z8_144)) (range_split (range_split z8_160 z8_176) (range_split z8_192 z8_208)))) (range_split (range_split (range_split z8_224 (range_split z8_240 z8_256)) (range_split (range_split z8_272 z8_288) (range_split z8_304 z8_320))) (range_split (range_split z8_336 (range_split z8_352 z8_368)) (range_split (range_split z8_384 z8_400) (range_split z8_416 z8_432)))))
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

def target (x : Fin 7 → Bool) : Bool := (340282366920937012756076191004850388992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [6, 2]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [2, 0]⟩, ⟨.and, [6, 11]⟩, ⟨.or, [12, 3]⟩, ⟨.and, [4, 13]⟩, ⟨.or, [10, 14]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [15, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_100860__k11_aux

theorem PEqualNP.Outside.V_meta_100860__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920937012756076191004850388992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920937012756076191004850388992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_100860__k11_aux.upper, PEqualNP.Outside.V_meta_100860__k11_aux.lower⟩
