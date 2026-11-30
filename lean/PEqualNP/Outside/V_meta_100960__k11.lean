import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_100960__k11_aux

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

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffccccccff000000aa00000000000000ffccccccff000000aa00000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfff0a000ff00a000faf0000000000000fff0a000ff00a000faf0000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffcccccff000000f0f0000000000000fffcccccff000000f0f0000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffcecccff00a000faf0000000000000fffcecccff00a000faf0000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_123
def pairsG : List (Nat × Nat) := [(24, 88), (25, 57), (25, 89), (26, 90), (27, 59), (27, 91), (34, 98), (35, 99), (41, 57), (42, 106), (43, 59), (43, 107), (49, 57), (50, 114), (51, 59), (51, 115), (56, 57), (56, 120), (58, 59), (58, 122), (66, 98), (67, 99), (72, 88), (73, 89), (74, 90), (74, 106), (75, 91), (75, 107), (80, 88), (81, 89), (82, 90), (82, 114), (83, 91), (83, 115), (96, 98), (97, 99), (104, 106), (104, 120), (105, 107), (105, 121), (112, 114), (112, 120), (113, 115), (113, 121)]
def r1sG : List Nat := [24, 25, 25, 26, 27, 27, 34, 35, 41, 42, 43, 43, 49, 50, 51, 51, 56, 56, 58, 58, 66, 67, 72, 73, 74, 74, 75, 75, 80, 81, 82, 82, 83, 83, 96, 97, 104, 104, 105, 105, 112, 112, 113, 113]
def r2sG : List Nat := [88, 57, 89, 90, 59, 91, 98, 99, 57, 106, 59, 107, 57, 114, 59, 115, 57, 120, 59, 122, 98, 99, 88, 89, 90, 106, 91, 107, 88, 89, 90, 114, 91, 115, 98, 99, 106, 120, 107, 121, 114, 120, 115, 121]
def mpG : Nat := 0xfffffffffff
def pool6G : List Nat := [82580061381208, 82648512419938, 47396228847673]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf224e3d8
  | 6, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f00000f0f00000f0f00000f0f0000f000f000f000f000f000f000f000f00f0f0f0f000000000f0f0f0f00000000f0000000f0000000f0000000f000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ca0a0a0a0a0a0a0a0a0a0a0a0a0a0a0af0f0f0f0f0f0f0f0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x26a886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf03f00ff03f0f00fcf0f3fffc000fffc0000000f003f003cf3ceef8ccb2ca0ddb6ffffff00000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfa3f5cff53faf17fcf5f3fffe8a3fffd2aa175cf553f55fcf3ceef8ccb2ca5ddb6ffffffaaaed
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 44 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 44 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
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
  scr dom_123 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_123 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_123 roots_123 goal_123 7 := by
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

theorem low_123 : Lower dom_123 roots_123 goal_123 7 := S_123.noCircuit

namespace S_125
def pairsG : List (Nat × Nat) := [(13, 77), (20, 52), (21, 53), (24, 88), (25, 57), (25, 89), (28, 60), (28, 92), (29, 61), (29, 93), (36, 52), (37, 53), (41, 57), (44, 60), (45, 61), (45, 109), (48, 52), (49, 53), (49, 57), (56, 57), (56, 60), (56, 120), (69, 77), (72, 88), (73, 77), (73, 89), (76, 77), (76, 92), (80, 88), (81, 89), (84, 92), (84, 116), (85, 93), (85, 117), (100, 116), (101, 109), (101, 117), (104, 120), (105, 109), (105, 121), (108, 109), (108, 124), (112, 116), (112, 120), (113, 117), (113, 121)]
def r1sG : List Nat := [13, 20, 21, 24, 25, 25, 28, 28, 29, 29, 36, 37, 41, 44, 45, 45, 48, 49, 49, 56, 56, 56, 69, 72, 73, 73, 76, 76, 80, 81, 84, 84, 85, 85, 100, 101, 101, 104, 105, 105, 108, 108, 112, 112, 113, 113]
def r2sG : List Nat := [77, 52, 53, 88, 57, 89, 60, 92, 61, 93, 52, 53, 57, 60, 61, 109, 52, 53, 57, 57, 60, 120, 77, 88, 77, 89, 77, 92, 88, 89, 92, 116, 93, 117, 116, 109, 117, 120, 109, 121, 109, 124, 116, 120, 117, 121]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [124439854143540, 124370799834169]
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
  | 0, 0 => 0xfff000fff003c03f03f03fe0f803ee3cfe431fcc40efc7c36c8d1b6cd7fffffc00000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffa00fff55beb7fabf7ffeafa5fff3cfe575fcd53efc7c76c9d3b6cd7fffffe082a9
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 46 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 46 (i % 8)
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
def pairsG : List (Nat × Nat) := [(20, 52), (22, 54), (24, 88), (26, 90), (28, 60), (28, 92), (30, 62), (30, 94), (34, 98), (36, 52), (38, 54), (38, 102), (42, 106), (44, 60), (46, 62), (46, 110), (48, 52), (50, 54), (50, 114), (56, 60), (56, 120), (58, 62), (58, 122), (66, 98), (70, 102), (72, 88), (74, 90), (74, 106), (76, 92), (78, 94), (78, 110), (80, 88), (82, 90), (82, 114), (84, 92), (84, 116), (86, 94), (86, 118), (96, 98), (100, 102), (100, 116), (104, 106), (104, 120), (108, 110), (108, 124), (112, 114), (112, 116), (112, 120)]
def r1sG : List Nat := [20, 22, 24, 26, 28, 28, 30, 30, 34, 36, 38, 38, 42, 44, 46, 46, 48, 50, 50, 56, 56, 58, 58, 66, 70, 72, 74, 74, 76, 78, 78, 80, 82, 82, 84, 84, 86, 86, 96, 100, 100, 104, 104, 108, 108, 112, 112, 112]
def r2sG : List Nat := [52, 54, 88, 90, 60, 92, 62, 94, 98, 52, 54, 102, 106, 60, 62, 110, 52, 54, 114, 60, 120, 62, 122, 98, 102, 88, 90, 106, 92, 94, 110, 88, 90, 114, 92, 116, 94, 118, 98, 102, 116, 106, 120, 110, 124, 114, 116, 120]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [50707698964532, 85891534173272, 85959984559202]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x2aaaaaaa800000002aaaaaaa8000000055550000555500005555000055550000aa00aa00aa00aa00aa00aa00aa00aa0141414141414141414141414141414142222222222222222222222222222222255555555555555550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc0007fff00e03f807f00ff1e007e78f0fc19bc7100eef300336de6ddcaffffff800000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffea49ffff53f53fb67f66ff9e15fe78f0fc59bc712beef32af36de6ddcaffffffd499ac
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_126 == dom_126) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 7 := by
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

theorem low_126 : Lower dom_126 roots_126 goal_126 7 := S_126.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(13, 77), (15, 79), (20, 52), (21, 53), (22, 54), (23, 55), (24, 88), (25, 57), (25, 89), (26, 90), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (34, 98), (35, 99), (36, 52), (37, 53), (38, 54), (38, 102), (39, 55), (39, 103), (41, 57), (42, 106), (43, 59), (43, 107), (44, 60), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 52), (49, 53), (49, 57), (50, 54), (50, 114), (51, 55), (51, 59), (51, 115), (56, 57), (56, 60), (56, 120), (58, 59), (58, 62), (58, 122), (66, 98), (67, 99), (69, 77), (70, 102), (71, 79), (71, 103), (72, 88), (73, 77), (73, 89), (74, 90), (74, 106), (75, 79), (75, 91), (75, 107), (76, 77), (76, 92), (78, 79), (78, 94), (78, 110), (80, 88), (81, 89), (82, 90), (82, 114), (83, 91), (83, 115), (84, 92), (84, 116), (85, 93), (85, 117), (86, 94), (86, 118), (87, 95), (87, 119), (96, 98), (97, 99), (100, 102), (100, 116), (101, 103), (101, 109), (101, 117), (104, 106), (104, 120), (105, 107), (105, 109), (105, 121), (108, 109), (108, 110), (108, 124), (112, 114), (112, 116), (112, 120), (113, 115), (113, 117), (113, 121)]
def r1sG : List Nat := [13, 15, 20, 21, 22, 23, 24, 25, 25, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 34, 35, 36, 37, 38, 38, 39, 39, 41, 42, 43, 43, 44, 45, 45, 46, 46, 47, 47, 48, 49, 49, 50, 50, 51, 51, 51, 56, 56, 56, 58, 58, 58, 66, 67, 69, 70, 71, 71, 72, 73, 73, 74, 74, 75, 75, 75, 76, 76, 78, 78, 78, 80, 81, 82, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 96, 97, 100, 100, 101, 101, 101, 104, 104, 105, 105, 105, 108, 108, 108, 112, 112, 112, 113, 113, 113]
def r2sG : List Nat := [77, 79, 52, 53, 54, 55, 88, 57, 89, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 98, 99, 52, 53, 54, 102, 55, 103, 57, 106, 59, 107, 60, 61, 109, 62, 110, 63, 111, 52, 53, 57, 54, 114, 55, 59, 115, 57, 60, 120, 59, 62, 122, 98, 99, 77, 102, 79, 103, 88, 77, 89, 90, 106, 79, 91, 107, 77, 92, 79, 94, 110, 88, 89, 90, 114, 91, 115, 92, 116, 93, 117, 94, 118, 95, 119, 98, 99, 102, 116, 103, 109, 117, 106, 120, 107, 109, 121, 109, 110, 124, 114, 116, 120, 115, 117, 121]
def mpG : Nat := 0x7ffffffffffffffffffffffffff
def pool6G : List Nat := [82580129789016, 86085006341197, 56209702401081, 49603891847732, 85891549575512, 124680372312116, 95859900234082, 93583901942360, 82713272476248, 61694173733684, 82597494928461, 51811455227961, 50707648698676, 56450020429108, 86137268679768, 51811505822772, 95859900953698, 82838935843917, 82580061381208, 62037771767092]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 2
  | 6 => 127
  | 7 => 1264
  | 8 => 1049
  | 9 => 60
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xa9df6b9045ee4b51
  | 6, 0 => 0x890e09fe836b2d9e8253d980821f2287817a4e9f7ef4bc1e7e7e89fa79c0850c79670ed578e1058f789afcba723fdf1a7009635a6e7e028a6747b99c65dbb60563cf6936612d65e960ccbe3a601bba91601150b35f3019fd5e0cd01e5ab6fbef59bfba9c5997217e594311d4591270ca56654e8f546cde84538e8b234dd36cce4d94b7174a722e714a219f0048d8159447022a4746afa9ab4390367042b73f0b3dca5a8c3ac814093ab1c22137681ecc3701c37130d6b87e2c0da28f2c0753bf2841108f232f8d6f20ffd96e194644c417f6bf5a16ee493b11cc76e70e387ba30d5c4e980afd6ddb07a130430549c06c0519f6b404becb9e03eb20ac01c6b552
  | 6, 1 => 0xfed3f6a6fa830bc2f6e2e917f5d78a13f490ecd5ee8b5526ed265bceeb10593eeaaa0442e8dffbfae7ac0757e704dad0e5a9c753e5437257e0a272b6df4548b4dd418858db677a5bdacd898fd9419791d233bf37d195ad5cd12d4ba0d11f36b1c9439cb4c8a01c90c88c9f43c82c2ed6c6e971cec57362dbc405e489c2e70a09c1578a01c11ed75ac0799cbdc001035db9f81189b96108cfb9172830b89da518b7ede1d0b795d588b5c54178b3d276a7b1c02771aee7d4c8adf4fb33ace018afaa8ffddca7659d22a56256889c2076fd99c75a939476ea1390dcba278ea65f828e22395b8cf978fa8cdb9e198c9b60248b72df238a3b499b89997383
  | 7, 0 => 0xc52c6710bda75390bd97f010bc71b850b9faaee0b5267ab0b37ca880ad222a80a8910280a6e173a0a448bfe0a43a2c80a35e04f0a16031a0a03363809bd396809af755a0998f67109928d3a098f4acd09717e6809380fd4090bc32608ff05a508ec05ad08c240fe089a90f10891d3ec0877477e080ed28007b3f6a507778738076ca8b507689f95072f7f9a06eb5efe06e6a5af06931115067fba6506702c4b061fa53005d95f52053fd13904efe59204d04f7504c274a2044817e303b66013038ed979038c13ee0346024902d6b59702af43b6023627df0210f54d01d9bbc601c8edaf01c0a2e7012c01f6010f314d00ef0bbb00e3454100bd3370008cadbf
  | 7, 1 => 0x1b6db82a1b56186d1ae869901aa030a61a8ed1bd1a8af6b41a1c587a19f6988819edad7f195324bb1935201219011df91874ded0182592c01815c0da17f3691517e67a60179f56e0178e88c91776e90c17756428175808f01720c066168b6466166030cc165ad6cc165248d915e7beba15e1007b1557faf414e9bf2214a2713214929691146ac20b1424bc5813db80c413cca60e138e48961385109f137d159a1339c75f1297dbf812373fbc1217d218120d0f3e11a581a2110d860010ffcc9c10c2f5051063ffc61012983e0ffd77280ff63e310fec53740f4dab8f0e7231730e6fa2b50e41ea2f0e150fb00d7142740d314a0d0d1cb5990ccb350e0ca67d53
  | 7, 2 => 0x259602d1254d36b025490c78250a137524a7126b249ed5922465667b23dab2aa23daaaca23daa7b4231151c222f80cc922ee679722ee04ba22d119492291958e2290d028227764612271615e22508b8921fdaa3a21b89a862180fbc1214a7dcd21330ddb20d44a1520cf6a4720b904b820ae554020a9d5a3208cfc252086e9f02078117a205b4efb204a08292014f6c6200418631fdd55ed1fa05fb21f4709081ed15e401ec9a6f71e6fda161e4bb9171e42d59d1e2ef8a01e14bd7d1df8bd821debdb6e1d48f2521cf51ab41ceaccc41cd9d5571cbc460c1caf01861cadccc41c8e841f1c71e4881c355ec21c1b4f211c0da5871bf5e1041be5404a1baa94c3
  | 7, 3 => 0x2f996bda2f96fda92f8cd8d72f4f3ae72f45eb3b2f3605002f2ce4cc2efc0c8a2ea2529b2e4893422e2d98992e1b1a982dfeff862df7d7e62dd1e7c02dcef4e22d8fa4172d7716ed2d62ead42d3aff422cf0b8ef2cc663a72c76e7bc2c5210522c46766c2b92157d2b895bc02b7c66cd2b6264c42b57d14a2b4fb9e82b2ee6b12b2caffd2ae907422a9d14172a994cca2a7509e22a6230c029e34875293cc1c128fb3b4428e7344628b48a2f28a985ec28727a44285c4dd92829122c2822d25f28181b2a27c49a3a278b7ca52773b8db277030e42757fe68274327e326bde4b6268b58172688cd3c267858ab265d765726332fcf2604191425c807b925a9658c
  | 7, 4 => 0x3bdd40a63b8dcaae3b7d12d03b614e5e3b56b80b3af7f12a3a12801f39f0b0df39c3ebeb395d73d2393e2975390fc92638b4604b38460891381e1c90377e35a036c2c61036b585e236ae2358367e9fd2366f70bd365c1b033652973f364a85543649fda2360bb4e535d2ac593580e82b356bab40352a871634f5a8ff34b1ebf2349c32e3347febe233fed9d133af252d33a2557d3352c3963315346132efd1de3293c93d328181fc327dfa05325fc72432574ada3233e70f31fa49f931b11721318250eb311bb38730f8a76830ea050630e893b330c1874830be633530bb4465309341e8307aa7fa3056d5992fce003c2fc5c9d62fc5a7dc2fbed9f72fa77c28
  | 7, 5 => 0x4974c047496638ed495d7fa149597aea494dc8ea494aa0a1492d725749247301491384b748eba98648d1af4748a6f855485aadf048471d16483e998a47f5327947bfe5134776b23b46ccef2a46a7880d4634331746250cd24574402345553f88450e38bb44a83e89446036eb440e2e5c43fe618743f68e9f43ed5e4243ce9078434e2aa4432d4a3a4313e077428bfec141e127b141d1236f41af5a8141665d3f4131d7c84128b858406ff8b6406732c94062af3140383abf3fea01423f61959f3f521db63f0ca2f23ec2225c3e43a00d3df1af803dab0aa53da1925e3d6d90453d3953f53cf239d73cabcc2d3c766e513c58ab683c2e3a943c26095c3c1464d7
  | 7, 6 => 0x56832d6156706fb2566cd1dc563011c755e5f96d55deb7e25584b287556ef3b35566d9d95506e36754ff0d6654c5ed86549072755478e2af5476faa354357bce54323c2253fe502253b74a9a535d1a36533f520a533d8a4952c2d72052bede435283bea75249aa2d5229e09251f3d5ae51bceae6511e7b2550705f9250216f3b50145d9c4fd24aa64fc893494f9dc3754f9b58fd4f56601e4f3dc68f4f3155844f0acf314edfaee24e17f5694e04f6154deb8f024d993b704d5c45354d5727714d00fea84cdeec904cafc42b4c83a5fa4c68bc324c2af7bb4ba183034b96cca04b5bdbda4af7ca634ad8304c4a8dc97d4a77870c4a2528ee49dd75b74982a83a
  | 7, 7 => 0x61a56128612176f4610723526105ed1760b4ef9f60927ba86062d4eb603d677f6039df88602730d05fe8db155fbd65735f57bf115f3019fd5ea479365e253fc65e12bb1c5e0501665de5ef405dd449385d448e255cc698bc5cbda0f15ca815a85c6f06355c5f392f5c5e381e5c37febe5c09abb45bff5dc45bf9ce315beaa7ec5bd7019d5bcd3a2f5bc1c96e5bbae5095bb5aa935bac8a5f5b5bdba75b2f385c5b21f82e5b0e71645af9d14a5ae63bb05a9ac02b5a82492a5a659f515a518d535a3f1ea55a25d20559b96e77596dacc058db0a7458bae34857896fd05785f1eb577cac4657725e5657105f8757070c4f56f8a74456b5173b56b3e7e056a319c9
  | 7, 8 => 0x720aae9771f0a60171ca9ab8713c407e70e818fb70dfdc7e70dab2b370d40c7e70abd6ca709007b3708c04e0705a60a27047e4446fe36aab6fc74e8e6fb564ed6ee49ddb6ed9ebf36e93a4626e295eb96dff6f096def1a866dc3f9396d5cf94d6cf2dada6cf2899a6ce793366c4f90426c3955c36b7f01cc6b47c2456b34f9f16b2975c86b12ba756af397156ac05b686a7750716a5d6d8d6989a0f6697306c76884795d6869785c68631a7e67ba188f6782860067607f7d67506bad66e2dce0669225b2662ec62465f834e665a3f96a653b971b64e7d4c564e4a61b647282f16414c61363a10d95632d2c43631001db62e1516561c56d4a61c4ca0961ba7c19
  | 7, 9 => 0x7f0c73637eeebb767ebd748f7eb5b3787e89b94e7e0913087d58310d7d573e807d475ee27d2177ed7d0a8db37c5e952b7c4de4f57bf5e21c7bf4613e7bc7bc8f7b92d5907b6994847b5f54757b4e4f277b4e07a07b3f20127b2cdee67b2246947b205a2c7b0f8c157b040a5379f31e1879945916794784407911f3f0788830f1786ac26e785591a8781672337806fb3477dab3ce77919002776d562d774daf8576f2570576cf6a3a768628ac76287fba7603029975eb62dc75b65fd375ae762f759330d2758401bd7567283f755e06ef751f57d87516bf6674c31e337480cfe8746f70fc7415c86473e0f2557377417d737288607318b35072fb49e772a06949
  | 7, 10 => 0x8d1a424e8c8f94688c4661908c3351a28c1c911a8b4ec28a8b313f378ac96ee189f3052f89a68d6f898eedb2898c180c896d434e8959ec9e88eb1ddf88ddddb188bb8eed88895147884a06e787ef607b87e6404787bd0df2875cc5a7875bae168754b39086e9adc286d4761386a577988698f625868e9052868b433b8645f25585caad4c85ad787d85ab29b3857a9b8085325e86848f9194847892e484554d61842a2c14840328a083fc51d983bda70983b3d10983af9dc383a1def08395fa128386b1e28322bf5c83134f6282f8317e82af60f18266625e82649a2081ab1ba08168d1ec8159c9f080b0623380761e00806bd0107f7740317f6643967f1603c3
  | 7, 11 => 0x99ffa31e99f0740999d72d4099d39a8b99a96ef699a7df6a998ff080998af3f9993a63059907b8ee98f0df7498d5e95c9886f9ef9876011e981c1dba9805368397e19724979656a297332a1496ec295d96c3850396b6da38965f42d8962e593b960ed42695ec4d4595cf48e894c45f1a94b45690949cb6d393b4f316937bc7e492cbdb9a9236fb1a91d5fadc91d10b019113a2ba910866ae90faa97290f6c0a690f27a0090c20f4b90bc028e903084ac8ff38e718ff1716e8f8fbb278f599bbe8f4736618f212ce38f0d1f5a8ef1d9fd8ec5d16a8ebddac68e51afca8e4e612b8e446f9c8e1d882c8e112fb38de4625f8da15e9c8d4c72af8d391bff8d32f147
  | 7, 12 => 0xa9c70475a999d69aa92d13a9a8dc3fafa7a34756a78f31a8a6f4aca9a6b3d68ea699b8eba6971700a696b787a668c145a659c14ca626a7f1a610798ba5f12649a5ecd2b1a5b70c88a5625688a458f83ba450281ba3cd5518a3120dc9a2feb719a2d4b0bba2d128c4a27a91eba23cb56ba1c4a359a1bba7cca14e09a6a144e972a13bc272a0c97d86a0ba5741a0aa0458a03def91a03607f4a0331f3e9fe9ec669fac8b849f73db939f4636889ef5815a9e7e74ea9e6d2d9b9e522e459e1e2fe69dede79d9dbfc3e49d65f69e9d487c209d1992669d0baa739c542b6c9c115c8e9b0e5f319b0d9c679aff38ec9a9a9c9d9a8db0ae9a552cae9a3e72399a1ae87b
  | 7, 13 => 0xb574d8fab55bb435b5582c3eb537b285b5179399b4b86120b4098ec8b3cdb8f7b38e477eb35d48eab33f8c24b335e757b33107d2b2df2d80b2de4f3db25f9167b21132e4b1d6f7a8b1c24a7fb17be717b151df95b14d5fabb05ddf64b03607c1b00e470fb0040d53aff90b2baff6235bafe89d7eafdf39f1afc067caafa095e0af6debc9af4ca8e9af2f0684aedc33f9ae320383ae27b593adf88a58ade8777fadc0bf04adbefb81ad5ae6cdad5428b2ad49e388ad3007c6ad222919acf5c393ac9d4b7eac65e7a8ac5bd2c7ac52b293ac523555ac2a84c5ac16f3faabc7603fabc4f88bab8d39dcab40e85faafa63baaaf7b587aa5056b2aa1d5a1caa0b4670
  | 7, 14 => 0xc4a1cf13c45af3f8c3d239f0c2dee86bc2589c56c24e5a2fc244f79fc1ef4465c1e6d52bc1d7e97bc1cd4310c18604b2c1609695c0f7b388c0c99b53c0c41093c07bc497c047c27ebfee87bcbf9f4a40bf7ad17dbf4c849dbf3f0888bed23e65be77e811be0edd4dbdaed146bda6d551bd816734bd2c47f6bc5c52a1bc041709bbc864ccbb08f23ebb0557aabace1b3bbaa00935ba7e2584ba4e8a93b966b376b94cd0e8b9375b9fb9344ae2b9113bbdb9012b50b89a4bd5b7ae08a2b7a1f54db78e6097b777c4cfb71603e4b7103733b6fad843b6a0808bb678c9cab6783b91b659775cb5f18713b5f12616b5ece8e1b5d99231b5a4d64fb5a3bbd3b57b861f
  | 7, 15 => 0xd0c9ffecd0563805d02833bad008803ed0070b00cfcce651cfb91ec9cf8088dccf007eb0cefcf6b9cefa377ecec121d0ce98c8f3ce763cc4ce21b05ace143b7dcded8847cdd53e1bcdd1fc9ccd886acdcd679067cd3d5fe9cd2dcdf1ccd5d24dccb0237dccab5ddbcc88d239cc478247cc3dd6abcc057ca9cb9de560cb8cf8d9cb82671bcb7526edcb5fe99bcb214f4fcb03894cc9b8d592c994b0ecc945605bc91f10f5c90df1b9c8c84686c8bc9a67c8bb1e6fc871f6cbc861f688c825cba5c820d431c813aa97c7d6cdfec7ac598cc639282cc61e73d1c5c6048cc5bbbe75c5ba0898c56630fac55a2346c53386e3c53154c8c506b13dc4a55fa2c4a27a40
  | 7, 16 => 0xdbef145fdbbbd8b2dbb46fdbdb8b9fa6db8828b0db57c61adae8fa02dab1a916da78f9f4da706628da222d67da208f12da18e610da17b84ad9ec8cf9d9c529f5d98405e5d969bdaed92f797bd904582ed8c49050d8c02ba6d8b3a6c1d896998dd79fc674d74b9fccd739dc77d72631afd70c6e5bd6e6c563d6cee20ad69e9c4fd69cffafd654ba97d64c5e49d633f60ad63069a2d600ba5dd5fe0f03d5c22955d5669d3bd4fca1f7d4e71ac7d4a27a0dd4a25d6ad4550fcad43ee6d4d42cda16d40d082cd3dcceafd3c8e790d39c51fed3984e2ad2cd0fbfd275bea4d240b5b8d23315a7d202a09cd1e0950bd1d9204fd1b12bfdd140a754d0e5cc5ed0e5aa67
  | 7, 17 => 0xea010cc7e9d2a346e965b42be95de944e8bdf12de8b96856e8975068e7e1bd1ee7ce666ee776c717e74bdd42e668c321e603d098e5fb1fdbe5d3c32de592816be575d4bfe53031e4e4fa7372e4f43369e4d3fea7e4cb9d88e485ba91e411372be3d9d697e36cade1e330be7de2a40986e243d4c0e2269ec9e1e899f6e1db59c8e1d7d1d1e16b748fe163807ae13de105e123dac1e0f8803fe02ea024e01c9ac7dfdd4bbcdfc005fcdfb0ad65df7e4a35df75648adf358e02deea97d0dede61eadebf7683de635fcdde50faa1de1a2cf5de096a95dda7b50cdd99ddf7dd8c6fafdd749ccbdd455094dd1950dedd191330dc9f5b07dc9a3549dc203b73dc198727
  | 7, 18 => 0xf4d3bca8f4cad83af4c76597f4a87c20f494a606f48dc47df4737d4cf3e928d1f380d692f3412ecff33ec79ef3340a00f2c866d9f2a5904bf28e22a6f264f621f25e5fc3f256d183f25253aef1ee5b8bf1e5d68df0eb88a8f0c94cbff0befecff0b3f493f0b138d6f0af8180f0980234f040f900efc2b789efb97255ef5f6388ef5ca711ef189e53ef005496ee9f484bee667abeee5c41c7ee587d50ee10966dee0f2c2aedc280a3edb1d2a7ed853575ed36b700ed2790bbed0991efecfb6a2aecc76811ec1a5c24ec1a55b1ebfda99aebcdba36eb7388ebeb50b2f4eb477ce2eb1ba777eb10593eeaf3ab7deab89a10ea86bbddea72a264ea5ac554ea267ae4
  | 7, 19 => 0xffd52eb8fed01455fe8e9fb3fe3e28e3fd9c6aa0fd70ca7afd3b8b21fc792c06fc6a6169fc5978d2fc38c45cfbdf11d5fb9fd784fb8547f4fb71f144fb44f4a7fb3a3182fb33ed66fb0291e7faa06856fa7ade33fa6d2ca9fa51a22ffa0eb0fffa009b7ef9c1622cf992519bf9573119f95211d0f926833ff8bf6ecff8b68fc1f8aa079bf85763bff7c4f1aef7aedcd5f7ae3510f7a652a3f7a0f4e2f766e720f75b0221f6be1b59f6a6a6fdf6787feaf6650233f65173b6f5ef30d3f55246ce
  | 8, 0 => 0xf0eb80d0ebf39420e5a47ce0dcb36fc0dadfa5a0d3268a60d1f0d050cd5cba30ca67d530c96cc030c8c6ab90c7be21b0c773f860c5d09e50c51f0e90c3965cf0bfe0a830b0609310ab35a530a944c7d0a7c280e0a7b81a90a79ceff0a6e173a0a39349c0a332f510a1fa6d609de22d109b19a350958a75709362f25092d7b59090539cd08f35af2084ce464082f42f207c4f17b078c230207778738074f5184072f7f9a06eb5efe069910f8068a02260542e9eb05133d1404f8aa7204c06354039fa6b50335e21d030b9f2e02c61e3b029f3d030225911702211b0c0207384501dbcf08012c952501203cb5011ae94c00ddf2a300cfb35b0028e6e600274461
  | 8, 1 => 0x2073dbac204a082920413c611f6c42e51f598dcd1f521a9e1f233dd11f1de2f31e1f0c7f1d6cc1251d48f2521d29cf891d12c60c1cf51ab41cca14431cb620801c4f9d401c429a3b1bfa5e071b7a5e6c1afe2ed51ac0a6871a8a871e1a69146e1a3c9bce19d9378519cec22119adf713194af0fa191da05119056fde18d249fc17beeb92179e9253168f19c115ecdf7b15c9f8f41526407d14e4c6381472a59a143b447a13e03d4013d5d67113b9b2991398ef50137f559c13741cbf13172ba712afea601297dbf812859ef0127e0843120d0f3e12034bf411f2fca411aa665d11a74fbc1134d98b10fb98ac10cf47f7100673930fd78a7a0fc3b1df0f5b4b4d
  | 8, 2 => 0x2ecb0af82e8161812e5ad0f42e4d59812de250752dc2dfc42d9c2f0a2d8fa4172d85324f2c75d4d22c6412602c54b4db2c1b908a2c07c3d52b7606152b6edaf12b6276682b61d0852b57d14a2b1fd4852adb030f2a92cbe42a709c152a4383fa2a23fcd82a134ad929cf964b29c1469029bd37e2299e18fb2993b03c29488055292cd5a028e43b1e28d33cda28c93b4a28c7ba9327b71d742795f4ba2788a41f2770017726bb1858263c19f42629e4ba2617efd52603f20d25b09a14254a64ef252c39f925050bbd24bbdf5924582c84242898c82406283b23d66c0123c8f7f1224ab55922406769213adaef211ed87820e76f1520d53b2f20d44a15209f6777
  | 8, 3 => 0x3e70b6583dd5d1c13dc259163db6d5af3d6e44253d64d1663d421e443ceb48163c82caf53c5a87423c1a0eb13bef7fd43b6409d33ac240543ab903833a4adc8f39b9f00639b5888339a231d33958a0f3394fb8b4392c4c5d38e1339038b59803386f3fd637db8c59379bce5137839df33758d8c136c21e2336b8da2f36703f8936650291360b263135d682b2351f28e73517af4534f241283415ef49340a2dc333fa8a6f33af252d3380ffa73320e7c332f7a626326090e2321af598320ae77e31e4c1ee31caa44b31b1172131a90883316461b0315b8c383157935130f8a76830ef0df930be6335309341e82fa0f73f2f407caf2efa42272ee480802ed6cecf
  | 8, 4 => 0x4ef8d9b44eca5aec4ea4dd984d8b8bdc4d654bd94d625a1e4d1f0d0a4c976bcf4c197ce34beff0934b8bd0864b7de2204a3e12424a0329c54982a83a4979bcf24974c04748c49ed048812873487a726248729a87485d335648262bfc4824f9f147fa03ff47b97a1f47aa8650479eb2bf4747e7a84729fcca4719203d46a7880d467d24f34674aa7a466ebc01465f8381462e36a1460f7327454ab35b451c491b44cc331244a1f9124464ac9d4328eb01431145a44273a13c426ce2424210a9cf41f729fd41bedf3841a5e610416b83fa41579f7d4129e34b41082a1640bb7374404f1c0b404bf1993f6bf1183f3c68383f2f8ff33eaffdf93ea9d6383e8e344a
  | 8, 5 => 0x5e7a48b85e76f40d5e46c38d5e10b92b5dfdfb1f5df503545df314645d220a4f5cf92bd15cd9d4965ccd19515c99a7b05c5f392f5c4f4d0e5c09abb45bd7019d5b642e405b4549cd5b104e755b03cc9f5b0107145abc8ed05ab1743c5aa50f235a659f515a3189ca5a126cd75a04d7e258d9d41758afec955843cc1457897d185709eed656e8bb2356cab36256bc14ea55b56957555817c954faa4b6548865cf547a381d53f2a6e153af9a6d53a138d5536d36bc52ffcd5b52f4ce4052d9dbb352c7434052c2d7205288adbf528778155259d3f65214412e51e8ca4851b693ab5184b1505146eedb50a4bc874fd860234fb656414f47666b4f3dc68f4f23b3f5
  | 8, 6 => 0x6ce1db266ccba2d86c7230226c6fb5386c53776b6c3fb0cc6c2af9786c21c35c6be59fe46bdfc9916bc50eb06ba28d866b6945db6aad1ab56aa6156169a020e96990f250698745fb696c7d4d6905f1de68cac95767c38335670c27f966a00faf66963696668492776633c4bb661c891c65a9e55465a3f96a65a07173658d4dec6589e6d0657e3cb1653f8376650d018564ea79b1648b31c7642c250c640b0b2163edca6b63e0daa363c0dad363794d07632cf89862e4a82462e151656256236e623d59bb61c4ca0961aab76f619d587e615fcb7161437d3a612176f4611f4c9560de9ed75ffebdc45fe8db155faa0f485f42f66a5f0070025ed814615ec4e522
  | 8, 7 => 0x7b6994847b560a617b4f81ea7b34b1e67b0689127b0410d47a915ed17a7d51517a72d5957a4a86af79eed83c79eac4a479d6d6de796de2c77947844078bbf1df789c2ad678684b4e781bbe887806fb347761408c775fe21d7703944876f5200b768084537656ba3b7610422375ae762f75a33844757993917546e97a7506df3b744b2fc67433b9e77432ac4a741e585273f2d57473d6544573c806ee739aba4d72f0848b723112c2722f1a60716e180b712eded37124643071219ea570c409cc709f29e0709007b36ffb47d66ff842d26fe72bac6efb5b9c6ecbe70b6e9f6f316e6019a66def1a866deb298d6ddf9bf86ddf391b6dc9ac696db13d6a6d7021b1
  | 8, 8 => 0x8a59084f8a31c07589e55ab8891d8b73890870db88895147887fc3178836d17687d44ae6878f7c008754b390873e4523873abcfc873a781286b12f5d869920c38679d8ee866a8faf863e8dca85e9baae85618e7784c7ef0684a4eb09848e733984833e2e84554d618379858d8335bccb8319792382bdd06b82912c538245fc6c81a96b4a81825f16817a4a4980f8674380bf2f29808328c380761e00805cdfa18059a252800163fe7fe33ba27fd0a08c7f4e6f717f3218677f07cb617eb1fcf27e66cd0b7e439ce07e29b6107e29734e7e1a41d17dbe67387cd1c3137c9d6db97c5139427c35fc257bf5a68f7be7163e7be224367be06ce07ba151157b71e460
  | 8, 9 => 0x99563c299953801d98a02c339856c76d980b9786973ed5bb971d1063971b78fa971576b396f806e596bfd52d961097e395f6170295beaa369575775e9462b9ff943c37c093ef512a93b4f316936e5d7d92e0a5cc92b76c1d925f47ca924c0e4492271bc392251e76920cf37f9176e311916cbbed913ca0a890f3b9b090ca03d590bdf75290bb5efa904481bd9016997d8fd5b8278fac9e2b8f7e85b78f0d1f5a8ebfc4d98ebcff4e8e51afca8e446f9c8e2a5d028d9263128d8d8c8c8d7d2b808d7050208d6196138cf9d90f8cf5db518ca08ee28bfe1f158bf9ac1f8bf8ef468bd5dd3d8b44b64e8b313f378af699a08af104c38addefd28abc432d8a80765f
  | 8, 10 => 0xa9dcb0daa9167427a87d0737a854886da850758ba8249728a7d86a90a7d6ccb2a7b45779a7a34756a7451c10a7325707a729c84aa707e295a6ca2c42a6c36e48a69ea38aa699b8eba641cd3da6132c8fa5b90342a5979a20a54897d8a51d260fa5131d6fa4b1058ea3bc95ada3a5a005a2dc573ea2856c09a22ad984a1f93924a1227608a11191f4a0cdf1f5a0996627a0580e3aa02f27bea01ea3699fdffdca9f9d36f59f7083209eb0b8559e7fde839e57715f9e3da5289e2ebeaa9ddc40279d99e6009d7dd3be9d74f3089d5b548d9d4346a79cc887c49c702a6a9b2729919af4a6149ac5a49b9a6fb1559a24df759a1ae87b99f3538199e605dd9980045f
  | 8, 11 => 0xb9797ea2b94a71c2b9344ae2b917cd8fb91526ddb8acea46b8a6039ab7f3667ab77b7096b777c4cfb7304f88b6e81122b6c6f64cb6b9fdb8b6b87180b6ad522db574d8fab54ee1f2b5416367b3a73663b398956eb38e477eb38388a0b36f1e86b359fd8cb3294770b2f97e81b2eae545b288bb04b2840b19b270e6dfb21132e4b1c7f7b8b1b9b89cb1835a13b12b8a76b0ba412eafe6373aafb0ccd5af18598aaedf1bd4ae42d19aae320383ae0204a9adeac070adb40031ad3efc7bacf5c393ac857047ac6a2aeaac0707d9ac040c56ac03c689aba938e9aba72f48ab8d39dcab8343f3ab623f55ab5143c1ab31a285aae6729eaaab0016aa8f5ebaaa83b7fa
  | 8, 12 => 0xca6f605dca247a61c9c2ec3ac95ae30ec93813c2c88e04d1c8056c20c7d6cdfec7bf2e41c7a1eb60c78ef939c74fc98cc749d4ecc712a95cc665ab70c65c11b6c5abd254c57e8c6bc56e85b2c4fea445c4c3a943c401c7bcc3de79fcc397ce49c3951c46c35c2706c31a71ffc2f82f95c25b793ec24a4dcbc2054b3fc1c961a3c1c7c6d9c1a17268c1905420c13ca045c1162fb5c0b1d38bc05ae385c01f313fc007f3c7bf604b5fbe91cc00be9151c1be46a967be3cff8dbe33af47be137c31bdadf2e6bd919daabd29a123bceb6dddbca76cc7bc61b383bbec2fc5bbe65413bb73ec4ebaf6b536bac7e909ba7e2584ba6412eaba5dd02cba0d321fb9b6b765
  | 8, 13 => 0xd96314cbd92f797bd8bf007fd8a058a1d886ad6cd866e599d7a55292d76b586dd7575791d744e4e4d70629ebd6d9413cd64c5e49d5a17579d56e1b5dd54d50f2d544fd3ed4f48d21d4e71ac7d4a43cbbd4950c5cd46d5c29d4555e61d4289873d4029aa7d3dcceafd3c2bc15d3770f2dd3261dd9d303e22ad2ef6187d2ef3c3dd2e7ae7fd292fa8ed220727dd2093797d170931fd134612bd0cad57cd0a58c92d08ef8b3cfe6bf07cf7e006acf2bfc21cee4c0d7ce88a557ce21b05acdfdc547cd75390ecd3d5fe9cd2c68a3cd221a8ccd12eb77ccf611f9cc498e70cbc2a3a1cb9ed109cb644391cb56f0a8cb4cccc0cb0bf4d2cacc134fcaada87dcaa8a944
  | 8, 14 => 0xe8975068e815afe5e7b46f4be7a23e5ee7919837e7484ecae6dd75bfe6c9add1e6b6c017e6666fb2e646e807e60659a2e5ca1755e5b9d19ce5b3348ae548998ee5439b84e4fa4eb6e4f1973be4ee52bee48b24f7e4491768e3e7eb29e3db6be9e39c45fae2b31bb3e2699555e1daa23be1b418c1e145aa89e11b01c6e052c65fe02ff8c6e0183b01dffc3c88dff6d8e6dfdc66f4df995cf2df7e4a35df752a01df632782df333469df3041e7deea97d0ded08536dec9a6b6de635fcdde2301cdde1a2cf5ddcd7784dd836026dd2676c2dcdb46dbdcae7700dba8f6f6db9cc1d4db22e5a3db1f1e4fdb1011a3dab1a916da67937eda3e4308da3bba91d980a4da
  | 8, 15 => 0xf9305a69f891dd94f886cad6f8213c27f81e769cf7e6f7f4f7cc7253f7c4f1aef7705476f6ba45b7f6b1a46cf65a6128f649ea54f5fca222f5d284e5f589f083f50052a3f4ea3e47f4e5aef1f4a87c20f43ab31cf42190f3f3f7ad9df39a63bcf2d80fa1f2d2750bf2becd6af29d48ebf28e22a6f2806609f2721ab8f2301733f1b3c92ff16dda4df1585dc2f1551f9cf0fd7c3cf0fa02bdf0ca0198f0c94cbff09436cef07ed1b1ef8f5aa1ef83ac5cef602a22ef56e089ef463ff4ee9ef714ee43f5cfee40ed3bed4cb68cec628b55ec4d3744ec49cb77ec02065ceb9a0147eb6e52dfea5ac554e9c11186e9b0e5b2e98d012ee98519f3e955a311e90c618a
  | 8, 16 => 0xffdc5800ffa59132ff42f187ff27f417ff11ddb5fea82cddfe2600bafe1aa226fe02d276fdcbb131fdae81a5fcfd74c7fc959272fc481500fbdf11d5fbd7cab9fbb7c077fba678c4fb8c9ad2fb7f6cb6fb692170fb443382faea3f8cfa3b72c5fa15893b
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f4ea3e47f1b3c92fe0183b01dec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2c2f82f95be137c31b777c4cfb398956eb2f317faac905a35aa83b7faaa179779a31aba40a11191f49222e770904481bd85e9baae7be7163e7b9511f56aa615616992b6f763e0daa35e7a48b85c4f4d0e586cdc5d4d8b8bdc475dbbe84328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf12402a92cbe425b09a14227957f719d9378515d5932113753dcd12859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfff00000fff00000fff00000fff00000f000f000f000f000f000f000f000f000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffff000000000000ffff000000000000ffccccccff000000ffccccccff000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0aa00aa00aa00aa00aa00aa00aa00aa00ffffffffffffffff0000000000000000
  | 0, 1 => 0xffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000cc33cc33cc33cc33cc33cc33cc33cc33ffff0000ffff0000ffff000000000000ff00ff00ff00ff00ff00ff0000000000ccccccccccccccccccccccccccccccccffffffff000000000000000000000000fffccccc00000000fffccccc00000000
  | 0, 2 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fff000000ff000000ff000000ff000000f0f0f000f0f0f000f0f0f000f0f0f000aaaaaa00aaaaaa00aaaaaa00aaaaaa00ff00ff00ff00ff00ff00ff00ff00ff00ff00aa00ff00aa00ff00aa00ff00aa00f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0aaaa0000aaaa0000aaaa0000aaaa0000
  | 0, 3 => 0xcccccccccccccccc8800880088008800ff00ff00ff00ff000000000000000000f0f0f0f0f0f0f0f0f0f0f0f000000000cccccccccccccccc00000000000000000000ffff0000ffff0000ffff0000ffffff00f000ff00f000ff00f000ff00f000f0f00000f0f00000f0f00000f0f00000ff00aa00ff00aa00aa00aa00aa00aa00
  | 0, 4 => 0xaaaaaaaaaaaaaaaa0000000000000000ffff0000ffff00000000ffff0000ffffaa55aa55aa55aa55aa55aa55aa55aa55a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a555555555555555555555555555555555aaaaaaaaaaaaaaaaaaaaaaaa0000000000000000ffffffff00000000ffffffffff00ff0000ff00ffff00ff0000ff00ff
  | 0, 5 => 0xffffcccc00000000ffffcccc00000000ffcc0000ffcc0000ffcc0000ffcc0000ffff0000ff000000ffff000000000000cccccccc00000000cccccccc0000000033333333333333333333333333333333fffcccccfffcccccfffcccccfffcccccff00ff00ff00ff00aa00aa00aa00aa00cccccccccccccccc8888888888888888
  | 0, 6 => 0xff0fff00ff0fff00ff0fff00ff0fff0000000000000000ffffffffffffffff00ff00ff00ff00ffff00ff00ff00ff00f0f0f0f00f0f0f0ff0f0f0f00f0f0f0fff00cc00ff00cc00ff00cc00ff00cc00ffccffccffccffcc0000000000000000ffccffccff00ff000000000000000000cccccccc000000000000000000000000
  | 0, 7 => 0xff00aa00ff00aa00fa00aa00fa00aa00cccccccccccccccccc00cc00cc00cc00aaaaaaaa55555555aaaaaaaa55555555aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aa00a000aa00a000aa00a000aa00a000f0f0f000f000f000f0f0f000f000f00000000000ffffffffffffffff00000000f00ff00ff00ff00ff00ff00ff00ff00f
  | 0, 8 => 0xfafa0000fafa0000fafa0000fafa0000cccc3333cccc3333cccc3333cccc33330000ffffffff00000000ffffffff000055ff55ff55ff55ff55ff55ff55ff55fff0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0cccccccc88888888cccccccc88888888aaaaaaaa00000000aaaaaaaa00000000fff00000ff000000fff00000ff000000
  | 0, 9 => 0xff00ff0000000000ff00ff0000000000f0f0f0f0f000f000f0f0f0f0f000f000ffffffffff00ff000000000000000000aaaaaaaaaaaaaaaaaa00aa00aa00aa0000ff55ff00ff55ff55ff55ff55ff55fffaf0aa00faf0aa00faf0aa00faf0aa00ffff0000ffff0000aaaa0000aaaa0000cc00cc00cc00cc00cc00cc00cc00cc00
  | 0, 10 => 0xffaaffaaffaaffaa0000000000000000f0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffffaaaaaaaaaaaaaaaa5555555555555555000fffff000fffff000fffff000fffffffffffff00000000ffff000000000000ff00ff00ff00ff00ff000000ff000000ffff0000ffff00000000000000000000
  | 0, 11 => 0xf0f0f000f0f0f000f0f00000f0f00000aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0cccccccccccccccc3333333333333333c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3f0f0f0f000000000f0f0f0f000000000aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0ffccccccffccccccffccccccffcccccc00ffffff00ffffff00ffffff00ffffff
  | 0, 12 => 0x3333333333333333ffffffffffffffffccccccccc0c0c0c0ccccccccc0c0c0c0cccccccc33333333cccccccc33333333f0f0f0f0f0f0f0f0f0f00000f0f00000ffccccccffccccccff000000ff000000999999999999999999999999999999990f0f0fff0f0f0fff0f0f0fff0f0f0fffff00ff00ff00ff0000ff00ff00ff00ff
  | 0, 13 => 0xf0f0a000f0f0a000f0f0a000f0f0a000ffff0000ff000000ffff0000ff000000ffffffff0000000000000000ffffffffffffffffffffffffffff0000ffff0000ff00ff00ff00ff00cc00cc00cc00cc0000ff00ff00ff00fffffffffffffffffff0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f00ffff0000ffff0000ffff0000ffff00
  | 0, 14 => 0xfafafafa00000000fafafafa00000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0aa88aa88aa88aa88aa00aa00aa00aa000000ffff0000ffffffff0000ffff0000aa88aa88aa88aa88aa88aa88aa88aa88aaaaaaaaaaaaaaaaaaaa0000aaaa000000ff00ffff00ff0000ff00ffff00ff00ff0000ffff0000ffff0000ffff0000ff
  | 0, 15 => 0xffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000fcfcccccfcfcccccfcfcccccfcfcccccfffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000000000000ffffffffffffffffffffffff0000000000ff00ff00ff00ff00ff00ff00ff00ffaaaa5555aaaa5555aaaa5555aaaa5555
  | 1, 0 => 0xfff0fff0fff0fff0fff0fff0fff0fff033333333333333332222222222222222fffff0f0fffff0f0fffff0f0fffff0f03333333333333333000000000000000033333333ffffffff33333333ffffffffffffffffffffffffff00ff00ff00ff0033333333000000003333333300000000cccccccccccccccccccccccc00000000
  | 1, 1 => 0xffffaaaaffffaaaaffffaaaaffffaaaaaaaaaaaaafafafafaaaaaaaaafafafafffffaaaaffffaaaaaaaaaaaaaaaaaaaafffffffff0f0f0f0fffffffff0f0f0f0ffffffffff00ff00ffffffffff00ff00ffffffff00000000ffffffff0000ffffaaaaaaaaaa00aa00aaaaaaaaaa00aa00fafaaaaafafaaaaafafaaaaafafaaaaa
  | 1, 2 => 0xaaffaaffaaffaaffaaffaaffaaffaaffccccccccccccccccffffffffccccccccffccffccffccffccff00ff00ff00ff00ccccccccccccccccffffffffffffffff33333333333300003333333333330000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee88888888888888888888888888888888ccccccccffffffffccccccccffffffff
  | 1, 3 => 0xf0f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5ffffffffff00ff00ff00ff00ff00ff0055505550555055505550555055505550ffff0000cccc0000ffff0000cccc0000ffccffccff00ff00ffccffccff00ff00ccccccccffffccccccccccccffffccccccccccccccccccccccccccccfffffffffcfcccccfcfccccc0000000000000000
  | 1, 4 => 0xcccccccccccc0000cccccccccccc000000ff00ff00ff00ff00aa00aa00aa00aa0033003300330033fffffffffffffffffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ffffaa00ffffaa00aa00aa00aa00aa00cccccccceeeeeeeecccccccceeeeeeeeffffcccc00000000ffff000000000000
  | 1, 5 => 0xffffffcc00000000ffffffcc00000000fefefefe00000000fefefefe00000000ccccffffccccffffccccffffccccffff0000cccc0000cccc0000cccc0000cccc00ff00ff00ff00ff00ffffff00ffffff0f0f0f0f0f0f0f0f0f0f0f0f00000000f0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f0
  | 1, 6 => 0xffffffffffffffffffffffffaaffaaffaaffaaffaaaaaaaaaaaaaaaafffffffffffff0f00000000000000000fa00aa00fa00aa00fa00aa00fa00aa00cccccccccc00cc00cccccccccc00cc00ffffff00ffffff00ffffff00ffffff00ffffffffffffffffffff000000000000ff00ff0fff00ff0fff00ff0fff00ff0f
  | 1, 7 => 0xff00ff00ff00ff00ff00cc00ff00cc00ffffffff00000000ffffff00000000000000ffff00ffffff0000ffff00ffffffcccccccccccccccccccc0000cccc0000ffffaaaa00000000ffffaaaa000000000000000000000000ff00ff00ff00ff00ffccffccffccffccffccffccffccffccffff0000ffff00ffffff0000ffff00ff
  | 1, 8 => 0xffffffffff00ff00ffffffff00000000ffffffffffffffff00ff00ff00ff00ffffffccccffffccccffffccccffffcccccccc0000cccc0000cccc0000cccc00000000000000000000ffccffccffccffcc00000000ffff000000000000ffff0000ccccccccffffffff00000000ffffffffffffaaaaffffaaaafafaaaaafafaaaaa
  | 1, 9 => 0xf0f0f0f0f0f0f0f005050505050505050505050505050505fff0fff000000000fff0fff00000000000ff00ff00ff00ff55ff55ff55ff55fff0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f0cccccccccc00cc000000000000000000ffffffffccccccccffffffffcccccccc
  | 1, 10 => 0xffff0000ffff0000fff00000fff00000ccccccccddddddddccccccccddddddddaa00aa00aa00aa00aaaaaaaaaaaaaaaaffffffffffffffffcccccccccccccccc0000ffff0000ff000000ffff0000ff00ffffffffaaaaaaaaffffffffaaaaaaaaff00ff00ff00ff00fffffffffffffffff0f0f0f0f0f0f0f0ffffffffffffffff
  | 1, 11 => 0xffffffffffffffffaa00aa00aa00aa0033333333ffffffff0000000000000000ffffffffffff0000ffffffffffff00000f0f0f0f0f0f0f0f0f0f00000f0f0000fff0fff0ff00ff00fff0fff0ff00ff00aaaaaaaaaaaaaaaaffffffffffffffff0000000000000000aaaaaaaaaaaaaaaaccccccccccccccccc0c0c0c0c0c0c0c0
  | 1, 12 => 0x33333333333333333030303030303030ff00ff00ff00ff00f000f000f000f000ccccccccffccffccccccccccffccffccffaaffaaffaaffaaffaaffaaffaaffaa5500550055005500550055005500550011111111111111111111111111111111555555555050505055555555505050500000ffffffffffff0000ffffffffffff
  | 1, 13 => 0x5555555555005500555555555500550000000000ffffffff0000fffffffffffffff0ff00fff0ff00fff0ff00fff0ff0000005555000055550000555500005555aaffaaaaaaffaaaaaaffaaaaaaffaaaaccccccccccccccccffffccccffffcccc000000000000000000ff00ff00ff00ffcccccccc00000000ffffffff00000000
  | 1, 14 => 0xccccccccccccccccfcfcfcfcfcfcfcfccccccccc00000000cccc000000000000ffffffffffffffffaaaaaaaaaaaaaaaaffffaaaaffffaaaa000000000000000000333333003333330033333300333333ff00ff00ff00ff00fff0fff0fff0fff055555555555555555500550055005500aaffaaffaaaaaaaaaaffaaffaaaaaaaa
  | 1, 15 => 0xcccccccc88008800cccccccc88008800fffffcfc00000000fffffcfc00000000fafafafafafafafafafafafafafafafa00ff00f000ff00f000ff00f000ff00f00000555500005555555555555555555503030303030303030303030303030303ff00fa00ff00fa00ff00fa00ff00fa00ccccccccccccccccccccffffccccffff
  | 2, 0 => 0xcccccccc00000000ffffffffffffffffccccccccccccccccffccffccffccffccaaaaaaaaaaaaaaaaaaffaaffaaffaafffffff0f000000000fffff0f000000000ffffaa00ffffaa00ffffaa00ffffaa00ffffffffffffffff0033003300330033ffff0000ffaa0000ffff0000ffaa000000000000ffffffff00000000ffff0000
  | 2, 1 => 0xccccccccccffccffccccccccccffccff00000000000000005555555555555555ffffffffffaaffaa0000000000000000ffff0000ffff0000ffff0000aaaa0000ffff0000fff00000ffff0000fff00000ffaaffaaffaaffaaaaaaaaaaaaaaaaaaffff0000ffffffffffff0000fffffffffcfcccccf0f00000fcfcccccf0f00000
  | 2, 2 => 0xff00ffffffffffffffffffff00ff00ff00ff00ff55ff55ff55ff55ffff0000ffff0000ffff0000f0f00000ff00ff00ff00f000ff00ff00ff00f00000003333000033330000333300003333fcfcccccfcfcccccf0f00000f0f00000ffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000
  | 2, 3 => 0xff00ff00ff000000ff00ff00ff000000afafafafafafafafaaaaaaaaaaaaaaaaaaaaafafaaaaafafaaaaafafaaaaafafcccccccc0000cccccccccccc0000ccccfffc0000fffc0000fffc0000fffc0000f0f0f0f0a000a000f0f0f0f0a000a00000ff00ffffffffff00ff00ffffffffff00000000ffffcccc00000000ffffcccc
  | 2, 4 => 0xffffeeeeffffeeee0000000000000000ffffccccffff0000ffffccccffff0000ccccccccffffffff0000000000000000ff00ff00ff00ff00ee00ee00ee00ee0000000000000000003333333333333333ccccccccffffffffffffffffffffffffaa88aa88aa00aa00aa88aa88aa00aa00ffff0000ffff0000ffff0000cccc0000
  | 2, 5 => 0xfffff000fffff000fffff000fffff000ffff0000ffff0000ffff0000ff000000ff00ff55ff00ff55ff00ff55ff00ff55ccccccccccccccccccffccffccffccffaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00aaaaaaaa0000aaaaaaaaaaaa0000aaaa
  | 2, 6 => 0xaaaaaaffaaaaaaffaaaaaaffaaaaaaff0f0f0f000f0f0f000f0f0f000f0f0f00aa00aa00aa00aa00aa00aa000000000000ff00aa00ff00aa00ff00aa00ff00aaaaaaaaaaaaaaaaaaaaaaffffaaaaffffff00ff00ff00ff00ff00aa00ff00aa00000000000000000000000000ffffffffcccccccccccccccc00000000cccccccc
  | 2, 7 => 0xffffffffffffffff0000000000ff00ff33333333333333333333000033330000ffffffff00000000ffffaaaa00000000ffffff00ffffff000000000000000000ff00ff00ff00ff00aa000000aa00000000ff00ff00ff00ff00ff00ffffffffffaa00aa00aa00aa00aa000000aa00000000000f0f00000f0f00000f0f00000f0f
  | 2, 8 => 0xffcccccc00000000ffcccccc00000000ffffff0000000000ffffff0000000000ff00f000ff00f000ff000000ff000000ff00ee00ff00ee00ff00ee00ff00ee0033333333333333333300330033003300f0f0f0f0f0fff0fff0f0f0f0f0fff0ff0000fff00000fff00000fff00000fff0ffaaaaaaffaaaaaaffaaaaaaffaaaaaa
  | 2, 9 => 0xff00ff00ff00ff00ff00000000000000ffffffccffffffcc0000000000000000ccffccffccffccffccffccffccffccff00cc00cc00cc00cc00cc00cc00cc00ccffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000fff0f0f0fff0f0f0fff0f0f0fff0f0f0ccccccccfcfcfcfcccccccccfcfcfcfc
  | 2, 10 => 0xff00fc00ff00fc00ff00fc00ff00fc000f0f0f0f0f000f000f0f0f0f0f000f00f0f0f0f0fffff0f0f0f0f0f0fffff0f0aaafaaafaaafaaafaaafaaafaaafaaafffaaaaaaffaaaaaaaaaaaaaaaaaaaaaaf0f0f0fff0f0f0fff0f0f0fff0f0f0ffffffffffffff0000ffff0000ffff0000ffffffffffffaaaa0000000000000000
  | 2, 11 => 0xff00ff00ff00ff00aa00aa00000000000000ffff0000ffff0000ffffffffffffffccffccffccffccccccccccccccccccffff0000ffff0000ffff0000ffffffff000000000f0f0f0f000000000f0f0f0fa0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafafafafafafafafaffffffff00000000ff00ff0000000000
  | 2, 12 => 0xaaaaaaaa00000000aaaaaaaa33333333330033003333333333003300fffffffffff0fff00000000000000000ffeeffeeffeeffee0000000000000000cccccccccccccccceeeeeeeeeeeeeeeefffa0000fffa0000fffa0000fffa0000cccccccc00000000cccccccccccccccc00003333ffffffff00003333ffffffff
  | 2, 13 => 0xffffffff00000000fffff0f000000000ff000000ff0000000000000000000000aaaaaaaaffffaaaaaaaaaaaaffffaaaa00330033003300330033003300330033ff00ff00ff00ff00ff00ff00cc00cc00ffffeeee00000000ffffeeee00000000fff0fff0fff0fff00000000000000000aaaaaaaaffffffffaaaaaaaaffffffff
  | 2, 14 => 0xffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000ffff000fffff000fffff000fffff000fffaa0000ffaa0000ffaa0000ffaa0000fcfc0000fcfc0000fcfc0000fcfc0000fffcfffc00000000fffcfffc00000000cccccccccfcfcfcfcccccccccfcfcfcf0f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a
  | 2, 15 => 0xff00aa00ff00aa00ff000000ff00000000ff00ff00ff00ff000000000000000000000000555555550000000055555555ccccccccccccccccdddddddddddddddd3333333300000000ffffffff00000000fff0f0f0fff0f0f0f0f0f0f0f0f0f0f055445544554455445544554455445544000000ff000000ff000000ff000000ff
  | 3, 0 => 0xccccccccffffffffccccccccccccccccff00ff00ff00ff00ff00ffffff00ffffcccccccccccccccc0000cccc0000ccccff00ff00ff00ff00ff00f000ff00f00003033333030333330303333303033333cccccccccccccccccfcfcfcfcfcfcfcfaaaaffffaaaaffffaaaaffffaaaaffff0000aaaa0000aaaa0000aaaa0000aaaa
  | 3, 1 => 0xffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaffccccccccccccccffcccccccccccccc000f000f000f000f000f000f000f000fffffffffff000000ffffffff00000000ff00ff00ff00ff00ff00ff00ffffffffffffffff00000000fafafafa00000000cccccccccccccccc00cc00cc00cc00ccffffffff00000000ffffcccc00000000
  | 3, 2 => 0xf0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffffffff0000000000000000000055555555555555555555555500000000ff00a000ff00a000ff00a000ff00a000ffccccccffcccccccccccccccccccccc0505555505055555050555550505555500000000cccccccc00000000ccccccccffffffff00000000fff0fff000000000
  | 3, 3 => 0xff00ff00ff00ff00ff000000ff0000ccccccccccccffffccccccccccccffffffff0000ffcc0000ffff0000ffcc0000fcfccccc00000000fcfccccc00000000aabbaabbaabbaabbaabbaabbaabbaabbffccccccffcccccc0000000000000000ff00ff00ff00aa00ff00ff00ff00aa00ffffffffffccffcc0000000000000000
  | 3, 4 => 0xff00ff00ff00ff00ff00ff00aa00aa00ffffff00ffffff00ffff0000ffff000033333333222222223333333322222222ffffffffffffffffff00ff0000000000ffffffffff000000ffffffffff000000fffcfffcfffcfffc0000000000000000ffffffffffffff0000000000000000000000ffff0000ffffffffffffffffffff
  | 3, 5 => 0xaaaaaaaaaaaaaaaaaaaaaaaaffffffff55555050555550505555505055555050f0f0f0f0f0f0f0f0f0f0fffff0f0ffffaa00aaaaaa00aaaaaa00aaaaaa00aaaa33333333333333333333333300000000ff00ff00ff00ff00ff00ff00ff000000ffffffffffffffffff000000ff00000000000000000000000f0f0f0f0f0f0f0f
  | 3, 6 => 0xfffff0f0fffff0f00000000000000000ffffffff00003333ffffffff00003333000000003333333300000000333333330000000000000000ccccccccccccccccf0f0f0f0fffffffff0f0f0f0ffffffff00000000f0f0f0f000000000f0f0f0f0ffffffffffff0000ffffffff00000000ffffccccccccccccffffcccccccccccc
  | 3, 7 => 0xffff0000ffff0000fafa0000fafa00000000000000000000ffffffffff00ff000000ffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff00000000cccccccc00cc00cccccccccc00cc00cc00000000000000000000ffff0000ffffff00ff00ff00ff00fa00fa00fa00fa000000000000ff00ff0000000000ff00ff
  | 3, 8 => 0xf0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f50055005500550055005500550055005500ff55ff00ff55ff00ff55ff00ff55ff33333333000000000000000000000000ff00ff00ff00ff00ff00ff00f000f000ffffffff00ff00ffffffffff00ff00ff00ff00ff0000000000ff00ff00000000aa00aa00aaaaaaaaaa00aa00aaaaaaaa
  | 3, 9 => 0xaafaaafaaafaaafaaafaaafaaafaaafaaaaaaaaaaaffaaffaaaaaaaaaaffaaffffffff00ff00ff00ffffff00ff00ff0033333333303030303333333330303030ff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000ff00ff0000aa00aa00aa00aa00aa00aa00aa00aa0f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a
  | 3, 10 => 0xffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000000000000000ffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000000000000000ffff000000000000ffff5555555555555555555500005555000055555500555555005555550055555500f0f0f0f00000f0f0f0f0f0f00000f0f0
  | 3, 11 => 0xfcccfcccfcccfcccfcccfcccfcccfccceeeeeeee00000000eeeeeeee00000000ffffccccffffccccffff0000ffff0000eeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaaffffffffaaaaaaaa0000000000000000eecceecceecceecceecceecceecceeccfafafafaaaaaaaaafafafafaaaaaaaaafffffcfcfffffcfc0000000000000000
  | 3, 12 => 0xffffffccffffffccffffffccffffffccfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ffffffffeeeeeeeeffffffffeeeeeeeeffffffffffffffffcccccccc00000000eeeecccceeeecccceeeecccceeeeccccfffcfffcfffcfffcfffcfffcfffcfffcffff0000ffff0000cccc0000cccc0000eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaa
  | 3, 13 => 0xffffccccffffccccccccccccccccccccffffffffffffffffc0c0c0c0c0c0c0c0ffffffffcccccccccccccccccccccccc0f0f0f0f000000000f0f0f0f0000000055555555555555550000000000000000faaafaaafaaafaaafaaafaaafaaafaaaf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8fafafafaf0f0f0f0fafafafaf0f0f0f0
  | 3, 14 => 0xfcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaffffffffccccccccffffffff0000000044444444444444444444444444444444ffffffaaffffffaaffffffaaffffffaaffffffffffffffffffffaaaaffffaaaaffffffffffffffffeeeeeeeeeeeeeeeeeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
  | 3, 15 => 0xfffffffffff0fff0fffffffffff0fff033330000333300003333000033330000fff0fff0fff0fff0ff00ff00ff00ff000f000f000f000f000f000f000f000f00ffffff00ffff0000ffffff00ffff0000ffeeffeeffeeffeeffeeffeeffeeffeeffffccccffffcccc0000000000000000fff0fff0f0f0f0f0fff0fff0f0f0f0f0
  | 4, 0 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cfffffffffffffffffafafafafafafafafffffffff0f0f0f0f0f0f0f0f0f0f0f0eeee0000eeee0000eeee0000eeee0000ffffffffffccffccffffffffffccffccffff0000ffff0000f0f00000f0f00000ffff0000ffff0000ff000000ff000000ffffffffaa00aa00ffffffffaa00aa00
  | 4, 1 => 0xffffffffffffaaaaffffffffffffaaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaafcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00ff00000000000000ff00000000000000fefefefefefefefefefefefefefefefeffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0
  | 4, 2 => 0xf0f0f0f0f0f0f0f0000000000000000fffff0f0ffff0000fffff0f0ffff0000ff88ff88ff88ff88ff88ff88ff88ff88ffffffff00000000f0f0f0f000000000ee00ee00ee00ee00ee00ee00ee00ee00ffffffffffffccccffffffffffffccccfcfcfcfcccccccccfcfcfcfcccccccccffffff00ffffff00ff00ff00ff00ff00
  | 4, 3 => 0xffffffffffffffffffaaffaaffaaffaaff00ff00aa00aa00ff00ff00aa00aa000f0f00000f0f00000f0f00000f0f0000ffffffffffffffffcccc0000cccc0000ffffffffaaaaaaaaffffffff00000000eeeeeeeeeeeeeeee0000000000000000ffaaffaaaaaaaaaaffaaffaaaaaaaaaafffffcfcfffffcfcfffffcfcfffffcfc
  | 4, 4 => 0xffffffff88888888ffffffff88888888fffffffffffffffffcfcfcfcfcfcfcfcfffffffffffffffff0f00000f0f00000ffccffcc00000000ffccffcc00000000fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0ffffffffffaaffaaffffffffffaaffaaffffffff00000000cccccccc00000000fffffffffafafafafffffffffafafafa
  | 4, 5 => 0xfcfcfcfc00000000fcfcfcfc00000000ffff0000aaaa0000ffff0000aaaa0000eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaafffffafafffffafafffffafafffffafaffffffffcc00cc00ffffffffcc00cc00ffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffccccffffccccfafaf0f0fafaf0f0fafaf0f0fafaf0f0
  | 4, 6 => 0xff00ff00cc00cc00ff00ff00cc00cc00ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00ffffc0c0ffffc0c0ffffc0c0ffffc0c0fafafafafafafafa000000000000000022222222222222222222222222222222fffffffff000f000fffffffff000f000ffffaaaaffff0000ffffaaaaffff0000
  | 4, 7 => 0x33003300330033003300330033003300fffffff0fffffff0fffffff0fffffff0ffccff00ffccff00ffccff00ffccff00fa00fa00fa00fa00fa00fa00fa00fa00ffaaffaaffaaffaaff00ff00ff00ff00fcfcfcfcfcfcfcfcccccccccccccccccffffaaaaffffaaaaffff0000ffff0000fffffffff0f00000fffffffff0f00000
  | 4, 8 => 0xffff8888ffff8888ffff8888ffff8888ff00ff00f000f000ff00ff00f000f000ffffffffffffffff8888888888888888ffff0000000000000000000000000000ffffa0a0ffffa0a0ffffa0a0ffffa0a0fafafafafafafafaaaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaa00000000ffffffffffffffffcc00cc00cc00cc00
  | 4, 9 => 0xececececececececececececececececffffcc00ffffcc00ffffcc00ffffcc00fffffffffffffffffffff0f0fffff0f05555555500000000555555550000000055550000555500005555000055550000ffaaffaaff00ff00ffaaffaaff00ff00eeeeeeeecccccccceeeeeeeeccccccccfff0fff0fff0fff0f0f0f0f0f0f0f0f0
  | 4, 10 => 0xfaf0faf0faf0faf0faf0faf0faf0faf0ffffffffaaaaaaaaaaaaaaaaaaaaaaaafffffffffffffffffff0fff0fff0fff0fffffffffffffffff0f0f0f000000000fffffffff0f0f0f00000000000000000ffffffffffffffffffffffffffff0000ffffeeeeffffeeeeffffeeeeffffeeeefafafafafafafafaf0f0f0f0f0f0f0f0
  | 4, 11 => 0xfffffffffffffffff000f000f000f000ffaaff00ffaaff00ffaaff00ffaaff00ffffffffcccc0000ffffffffcccc00000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0afffffffffcfcfcfcfffffffffcfcfcfc50505050505050505050505050505050fcfcfcfcfcfcfcfc0000000000000000ffff0000f0f00000ffff0000f0f00000
  | 4, 12 => 0xfffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0ffffffffcccccccc0000000000000000fc00fc00fc00fc00fc00fc00fc00fc00ffffffffffffffffa0a0a0a0a0a0a0a0ff00ff00000000000000000000000000ffccffccccccccccffccffccccccccccffffffff00000000aaaaaaaa00000000
  | 4, 13 => 0xfffffffff0f0f0f0ffffffff00000000fffffffffffff0f0fffffffffffff0f0ffaaffaa00000000ffaaffaa00000000ffffffffc0c0c0c0ffffffffc0c0c0c0eeeeeeeeeeeeeeeeccccccccccccccccffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0fffafffafffafffafffafffafffafffaffffffffa0a0a0a0ffffffffa0a0a0a0
  | 4, 14 => 0x30303030303030303030303030303030ffffffffffffffffffffffffccccccccffffffffaaaa0000ffffffffaaaa0000fffff0f0fffff0f0ffff0000ffff0000ffffffffffffffffaaaa0000aaaa0000ffffffffffffffffffffff00ffffff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x20070180500140400c02004005
  | 6, 0, 0 => 0x3c160540a08c006030130080a08809603c0e008180001c601c0602805084006038200080a01400603c0e0080107c1e60380b0740a01409603c07018050001c603c020281806c00603c1a0640a00400603c0e0281805c00603c160540a0500060200704c0201400603c120440a04000603c0e0080d0140060300b0080a014096
  | 6, 0, 1 => 0x3c1a0640a08c00603c0e0d402028056038130d00a01400603c0e0cc0201432603c070180a00400603c0e0080a00431603c0e008010783060bc2e04c020140060b4130082c01400603c16054050ac00603c2a01c0601400603c0e008290a027603c130080a01426603c0e0080a094006038020281808400603c0e04c0a090006
  | 6, 0, 2 => 0x3c400080a00400603c0e0fc0202800603c0e0083e0041e603c1a064050ac00603c0e0440a0a400603c0e0080a060006038130080a0f400603c070180a0f000603c1a0640a0ec00603c160e80a0140060e40e04c0202805603c0e0e00a01400603c19028050dc0060d80f0581502805603c020041b0781c603c0e004170781c6
  | 6, 0, 3 => 0x148510080a0145060384f1380a0144d603c0e0083e1301e603c0e0080a12c00603c161280202800603c130440a12400603c0e008480043260d80f0681902805603c1211c020280060381310c2c10400603c130084601400603802004210781c604c020280511400603c0e008440781c603c160542c0140060381310c42104006
  | 6, 0, 4 => 0x3c16054050001c603c0e008290702760381316c2c16800603c0e008010781c603c07018050ac00603c590581501400603c150280516000603c0e00c020040060bc0e04c0201432603c0e0080115c1c603c131580a014006154130080a01400603c1a0642c01400603c0e04c0202854603c060280514c00603c070180a08c006
  | 6, 0, 5 => 0x3c0e0082c0043160380804c02014006148131900a01450603c0e18c020141e603c0e04c0218800603c160280518400603c0e0080a01460603c0e0083c0781c6010160082c004006058150280508400603c1617c0a0140060d80f01c0602805603c1a0640a17800603c0e04c020145d603c0e008180ac00603c0e04c5c014006
  | 6, 0, 6 => 0x38130080a0146d6068190280508400603c0e0082c06000603c6c0080a06050603c0e0086b0041c603c1a064050001c61a80f038020041c603c0e04c0a0146960100304c0201400603c02028051a000603c070182c0140060d80f0380202818619c0f038020041e603c0e0084c0781c60381316c661680060381300865014006
  | 6, 0, 7 => 0x3c130080a1e0006038131dc2c1d800603c0e008750781c603c7404c02028056030130740a01409603c07008050781c603c0e008481cc32603c160540a01400603c161bc0a014006148130080a1c850603802028051c400603c700080a01400603c160540a00400603c161bc0a0040061b84f0080a0144d6
  | 7, 0, 0 => 0x3c040580202801001c0f038160082c00400703c0e008050a42b001c0f038820280505c1e703c0e0080a16879001c0f03802014290a000703c0e04c0200481001c0f03802200051e400703c0e008010ac79001c0f1fc02028051f800703c131f4020141b001c0f038130082300030703c130080a0141b0c9c0f038131f0050ac7b71e80c04c0202805025c0e0082c01479084007
  | 7, 0, 1 => 0x3c0e04c1d02822001c8b0384f0082c01400703c0e008050ac79001c0f038130280105c0072280e04c0202805001c0e04c0202889084007038132200202821001c0f03887018050ac00703c0e008050a079001c0f038130080521800703c8504c190b005001c0f038130440a08c00703c6e04c0a01417001c0f0387c028051e47b703c0e04c0505c00211c0f038130148305c007
  | 7, 0, 2 => 0x3c0e04c02120050c9c0f038130082c1c80072503603c0e04c0505dc0f038130080524c00703c130080520c1b001c0e04c022489108400703802240051e421001c0f1b0130080a1c85070bc0e04c020142b001c0f23c120080a04000703c0e04c020288e001c0f208020280506c1e703c0e04c0223400071c8c0381316c660140070d80f038130740a015c0f0381300805204007
  | 7, 0, 3 => 0x3c0e2780202805079c0f038130080a2740070389c04c020b005001c0f0389b0082c004007038130089a01421001c0f0381308c170001c703c0e04c0226405001c0f038130080500098703c0c04c020b005001c3603c0e04c0202823703c0e0080a25c01001c0f038130084208c00703c130142b05c1b001c9603c0e04c0201400703c130080506c00211c0f038950080a0141e7
  | 7, 0, 4 => 0x1e80e04c1d02805025c0003c1a0640a014006010130082c01400141c9403c0e04c020141c70d80f0380202801079c0f038130082c0144d72503603c130080506dc0f038130080a2880070d80f038130540a015c0e04c022840508400703c0a014171e41b001c0e28013008050001c703c0e1641300801001c0f0381327c0a0140070bc0e0080a01479001c0f04c020280106c007
  | 7, 0, 5 => 0x3c0e04c0201432071c0f038a9028052a00070380404c0229c05001c0e148130080a1c800703c131900a0141b001c0f0380202805298007038130080a23421001c7a038130080a08c0972940f038130080a015c0f0385904c0201400703c13290a30141b001c0f0381a0080a08c00703c130080a0141b001c0f04c430280506c00703c130082306c00071c3603c0704c02028057
  | 7, 0, 6 => 0x2bc0e04c0202805001c3603c0e04c022000570d80f03813008010adc0f03813044050ac00703c0e008051e4000c1c0f0381300880088007038132b80202805001c0f0380202805060007038130282305c21001c0f04c022b4052b00070d80e04c020b005085c0f03802028052ac00703c0e04c0a014aa001c6703813008050840070d80f0380b0080a015c0f0380b0080a088007
  | 7, 0, 7 => 0xd80f03802028011e5c0f03811028051e400703c0e0080a01437001c0f038130283c05c00703c0e04c1d0b005001c0f038130080a014b5703c0e04cb40080a001c0f2c8020280516000722c0e13c022cc05001c0f038130080515c1c703c8f04c0a04017001c0f2c8160280505c0070d80f038130080a169c0f0381a16c0a01400703cb104c0202805141c0f038b00080a014007
  | 7, 0, 8 => 0x3c0e04cba00805071c0f038130082c08c0070d80f03813008050adc3603c0e0080a01429703c0e04c021cc2b001c0f038b91200505c00703c6c04c0202823141c0f03813008220ac00703cb804c0202805001cb71e80e04c0202805703c0e208020141e071c130080a08c1b08400703c0e00c1300805001c8c04c5b0280506c0070d80f03813008050a1c0f03802028b61e4007
  | 7, 0, 9 => 0x380404c2c01417001c0f04c020283c06c00703c0e04c0200400071c3603c0e21c060280572f80e04c0202805001c0e04c7d00805084007038130080a014210c9c0f2c859058020140070d80e04c0224005085c0f04c02028052f400703c0e04c022f001001c0f038130083e08c00703c0e068020283b001c0f1b813008050001c72ec0e04c020b005001c7a0380b0080a014097
  | 7, 0, 10 => 0xd82f038130080a015c0f2e4021200506c00703c0e04c022cc05135c0f31413008c400400703c0e30c130080a015c0f0380505c790001c7038130082c014c2001c0f038130542c01400703c0e04c02014c1001c3603c0e0080a01479703c0e04cc00080a001c0f03802028731e40071e80e04c0220005025c0f03802108051e400703c0e0080a08879001c0f038bf0080a014007
  | 7, 0, 11 => 0x3c0e04c642f005001c0f038130287633800703c0e04c4301400071c0e334130082c01400703c0e04ca701417001c0f0381a008050ac00703c0e0080a014cc001c0e04c770082c0140070d80f04c0a0141706dc0f01c130082c01400703c1332c0a014ca001c0f0381300805134c973200e04c2c01417001cc7038130082c01400703c0e0082c00400079c0f03813008053181c7
  | 7, 0, 12 => 0x3c0e04c1102841001c0f0380b0082c0140070385204c0202823001c0f008051e41b0001c703c0e04c6401400071c0f04c020280534c007038820080a01421079cd203813008410ac00703c0e04c0a05017001cd10d80f0380202801722c0e13c4e02805001cd003c0e04ccf028057010130082c0141b001c7a03813008050ac09703c0e04c0224023001c0f038130640a178007
  | 7, 0, 13 => 0x3c0e04c020041e071c0f35c130080a0140073480e0080a10479001c0f03813008d601400703c0e0080a0a476001c0f04c0229c0506c0071e80e0080a01479025c6e04c02028050840070d80f038130080a355c0e04c050ac17084007038130080508400211cc804c020b00506c00703c0e04c0a13017001c0f03813008d40041c703c0e1440202801001c0e04c0201483084007
  | 7, 0, 14 => 0x3c0e1440202805001c0e04c020b00538000703c0e04c7c0b0051edc3603c0e04c0201430703c0e0080a37c01079c0e0280505c7908400703c8504c190285e001c0f0381300805000de703c130080a0501b001cdd010130080a00400703c0e04c0a014dc001c0f038db0080a0040073680f038130080a365c0e04c020280108400703c0e04c020b05a001c0f038133600505c007
  | 7, 0, 15 => 0x2300e04c5b01400071c0f038023980a00400703c0e04c0239405001c0f038511900a01400703c0e01c0602805001c0f1b013008050ac50703c0e390020042b001c0f038131380a0144d704c020142b06c21001c0f038020b0011e400703c130080a1301b001c0f03813008e30ac007250360381300805085c0f038130089138800703c0e04c0225c2b001c0f038130080a384007
  | 7, 1, 0 => 0xd80f3a80e04c02015c3603c0e04c110280573740404c0202805001c0f04c023600506c00703813290a301421001c0f03802028053a41e7038130080a01421001c0f038020280116000703c0e04c020141e071c0f3a00e04c020140070381310c0a01421001c0f03813008b308c00703c0e0580a00417001c0f038020b0050a4007038130082308400071c0f038130080539c007
  | 7, 1, 1 => 0x3ced0580202805001c0f04c02028103b000703c0e04c020f000071c0f038020b0051e400722c0e13c0a01417001c0f038130080a3ac00703c6c0080a01479141c0f038870182c01400703c8f04c0204000071c02028051e41b084007038131900a01421001c0f2c816008050001c703c0e0080a014df079c0f1b8130080a22400703c0e0080a38c79001c0f03802028971e4007
  | 7, 1, 2 => 0x3c0c04c0a01417001c0f04c2c0141706c00703c0e04c02028f1001c3603c0e04c020287370d80f0381300842015c0f038130080a3c00070d80f038130080a089c0f038130080a3bc0071e80e04c02014090c1c0f038590580200400703c0e04c0a1c817001c0f058020280106c0070bc0e04c020b005001c0e04c02028053b80072500f0381300823001c0f038020f8051e4007
  | 7, 1, 3 => 0x3c0e3e40202805001c0f04c020287206c00703c0e04c4a0080a001c0f0381318c0201400703c0e04c0219823001c0f03813008f80140070385204c020142b001c3603c0e04cf70080570385204c023d805001c8b13c020280506c00703c0e2e43300805001c0f038120080a08c00703c0e04c02028f53d1c0f03813008053cc0070d80f038f20080a015c3603c0e04c0505c1c7
  | 7, 1, 4 => 0x3c0e04c023fc01001c0e04c020283c08400703c0e04c0226805001c3603c0e06802028057038520080a01479001cfe038130080a01400723c130080a04021001cb205802028050840070d80f04c020141b071c0f038123f40202800703c0e0080a014fc001c0f038130080a3ec00703c0e04c4e02823001c0f03802240051e400703c0e04c0a01417135c0f0381328c053e8007
  | 7, 1, 5 => 0x3c0e04c0202905001c0f03813008053d01c719c0f0381300801001c36038130280505c21703c130080a0141b135c0f038130084c0001c74100e04c020b005001c0f40c160080a00400703c0e04c0202805409c0e2e4021200508400703d0104c0202805001c0e04c02028054000070d8d2038130080a105cd2038130084210400703c0e04c0205000071c7a038130080a088097
  | 7, 1, 6 => 0xd80f038130080a38dc3603c0e04c0202897703d030580202805001c0f038130080a23400703c0e008b301479001c0e008051e4210001c703c0e04c7702876001d0904c020280530800703c0e04d0800805001c0f038130082320400703c0e008230ac79001c3603c0e04c020b001741c0f0381300805001c0f038130442c01400703c0e4181300805001c0404c160082c014007
  | 7, 1, 7 => 0xd80f038130082c015c0f038130090f01400703c0e04c021985a001c0f038130082c1cc0073740404c0229c05001c0f23c1311c0202800703c0e04c020b022001c0f03816008010001c703813008a701421001c0f038130080a4382770d80f038e40080a005c0f038130080a0150d703d0c04c0202805001c3604c020280506c21703d0b04c0202805001c0f038020290a004007
  | 7, 1, 8 => 0x22c0e13c0201400071c0e04c020284c08400703c13008c401513001c0f04c1d0280506c0070000f01c060280500180f0384f008050781c7038a004c0202805001c0f03812008050ac0072500f0380201479001c0e04c020281408400703c8504c1901400071c0f0381316c0a1780070d80f038130083e015c0f0381300912014007444130080a01510001c0f038130282305c007
  | 7, 1, 9 => 0x3c0704c0a01417001d1703c0e04c0202805703c0e1641300823001c0f038130440a04000703813008d801421001c0f039160080a01400703c130080a08c1b001c0f03813008720001c703c0e0280105c00079c0f03813138050ac00703c0e04c020b0050c5c0f454130080a01400703c0e4500202805001c0f038131f40200400703c0e04c02028010c9c0f03813008bc1c8007
  | 7, 1, 10 => 0x38160080a00421001c0f0380b0280505c0070d80e148130080a015c6703c0e04c020141e703c130540a0141b001cd2038130082c10400703c0e04c02028050c9c0f0384e028051e40071e80e04c020b005025c0f0381311c0a1d800703c0e0a81300805001c3603c0e04c0224005703c0e0086601479001c0f0381a0082c01400703c0e0580202844001c0f03013008050001c7
  | 7, 1, 11 => 0x3c0e47c0202801001c0f038130080100084703c0e04c023d42809dc0f038130291e05c007214130640a01421001c0f038130080120c00703c0e04c020144d071c0f038130080a474007038130b00505c21001c0f04c024700506c00703c0e2080202801079c0f0080a0041b0001e703d1b04c0202805001c0f038134680a00400722c0e0080a01519001c0e04c0202805460007
  | 7, 1, 12 => 0x38130080a1c821001c3603c0e04c0208c2b703c0b0080a0141b001c0f03816008050781c703c0e21c020141e071d2203c0e04c0201400703c0e04c0a16817001c0f038130082c48400703c0e04c023d42b09dc0f03802028f50a427703c0e1440202872001c0f038130085e0ac00703c6e04c0202801001c0f480130080a01400703c0e04c8001417001c0f038130042b05c007
  | 7, 1, 13 => 0x3c0e04c0201400211c0e010130080500030703c0e04c0201523071c940d80f0381300801703c6c04c020b005141c0f038e40082c00400703c0e0080a3d47909dc0c04c020280508400704c020b00506c21001c0f03802014811e400703c0e04c050a017001c0f038020285e1e400703c0e04c020b0e3001c0f0380a004171e400703c0e2080202805079c0f038130082c25c007
  | 7, 1, 14 => 0x3c0e04c4302801001c3603c0e0080a08c797038132400505c21001c0e04c020142100125703c130080a1681b001c6a03c0e04c020141c703c0e008050041e071c0f038024900a01400703c13008800141b001c0f1b8130080a01400703c13008010ac1b001c0f038120080a10400703c0e04c050ac17001c0f0380a0142905c0070d80f03813008b3015c3603813008050841c7
  | 7, 1, 15 => 0xbc0e04c0a01417001c940d80f0381300805703c0e04c022f023001c8b0384f0080a22400703c13008050a01b001c0e04c02028050844d74980404c0202805001c0f0080a0047906c00703c0e04c6402801001c0f03813074050001c703c0e0280505c79001c0f038120440a01400703c131f00a0141b1edc0003c0e0080a06000603c0e04ca428c01001d1104c020b00506c007
  | 7, 2, 0 => 0x385204c020b005001c0f03859008051e40071b05204c0202805141c0f0080a0147906c0070d80f038120080a015c0f31413008c408c00703c870180a0141b001c0f038130086b0141c703c8f0380202829001c13008900141b08400703c0e2e402120050c9c0f058020640a00400703c0e04c0208c00071c0f038130080a01527703c13008050ac1b001c0f0080a0142906c007
  | 7, 2, 1 => 0x3cb20580202801001c0f038130092c01400703c0e04c0235023071c0f038510080a08c00703c0e0080a4ac79001c0f4a802028054a400703c0e04c0202889135c0f01c13008050001c70d80f038131380a015c0f03802004000781c72300e04c5b02801001c0f04c020292806c0070d80f0381300866015c2f04c020280506c00703cc50b81300805001c0f03813054050001c7
  | 7, 2, 2 => 0x3c0e2e40212001001c0e2c4130080a01409703c0e04c0202933001cdd010130080a08c00703c0e0cc0202801001c0e04c020282308400703c0e04c0208c1e071c0f0380b008050001c703c0e4c80202805001c0e04c02028054c4097038130080508530001c0f038130141700030703d2f0580202805001c0f4b8130080a01400703c0e4b40202805001c0e04c1d02805084007
  | 7, 2, 3 => 0x3c130080506c000c1c0e04c150280508400703c0e04c021d400071c0f038130080a4dc00703c0e04c0216800071c0f038020b0231e400703c130581502805001c3603c0e04c020148170d80f038130080a179c0f2c8160080a0140070d80f038020142b1e5c0f03813028054d80070d80f038130280105dc0f0380b0080a4d400703c0e0080a01534001c0f03802028440001e7
  | 7, 2, 4 => 0x3c0e04c0a1cc17001c0f038131080505c00703c0e04c0a08817001c0f03802014290001c703c0e04c020153c071cc8038130082c00400703c0e0080a0153b001c0704c020280508400703c0e0080a0153a001c0f038510080a4e400703c0e008011e400071c0e0080a004210001e70d89603c0e04c02015c0f04c19028054e000703c0e04c7c0147b071c0e010130082c004007
  | 7, 2, 5 => 0x380b0080a01421001c0f0381a0080a17800703c0e048020b005001c0e010130082c01400703c0e5000202801001c0f038130080a0153f703c0e008bc01479001c0f03813008440ac00703c0e04c020153e001c0f03813008a700400703c0e208020284c079c0f03802014c61e41c70d80f04c020280106dc0f04c110280506c0074f40e04c0202805001c3603c0e04c0a014177
  | 7, 2, 6 => 0x3c0e5100202805001c3603c130080a0141b703c0e04c4e0b005001c0f04c020287306c00703cc5008c401479001c0f04c021080506c00703c0e0080a11079001c0f04c020282206c007038130088001421001c0e04c020042b0840070bc0e04c0201400071c0f038130080550c00703c0e04d4202805001c0f03802014790001c703c130080a01541001c0f03887018050001c7
  | 7, 2, 7 => 0xbc0e2e41300805001c0e0080a004790840071e80e04c0a01417025c0e04c025200508400703c0e51c1300805001c0e04c7c028050847b703c0e0680a01417001c0f03813008d800400703c0e144020142b001c0c04c02028050000973142f04c0231005001d46038130082c01400703c130141706c00071c0e04c020285a0840070d80f0385904c02015c0f039450080a014007
  | 7, 2, 8 => 0x3c0e04c020b05e001c0f038130b00105c00703c1a0080a0141b001c0f23c130080a12400703c0e04cfd1d82b001c5204c020280500050752c0f528130080a015c0f524130640a01400703c0e008970ac79001c0f03802350051e41c73740404c020142b001c0e04c020142b08400703802028050a421001cd2038130284105c00703813008050a021001c0f038130440a3d4007
  | 7, 2, 9 => 0x22c0e13c0202801001c0f038130080a01550719c0f0381300823001c0f0394f0080a014007348130080a1041b001cdd01002028051e40071e8130080a0141b025c0e0080a0147908400703c0e008051e41e071c0f038130080a0154e703c0e04c020b0f509dc0f038120080a04000703c0e0094d0154c001c8b1b84f0080a01400703c8504c1902801001c0e21c0602805084007
  | 7, 2, 10 => 0x3c2d04c0202805001c0f038130b00505c00703c0e04c0202954001c0f1b0130280505c50703c0e3900a00417001c0f038130080a54c00703c0e04d5202805001c130280505c1b08400703c0e0580202801001c0f03802028eb1e400703c0e04c0a38c17001c3603c0e04c020b02371a80f038820080a015c0f038fd028761e400703c0e04c0a25c17001d51010130080a014007
  | 7, 2, 11 => 0x3c0e04c0a01556001c0f04c02028e306c00703c130080a25c1b001c0f1b8130080a0144d7038135540a01421001c0f058020540a01400722c0e13c0202805001c0f2c8160080a05000703c0e0080a3c079001c3603c0e04c020041c703c0e04c1101400071c0f038130f80505c00703c0e04c022242b001c0f03813220020ac00703c0c04c0202801001c0f04c020b00106c007
  | 7, 2, 12 => 0x3c130083e0141b001c0f038131900a1c80070d80f0381300805071c0f03813008730001c703c0e04c0208800071c3603c0e04d590080a703c0c04c0202805001c0f038130080a0044d703c130082c0141b001c0f039580080a0141e703c0e55c0202805001c0f03813138b301400703ce40080a0041b001c0f03802028891e400703c0e2200202879001c3603c0e04c022f0057
  | 7, 2, 13 => 0x385204c0a01417001c0f038130095d0141c703c0e04c020041f001c0f570130080a0140070d80f31413008c4015c0f038132400505c0070381316c0a0155b001c0f03813008050012570d80f038130080a111c3603c0e04c020295a70381300805084000c1c0f038131f40208c00703c0e04c02028230c9c0f03802248911e400703c0e26c0202801001c0f0380202801000577
  | 7, 2, 14 => 0xd80f0381300963015c0f038820080a08c1e703d6204c0202805001c3603c0e1440202805703c13008900141b001c0f0381a008050001c703c0e04c022342b001c0f04c1a0640a0140070d80f0381300961015c0f0a80704c02014007038130080a01560001c0f038020280557c0070d80e04c0202801085c0e04c110280508400703c0e04c0202805135c0f04c0202805578007
  | 7, 2, 15 => 0x38130080a1cc21001c0e04c02108050840070d80f3a00e04c02015c0e04c020282208400703c0e04c0202805595cc7038130080a01409703c6e04c0202823001c0f03802028010241e703c0e04c230ac17001c0f038130082300084703c0e04c1d02801001cd203813008410001c7148130080a0141b001c0f038130082320c0071e80e04c0201409071c0f038130080a015647
  | 7, 3, 0 => 0x3c0e008480156c001c0f0396b0080a0140075a80e04c0202805001c0f03813008055a41c703c0e0282305c79001c3603c0e0082c0147970d80f038133f40a1d9c6703c0e008051e400703c0e04cb301417001c3603c0e0080a25c797038130141708400071c0e04c020296859c00703c0e04c0201566001c363740404c0202805703c0e0080a23479001c36038130080a014217
  | 7, 3, 1 => 0x3c0e04ca428c23001c0f04c022cc0506c00704c020141b08400071c0f0381310c0a08c00703c0e0080a004005b9c9403c0e04c0505c00703c0e04c0238c00071c0f03813008970001c703c0e04c1502801001c0f1b013008bc01450703c0e04c6f02801001c0f04c0208c2b06c00703c0e02c0202805025c0f4a8020280106c0072503603c0e04c0208dc0e04c020296d084007
  | 7, 3, 2 => 0x3c0e04c025c405001c3603c0e04c022489170000f038020041e07180f03813028055c000703c0e0480a01417001c0f038130082c1100070d80f038130080a225c3603c0e04c880080a703c02028231e41b001c0f038131900a08c00703c0e04c020142b0c9c0f01c130080a0040070381a0080a01421001d6f038130080a01400703c6c04c0201450071c0f038e4008010001c7
  | 7, 3, 3 => 0x3c0e144020b005001c0f5d4130080a01400703c6c1440202805141c0f038130088000400703c0704c0202805001c0e04c020b00108400703c0e0580202814001c0f039740080a00400703c0e0080a00400079c0f038131980505c00703c0e1f40201479001c0f314135cc0201400703c0e0080a014790c9c0f0380b0080a0040070397204c0202805001c9403c130080506c007
  | 7, 3, 4 => 0x3c160080a01578001c0e04c02028055dd7671b0130080a01421141c0e390020280108400703c13008660141b001c0e14813008050001c703c6e04c020142b001c0f038020282900027703c0e04c7c028011edc0f0380b0080a014007038130080a38c21001c8c0381316c0a08c007038130080a25c21001c0e14813008bc01400703c0e208020142b079c0f048020280506c007
  | 7, 3, 5 => 0x3c0e008051e400211c0f0384f0080a0144d703c0e04cfd0b076001c0f03802014831e400703c0e04c020042b001c0f0380202829004007038130083e01421001c0f038020b0971e400703cb20580202823001c0f038130080a47800741c3603c0e04c02015c0f04c4e0280506c0070d80f0390604c02015cdd010130082c01400703c0e04c0200428001c0e04c020b005084007
  | 7, 3, 6 => 0x3c0e0080a00479001c670d80f0381300805703cb20581502805001c0f038b90084808c00703c0e21c0602801001c0f5ec0e04c0201400703c0e04d7a02805001c0f03813028f505c277038130089000421001c3603c0e04c020288d74440e04c020b005001c0f1b802028051e400703c0e04c0520417001c0f038130080a5e400703c0e04c0a17817001c0f038050ac171e4007
  | 7, 3, 7 => 0x38130089001421001c0f008050ac7906c00703c0e04c640142b001c0e010130082c08c00703c130280105c1b001c940d80f03802014797038521440202805001c2f038130080a00400703c0e0080a01429001c0f03802028010017e703cc503813008050c9c0f038120080a3d400703c0e04c430142b001c3603c0e04c0a08c177038130080a1057d001c0f038130097c014007
  | 7, 3, 8 => 0x3c0e6100202805001c0f03802028051e400703813008900b005001c0f03843028051e400703c0e04c0201583001c0f038130098201400703c130080a60580001c0f0380208c790001c703c0e5fc0202805001c0f01c130080a0f000703c130080a3d41b09dc0f038130082c22400703c0e04c880082c001c0f03802028053197e703c13008052041b001c0f04c020285e06c007
  | 7, 3, 9 => 0x6200e04c0202805001c0f0385904c0505c00722c0e13c0202805135cd103c0e2e802028057038130098701421001c0f04c0a0141706c00703c0e0080a0f000079c0f03813008a708c00703c0e6180202805001c0f03864028051e40070bc0e04c0202805001c0f04c020141b6140072300e04c5b0285a001c3603c130080a08c1b73200e04c020b023001c0f038a428c051e4007
  | 7, 3, 10 => 0x3c8f04c020402b001c0f2c816008050ac00703c0e04c0236023001c0e04d8a0080a01400703813008b301421001c0f038130540a05000703c0e04d5502805001c0f03802028010781c703c0e04c02004000c1c0f038020147962400703c0e0480201400071c0e04c0208c2b0840072300e04c5b0142b001cd103c0e0080a0040070d80f038131f402015c0f038130080a1cc327
  | 7, 3, 11 => 0xd80f038130080520dc0f23c02028101e400703c0e04c4302841001c0f038130082c23400703c0e04c1102801001cc70384f0080a01400703c6c04c020288d141c0f038060280563400703c0e04c020f02b001d8c038130080a0140070bc0e04ca400805001c0e0080a08c790840072300e16c0a01479001c0f03813138050001c703c0e62c0202805001c0f164130080506c007
  | 7, 3, 12 => 0x3c0e0080a13000079c0f038130080a2d80070d80f038130080a005c0f038130084200400703c8504c1902823001c0e04c022400564400703c0e0080a0f079001c3603c6e04c0202805703c0e04c2c08c17001c3603c0e04c050ac1770399004c0202805001c3603c0e04c0201484703c0e04c020298f001c0f038870180a0f000703c0e6381300805001c940381300805084007
  | 7, 3, 13 => 0x3c0c04c0202823001c0f04c020b02306c00703c0e6500202805001c3603c13008050ac1b7038130086601421001c0f038130099301400703c0e04c023d41c09dc3603c0e0280505c79703c0e04c0217800071c0f038130080a64800703c0c04c1d02805001c0e048020280508400703c0e04c0105c00071c0f03813008b322400722c0e13c0202823001c0f3a80e04c02014007
  | 7, 3, 14 => 0x3c0e0581502805001c0f039990080a01400703c0e04c020502b001c0f038130080a0159870d80f03813290a3015c3603c0e04c0202805703c0e04d9702805001c3603c0e04c43028057010130080a01400659c0f0381310c4201400703c0e04c0202995001c0f038132f00505c0070d80f0381300823071c0e04c4e02805084007038040082c01479001c0f03895008050781c7
  | 7, 3, 15 => 0x3c0e04d9c00805001c0f038130080a66c00703cc504cc401417001c0f038131f0d80147b703c0e04c0a11017001c0f0380229c051e400703c0e04c021302b001c0f0381a0080a0040070d80f0080a0147906dc3603c0e04c6402805703c0e04c020b0050c9c0f038130080507830703c0e04c0201400669c0f04c020041b0001c703c0e04c0505c00071cc8038020b0051e4007
  | 7, 4, 0 => 0x38020142b1e421001c0f04c020141b0001c7038130280105c21001da003c6c04c0202805703c0e0080a13079001c6a03c0e0080a00400703c0e0080a0159f001c0f038130099e01400703c0704c0602805001c0f04c022f00506c00703c0e04c02028050c5c0f674130080a01400703c0e0080a05079001c0f038130080a5b40071e80e04c0202801025c0f038130080a08c4d7
  | 7, 4, 1 => 0x3c0e208020b005079c0f03802360051e40071e80e04c0202805025c0f038133500505c1c768c0404c0202805001c0f038510280505c00703c0c02c0202805001c0f04c020284406c00703c0e04c0202805689c0f038131380a22400703c0e0680202805001c0e04c02028f508427703c8f04c1102810001c0e04c020148108400703c0e04c0202805685c0e04c020285e084007
  | 7, 4, 2 => 0x4c020280106c21001cdd010130280505c007038130280505c21001c0f03813014170781c703c0e69c0202805001c0f21413064050ac00703c0c04c0220005001c0f1b8130082c01400703c0e208020f805079c36038130080a08c21703da60580202805001c362300e04c5b02805703c0e058020042b001c0f038130080569400703c0e6900202805079cd20381310c0a104007
  | 7, 4, 3 => 0x3c13008d40141b071c0f144020280506c00703c0e04c020f801001c3603c0e04c020283c703c0e04c1d02823001c0f039aa0080a01400722c0e13c020142b001c0f038130082c00400703c0e0080a1ac01001c0f039a90080a0141e703c0e0289705c79001c3603c8f04c0202810703c0e0080a06000141c0f1b0130080a0045070d80f2c8160080a015c0f03813028056a07b7
  | 7, 4, 4 => 0x3c130080506c1e071c0f038130080a38c00703c0e04c02029af001c0f038130080a25c00703c0c04c020142b001c3603c0e2e40212005703c0e0080a0047e001c0f038b9008481cc00703c0e04c02029ae001c0f038136b40a01400703c0e04c021c82b001c0f04c02029ac06c00703c850640a01479001d26010130082c01400703c0e0b00505c79001c0f03813008056ac007
  | 7, 4, 5 => 0x3c0e04c640b005001db6038130080a0140070d80e010130082c015c0f1b0131900a01450703c133f40a1d81b001c0f03802028721e4007038130082c015b5001c9403c0e04c026d005703c02028971e41b001c0e04db3028056c800703c0e04c430b005001c0f1b0130080a0145070385904c0201421001db1010130080a01400704c020280506c21001db0038130082c014007
  | 7, 4, 6 => 0x3c130080a01453001c0f039b90080a01400703c0e04c0202818001c0e148130080a00400703c0704c0202823001c0f038132489105c0070384f0080a015b8001c0f03813008056dc1c70d8c8038130082c015c0f03813008050ac4d703c0e04c0224001001c3603c0e008051e41c703c0e04c1502823001c0f038130288905c00703c0c0080a01479001c0f0082c0147906c007
  | 7, 4, 7 => 0x2300e04c5b0b005001c3603813008050ac21703c0e04c0211000071c3603c0e04c020284c703c0e02c0202823001c0f038130748001400703c0e04c0224005001c0f04c020288906c00703c13220020281b001c3603c0e04c0202814703c0e0080a01479135cdd04c020280538000703c0e02c1d02805001c2f03813008c401400703c130080a015ba141c3603c0e04c0229c057
  | 7, 4, 8 => 0x3cb2058020b005001c0e148131900a0140070d80f03813008d8015c0f038130083e0141e703c136fc0202805001c0f038130088008c0076f80f038130080a015c0f04c02028056f400703c6e04c022cc05001c0003c160540a01400603c0e5240602805001c0f03802028056f000703c13008922441b001c0f038026ec051e40070385204c0202805001c0e04c020b023084007
  | 7, 4, 9 => 0x3c0e04c0201400711c0f038130288d05c00703c4004c0202805001c0f039c30080a01400703c0e04c020b03c001c0f038131f00a08c7b77080e0080a015c1001c0e04c02014c108400703c0e04c1d0142b001c0f03813009870140070d80e0080a01479085c0f03851008bc01400703c0e04c022cc01001c0e04c02004210001c7038130080a70021001c0f23c130082c040007
  | 7, 4, 10 => 0x2500f0381300801001c0f0381316c0a16800703c0e04dc702805001c0f0381d028051e40070d80f038130b00505dc6703c0e04c0505c00703c0e04c0208c2b001c0f038020282908c00703813008bc01421001c3603c0e0580202801703c0e0080a005c6001c0f038020280571400703c0e4a80202801001c0f01c02028050001e703c0e04c020a023001c0f03851008050001c7
  | 7, 4, 11 => 0x3c130080a2341b001c0f03813054050ac00703c0e04cfd1d800071c0f03802028231e400731413008c401421001c3622c0e13c02028057038130080a11021001c0f038870180a08c00703c0e008971e400071c0f0381a0640a01400703c0e04c0a015c8001c0e010130080520c0073740404c0201400071c0e04c0224023084007038130080508400071c3603c8504c19028057
  | 7, 4, 12 => 0x3c0e0540a01479001c0e72c02028057280072500f0381300805001c0f04c0a08c1706c0070d80f030130080a015c0f1b8131380a0140070d80f04c020b00506dc0f030130080a08800703c0704c020142b001c3603c0e04c0202872719c0f04c020141b001c0f038120080a0040070bc0e04c0202823001c0f038020042b0001e703c0e02c0220005001c0f0380202897724007
  | 7, 4, 13 => 0x3c070080a01479001c0f038130280505c32703c0e04c02029d1001c0e04c02350050841c703c8701c0602805001c0e144020280508400703c0e04c020b014001c0f2141a0640a01400703c137400a0141b001c0f038131380a00400703c0e0080a73c79001c0f038130080a73800703c0e0080a23418001c0f734160080a01400703c0e04c0219801001c0f0381300805730007
  | 7, 4, 14 => 0x38133f40a1d821001c0f038130085a0ac00703802028971e421001c0f038130080a015d8703c130080a015d7759c0e04c02014210781c703c0e04c020f84c001dd57500e04c0202805703813008e501421001c0404c020280574c00703c0e04c020b04c001c0f038120080a01400703c0e04c02029d2001c0f03813008890001c703c0e04c8800800071c0f0380b008050ac007
  | 8, 0, 0 => 0x22c0e04c020280508400803c0e04c0202805001db803c0e500130080a01400803c0e04c020280544c0083200f038130080a08c00803c0e04c027680a00400803c0e04ca40082c01400803c0e04c022400a01400803c130080a6040506c00803c0e04dd90080a01400803c0e04c02028055dc008038130080a1200508400803c0e04c0a0142305c00803d03038130080a01400803c0e010130080a08c00803c0e0080a014171e4008
  | 8, 0, 1 => 0x3c0e04d580080a01400803c8f038130080a08c00803ddd03813008050001c803c0e04c02770050001c80000f038130080a3d427703c0e04c027680a0140080000f03813008052040070000f038130080a1780070000f038020142b1e40070000f038130280105c00703c130080a0142306c00803c0e0080a014911e400803c0e04c4f0080a01400803c6c038130080a00400803c0e2e413008050001c803c0e04cfd0280505c008
  | 8, 0, 2 => 0x38130080a014210001c803c130080a0141b4400083480e04c020280508400803cc503813008c401400803c0e04c02029e101400803c133f4020280506c00803c6c038130080a0140080003603c0e04c0202823703c0e04c02028230ac00803c0e04c027800a014008038130080a0147908400803c0e04ddf0080a01400803c0e04c027780a01400803c0e04c7c0080a00400803c0e04c020280570400803c0e04c0216c050001c8
  | 8, 0, 3 => 0x3c130080a0141b60000803c0e04c7c0080a01400803c0e04c020b0051d800803c0e04c02248050ac00803c0e04c02029e401400803c0e04c0278c0a01400803c0e04c160080a00400803c8f038133f4020280080000f04c020280106c00722c0f038130080a22400803c0e21c130080a0040080d80f038130082c0140080d80f038130080a01410803c0e788130080a0140080000f038130280505c00703c6c038131900a014008
  | 8, 0, 4 => 0x3c0e01013008050ac0080000f0385904c0201400703c0e04c160080a01400803c0e208130080a08c0080000f04c020280506c00703de7038130080a01400803c0e21c130080a01400803c0e00892028051e400803c0e04de60080a0140082500f038130080a01400822c0e04c4f0080a01400803c0e04c02028056e8008038b904c02028050840087940f038130080a01400803c0e04c02028f508c00803c8503813008050001c8
  | 8, 0, 5 => 0x3c130080a0141b0007b803c0e04c020280500196803c0e01002028051e40080d80f038130080a01417803c0e04c02028050003283200f03813008050ac00803c0e04c020280556c00803c0e04c0202801000098038130085b028050840080d87a03c0e04c020280583740e010130080a01400803c0e04c02028054380081e80f038130080a08800803c0e04de80080a0140080d80f038130080a31005803c0e390130280505c008
  | 8, 0, 6 => 0xd80f038130080a01491803c0e04de90080a01400803c0e04c020282300050803c8f03813008050ac00803cc5038130080a08c00803c0e26c130080a01400803c0e04c02028050005782140e04c020280508400803c0e04c02014230001c803c0e04c020280500009803c1332c020280506c00803c0e04c02028055f400803c0e04ca90080a01400803c0e04c020280575c0083200f03802028051e400803ce404c020280506c008
  | 8, 0, 7 => 0x3c0e04c027b40a0140080000f03813008010001c703c0e21c130080a0f000803c0e04c020296801400803c8f03802028051e400803c0e04c020b00504000803c0e04cba0080a01400803c0e04c02028057b000803c0e04cfd008050001c803c0e20802028050001e80000f038130082c08c00703c0e04c020280563400803c0e04c020640a0040080003603c0e04c020142b703c0e04c0202823001eb803c0e04dea0080a014008
  | 8, 0, 8 => 0x3cb2038130080a00400803c0e20813008050ac00803c0e04c02028050241e83740f038130280505c0082503603c0e04c0201400803c0e04c0a0144105c0080000f03813008bc01400703c0e04c020280531800803c0e04c023d4050ac00803c0e0080a3d4050a400803c0e04c023d4050a000868c0f038130080a01400803c0e04c02028052040083400f038130080a0140080003603c0e0080a01479703c0e0080a0142b1e4008
  | 8, 0, 9 => 0x38133f4020280508400803c0e20802028051e400803c0e04c027bc0a01400803c0e04d730080a01400803c0e04c020b00505c0080000f31413008c40140070000f038130080a11000703d26038130082c0140080d80f03813008920280581e80f038130082c01400803d2f038130080a01400803c0e0080a3d4051e400803c0e04c02029ee0140080d80f7500e04c020280580000f03813008050001c7038130080a01423084008
  | 8, 0, 10 => 0x3c0e04c02014001ec1c852c3603c0e04c020280580000e04c020280108400703c0e04c02028056d400803df2038130080a01400803cb2038130080a014008038130080a0142159c00803c0e04c027c40a0140086c40f038130080a0140083740f04c020280506c00803db0038130080a01400803c130080a0144106c00803c0e04c027c00a01400803d2a04c020280506c00803c0e04c023500a00400803c0e04c020180a004008
  | 8, 0, 11 => 0xd8c803c0e04c0202805803c0e04c020142b00050803c0e04ca40280505c00803c0e04c02028237d00087540f038130080a0140080000f03813008d40141c703c0e04c7c008d80140080000f038510080a01400703cc503813008050ac00803c0e39013008050001c803c0e04c02028010001e80d80f0380404c0202805803c8f038130080a10400803c0e164130080a01400803df3038130080a01400803c0e04c02028050016e8
  | 8, 0, 12 => 0x3c0e5d0130080a01400803c0e04c02028050001e80000f03802028971e400703c0e04c027d80a01400803cc503802028051e400822c0f038130080a00400803c0e04c0b0080a014008000dd010130080a0140077d40f038130080a0140080000e04c02028050840070000f03813008050781c703c8f038130440a01400822c0f1b8130080a01400803c0e04c023500a0140082300f038130080a08c00803c0e04c0202848004008
  | 8, 0, 13 => 0xd80f038130080a0142b80d80f03813008cf02805803c0e04df70080a0140080d80f23c0e04c0202805803c0e04c02028230840082300f0381316c0a01400803c13290020280506c0083683603c0e04c0202805803c6c038130080a1c80080000f038020b0051e40070d80f0394a04c020280583142f038130080a0140080000f038133f40a1d800703c0e0080a0147900050803c0e04c020282306c00803c0e2e4130080a014328
  | 8, 0, 14 => 0x3c0e04c02028010001c80000f038130080a2240070000f038132200202800703c0e04c02028050a4008038130080a0142130800803c0e7e0130080a01400803c0e04c02028a308c0080d80f038130280505c0083480f038130080a00400803c0e04c02028011e400803c0e04c02028054e0008038e404c020280508400803c0e04c02028056a000822c0f038130080a01400803c0e04c020282c08c008038130080a014210007b8
  | 8, 0, 15 => 0xd80f04c020280506c0083480f038130080a01400803c0e2e4130080a0040083740f03813008050001c83480f0381310c0a01400803c0e04c02014410001c803c0e04c02028051e40082300f038130080a16800803c0e21c130180a0140080000f038130089224400703c0e04c02028057f00080d80f038130080a3d405803dfb038130080a01400803c0e7e8130080a01400803c0e04c0202805001f9803c0e04c022482c014008
  | 8, 1, 0 => 0x3c0e04c0216c0a00400803c0e04c028080a0140083200f038130082c0140082300f03813008050ac00803c0e04e010080a01400803c0e04c02028054c40088000f038130080a0040087fc0f038130080a01400803c130080a0147606c00803c0e04c020142b7f800803c0e7f4130080a01400803c0e1b8130080a01400803c0e010130082c01400803c0e05802028050040080d80f0388204c0202805803c0e04c02028050017e8
  | 8, 1, 1 => 0x3ddd038130080a01400803c0e25413008050001c88000f038130080a01400803c0e04c02029dc01400803c0e524130080a01400803c0e04e060080a0140082300f03802028051e400803c0e04e050080a01400803cb2038130080a05000803c0e04c020142b06c00803c0e04c0202805000f4803c0e2e4130080a01400803c0e2c4130080a01400803c0e04c4f0080a08c00803c0e04c028100a01400880c0f038130080a014008
  | 8, 1, 2 => 0x3603c0e04c020b00573740e04c020280508400803c0e0080a0147906c0080006703c0e04c02014007038130080a014410840083440f038130080a0140080d80f038130080a01450803c85038130080a00400803c8f038130082c01400803c0e04ca4008050001c803c6c038130080a08c00803c0e04c020142b08400803c0e04c020280574c0080d80f3140e04c0202805803c0e04c0a0141781c0080000f038130080a234007
  | 8, 1, 3 => 0x82c0f038130080a01400803c0e04c020b0f501400803c0e04c020280533800803c85038130080a01400803c0e04e0a0080a01400803c0e13c02028050001e803c0e0080a0b0051e400803c130080a0141b32800803c0e04e090080a01400803c0e04c7c0080a08c00803c0e04c0a0141005c00803c0e0080a0147908400803c0e820130080a01400803c0e04c02028050781c80000f038130282305c00703c0e04c02028f51d8008
  | 8, 1, 4 => 0x381329002028050840080000f038130080a01432703c0e04c0a3100505c00803c0e208130083e01400822c0f0384f0080a0140080d80f03813008050001c803c13008ad0280506c00803c0e04da40080a01400803c0e208130082c01400803c130080a0141006c00803c0e04e0d0082c0140088300f038130080a01400803c0e04c160080a08c00803c0e0080a28c051e40080000f04c020282306c00703c0e21c130080a08c008
  | 8, 1, 5 => 0x3c0e04c020282300009803c0e04cfd0080a00400803c0e270130080a01400803c0e04c02028050004d803c8701c130080a01400803c0e04da90080a01400803c0e04c4f008050ac00803c0e04cfd0080a00027803c0e0080a0147972400803c0e04c02014760001c803c0e04c020298101400803c8f038130080a04000803cb2038160080a0140080000f038131f4020140071e80f038130280505c00803c0e0094d028051e4008
  | 8, 1, 6 => 0x3c0e04c0a0149105c0080000f038130080520c0070d88c03c0e04c0202805803c0404c020280500050803c0e04c020b00500050803c130080a0141706c00803c0e04c1a0080a01400803c0e05802028050001e80000f038820080a0141e703c6c03813008050ac00803c0e21c02028050001e803cc5038130082c01400803c0e13c02028051e40081e80f04c020280506c00803c130080a3100506c00803c0e058020180a014008
  | 8, 1, 7 => 0xf038130080a00400703c0e04c7c008050ac0080d80f038130080a0141b803c6c03802028051e40081a80f038130080a01400803c0e0080a014010001e803c0e04c02028053e80080d80e04c020280508400803c0e04c020280548c00803c0e04c020280544000803c0e0080a0147970400803e0e038130080a0140080000f1b8130080a01400703c0e04cfd0080a0140080000f038130142b05c0070000f0381300805000847
  | 8, 1, 8 => 0x3c0e04c16008050ac0080000f04c020142b06c00703c0e21c13008050ac00803c0e04c028500a01400803c0e04c0284c0a0140080d80f038130080a014218000940d80f0381300805703c130080a0149106c0088480f038130080a0140082dc0f038130080a0140080000f0380a014171e400703c0e04c020640a08c00803c0e04e110080a014008038130080a0147608400803c0e840130080a01400883c0f038130080a014008
  | 8, 1, 9 => 0x3c0e21c02028051e400803c7f038130080a01400803c0e390130080a0040080d80f038130080a28c05803c0e04c02014100001c803e16038130080a01400803c0e04c02028010007b80000f03813290a301400703c0e854130080a0140080000f038130080a01400703c8f038120080a0140080000f0381310c0a01400703c0e04c020142b0002780d80f038130080a0b00580000f03813008230001c703c0e1f002028051e4008
  | 8, 1, 10 => 0x3c0e04c020142b00009803c0e04c0a0141700217803c0e0080a014011e400803cbb038130080a01400803c0e04c02028051f800803cb2038130080a08c00803c0e0080a0147900027803c0e04c02028055e000822c0f038130080a0144d803c0e04c920280505c008038130080a0142100176803c0e05802028051e400803c0e04c020286b0140080000f0080a0147906c0070000f038131900a01400703c0e04c02014010ac008
  | 8, 1, 11 => 0x3c0e2a402028051e400803c0e04c02028055b000803c0e04c020280530800803c0e04c7d0080a0140081e80f03813008050001c803c13008920280506c00803c0e04c023500a08c00803c0e864130080a01400803c85038130640a01400803c0e04c020180a08c00803cb2038130540a01400803c0e04ccb0080a01400803c0e010130280505c00803e18038130080a01400803c0e390130080a01400803c130080a0141b4a4008
  | 8, 1, 12 => 0x3c0e04c020142b2040080000f2c8160080a01400703c0e334130080a014008038130080a0141008400886c0f038130080a01400803c0e04c02028230001e803c0e04c770080a0140080d80f0381313c0202805803c0e04c02014170001c80000e04c02028230840072300f038130082c0140083200f038130280505c00831c0f038130080a0140080008c0381316c0a01400703c0e04c02028050021a803c0e0080a01479000098
  | 8, 1, 13 => 0xf038b90084801400703c8f038130280505c00803c0e04c7c028050007b803c0e04c020b00508400822c0f038130080a08c0080d80f1b00e04c0202805803c0e04c0a014178740083200f04c020280506c00803c0e04c0202a1c01400803c0e04c02064050ac0080000f038130080a0f000703c0e04c020284808c00803c0e030130080a01400803c0404c020280506c00803c0e04c020b00506c0080000f23c130080a040007
  | 8, 1, 14 => 0xd80f038130080a6d005803c0e04c02028053800080d80f038131f0020280580000e010130082c0140071e80e04c020280508400803c0e0080a014c61e40088800f038130080a014008038130080a310050840083740f038130080a00400803c0e04c02028050013c803c0e00819028051e40080003603c0e04c0a01417703c0e87c130080a01400803c0e04c0a0142b05c00803c0e04c020280500084803c0e04e1e0080a014008
  | 8, 1, 15 => 0x3603c130080a0141b703c0e04e230080a0140080d80f0388704c0202805803c130080a0142b06c0083480f038130080a08c00803c0e04c0a3d40505c0082503603c0e04c02028058000c8038130082c01400703c0e04c02028231e400803cb203813008050ac00803c8f04c020280506c0088880f038130080a01400803c0e04c0201400024308038130080a014170840080000f03802014790001c703c0e04c0202a21014008
  | 8, 2, 0 => 0x3c0e04c02018050ac00803c0e04e260080a01400803cb203802028051e400803c0e04c028940a0140080000f038130080a05000703c0e208130280505c0080d80f038130080a01427803c0e04c022400508400803c0e04c02028230001c80000f03813008a701400703c0e890130080a0140083740f038130080a0140080d80f038130580202805803c0e04c020280571800803c0e04c470080a01400803c0e4a8130080a014008
  | 8, 2, 1 => 0x3c0e04c120080a01400803c0e04c020142b0001e803c0e04c4f0082c01400803c130080a0141b2b000803c130080a3d40506c00803c0e04ca40080a0040080000e04c020142b08400703c2f038130080a01400803c0e2e4130080a08c0080000f038130080a13000703c0e04c02248050001c8038130080a01491084008039cb04c02028050840080d80f038130080a01401889c0f038130080a01400803c0e04c02350050ac008
  | 8, 2, 2 => 0x22c0f03813008050ac00803c0e04c027802c01400803cc5038130280505c00803c0e04ca40080a01400803c0e0080a014790001e803c0e01013008050001c803c0e254130080a01400803c0e04c0216c0a08c00803c0e04e280080a0140080000e0080a0147908400703c8204c020280506c0080d80f038130080a01409803c8f038130080a3d40080000f03813008d801400703c0e008d4028051e400803c0e00806028051e4008
  | 8, 2, 3 => 0x22c0f03802028051e40083403603c0e04c0202805803c0e04c027902c01400803e2c038130080a0140080000f214130640a0140070000f038130b00505c0070d80f038132e8020280588ac0f038130080a01400803c0e0080a120051e40088a80f038130080a0140080000f038160080a0040073200f03813008050001c803c0e04c0a0141700050803c0e278130080a01400803c6c038130082c01400803e29038130080a014008
  | 8, 2, 4 => 0x3c0e04e2f0080a0140080000f038130080a1c800703c0e04c020142b1e400803c130080a0141b00050803d04038130080a01400803c0e8b8130080a01400803cc504c020280506c0082300f03813008660140080d80f038130081902805803c0e04c028b40a0140080008b0384f0080a01400703c0e04c7c0082c0140080381300892028050840080d80f038130080a00400803c85038130080a08c00803c0e01c130080a014008
  | 8, 2, 5 => 0x3c0e04c020142b8c80088c40f038130080a0140080d80f038130080a01400803c0e04c02028056e00080380404c020280508400803c0e04c020b00500027803c0e04c02028053b00080003603c0e04c020141c703c0404c160080a01400803c0e04c160082c0140080000f030130080a0140070000f04c020b00506c00703c0e21c130082c01400803c8f03813008050001c83480f03813008050ac00803e30038130080a014008
  | 8, 2, 6 => 0x3740f03813008a70140080d80f2c80e04c020280580000f038130080a0144d703c0e04c025740a01400803c0e2e413008050ac00803c0e0080a014790001c803e34038130080a0140083200e04c020280508400803c0e04c020280500233803c0e0080a014790017e803c0e04c020b0050040080380404c020282c0140083480f03802028051e400803da6038130080a0140081b00e148130080a01400803c850381316c0a014008
  | 8, 2, 7 => 0x3c0e04c02028050017681e80e04c020280500009823c0e04c02028050840080d80f03813008d40280580d80f03813008060280587543603c0e04c0202805803c0e20813008050001c88d40f038130080a01400803c0e04c0216c050ac00803c0e26c130082c01400803c0e2e402028051e400803c0e04c020b0050000987080f038130080a01400803c0e04c020280538c00803c0e04c020289701400803c0e04c023d4050001c8
  | 8, 2, 8 => 0xd80f038130080a120058038130080a014216c80081e80f038130080a01409803c0e04c0a0141706c00803c8503813008050ac00803e39038130080a01400803c130080a0141b001d680d80f038130080a0141e803c0e0085b028051e40088e00f038130080a01400803c0e04e370080a0140082300f038130280505c00800036038130080a01421703c0e8d8130080a014008038130080a0142b08400803c0e04cfd0080a08c008
  | 8, 2, 9 => 0x3c8503802028051e40080000f038130080a08c00703c0e8f4130080a01400803c0e04c02014001401c803c0e04c0a0141708400803c0e04e3c0080a0140080d88b03c0e04c020280582300f04c020280506c00803cc503813008050001c8038130080a3d40508400803c0e04c020642c01400803c0e04c02028050016980000f038130740a01400703c0e8ec130080a0140083480f038130080a10400803c0e04c028e80a014008
  | 8, 2, 10 => 0xd80f038130080a0147980000f03802028010001e703c0e04c0202a4201400803c130080a0141b08400803c0e04c020280590400803c0e04c0202a4001400803c0e04c02028058fc0081e80f038130080a0040080000f038130540a01400703c0e04c02028c400400803c0e04c022b40a01400803cc5038b904c0201400803e3e038130080a01400803c6c04c02028050005080388204c020280508400803c0e04c0a0b00505c008
  | 8, 2, 11 => 0x3c130080a28c0506c0084440f04c020280506c0080d80f038130080a0141c80d80f038130080a014d9803e43038130080a01400803c0e04c02014230ac00803c0e04c02028df00400803c0e390130080a08c00803c130080a0b00506c0080000f01c130080a014007038136cc02028050840080d8d203c0e04c0202805803c0e04c020280105c0083480f038130084201400803cb2038130082c01400803c0e04c02028230007b8
  | 8, 2, 12 => 0xd80f038b904c0202805803c0e2e4130080a1cc00803c0e04cfd008050ac00803e47038130080a01400803c0e0080a014231e400803c0e04c02028053a4008038130080a014210005080000f0380b0080a01400703c0e04e460080a01400803c0e04c020280591400803d26038130080a01400803c0e04c023502c01400803c0e04c020182c0140083140e04c020280508400803c0e04c02028050024481e80f038130080a014008
  | 8, 2, 13 => 0x380404c02028050000983443603c0e04c0202805803c0e148130080a0140080000f038131f00a0147b70d80f038130085b02805803c0e3f402028051e400803c0e04c02028053880080000f038130080a16800703c0e04c029240a0140080000f03813008800140070000f03813008010ac00703c0e04c020b0050001e803c0e04e480080a01400803c0e04c4f0280505c00803c0e04c020280537c0080000e04c020b005084007
  | 8, 2, 14 => 0xe04c022400508400703c0e04c020280512400803c0e04c020280592c0084240e04c02028050840080000f03813008050ac0070000f03802028050a40072300f03813008050001c803c1313c020280506c00803c0e04c510080a01400803dcd038130080a01400822c0f038130082c01400803c6c038130280505c0080000f03813008050a000703c0e928130080a01400803c0e72c130080a0140080000f03802028011e4007
  | 8, 2, 15 => 0x3c0e04c020b0051e400803c0e04c020142b0007b80002f038130080a0140073740f038130080a08c00803c7f03802028051e400803c0e04c022480a00400803c6c04c020280506c00803e4d038130080a01400803c0e04c02028971e40080000f03802028051e400703c0e04c7c0280505c0080d80f2140e04c0202805803c0e04c020280593000803c0e04c020141b0001c80000f038870180a01400703c0e36c130080a014008
  | 8, 3, 0 => 0x3e4e038130080a01400803c0e010130080a00400803c0e0080a014790007b803c131f0020280506c00803dd4038130080a01400803c0e0080a014791f800803c0e04c020280516000803c0e04c0a0141700027803c0e04c02028054a400803c0e04c160280505c00803c0e04c023980a0140080000f04c0a0141706c00703c0e21c130280505c00803c0e39013008050ac0083480f038130082c01400803c0e04c02014210001c8
  | 8, 3, 1 => 0x38130080a0141b08400803c130080a0141b00027803c0e04c020288d00050803c0e164130580201400803c0e04c020280500217803c13058020280506c00803c0e04e500080a01400803c8704c020280506c0083200f038130080a00400803c0e2e4130082c01400803c850381a0080a0140082300e04c020280508400803c0e04c0a0140105c00803c0e39002028051e400803c0e04c0293c0a01400803c0e04c022480a014008
  | 8, 3, 2 => 0xd80f038133f40202805822c0f03813008b30140083200f038130080a01400803c0e04c020142b0008489480f038130080a01400803c130080a0140106c0080000f0381300805000307038130080a0142172800803c0e04c0216c2c01400803e51038130080a01400803c0e04ca40080a08c00803c0e010130080a01400803c6c038130080a01450803c0e04c0a0141700009852c0f038130080a0140080d80f038130080a014238
  | 8, 3, 3 => 0x3c6c03813008bc01400803c0e528130080a01400803c85038130082c01400803c0e04c029500a01400803c0e04c0202805002538038130080a28c0508400803c130080a0141b0000980003603c0e04c020280170000f038130440a01400703c0e04c02028010ac00803c0e04c0a014177b000803d46038130080a01400803c130080a015d706c00803c0e04c4f008050001c8038130080a0b00508400803c8f038130080a004008
  | 8, 3, 4 => 0xd80f038130080a08c0080003603c0e04c0202805703c0e04c02028f50040080000f038130080a1cc0070000f03813008420140070000f038130080a08800703c6c03813008050001c803c8f038130080a0140083740f03813008050ac00803c0e04e570080a00400803c0e04c020280587400803c0e04c02014410ac00803c0e04c0202a5601400803c0e04c02028f50002783680f038130080a01400803c0e954130080a014008
  | 8, 3, 5 => 0x6800f038130080a01400803c0e04c02028f50140080381313c020280508400822c0f038131380a01400803c0e960130080a01400803d51038130080a01400803c0e04e570080a01400803c13008190280506c00803c0e04c7c008050001c803c0e208130080a0040083740f03802028051e400803c0e0080a014411e400803813008900280508400803c0e04c02028054640080000f03813014170001c7038130080a01577084008
  | 8, 3, 6 => 0x3c0e04c02014000702781e80f030130080a0140080000f0381a0080a01400703c0e04c020b00508c00803c0e04c020280500259803c0e04e0d0080a01400803c0e04c16008050001c803c6c038510080a0140080d80f038e404c020280580000f04c020141b0001c703c0e21c13008050001c803c0e04de6008050001c803c0e04c020290a01400803cb2038130280505c00803c0e04c020282338c0080d80f038130080a0147b8
  | 8, 3, 7 => 0x3c0e04c02028010005080000e04c0a0141708400703cb204c020280506c00803c0e0080a014792a000803c0e04cfd0082c01400803cc5038130080a00400803c0e04c02014010001c803c0e04cd40280505c0081b00e04c020280508400896c0f038130080a014008000d2038130080a10400703c0e04c02028239680080007a038130080a01409703c0e04ca4008050ac008038130080a0142164400803c0e208130080a014008
  | 8, 3, 8 => 0xf038130080a25c00703cc5038130080a01400803c0e04c0297c0a01400803c13008d40280506c00803c13008060280506c00803c0e04c0a1200505c00803c0e04c02014000241c8038131f0020280508400803c0e0080a0147953000803c0e978130080a0140089740f038130080a0140080000f038130082c00400703c0e04db30080a01400803c0e04c0a0141797000803c0e04c0a014170001e803c0e29002028051e4008
  | 8, 3, 9 => 0x3c0e208130080a0141e80000f038130082c0140070d80f03813008050ac00803c130080a0141b0001e803c0e04c020280500262803c0e04c0202805001eb80000f1b0130080a0145070000f038e40080a00400703813058020280508400822c0f038130280505c00803c0e984130080a014008000130080a0141b0840070388704c020280508400803c0e04c02028050005080000f038130080a38c00703c0e04c0202805980008
  | 8, 3, 10 => 0xd8dd03c0e04c020280581e80f038130740a0140080d80f038130080a01441822c0f04c020280506c00803c0e04c0a014177f000803c0e04c02064050001c803c0e04c02028050026580d80f03802028051e400803c0e04e640080a014008038130080a0140108400803c130080a1200506c00803c0e04c02014760ac00803c0e04d1f0080a01400803c0e04c020280598c0080000f038130083e014007038130080a01421000278
  | 8, 3, 11 => 0xf03813008900140079a00f038130080a0140081e80f038130080a08c00803c0e04e670080a01400803c0e04c0a014170001c803c0e04c02028c408c00803c0e390130082c01400803d09038130080a014008038130080a0142100009803cc503813290020140083480f038130280505c00803e66038130080a01400803c0e04c020b0050007b803c0e0080a014761e400803c0e04c0a014171e400803c0e04c0202805001b78
  | 8, 3, 12 => 0x3c0e04c0202805001d6803c13058020640a01400803c130080a0141b0001c803cb203813008050001c82300f038130080a004008038130080a5a0050840083480f04c020280506c00803c0e2e4130280505c00803c130080a0147906c0080000e148130080a01400703c0e04c020282305c00803c0e0b8130080a0140087080f03802028051e400803c0e9a8130080a01400803c0e9a4130080a01400803c0e0080a25c051e4008
  | 8, 3, 13 => 0x2300f038130080a01400803c0e208130080a13000803c0e9b4130080a01400803cb904c020280506c00803c0e04c880080a01400803c85038130080a17800803c0e04c02350050001c80000f03813008230ac00703c0e04c02028057f800803c0e04c02018050001c89b00f038130080a01400803c0e04c020280106c00803c0e04c029ac0a0140080381300819028050840080d80f038132900202805803c0e3b4130080a014008
  | 8, 3, 14 => 0x3c0e04c020142b8fc00803c0e04c020280506c0081e80f03813008800140080000f03802028231e40079bc0f038130080a01400803c0e04c020282c00400803c0e04c020282393000803c0e04c02014000781c89b80f038130080a01400803c0e04c02014100ac0087d40f03813008050001c80000f03813008b30140070000e04c02014210001c703c0e04c020280108400803c0e04c020282392c0081e80f0380b0080a014008
  | 8, 3, 15 => 0x3c0e04c330080a01400822c0f03813008050001c803c0e04c02028059c40083740f010130080a0140083740f038130082c01400803c0e04c020280508400803c0e04c020b0051040080009403c0e04c020140072c80e04c020280508400803c0e04c020280572800803c0e0080a014101e400803cb204c160080a01400803c0e04c02028a300400803c85038130280505c00803e70038130080a01400803c130085b0280506c008
  | 8, 4, 0 => 0x3c0e04c020142b9d400803c0e0080a310051e40089d00f038130080a0140089cc0f038130080a01400803c0e04c020142b05c0080000f038120080a01400703813008d40280508400803c8504c020280506c00803e72038130080a0140080381300806028050840080d80f038130080a01476803d03038130080a00400803c0e04c022480a08c0084440f038130080a0140081e80f03813008050ac00803c0e2e41300848014008
  | 8, 4, 1 => 0x3c0e04c4f0080a0040083480f03813008050001c803c0e04c025340a0140080000f038131380a01400703c0e04c02014790001c8038130080a014210001e80000f03813008660140071e80f03802028051e400803c0e04c020288d014008
  | 9, 0, 0 => 0xe04c020280508400703c0e04c023500a01400803c0e04c020180a01400803cb2038130080a0140080000f03813008050001c703c0e04c020640a01400803c0e04c020280500009803c0e04c020280500400803c0e04c020280500027803c0e04c160080a0140080000f04c020280506c00703c0e21c130080a01400803c0e04c7c0080a0140080000f038130280505c00703c6c038130080a01400803c0e04c4f0080a014008
  | 9, 0, 1 => 0x3c0e04c020280510400803c0e390130080a01400803c0e04c02028050007b80000f038130080a0140070000f038130080a00400703c0e04cfd0080a01400803c0e04c020280508c00803c85038130080a01400803c0e04c0216c0a01400803c0e2e4130080a01400803c0e04c02028050001c83480f038130080a01400803c0e04c02028051e400822c0f038130080a01400803c0e04c020284801400803c0e04c02028050001e8
  | 9, 0, 2 => 0x3c8f038130080a0140083200f038130080a01400803c0e010130080a01400803c0e04c022480a0140080000f03802028051e40070000f03813008050ac00703c0e04c020280524400803c0e04c020280505c0081e80f038130080a01400803c0e04c02028c401400803c0e04c02028050400080000f038130080a08c00703c0e04c02028051d80080d80f038130080a01400803c0e04ca40080a0140083740f038130080a014008
  | 9, 0, 3 => 0x3c0e04c02028a301400803c0e04c020282c01400803c0e04c020280508400803c0e04c020280506c0082300f038130080a0140080000f038130082c01400703c0e04c020280500050803cc5038130080a01400803c0e208130080a01400803c0e04c02028f50140080003603c0e04c0202805703c0e04c02028050ac008
  | 10, 0, 0 => 0xf038130080a014007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 54
  | 6 => 64
  | 7 => 74
  | 8 => 84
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
  | 0, 0 => 0x7f8000003f0000001ffff8070000003e0000001fc003fc00f81ce5999039b6039b36e5666d5fe000000000001fff800000000000000000000003ff8f1de7fff800707cff03e01e0001fc3f3fc0fc01c000000398000033680666c1fffffffffffffe0000000000000
  | 0, 1 => 0xfffff800000003fffffffe00001f8000fffc00007ffe00003ffff3f00fe1e1f3e04e01fc706787077e0003fff00001fff800000000003fc00001fff03f00ffe000000000000f0f39f1df1f1e3bcfc38cbffffe00000000000000000000000000000000001ffc78ef300000
  | 0, 2 => 0xfc7c1807e0ff0ffff01e0601f8000000000000007e0000003fff000e001fe07c0000003f8007f81ff038033320730007366d00ccdab03fc00001fff03f00ffe01fff8600e0000001cc07e019b403fff0c000e1fe000034000330647f81ff000033320000007300000ccda8
  | 0, 3 => 0x7879cf8ec000c18018180407f800003ffe0000000000000000e0f9fe07c03c0003f87e00000000003c3ce7c76000000000000003fff8001ffffc000ffffe00006070000003e0007e01fc003fff0c00001fe000000000000007f81e0038000000730000066d00ccd83
  | 0, 4 => 0xe073966640e6d80000000000001f8000fffc00000001ffffc0000c71c1a666839890067369ae66cb8e07c730d00cebf8ce62c9cc26b1f8c6999bf1927f193246a664a9c0e72ccc81cdb01cd9b7280000000001ffffffff000000007ffff81fe03fff0007ff807ff000003c
  | 0, 5 => 0xfc000000000003ffff1de60000000000f0f000007ff000003fffc3f000000000000fffc00000000000000000000001c7c78ef300000fffff8786307107070e2181e39a00000fff39f1dfff1e3bcfffff80ff000007ffc000033680666c1800003c3ce7c7607060cc2c0c22
  | 0, 6 => 0xfc7fffffe0fffc0ff01ffe0007800000000000007ffffffffffffff00fffff8003ffc03ff807ffe181c1f003f07f860007f0fc00fc0000000001cf803f00f1c01fff8407f80f0f3fffd800000000000000ff000007ffc00000000000000000000000000000000000000000
  | 0, 7 => 0x70000000e600000cda01ffb0600000f0f39f1df001e3803c380b81ce4666fc649039b36e51992a0039c33000736800066dc8ccdab00000000000000000cc00199b06070000003e0000001fc003fc00c00001ffffffffffffffff800007fc00c03ff800607fff003ff003
  | 0, 8 => 0xe00007fe4000000e600001ffb7807ffff0f060e271f01c433c38c40fffffff800000003ffffffffe7fc7ffffff8cfffff992ff3327c0383e6600000d0000fe1f99805600000c0c01c1971f1e3bcf0308b81ce400000000039b36e50000000000000000001f8000000fffc0
  | 0, 9 => 0x3fc0000000003f00ffe00000000707c0003e0000001fc3f3fc00fffffe0007ffc000000000000007039cb3320736c00066d00ccd83ff8fffffff19fffff325fe664f800e00ff001cc000019b403ff6fff0001fff8000003980000666d4000000000e7c01c0078e00f0e02
  | 0, 10 => 0xe3ff96665fffd8000000000000000f83ff001fe1800003c0ffc0f3f00000007fffffffc000000001f039cb3320736df8c9923533254fffff807fffffc0ffffffe00007fffff000000007ffe00000000000ff000007ffc0fc0000007ffe07e0003fff000000000000000000
  | 0, 11 => 0x38007f81f000000000001fe079c0070ccc8001a01cd98323336ac00001e1e73e3b1c1c3886078e6fe3e0fc03e03f0383f81f0f01f20383e000000000000fe1f800001c0e72cc00001a01cd9b72b300ac00001e1e73e3bffe3c779ffff97ffffffffffffe07ffffff0003f
  | 0, 12 => 0xfffff878630713ffffffffffffe00000f003801c71f1e3bcfc00c8000001e18c1c4e3e3c779878e681c1f3fc0f807800000000ff03c000007879cf8eff0000001fff803f18dc3c47c390fc38731b0f19bf1ffe01f83ffffffc07ff807e001fe00000fff8007f800ff0003c
  | 0, 13 => 0x7f8000000000cc001fe07ff8000000000007ffe00003fff03ffffe00000000000000007fffffffffffffffffffff80000ffffc03fc00001fff03800f1c01e1c05f807ffffc001ffffffffffffffc0e0f9fe07c03cfffc0781807e07ffe03ffffff8007ffff000003f
  | 0, 14 => 0xe3f3f0000000000e6ffbfc0000000070cc00001a000198323300ac01c01818039b200033680666c181fffc000ffffffff80000ffffc0070060600e6c80e0cdb8599b47c0e72ccc81cdb01cc00003336a3f00fe0007ffc003fc007ffffe18001fc0000007ff80000fffffc0
  | 0, 15 => 0xfc03ffffe000fffff001ffffff9f8000fffc000001fe00000000f000001ffe73e3be3e3c779fff1f7ffffffffffffe0007f0fcff03f0383e7f81f00f00000000000001fffffffffffffffffffffc00003f00fffff8003f03fc007f8001e71c637332f8c9207319235ccda8
  | 1, 0 => 0x3ffe7f81ffff3f00ffff9ffffffffff0f0c60e2000c1842030627fe0f9ffffc03cfffff87e7fffffffffc3c3183880000000000000fffffffffffffc7070e219fffffffffffffffffffe01ffc03fff0fffffe000000001c1c388600000000003c3ce7c77c7c78ef300000
  | 1, 1 => 0xfc7397ffe0e6dbfffcdb95fffffc0e72ccfc1ffb81cd9b72b33faff1ce5fff839b6039b36e5666d5fffffffc0f8079ffffffffff03ffffff8001fff03fffffffffff87fffff000000007fffffffc0000f81ce400003980039b36e5666c1f039cbff20736c07366dcaffdbf
  | 1, 2 => 0xfc73ffffe0e6fc0ffcdbff99b7e00000f0f39f1dfffffffffc38c80ff01e1e7fffbfc03ff807ffe1800003c3ce7c77ffffffffffffffffff8786000007070e2181e399c0e72fcfb9fdff1fdfbfeff3eec00001818038320383066160611000003ffffffffc7c78ef3fffff
  | 1, 3 => 0x38feff81f19f4000fe5fbfe07ffffff0003ffe07e01ffc03fff0c0e3186607c648fc00c91a1992a7e0003c3c00001fff80000f0e3003fc00001fff03ff8fffe7fff8600000ffff9f1df1f1e3bcfffff800001e1e73e3be3e3c779fffff800003ffce7c760000000000000
  | 1, 4 => 0x7878000038f8f1de7e1c61f807ffffc001f81cc00328000a3f00fe1e180004fffffffffffff81c1f3ffcffc7fc7c7feffffe3f000007801c00e0000f01e1e0065f8e00fffc1cc000019b4033360c00001f9f73fbfe3e3c779fe7ddfe000000000001fff8000000000
  | 1, 5 => 0xfffc0000000003ffffffe600001c7e7e0000000071fdffffc000000ffffe1e7ffffe3e3fffff8719800000000e7c7600078ef300002fc03ffffe000fc0ffffffe0007ff8f8300fc1fe1fffe03c0c00003fe0ffffffc03f03fff87fff81f8001f3fc000078000000fc0003c
  | 1, 6 => 0x7ffffffffffffffffffffff8e7ffffc1cdf81cd9b72b336affffffffffc03c00000000000000038000000730000066d00ffd83000000001cf8038f8f1de7e1c05fff80ffffffe07fffffc03fffffffffffffffffffffc00000000001fe0c000fff87f807ff03fffc3
  | 1, 7 => 0x3fc00001fff03f00f1c01fff85fffff000000007fffffc00000000ffffffffffff0003ffff8001f800003c3ce7c77c7c00000f0e30fc739000000003fffcdb940000000000000000007e01ffc03fff0c0ff01e1e7fffbffe3fff9ffff9fe0003fff0007ffff80000ffffc
  | 1, 8 => 0xfffff8001fff03fffffffe00001fffffffffffff81fe003fc000f3f0001ffff3e3bffffc779fffff000003c3c00001c7c00000f0e3000000000000003ff8fffe7fffe600000fffc0000000000003ffff000001ffffffff000000007fffffe39cbfff0736c07366dcaffdbf
  | 1, 9 => 0xfe1f9fe07e3818100340320fe3200804009000fff800000000fc03fffe000007e01fffff0007ffff992ff3327c03fffff81ffffc000ffffffe07e0707c0003e01e0001fc3f00000c0000000073e0000000000000007fffffc3ce7c77fffffffff0e32
  | 1, 10 => 0xfc0007ffe00003f0000001ffff800000f3f7ff3df1f1e3bcfcf9d801c0000003980039b36e5666d5ffffffffffffffc7c78ef3f0e3203fff8001fff00000ffffe00007fffffccc81cdb7ffffffff336ac0ff000007ffc0fffffffffffff81c1f3fc0f8079fffffffffffff
  | 1, 11 => 0xfffffffffffffc000cda0199b07fffffffffffff80000000000003ffffffff80000ffffffffffffe7e3e0c03f07f87fff8000000fc003ffe0001fff03f00ffff9fff87c0e72ccc81cdb7ffffffffffffc0000000000000039b36e5666d5800003c3ce7c76000780f0f0032
  | 1, 12 => 0xfffff8786307100000e0181e01a07f800003ffe00001fc003fc00c00001e1e7fffbe3e3c779ffff9f1ffcb332fffedff37ffcafffeb038c00001f1903f0032400664803f18d030460200e02040100c1107e31a6607c008fc64c91a9980a01fffffffffffe0007fffffffff
  | 1, 13 => 0x1f8c68001f1903f193246a6648000000ffffffff8001fffffffffc0ff01fe07ffc0fc03ff807ffff81c634000f8c920001923500000fc7397ffe0e6d80ffcdb9599b7e00000f0f39f1dffffe3bcfffff8000000000000003fc007f8001e00000000000001ffffffff00000
  | 1, 14 => 0x7879cf8ef8f8ffdffffc7e000000000000071f00000000003fffffffffffff039b36e5666d5fe39cbfff0736c0000000000000fffff8786307100070e2180001a07f800003ffe07e01ffff3ffffc7e31a666fc649fc00c900199207e39ff3320736c07fe6dffccdab
  | 1, 15 => 0xe0038f8f1de781805ff07c000000007fffffbfc000038fcfdff97f9be039bfeff7fedffe01f3fff0007807f800fc0003c038c68001f1927f193246a664a9f8f83000c00e00e0e00400007000fc000007f980fc03fe807ffe1800003c3ce7c77c7c7fffff0e33
  | 2, 0 => 0x3ffffffffffffe00000f0f39f1dfff1fffcffffcf81ce5999039b603ff36ffe66dfffc1f000000001fffff0fc00000fc7007ffe0e603fffcda01ffffffffffffffffff800e0003000033f000199900000fffc00007fff4000003fffffffe00000000ffffc
  | 2, 1 => 0x7fffcf8ff8f8f1de7e1c7c00000000000007e32648d4cc953fffff9997fff600000000000007e0003fff00001fff80000ccda8fc0007f8000003fff00001ffff9c7ff2cccbfffb01cd9b72b336aff0001fffffffffffc00007ffff800003fc000001c7c78ef3ff03c
  | 2, 2 => 0x7ffe000ffffffffffffffe07f800003ffe07e33ffcd7fff5ff0001fff80000fffc00007f81e01fe00000f8001f807ff00fffc303fff8000307100000e2180000200000fff39f1d800000003fc0f3ffffe0007ffffffffffff8000181fffc000000000007ffff00000
  | 2, 3 => 0x3fc0000000003f00ffe01fff81f8ff3ccfc1ffb81cd9b72b336af81fe799903ff7039b37e5e66d5800000000e7c77c7c78ef300002000007ff800003ff800001ffff80707c000000000001fc3f33000ff00ffffffffff03fc007ffffff800003fffe7c7600000000ffffe
  | 2, 4 => 0xfc7397fffcfefc0000000000001f8000fffc00007fffe3bcfffff000001ffffffff000000000000001fe00000fff81c007ef00fcf83000000000000007070e2181e39a00000fffffffffffffffffffffc01c0000003980038336e1666c1fe0003fff00001fff80000f0e30
  | 2, 5 => 0xff8007ffff0003ffffe001ffffff8000fffc00007ffe00003fff000ff1a0007ffc9fc03ff9afffe1800003c3ce7c77c7ff8efff0e3ee07397e7c0e6fc0fecdbf799b7607fff0003fffffe01ffffffff0c0ff000007ffc00003ff8000001f039c80000736c07366dca00003
  | 2, 6 => 0xe073fe6640e6fc0e6cdbff99b57f8f8000fc1fe07ffe03c0003f0001c000000398000033680000007e01cbfff0006c07f800ca0003ce073966640e6d80e6fffff99b5607f800003ffe07e019b403fff0c0000000000000000000007ffff800003c3ce7c7600000000f0e32
  | 2, 7 => 0xfffffffffffffc0000000000079fffff0f0c60e20e0e000003c733ffffe00000000ffff36e5000007ffe03ffffff80000000000000003fc00001fff000000000199b01f807ffffc001f81fe003ffffffc01c000000398000000000666c0003e0c00007f8600000f0300000
  | 2, 8 => 0x3ff8f1de600001fff80000000007fffffc00000000e0000007c000fc0000007ffe0003800000e7f01f807ef00fffc3fffff8786307107000e2001e3820707cffffe01f8001fc3f3fc0fc0fff80007fffc0003fffe00001f039cb3320736dff366dcafffeb
  | 2, 9 => 0x3fc00001fff03f000000000001fff80fffffffd80000000000003f00ffffff3e3fe3ffc77ff871f000003c3c0007607c000f300030fc0007ffe00003ffffffffffffe00000000000007ffe00003ffff00e0f9fe07c03cfc03f87e7ffff800003ffcffc7fc7c78ef3ffe3f
  | 2, 10 => 0x38000001ff803f00ffc01fff87f8f8300001fe07ffe03c0c03f000e0f9ffffc03c0003f87e7fffffe39cf33f0736e07fe6dcbccdabe073966640e6d80e6cdb9599b560707fff03e01f8001fc3fffc0ffffffffff80000fffc00007fffe7ffffffff0736c0000000000000
  | 2, 11 => 0x3fc00001fff00000cda000000007fff0003ffff8001fffffffffc0ff01e1e7fffbe3e3c779f87197e0003fff00001fff80000fffff00000007e0ff0c0000000001f8000070cc00001a01cd9b72b336af81ce5999039b6039bfeff7fedffffffc00000001f807ff0000000
  | 2, 12 => 0x66640e6d80000000199b57fffff000060e00e0e1c4303c707ffffffe07fffc000000000000071ffcbf3effffe0000000000000000007879cf8ef8fefdff7f9f77c0000ffc800007fcc00003ffff00000000000000e3e3c779f871901fffffffffffe0000710cfffff
  | 2, 13 => 0xfffff800000003ffffe1f80000000000000000000000000000000381ce5fff839b6039b36e57fffffe01fc3c3000080038000c0000c03fc00001fff03f00ffe01e1c05f8e72000000007ffffbfec000000fff9fe07fffc00000000000007039cbfffffffe07366dcafffff
  | 2, 14 => 0xfffffffffffffc00000001ffffe00000ffffffff80000000000003f0007fff80003fffc0001ffffe70000333200001ff300000fffe8000007ff8000038f800001ffc7807ffc000000007ff1ffffc0000000001e1ff3ffbe3e3c779f87f97e3e0c03207305fff80f0300d80
  | 2, 15 => 0x70000000e603f0000001fff81f807ffffc001f8000000000000000000666fc649000000001992a000003c3ce7c77ffcf9ef7f3e76fffff800000003fffffffe000000707cff03e01e0001fc3f3fc0fc0e3006067c649fc60c918999280001fc0000007e000000ff00000
  | 3, 0 => 0x7ffffffff8f8f1de7e1c6407f800003ffe07e01ffffffff0c00001e1e73e3b0003c7798000101fe00000fff81f807f000fffc3fffff8006307107070e2180038200000f0f39f1dffffe3fcfc3fcb8ffff9997ffff039bffffe66d58039c80000736c00066dca00003
  | 3, 1 => 0xfc73966640e6d80e6cdb9599b5600000f0f39f1dfff1e3bcfc38cbf000601f8000303fc0001800007ffffc00000001ffffffff0000003fc00001fff03f00ffe01ffffffffff0000000001cdff7f80000000001e1e73e3b03e00079800187ffffc00000001ffff8ef300000
  | 3, 2 => 0x383e7f81f00f0000fe1f9fffffffffffffc0000000000000000007e31a666fc649fc64c91a8000000000000000001f8066000fffc3000007879cf8ef8f8f1de7e1c643f18d0037e324fe32648d40090000001e1e73e3b00000000787197ffffc00000001f807fffc00000
  | 3, 3 => 0xfc03ffffe000fc0ff000000007800000f0f3fffff1f1e3bcfc38cff0001e1e00000fffc00007fff800000000000001c7c78ef300000fc73fe7e60e6d80e7cdb9d99b5e00000f0f39f1d800000000000000ff0000003980fc03ff807ffe1ffffffc3cffff60000000000000
  | 3, 4 => 0x3fc00001fff03f00ffe0199b07fff80ffffffe07ffe00003ffff3ffffe181001841c1c3886060c4fffffffffffffff807ff0000000fffff800000003fffffffffff8007ffcfff3ffff80000000000003fffffffffffc0000000000000001fffc000ffffffffffffffffff
  | 3, 5 => 0xe073966640e6d80e6cdb95ffffe3f00c3337e0047e32640d0cc9500e0f9fe07c03c0003ffffff81f8039c80000736c00066dcaccd83fffff8786307107070e2180000007f800003ffe07e01ffc03fff03ffffffffffffffc0000007ffe000000000000001fff80f0300fc0
  | 3, 6 => 0xff83e7ffff00f00000000000001fffff000060e27fffffffc00004000001e18c1c400000000078e680000000000001c7c78ef3f0e320383e7fffffffc000fe1f9ffffe00000ff03e01e000000003fc0ffffffffff80000ffffffff800007e0003c3ce7c77ffff8ef3f0e32
  | 3, 7 => 0xfc0007ffe000000e600001ffb7800000000000007fffffffffff0c0fffe0007ffff0003ffff800007e01fffff0007e07f800ff00000000007878000ef8f8f1de60006000000000000000001ffffc0000c0ff000007ffc00003fe807fec1800003fff0007e000000000003c
  | 3, 8 => 0x383e7f9bf19f4000fe1f9fe4fe3800d333400048032000d400053fe3ffffffc67f03fcc97f8001e7ffffc00000000000000000000003fc00001fff03f00ffe01fe007ffffffffc001fffffffffc000f3f00fe0000000003fc007f800000038033320736c00066d00ccdab
  | 3, 9 => 0xe073f7fe40e6f80e6cdbfd99b7fc0e72fffc1cdf81cd9b72b336fffff000007ffc0ffffff807ffe1fffffc3c0180083838710c0f00d03fc07fffffffff00ffe01ffffe000000003ffe0000000003fff0f800e59990003603980065000147e380803f07305fff80d0200fc0
  | 3, 10 => 0xfffffffffffffc000ffffe0000607fff0003ffff80000000000003ffffe00000000fffffffffffff80000000000001ffffffff00000000000001ffffc00000000000063f18d3337e324fe3200000cc9507e300666fc640fc64c9001992a01c1f0000f80780007f0fc00003
  | 3, 11 => 0x38007879ff8ef8f8ffde7ffc67c0e720000000071fdfbfec00003f0001ffff3e3bfffc00007fffe7039cbf3ee7f7e07366dcaccdabfffffe6640e6d8000000000000000e00f0f39fddf1f1fbfcff3ecf8fcfd999039b6039bfeff666d5ffc1f3fffffc7e0000000000000
  | 3, 12 => 0xfffc07ffffffefffffffe7ffffe0707cfff3ff1f8001fc3f3fc0ffffffff9f73fbffffffffffe7ddffffffffffffffc7c78ef300000e00007e7dcf8ef8fef1de7f9f7407ffcfff3fffffff1fffffffffff0001fff80000e3e00000787187039cb3320736dc7f7effbccdab
  | 3, 13 => 0xfc0007fffcf8ef8f8f1de7e1c65fffffffffffff8001e03c3c00cbfffffe1e73e3be3e3c779f87197e3e0c00000001fff80f03000001f8c6999bf19240000000000001c7e72cccbfcdb01cdff72bff6ac0e0f9ff87f83e0383fe7f7fe1ff1f9fbfc0f80780737fdfeff03f
  | 3, 14 => 0x383e7ff9f00f38f8fe1f9ffc7fc0e72fcf81cdb71fd9b72bf3eeffffffe1e73e3bffffffff80000000000c0ce0c13c0c1823130210ffff97ffffffdbffffff95ffffffffffffffffffffff9b72bffffffffffffffffffe3fbf7fdfe7ddf039cbf32e737c0737edfafcdbb
  | 3, 15 => 0xfffffff81ffff3ffffffffffffff80000f0c00000e0e000003c7300fff9fe07fffcfc03ff807ffe1803e0000007f81f8000f0000fc0fffc07ffe00003fffffe01ffff9c7ff2fcfbfffffffdfffeffffeff0001ffff3e3b000000000000001fff3fc0f8079f807fffcff03f
  | 4, 0 => 0x780f80f8f801c0601c01fffffffffffff81cdff7fbff6ffffffffe07c03c0003f87e7f81ff00003f3e00001c7f00000fcfb8ffffff879fffeffffffffffffe7f8000fffc0000000000003fc0f3f0001fff80000fc0000007ffe07ffffc00007301ffffffffccd83
  | 4, 1 => 0xffffffffe0e6dbffffffffffffff8e72ccc81cdb7fff9b72b336ac0e0f9fe07c03ce3e3ff7fff81fffffffffffffffffffffffff03ffffffffffffffffffffffffff8600000000000007e0000000000038fcfdfff7ffbfe3fbfffffffdf81fe03c00ffff1f807fff0ffff3
  | 4, 2 => 0xfc7c1807e0ff0c0000000000001ff07cfffc00007ffffc3f3ffff00ff018187fff2ff83ffe17fff1fffffc000000000007f0fc00000007000001cfe03800fde01f9f07fffffffff9f1dfffffffffffff80e0f9e1e73e3be3e3ff7ff87197ffe03ffffff81f807ff00fffc3
  | 4, 3 => 0xfffffffffffffffe6fff95fffd607f8000001cc07e01ffc033360ff000001f80000fffc0000007e07fffffffffffffc7c00000f0e30fffffe6640e6dbfffffffe00001c0e72fcfb9fdf800000000000038ffe5999039b6ff9bffe5666d5ffc1f3fffffc7ffffffefffffff
  | 4, 4 => 0xfffffe0600e0cbffffffff81845ffffffffffffff1f1ffbffff8fffffffffffffff000000007f81e01fe0000000001ffc7fff3000000383e7f81ff8f3800ffdf9ffc7ffffffcccbfffb7fffffffffffafffffe00000000e3e3c779800007fffffff2ff37dffffffffffdbf
  | 4, 5 => 0x383e0000000038f8ffdfe00001f8000ccc800007ffe00003336a381ce599973fb6e39bf7e57e7d5fff9fbfffff37dfffffdfeffffffffff8001cf803ffffffffe1c05ffffffffffffffffffffff336affffffffffffffffffc779fffff71c1f3ff2f80780737f0fcffdbf
  | 4, 6 => 0x3fc00001cf803f00ffe01e1c05ffffffffffffffff1fffcffffcffffffffffffc0ffffffffffffffe0003fffe0071ffff80f0ffffee3f3f7fe5fe6f80000000000001c0e720c0800c2000c1842030627ffffe0007c000ffffffffff801fe39cbfff00001fffe6dcaffffc
  | 4, 7 => 0x3fc00000307007000e2001e383ffffcfffffffe7fffffff3ffffc0ff01e1e7ffc0ffe3ff807fff981f800000ff3000007fd00ffd83e3ff96665fffdbf00ffe01fff860707cfff3ff1ff1f1e3bcfc38cbf1ce5fff839b6fffc00007fffe7ffffffc000001ffffffffff03c
  | 4, 8 => 0xfc0007ffe0e0cbfffc1985ffffc07f800003e0007e01ffc03fc00ffffffffffffff03830661606117e0000000000000000000000000fc0387ffe000d3fffcc191fffffc7e7effcbfcdf01cd9b72b336affffffffffffff039b36e5000007fffffffffffffc0078e00f0e02
  | 4, 9 => 0x387e79cf8ff8f8fddf7f9c77f8000ffff9f007fffe3803ffffbffffffffffffffffff87e7ffff8fc63400000001f8c99235000001c000199a00003f1900000664a9c7ff20003ffe07fcdfff2bfff0f81ce5e1e73e3be3fbf7fdf871901fff3fc0ffff80007f0fcff03f
  | 4, 10 => 0x3f3e7f81fe6f0000ffbf9ffb7ffffffccc81cdb01cd9b72b336afffffffffffffffc03fffe7fffffffffffffffffe0007f0fc00000fffffff81f00f00000000000001ffffffffffffffffffffffffff3f1ce5ffff3fbffffff7fdffffff1f9fbff2ff37c0007f0fcff03f
  | 4, 11 => 0xfffffffffffffc000fe001fe007c7f80cccbffe07fcdffc03fffaffffffe1e00000fffffffff87187038080320730407300d0200d80ffffffff9ff8ffffffffffffc7e0700c3303e0040000640d0cc0500e0f9ffe7fe3f00000000000007e0003fc000001fff80000ff03c
  | 4, 12 => 0xff83e7ffff00f0000fe1f9fe07fff07cff03e01e7ffffc3f3fc0fffffffe1e73e3b000000000000001c000000ffc01c007fe00ffe03fffffffffffffc000cc1919805607f8000000000000000000000000ff01e1e73e3bffe3fff9f87197ffffc0000000007366dca00000
  | 4, 13 => 0xfffffff81f00f3fffffffe00001fffffffffe01e7fffffffffffff8ffe400000000ff9bffe5000007fffffc00e0071fffffffff0032e07397e7dcfeff8f8f1de7e1c6407ff0cc03fffa7e01fff23fffaf8fffdff97fffeff9bffff7ffffffffff30000069ffffffffcc02b
  | 4, 14 => 0xe0f81e00c0040000380607806fffffffffffffffffffffff0e32fffffe66400003ffffffff99b51ff07cffffe01e7ffe00003ffff3fffffffffffff03980000666d47fffffffffffffffffff00fffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xda4a47faea4d03f6f56ab9ffff8074205503e44a2401fc003fc00f83ce5999179b6279b36e5666d5ff2522aa800001fffab55c554bcb75cbfaffaddafffcf7fe7fffe09747cff03e45e2457fc3f3fc0fe03c408891799425133680666c1ffffffffffffff24854aa3aab43
  | 0, 1 => 0xfffffd551090affffffffeaa979fc948fffd49a07ffead573ffff124590b4a73e10e10fc706787077f2523fff52681fffab55cffffc93fd02aaffff53f44ffe01fff864a297f0f39f1df1f1e3bcfc38cbfffff5544242b9242a551800007faf7eaa884857ffffbfff554bc
  | 0, 2 => 0xb45c1807e0dd0edd401e0601f8124900555d49a07e88ad403fff012e8d1fe07c89448aff82e7f81ff079833322f3284f366d48ccdab93fd02aaffff53f44ffe01fff8725f20555dfdea7e89bf403fff0d2a8f1fe03c8b448af786e7f81ff02103332022004f322548ccda8
  | 0, 3 => 0x2514bf879cf8ee8d0e1d47c1c0527fa0555fffea480152802aad0d2e8f9fe07c8bc48aff87e7f81f928a5fc3ce7c7704850aa3a0a0201b5b80015b2fc000a95460000727d20555fedea7e89fd403fff0d28091fe02800048ad582e7f81e497c815577f7a96a266d00eefc3
  | 0, 4 => 0xe0f3966645e6d80808910511207fc948fffd49a0492000002aad0233c5accd1799d2577369ae66cbaa57c730d29deb219662c9cc26b1f0c6999ba19276193246a664a9c1e72ccc8bcdb13cd9b72b336ac00000aabbdbd400000000555a1c9fe8000084801fa27ff0055480
  | 0, 5 => 0xff5efd551090afffff7ffeaa9796c900f5fd49a07ff8ad543fffc3f9291fffa9340fffd5aae7fffe128a5e82884857c7c78ef350430daeb40786307107070e2181e39bfebdfffffdfbdffffeffffffffa4ff40aabfffd4b513b780777e1928a5fc3ce7c7747870ee3e0e22
  | 0, 6 => 0x6c16fd550090ac0bb015fe00078000000000000036dead571552f1b00bf5540002b6f515ad1aaa4025d1f2a97826d0915ff0fc55b7c935c02aafefd43f44f7e01fff856ffb7f5ffffffc92152a8eaad0edff6febffffff9242a551d55a1928a5e8288485704850aa300000
  | 0, 7 => 0x92f902aaefef53f44dfa01fff864a297f0f39f1df1a1e3a8fc380b83ce5332aa262279b36e5333746079c33122f3684b366dc8ccdab80e10222456650944cca0199b0697468ff03e44a2457fc173fc0fc00000aabbdbd46dbd5aae7ffff93d08d568f912e9487f003ff003
  | 0, 8 => 0xea4247fe4a4401bef56ab9ffb7849420f0f1294271f0b1143c38c406d6eaabeb76b0002a551d55a03f877eeedd0cd7b5d992ff3327c4ba3e7701522f122bfe1f9ba07e4a297e0e29e1df1f1e3bcf430cb83ce511002022279b36e5222546d2523fd752681fb7ab55cffffc
  | 0, 9 => 0x93fd0000109003f44ffe00aa9009747cff03e45e2457fc3f3fc0fffffffffffffff9242a551d55a1f079cb3322f36c4e266d82ccd836d06fd551010ad2bb325fe2207995e68ff49fcca36dfbf573ff6fff9291fffa9340b7d912a4777f4008a01414e7c21c2078e00f0e02
  | 0, 10 => 0xf3ff96eeffffda480a950555686942cbff015201a456ae97ffc0f3f929155414894fffd5aae2aa5ff079cb3322f36c944cd8969991725b5b80515b2fc090a954600007fffffaaa21215ffffffffd552f24ff40aabfffd4fd13ff807ffe1ff2523fff5268124800000aab40
  | 0, 11 => 0x4ba347f81f225122bfe0b9fe07fc1c70ccc8acda13cd99723336ac9452fe1e73e3b8e5e9dd7d2d4748a453c03e12f0a96781f0f01f24ba3e5501000a122bfe1f8aa079c1e72cc80b45b13cd9b72b312aedd72febffbf7bfff3dff9ffff936dbfeaa8ad97e05dd4aff0003f
  | 0, 12 => 0xdaeb4078630711f6f5eab8bebfa4a297f0a3961df1f1e3bcfc10c89452f4b5ce5efe3e3c779ad2b8a5d1f3fc0f9178915ff0fcff03fb75cbfaffefdeffd4f7f47fff847431ac3c4dc391dc38731b0f19ad172e01f8376bb75007d1807e049fe81557fffa9215d4a5caab7f
  | 0, 13 => 0x4aa347f80f225122bde0b9fe07ffc948fffd49a07ffead573ffff3fffff5544242b9242a551800007ffffffffffffffffffffffffff93fd02aaffff53c40f9c01f5e86d805faaa00015b7fead7fd552f12e8f9fe07c8bc2512a2d055241b6dba2aa8ad92805dd4a5c0003f
  | 0, 14 => 0xebf3f5541080a9befffbfcaa97881470cc00a45a004598323300ae83c65899179b6271336c1666c180dadc000ad97edb7fffff554bfa0f1962645e6d89e4cdb8599b47c1e72ccc8bcdb13cd9b72b336adb00bffffbdbff02ec007fd55bfc9245d557526d7fa22b5a3fffc0
  | 0, 15 => 0xfe4affffea4daffff56bffffff8d8048aaa00000017600170000f1bc5bfffe7be3bebefdf7ffff1f7fffffffffffffb5dffaffffb7f4ba3e7f81f22f0000a814154007ffffffffffffffffffffffffffdb00bf5540002b02ec007f8001e70a31733282a124f332769ccda8
  | 1, 0 => 0xdbffe7fafffff3f6fffff9fffffb5d680f0c60e20a0c1842038727ffaf9ffffdbfcfffffafe7ffffed75a03c318388200040000a141daeb42faef6f507070e2195f79ffffffffffffffffa9ffe8ffff0f6bad0140000001c1c388602846128a5fc3ce7c77c7c78ef3f0e32
  | 1, 1 => 0xfefbd7ffefefdbfffdfbbdfffffc1e72ccdcbdfb13cd9b72b33faffbef5fffbfbf6b7db36e5777f5fffffffe8fd97fffffffffff4bfffffffffffffffffffffffffffffffffaaa21215ffffffffd552f383ce5999179b6279b36e5666d5f579ebff27f36cdf7efddeffdbf
  | 1, 2 => 0xecf3ff7745e6fc9ffcdbff99b7e4a297f0f39f1df7ffeffffd7afadff6febffffffff53ffd1fffe1928a5fc3ce7c77dfffbffff5ebedaeb40786205007070e2181e399cbef7fcfbbfdff3fdfbfeff3eec80425818138322383066160611128a5fd7ffffffc7c78ef3faf73
  | 1, 3 => 0x4ba7eff81f32f522bfe5fbfe07ffffffffffffffffa9ffe8ffff0c6c318662e8648d824c91a1992a7f2523ebc42401fffab55cf5ebcb7fdbfafffffffffcfffe7fffe64a297f5ffdfbdf1f1e3bcfebdc89452fe1e73e3be3e3c779f8719378b7fffcf7c7704850aa3aaa02
  | 1, 4 => 0x2514bf8798d8af8f8f1de7e1c60d805faaa000158164003ac000a120090140000006dbd5aae2aa5e37dbffffcffd7fd7dffeffffe3f0100a7801c20e1028f01e1e0065fdf68fffdfdea5ba99b403bbf0c9452fe9f77fbfe3e3c779fc799ffaf7eaa884857ffffbfff554bc
  | 1, 5 => 0xfffffd551090affffffffeaa979dfeffaaa21215f7ffffffd552f096d6fe1e77ebfe3e3e779f8719808a5c000a587600050aa3000026c02fd550000ac0bb001fe0007968b8300fc1ba1dba803c0c03f01be8ffff47c8bf4aeff87fff81fa40172a8000050015800fc0003c
  | 1, 6 => 0x2aaef6f51b6f56ab9fffffd9e7feee8bcdf93ed9b7af336affffffffffffff9242a551d55a1c178815527f328da26fd00ffd832514bf879cf8ef8f8f1de7e1c65fffe8ffffffea7fffffd73fffffffffffffffffffffffffffffffc9fe8d557fffaffa27ff03fffc3
  | 1, 7 => 0x93fd02aaffff53f44ffe01fff87fffffaaa21215ffffffffd552f006d6e00056cbf0002a55180001928a5fc3ce7c77c7c78ef3f0e32fefbd55500808bfffdfbbcaa97800000000000003688ad40155202dff6febfffffffff3fff9ffff9ff2523fff52681fffab55cffffc
  | 1, 8 => 0xffffffffffffffffffffffffffffffffffffffffc97752bfeaadfffd7bfffffbf7bffffdffffffff120003c3c42401c7c28450f0e3000000000000001b6c56aa0aa96000000555d49a0000000002aad009452febffffff82428551d55a1ff7debfff7f7edfffefddefffff
  | 1, 9 => 0x122b560b8aa0782818100340320c82000804009036fff954042428fdbffffe2aa5e36017eaa80005695d890ff1103c4bb7fff81fb2fd22bff5fffe07e034340002a45e0001502800000c9452fe1e73e3b82428551d05017fffffebce7c77fffffffff5ebe
  | 1, 10 => 0xfe4a47ffea4d03fff56ab9ffff84a297f1f7df3df1f1e3bcfcb9ca03c4088917994259b36a4666d5ffffffffffffffe7c7cef3faf7301b5b80015b2fc000a954600007fffffeeeabedffffffffff776fe4ff40aabfffd4fdbfffae7ffffa5d1f3fc0f9178db7ff5fcff4bf
  | 1, 11 => 0xfffffffffffffedd4edf47ddf87b5d685f5dedea080010002aad0fffffffffeb76bffffffffffffe5a2e0c03f06e876ea00f0300fc0dbffe7fafffff3f6fffff9fffffc1e72ccc8bcdb37dfbf77b776fc0000000000000259912a422254128a5fc3ce7c7785c78af3f0a32
  | 1, 12 => 0xdaeb40786307106030e0181e29b27fa0555fffea6c01fe803fed0c9452febffffffe3e3c779fd7b9f9ffcb777fffedff37ffcafffeb130c0088ba1903600324006648034108030440200c02040100c1107c31a66468409d864c91a9980a00dadd557ffffe00054aa3aab43
  | 1, 13 => 0x1f0c6999ba19276193246a664a800000555dedea000000002aad0f6ffd1febfffd4fdbfffae7ffff808214000808120001022100000ecf3d77745e6d89ffcdbbd99b7e4a297f0f39f1df7ffeffffd7af8000000000000000ac002e0001e128a5e82884857dfffbfff554bc
  | 1, 14 => 0x2514bf879cf8efafbf7dffebc7c4a297a0a21215f1f1e3bcd410c3fffffffffffffb7dbb7f5f77f5ff7debfff7f7ed24844882aab4348a34050010210003080180001b27fa0555fffea7edfffd73ffffc7c31a666e8649d840c910999207679ffbba2f37e4ffe6dffccdbf
  | 1, 15 => 0x2514bf0714f0ef8f8f1de7a1865fffffaaa21215ffffffffd552f3afcfdff97f9be6fbffeff7fedfb60172aa80005005d800fc0003c010428001010252093246a2202920900000c00a00a0800400007024fe40aabffbd4fd13fe807ffe1928a5fc3ce7c77c7c78ef3f0e32
  | 2, 0 => 0x2514bd051090afbfff7ffeaa9784a297f0f39f1df7f9effcfd7acb83ce5999179b627bf36ef666dffff5f2aa880051fffff5fc554bcfefb47ffefef53fffdfab9ffffffffffffffffffc92752abeaad3ff9291fffa9340fffd5aae7fffe0000015577b7a800000000aab43
  | 2, 1 => 0x2514bf879cf8ef8f8f1de7e1c64000000000000024122405044053fffffffffffff9242a551d55a1ff2523fff52681fffab55cffffcfe4a47ffea4d03fff56ab9ffff9e7ff2dddffffb5bcddbf2bbbfaff9291fffbdbd4fffd5aae7ffffb78b7ffe8d4857d7dfbeffff43c
  | 2, 2 => 0x1b6f56ab8aa97927fa0555fffea7e9bffc53fff5ff9291fffa9340fffd5aae7fffe49fe81557fffa9fa27ff00fffc300a100000102100000800000002de2dffff3df1de577eebfffe8fbfffff55456cbfffffffffaaa5f80dadc0008485600054aa300000
  | 2, 3 => 0x93fd02aafadd03f44ffe01fff81e9ff3ccfcbffbdbed9bf2f33faf83de799917db7279b37e5e66d5928a5e828a5877c7c78ef350432fe4a47ffea4d03fff56ab9ffff89747cee02a45e2457fc3f3740fdb00bffffbdbff02ec007fd55bf800001557736a000000000aab42
  | 2, 4 => 0xfffffffffffffe490a954755687febdfffff5bb5ffffeffffffff09452febffffff82428551d55a1c9fe81557fffa9ea27ef00fefc300000000000000307062180a1184a297f5fffffff7ffeffffffffe83c65899179b6279336e1666d1ff2523fff52681fffab55cffffc
  | 2, 5 => 0xffeb47ffff6f53ffffeab9ffffffc948fffd49a07ffead573ffff24ff4aaabfffddfd13ff90fffe1928a5fc3ce7c77c7df8efff0e3ee4f3bf6745e6fc9fecdbf799b7727fb7555ffffffe89ffe8ffff0c06d4000056c940002a50000001f079ca2202d16c4f366dca444ab
  | 2, 6 => 0xe0f3be6645e6fc9e6cdbd799b5768b8000fc1ba05ba803c0003f0203c408891799425133680666c1b6016aaa80004405d800de0003ce0f3966645e6d89e6cdb9599b5727fa0555fffea7e89ffc03fff0c00000000000000000000000000128a5fc3ce7c7704850aa3a0a02
  | 2, 7 => 0xfffffffffffffe490a954755687b5d680f0c60e20e0e1c4303c737fffff5544242bffffffffaaa5e7fffa3ffffffa924854a00aab4393fd02aaffff52d44ede01ddf86d805faaa000158176003fc000f203c408891799425133680666c1800a0c0000480600000a0300000
  | 2, 8 => 0xb75cbd051090afffcf7fe6aa961fffe8aaa212007fffffd71552f24fa40aabfdbd4fd13fa807ffe1c9fe81557fffa9fa27ff00fffc3daeb40786307107040e2001e3829747cff03e45e2457fc3f3fc0fc06d6800056cbc0002a55000001f97dcb7777f7edff36fdcafffeb
  | 2, 9 => 0x93fd02aaffff53f44ffe01fff87fffffffffffffc92152a8eaad0db45bff5e73e3be3efc77ff871f12005e8280005605c000f300030fe4a47ffea4d03fff56ab9ffff8000000000000036dead571552f36faf9febfdbfcfdbffafe7ffff928a5fd7cffd7fc7c78ef3fae33
  | 2, 10 => 0x93fd02aaffff53f44ffe01fff8768b8300fc1ba1dba803c0c03f012e8f9febfdbfc48aff87e7fdbff279cf33a2f36e4fb66dcbccdabf2fb96eeefefdade6cdb95ddfd69747fff03e45fa457fc3fffc0ffffffffffeb76bffffffffffffe7fffffffffffff24854aa3aab43
  | 2, 11 => 0x93fd02aaffff52d44ede01ddf86036b70002b65f800152a8c0000edff6febfffffff3e3e779fd7b9ff2523fff52681fffab55cffffc00000002e04d00000000000168081470cc00a45a12cd99723312af83ce5999179b66fbf7eef6eedffffffeaa884857fea7ffa355480
  | 2, 12 => 0x2224566500000000111207b5d680f0c60e20e0e1c4303c737fffffffffffff9242a551d55a1fbffdff7ffffff24854aa3aab432514bf879cf8ef9fef5ff7e9d75f4948ffdd49a07fdead573ffff09452f4144242be3e3c779a82180050815577b7a800004000aab43
  | 2, 13 => 0xfffffd551090affffffffeaa97924900555d49a0480000002aad0383ce5bbbbfbf6279b36e5777f5a40120280000000018000c0000c93fd02aaffff53f44ffe01fff87fffffaaa21215ffffffffd552f36fff9febffffc9002a550555a1f079cb7777f7ec4f366dcaeefeb
  | 2, 14 => 0xfffffffffffffe490a95475568600000555dedea000000002aad0ff9297fffa9343fffd5aafffffe79250377752681ff32b548fffe86e0247ff8a4803afb568b9ffc79fffffaaa21215ffffffffd552f09452fe1ff3f7be3e3c779f87b95a2e0c03a06a076ea00f0300d80
  | 2, 15 => 0x92f902aaefef53f44dfa01fff86d805faaa0001581200028c0000000000222a82400000000011120128a5fc3ce7c77d7cf9ef7f1e36daeb4050000001f6f5eab8aa979b7d7cff5fedfe6c57fc3f3fedfc5c30a626e8649d860c9189992800005c00000056000000a300000
  | 3, 0 => 0x2514bfafffffff8f8f1de7f5ee727fa0555fffea7e89ffc03fff0c9452fe1e73e3b82428551d050149fe81557fffa9fa27ff00fffc390e9000061071050408200003824a297f0f39f1df3f9e3fcfc3acb87def99957dbf279bb7f5e66d58058c80002d16c0004488200003
  | 3, 1 => 0xfefbd77745e6dadf6cdb9599b576eb97f0f39f1dfff9effcfd7ac8900060140000302400001800007ffffffffd6ed7ffffffffffffc93fd02aaffff53f44ffe01fff87fffffaaa21215ffffffffd552f09452fe1e73e3b82e28579d05197ffffeaa884857ffffffff554bc
  | 3, 2 => 0x4ba3e7f81f22f122bfe1f9fe07ffffffffff5bb5c92152a8eaad007c31a666e8649d864c91a9992a4974815577b7a9fa26f500fffc3b75cbfaffefdefcf8f1de7f5ee42a18500360324c820408840090000000a0a31a1000000000505017ffffeaa884857ffffffff554bc
  | 3, 3 => 0x6c02fd550000ac0bb001fe000784a297f0f3bf5ff1f1e3bcfc38cff9291fffa9340fffd5aae7fffe378b7eaa884857d7dfbeff5543ce8f3d67645e6d89e7cdb9d99b5f6eb97f5ffdfbdc92142a8eaad0a4ff40aabfffd4fd13ff807ffe1ffffffffffffff24854aa3aab43
  | 3, 4 => 0x93fd02aaffff53f44ffe01fff87fffe8ffffffea7fffffd73fffff6bad01c1041841c1c3886068c6fffffffffffffffea7ffa3fffc3fffffffffaddafffffffffffff9fffffffffffffc92152a8eaad0ffffffffffffff9242a551d55a180dadc000ad97edb7fffff554bf
  | 3, 5 => 0xe0f3966645e6d89e6cdb9599b563e10c333741246c32640d0cc9512e8f9fe07c8bc48aff87e7f81fc078c91122f36c4a266d82ccd83daeb40786307107070e2181e39b27fa0555fffea7e89ffc03fff0ffffffffffffffff53ffd1fffe1800000000000004a20050000480
  | 3, 6 => 0xffebe7ffff6ff2490a814155687fffffaaa23257ffffffffd552f4000000a18c1c400000000050a080000000000000c3428450504304ba3e7faff6ff122bfe1f9ff6fe000005501e44a000000002a800fffffffffeb76bffffffffffffe7faf7febce7c77ffffbffff5ebe
  | 3, 7 => 0xfe4a47ffea4d03fff56ab9ffff8000000000000036dead571552f006d6e00056cbf0002a55180001b6017eaa80005605d800ff0003c2514bd051090af8f8f1de6a08600000000000000000000000000024ff40aabfffd4fd13ff807ffe1800000000000000000000000000
  | 3, 8 => 0x4ba3e7f8bf2bf122bfe1f9fe4fe1800d222000048032000d400051b41bf5544042b02ec817f8001e6d75a028000000200040000000093fd02aaffff53f44ffe01fff87fffffaaa21215ffffffffd552f1b00bf5540002b02ec007f8001e4078811122f3284a266d00ccd83
  | 3, 9 => 0xe8f3f77645e6f89efcdbfd99b7fc1e72ccc8bcdb13cd9b72b336affffd1ffffffd4ffffffae7ffffed75a03c0181083838710c0f08d93fd02aaffff53f44ffe01fff8600000555dedea000000002aad0d800a51100002202880065000145a2c0803f066856ea00d0200fc0
  | 3, 10 => 0xfffffffffffffe490a954755686036b70002b65f800152a8c0000ffffff5544242bffffffffaaa5e00000000000000db7ab55c554bc0000000005225000000000000063e18d33374324ec32648d4cc9507c310666e8640d864c90a1992a25d1f2a80a9178915ff0fc5503f
  | 3, 11 => 0x27b5bfaf9ffaffaf8ffde7ffc67cbef7a8a21215f3fdfbfed512e3fd7bfffffbf7bffffdffffffff72fbdff3eeff7f4fb76febecfabffffff7755f6fe490a9547112074beb7f4fbbfdff3f9fbfcff3ecfafcfddd9579be6fbffeff6eedfffffffffffffff24854aa3aab43
  | 3, 12 => 0xffffffffffffffffffffffffffedf6fffff3ff5fe577febfffe8ffffffffdf77fbffffffffffefdfffffffffffffffe7c7cef3faf73e556bfe7dcfcef9fef5ff7f9f75ffffffffffffffffffffffffffff9291fffa9340f3e142287d7b872fbdfb3aafb7fcff7effbdcdbb
  | 3, 13 => 0xff5efffffefdefcf8f1de7f5ee5fffffffffffffe971f2bcfeadcfffffff5e73e3bf3e3e779f87195a2e0c028048076ea00f03004801f0c6999ba19264102044244481c7e72ddcbfcdb37cdff72bff6adaecfdff87f8be6baffe7f7fe1ff5f9fbfe0fd17cdf7ffdfeff4bf
  | 3, 14 => 0x6fa3e7ff9f6af3afbfe9f9ffc7fc9e72fcf9bddb73fdbb76bf3eefffffff5e73e3bfffffffffaf5f028214c0cc0c1380c1823130210ffffd7ffffffdbffffffbdffffffffffffffffffffffffffffffffffffffffffffff7fbf7fdff7fdf0f9dbf32ef37ccf77edfafcdbb
  | 3, 15 => 0xfffffffffffffffffffffffffffb49480f0c40a00e0e0c4303c7336fff9febffffcfd13ffd07ffe1c82e0001706e816a200f0000fc0ffff47fffadd03fffffeb9ffff9efff7fdfffffffffdfffeffffeffd7bfffffbf7b92428551d55a16dfff3fc0fd979fb7ffffcff4bf
  | 4, 0 => 0x2414180780d80e8d001c0601c01ffffffffffffffffffffffffffffffffff47ecbfdaeffd7fff81ff22103f3e42601cff2a558fcfb8ffffffffffffffffffffffffffffc948fffd49a06d76ac173fedf3f9291fffa9340ff515a807ffe07fffffbbaafb7fffffffffdddbf
  | 4, 1 => 0xffffffffffffffffffffffffffffdf7aeee8bcdb7fffbf77b776fdbedffff47ecbfebefff7fffa1fffffffffffffffffffffffffffffffffffffffffffffffffffffff24900000000007e88ad40155203bfdfffff7ffbfeffffffffffdfc9fed3d57ffff9fb67fff0ffff3
  | 4, 2 => 0xb45c1807e0dd0e4900140601681ffd7cffff49b47ffffd7f3ffff2cff65abbffff6ff93ffe17fff1fffffeaa884857b5dffaff5503c81f502a2ddfe53944fde01f9f07fffffffffdfbdfffffffffffff9bedfff5e73e3bebefff7ffaf1f7fffa3ffffffa9fea7ff00fffc3
  | 4, 3 => 0xffffffffffffffff6fffd7fffd727fa0444abeca7e89ffc037760ed120001f81340b7500280007e07fffffffffffffe7c7cef3faf73ffffff7755f6ffffffffffbbb7fcbef7fcfbbfdfc12152a8ea2c0fcffe599957db6ff9bffe56eed5fffffffffffffffffffffffffff
  | 4, 4 => 0xffffff5714f0efffffffffab97dffffffffffffffdf7ffbffffdfffffffffffffffdaeffd7fffdbfdbfede82884857ffe7fff3554b04bb7e7fa9ffaf3a6bffdf9ffc7fffffffffffffffffffffffffffffffff5544242bf3e3e779a82187fffffffaffb7fffffffffffdbf
  | 4, 5 => 0x6fb7fd551090afafbffdfeaa879fc948eee808807ffead573776f387de5b9b77fb6e79bf7e57e7d5fffdfbfffff7fdfffffdfefffffffffffd79cf8efffffffffebd7dffffffffffffffffffffffffffffffffffffffffffffffffffffff5f1f3ff2fb378df7ff5fcffdbf
  | 4, 6 => 0x93fd02829cf843f44ffe01ebd05ffffffffffffffff9fffcffffcfffffffffffffffffffffffffffffa573ffff36f1ffffb5fcffffeebf3f7fe5fe6f8080a91455520781c600c0820c2020c1842030627fffffff47ecbfffffffffffa5fff7debfff566c5fffefddeffffc
  | 4, 7 => 0x92e900286307107040e2001e383ffffcfffffffe7fffffff3ffffedff41ebffffd4fff3ffa87fff9c1f881552ff328da27fd00ffd83f3ff96eeffffdbfc4fff05fff86df6fffff3ff5ff1f1f3bcfeb8cffbef5fffbfbf6ffff7eef7fffffffffffe8d4857ffffffffff4bc
  | 4, 8 => 0xfe5ad7ffeeedcbfffd7bbdffffd27fa05503f64a7e89ffc03fd20ffffffffffffffb3c3a771f57b1ff2522aa8000012480000000000feebc7ffef6fd3fffdebb9fffffd7e7effcbfcdf13cddb7abbb6affffffffffffffb7dbb7f5f77f5ffffffffffffffe687cea3faf43
  | 4, 9 => 0x65b7bfe79dfaff8fafddf7f9c77febc8ffffdfa87fffefd73ffffbffffffffffffffffffffffffff8f863488880813b0c99235110141e084199aa090361912028664a9e7ff2dddffffb7fcdfff2bfffaf97deff1e73e3be7fbf7fdfa75d6dfff3fd7ffff9b15ffafcffb7f
  | 4, 10 => 0xcbf3e7fa5fe6f1b6fffbf9ffb7ffffffeeeabedfdbeddbfaf336afffffffffffffffffffffffffffffffffffffffffb5dffaffffb7ffffffffd1fb2fe490a954754007ffffffffffffffffffffffffffffffffffffffffffffffffffffff5f9fbff2ff37c955ff8feff93f
  | 4, 11 => 0xffffffffffffff690ff547ff687e7fe0dddfffea7fcdffd23fffafffffff5e6362bfffffffffaf5e502808032062044e200d0200d80ffffffff9ffaffffffffffffd7e1600c330340042412640d0cc051bedffffe7febf8242a551d5501ff2523fe850001fffab55cff4bc
  | 4, 12 => 0xffebe7ffff6ff36bbfe1f9ff6ffffd7cffa3e45e7ffffd7f3fd2ffffffff5e73e3b9242a551d050101da81554ffd29d207fe00ffe03fffffffffffffe4b2ed5d7dd6d727fa00002120048015280000002dff6fe1e73e3bfff3fff9faf597ffffeaa8848576fb76feb444a8
  | 4, 13 => 0xfffffffd1fb2fffffffffffe97ffffffffffffffffffffffffffffcffe511042422ff9bffe52aa547fffffea8e5877fffffffff54bee5f7bfe7ddfeff8f8f9de7f1e67a7ff0dd5ffffa7ecdfff23fffafefffdffbffffeffbfffff7ffffffffffba8ad97fffffffffdd4bf
  | 4, 14 => 0x12a8d01e00c084080c380607806fffffffffffffffffffffffffffffffff7750d4afffffffffbbb79ffd7cffffedfe7ffffd7f3ffffffffffffffffffb7dbb7f5f77f5fffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 107 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 107 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 630 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 630 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 630 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 630 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 12 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 9
  | 7 => 327
  | 8 => 243
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xff82f27ef332014be62556f6b744a18e93c5c9724c68bc322964e0a21063ffc606dcce9a
  | 7, 0 => 0x32f7a62632607e9c30fdb59830cc821c2eecde952dc2dfc42db8c1c32d3c4e342cb24ee02bb7946e2ba14e5f29a144a829689b0728d8faf32898237228370b7227b71d742795f4ba27658a0527531fb926cf67d32616ccf425b09a1424e08d7223d66c0123981680228d49a220e5525020cdd0012095c482202c095d1f88a60e1c9b824019a372361931313f16d9da461634d81613a9910b1399e5af130cb9c812344f221224450011ed677b0d69f8b30cd142340c7697f70c51f0e90ae507220ac65b250a8dbed60975d7d2091783d608d2564307c4f17b074f5184060a6a3f0508f76c04f27c6e04bc78390469870f039d8bc802dd72760285c8da00fe0bba
  | 7, 1 => 0x642b931f640b0b2163e67dd563e0daa363794d0762ccf2c461b8fef3617e618d5fc444005ec9c80b5e7a48b85e542e935d8b50955d81b6995d2738d75b72c7095b4549cd5b2b97465b2597be5aa9b19959df749a59b50b9859b2f5d35908c12d545d04a753877f1852ffcd5b51b27c0b51234980508cb8124fee32ef4f794c924f29e0d14f10b6a24d599d444d51dbb64be2eb4c4bd466e34a4638e3487a7262471f02be452fd3f844b8afa1449cab7f447f081143c02be143865724421dfd1941c9edef411cef863fa462ac3e06d4c33d459d153c5a87423a13611739b5888339a231d33926d0fb37235dc336fff84636e9b4de34169700341521d8335a973e
  | 7, 2 => 0x97acbdb19751a6df973c8cc796dbb83896d95f6593646bf093066217928f37499066cae3901edd428eac1c1c8df3f5888deb1aab8d6196138c5bedf68b41cc588b02c9b08a6c67b389a81592890870db887a3a6285d32e13846045eb83d55b4e82bdd06b8146080f800163fe7f34ac6f7f16c98d7ef40c837e36f1407e1a41d17d6d98b07c7c8b577c35fc257b694c667b3c6fc47b2df68d7a7d515179f6d0847966c62c7827639378273e62744b2fc6740f871773fad5ba722f1a6071b92228719899b970c409cc705096566dc9ac696cd6c8606bdbbe3f6bc734426b56c2126a77f3216a7398016889e073679e92206770f19466dbb40165a0717364b2fce3
  | 7, 3 => 0xcc76e58bc9c41893c952a32ec7bf2e41c7a5d554c4a68e92c3de79fcc11c134cc03691f8bf9eb5febe31eb63bd3559e1bd0f724abc6a13d8b98de3f4b7599c14b73af671b6b87180b5c738d6b5c72fceb44b4698b398956eb34a013ab2d3af00b28eac9cb288bb04b1bad7c1b12b8a76b0a26912affadb47af18598aae42d19aada54cd5ad3c9579ac013418aaa477dfaa66fef0aa2adcf2a9430d46a890d603a84c7657a7d3d57ba7732e94a6daaecca5d11986a5131d6fa4acc873a49e2640a46037bda454e127a257c8cfa20951b7a11191f4a00a0aa49ee8402f9ec525f09e57715f9e2165459db7aeba9d8085719d693aad9b69b2ca99cf7a309845fb43
  | 7, 4 => 0xfb70e3a1f9ff19d6f905cab7f88b93dff72cb833f6bc8ae0f5aa601df53ae9b1f473714bf323f456f29d48ebf0efa983efc8a02feefdf988eda1b045eca7257eec3446d8eb5b6847eab87239ea27aeb4e825346ae74e6f55e5fdd998e59e1bbbe3d1af63e3cd5a8ae2e37376e2e25028e2989782e270f368e2134819e11b01c6e0183b01dfcc4edcdf9f142bdf752a01df1e4874dedfcd84debad3e1de6f68a2dd85be9cdc2f9540dc1e7956db57d808db4e918ddb126aabdaeafa2fd8bcdf0bd7d4ee3dd7c9d0fdd70629ebd5f63ab4d53a5323d4f9c91cd3a96ad8d1b788efcf1008b0ceb9b6ddcdb88d33cdb5eb8acd88a925cd221a8ccd12eb77ccf611f9
  | 7, 5 => 0xff27f417ff17005dfef5b678fe2600bafba17b77fb7b65c8fb762a92
  | 8, 0 => 0x3e95daab3d5b38783d4653de3cecc7523b7a38d33a93fdb63a5d6d8d378e462f375cae673674907335758c3a353ad8eb343d60ba31cd2cc22f2a78582eaf12402dbc729b298a64c92946da27281f5435264ef7d724ebbc0223ba19b02337f35b22a83ace227957f71dedaf2f1b5837d81b23c1681aea0a4d1a017ca41795e897166637bb165c071915d593211583786213753dcd120700081203cd3d11f56dd811984aaf113370610fccaf800f3fa5900ebc67fb0e0eabe20e0815b50dd52f760d82bce40c0d30c809d68ccf089092cb0833f08107db97c8074f616d05dedabf053879fc04d926380449746d03b7b65302aad2c502364b0c00e490f200e34df1
  | 8, 1 => 0x847d64f584515c6283f51b858162dfe37e6dab6a7df89e587d7af2fe7b9511f57a73dcc577e7dc9d769239d8762e800a75835276757c98e974c2d76b74b531aa748f851c73f5bfea73ce2ab671ed8a39701cc08b6ffad12e6fe334a96fdeeb236be756ea6992b6f7687be4eb686b79bd67fd978d6673a3f364fe0ced62c0d36d61ea5a3f60e283725d9313835985c237586cdc5d57071c3856f6dacc55eec6f455ca6f1f53064a725169f3c250a5f51e4d0926484b68370a4999d4f8493fdda9475dbbe84732c7a146710d20455186bb4518904744fac76444bce07c43007ac44127055141063c8740fbaa5140c7e7073ff68f7c3f2081f13ef803273ebff62d
  | 8, 2 => 0xc6961c3bc5d12534c57106b6c3c94e1ec28895cfc2838668c23db30dc11ea7c2bffa6377bf932072bf203be4bf043721beaa9bedbd803bb0bc493651bb57e24fb8d96746b8c5c946b87c35b6b873dd03b5f3d32ab2f317fab1c03c6db07cfb78b074c118aec60e88ae13f666ad8c860fad2b887facd12ef0ac905a35aa179779a787170ba4219285a390573ea31aba409f665d639f1e214a9ea809f79e6b37349db428559d88b8ae9c2db8489b53d3019a2e810c99a889eb988a940b96d0746a95cf9faa95a5e40293ed392e92e93b1e9222e7708ed83cbc8e6174548dbb17a38d6ad0bf8cbc55858c564a1f87eccaff878bfb7786ca8c498552cf1785096e75
  | 8, 3 => 0xff4ee851ff1600c5fbb07c3ffb7dff07fad91c3efa8ae9a3f9cf5244f98822def83aaf27f60d202bf4d53b27f4062968f3b5d1abf3481209f27bd459f11ca230f110d2ecf0ec9208f0cb414af08bbb4af023cf4befced22eed407379eb937f53ea6b2033ea52f08fe682d354e04b7191def13f23dd4e61d9d9ce1a0cd98aad38d8a178c2d85ec19bd7202886d5785759d5615f69d3803890d33ae6d7d3360f72d2cc32a8d12c9509d0a04b2ccfa4eee7cf539ec1cd087d4bccaea0ebcbf8a2e1caea6e3dcad798a1c7b2b977
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0xc8100c8100c8100c8100c8100c8100c8100c8100c8100
  | 7, 0 => 0x100000000000000100002000010000000002000020000000001000000000000001000000000100001000020000000002000000000200002000020000100002000020000200001000010000100002
  | 7, 1 => 0x200001000010000100002000010000200001000010000200001000020000000001000010000200001000020000200002000020000100001000010000100002000020000200002000000000200001
  | 7, 2 => 0x100001000010000200001000000000200001000010000000001000020000200001000010000200002000010000100001000010000200002000020000000002000000000200002000010000100000
  | 7, 3 => 0x1000010000200000000020000000002000020000000002000020000100000000020000000001000020000100001000000000200000000000000100001000000000100001000010000200001
  | 7, 4 => 0x200001000010000100002000020000100001000010000000001000010000100000000020000100000000020000000000000020000000000000010000100001000020000000001000010000000002
  | 7, 5 => 0x20000100001000010000100000c810000000000010000100002000000000000002000010000200000000020000200000000010000200002000000000100002000020000100001000020000000002
  | 7, 6 => 0x100002000010000100002000010000100002000010000100002000010000200000000000000100001000000000100000000020000100002000020000000002000020000000002000000000100001
  | 7, 7 => 0x1000010000000000000000000100001000010000200002000020000100002000010000200002000020000000001000010000100001000010000100001000010000200000c8100000020000200001
  | 7, 8 => 0x100002000020000200001000000000200000000010000100002000020000200002000020000200000000020000200001000010000200002000000000000002000000000100000000020000100002
  | 7, 9 => 0x10000100001000010000100002000010000100002000010000000001c810000002000020000100002000000000100001000010000200000000000000000002000020000000001
  | 7, 10 => 0x10000200001000010000000002
  | 8, 0 => 0x200000000020000200002000010000000001000000000100001000010000100002000000000200000000010000000001000010000000001000000000200001000000000000001000010000200002
  | 8, 1 => 0x10000100000000000000000001000020000200002000020000100002000010000000002000020000000002000010000200001000010000000000000000000000000000020000200001
  | 8, 2 => 0x100002000020000100002000010000000002000010000200000000020000000001000020000100000000010000100000000020000000002000000000100002000000000200000000010000200001
  | 8, 3 => 0x200002000010000100001000020000100002000000000100001000020000200000000010000100002000010000200000000020000200000000020000100000000020000000000000020000200002
  | 8, 4 => 0x10000200000000010000100000000020000100001000020000100000000000000200002000010000100002000020000100002000010000100002000020000000001000020000200000
  | 8, 5 => 0x200000000020000000001000020000100001000000000100002000000000200001000000000100001000020000100000000000000200002000000000100002000000000200002000000000000001
  | 8, 6 => 0x200002000000000100001000020000200001000020000200001000020000200002000010000000000000000000100002000000000100001000000000100002000010000000001000000000200001
  | 8, 7 => 0x1000000000100002000010000100001000010000000001000020000200002000010000200001000020000100000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_123 roots_123 7 s ws hint
  | 1 => checkCutEntry dom_125 roots_125 7 s ws hint
  | 2 => checkCutEntry dom_126 roots_126 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 20 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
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
private theorem z6_112 : ∀ i, 112 ≤ i → i < 127 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 112 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 127 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112)))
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
private theorem z7 : ∀ i, 0 ≤ i → i < 1264 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 (range_split z7_192 z7_208))) (range_split (range_split z7_224 z7_240) (range_split z7_256 (range_split z7_272 z7_288))))) (range_split (range_split (range_split (range_split z7_304 z7_320) (range_split z7_336 (range_split z7_352 z7_368))) (range_split (range_split z7_384 z7_400) (range_split z7_416 (range_split z7_432 z7_448)))) (range_split (range_split (range_split z7_464 z7_480) (range_split z7_496 (range_split z7_512 z7_528))) (range_split (range_split z7_544 z7_560) (range_split z7_576 (range_split z7_592 z7_608)))))) (range_split (range_split (range_split (range_split (range_split z7_624 z7_640) (range_split z7_656 (range_split z7_672 z7_688))) (range_split (range_split z7_704 z7_720) (range_split z7_736 (range_split z7_752 z7_768)))) (range_split (range_split (range_split z7_784 z7_800) (range_split z7_816 (range_split z7_832 z7_848))) (range_split (range_split z7_864 z7_880) (range_split z7_896 (range_split z7_912 z7_928))))) (range_split (range_split (range_split (range_split z7_944 z7_960) (range_split z7_976 (range_split z7_992 z7_1008))) (range_split (range_split z7_1024 z7_1040) (range_split z7_1056 (range_split z7_1072 z7_1088)))) (range_split (range_split (range_split z7_1104 z7_1120) (range_split z7_1136 (range_split z7_1152 z7_1168))) (range_split (range_split z7_1184 z7_1200) (range_split z7_1216 (range_split z7_1232 z7_1248)))))))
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
private theorem z8_848 : ∀ i, 848 ≤ i → i < 864 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_864 : ∀ i, 864 ≤ i → i < 880 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_880 : ∀ i, 880 ≤ i → i < 896 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_896 : ∀ i, 896 ≤ i → i < 912 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_912 : ∀ i, 912 ≤ i → i < 928 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_928 : ∀ i, 928 ≤ i → i < 944 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_944 : ∀ i, 944 ≤ i → i < 960 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_960 : ∀ i, 960 ≤ i → i < 976 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_976 : ∀ i, 976 ≤ i → i < 992 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_992 : ∀ i, 992 ≤ i → i < 1008 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1040 : ∀ i, 1040 ≤ i → i < 1049 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 9 1040 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 1049 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112))) (range_split (range_split (range_split z8_128 z8_144) (range_split z8_160 z8_176)) (range_split (range_split z8_192 z8_208) (range_split z8_224 z8_240)))) (range_split (range_split (range_split (range_split z8_256 z8_272) (range_split z8_288 z8_304)) (range_split (range_split z8_320 z8_336) (range_split z8_352 z8_368))) (range_split (range_split (range_split z8_384 z8_400) (range_split z8_416 z8_432)) (range_split (range_split z8_448 z8_464) (range_split z8_480 (range_split z8_496 z8_512)))))) (range_split (range_split (range_split (range_split (range_split z8_528 z8_544) (range_split z8_560 z8_576)) (range_split (range_split z8_592 z8_608) (range_split z8_624 z8_640))) (range_split (range_split (range_split z8_656 z8_672) (range_split z8_688 z8_704)) (range_split (range_split z8_720 z8_736) (range_split z8_752 z8_768)))) (range_split (range_split (range_split (range_split z8_784 z8_800) (range_split z8_816 z8_832)) (range_split (range_split z8_848 z8_864) (range_split z8_880 z8_896))) (range_split (range_split (range_split z8_912 z8_928) (range_split z8_944 z8_960)) (range_split (range_split z8_976 z8_992) (range_split z8_1008 (range_split z8_1024 z8_1040)))))))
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
private theorem z9_48 : ∀ i, 48 ≤ i → i < 60 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 12 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 60 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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

def target (x : Fin 7 → Bool) : Bool := (340266400623635371958167610252666601472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [3, 9]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [2, 11]⟩, ⟨.and, [4, 12]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [5, 15]⟩, ⟨.or, [10, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_100960__k11_aux

theorem PEqualNP.Outside.V_meta_100960__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340266400623635371958167610252666601472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340266400623635371958167610252666601472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_100960__k11_aux.upper, PEqualNP.Outside.V_meta_100960__k11_aux.lower⟩
