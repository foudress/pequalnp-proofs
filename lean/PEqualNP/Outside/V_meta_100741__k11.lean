import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_100741__k11_aux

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

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffa0a000ff00a000f0a0000000000000ffa0a000ff00a000f0a0000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffccccccff000000f000000000000000ffccccccff000000f000000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffececccff00a000f0a0000000000000ffececccff00a000f0a0000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_125
def pairsG : List (Nat × Nat) := [(13, 77), (21, 53), (24, 88), (25, 89), (28, 60), (28, 92), (29, 61), (29, 93), (37, 53), (44, 60), (45, 61), (45, 109), (49, 53), (52, 53), (52, 60), (56, 60), (56, 120), (57, 61), (57, 121), (69, 77), (72, 88), (73, 77), (73, 89), (76, 77), (76, 92), (80, 88), (81, 89), (84, 92), (85, 93), (85, 117), (101, 109), (101, 117), (104, 120), (105, 109), (105, 121), (108, 109), (108, 124), (112, 120), (113, 117), (113, 121), (116, 117), (116, 124)]
def r1sG : List Nat := [13, 21, 24, 25, 28, 28, 29, 29, 37, 44, 45, 45, 49, 52, 52, 56, 56, 57, 57, 69, 72, 73, 73, 76, 76, 80, 81, 84, 85, 85, 101, 101, 104, 105, 105, 108, 108, 112, 113, 113, 116, 116]
def r2sG : List Nat := [77, 53, 88, 89, 60, 92, 61, 93, 53, 60, 61, 109, 53, 53, 60, 60, 120, 61, 121, 77, 88, 77, 89, 77, 92, 88, 89, 92, 93, 117, 109, 117, 120, 109, 121, 109, 124, 120, 117, 121, 117, 124]
def mpG : Nat := 0x3ffffffffff
def pool6G : List Nat := [115574035002712, 127669332432956]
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
  | 0, 0 => 0xfff001ffc03e03e07f0fe07c07de3bf718f9886ff331bd1b8772ffffff80000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff801ffd4bf5bf57f7feafd7fff3bf75af9aafff373bd3b8f72ffffffd08ad
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 42 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 42 (i % 8)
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
def pairsG : List (Nat × Nat) := [(24, 88), (26, 90), (28, 60), (28, 92), (30, 62), (30, 94), (34, 98), (38, 102), (42, 106), (44, 60), (46, 62), (46, 110), (50, 114), (52, 60), (54, 62), (54, 118), (56, 60), (56, 120), (58, 62), (58, 122), (66, 98), (70, 102), (72, 88), (74, 90), (74, 106), (76, 92), (78, 94), (78, 110), (80, 88), (82, 90), (82, 114), (84, 92), (86, 94), (86, 118), (96, 98), (100, 102), (104, 106), (104, 120), (108, 110), (108, 124), (112, 114), (112, 120), (116, 118), (116, 124)]
def r1sG : List Nat := [24, 26, 28, 28, 30, 30, 34, 38, 42, 44, 46, 46, 50, 52, 54, 54, 56, 56, 58, 58, 66, 70, 72, 74, 74, 76, 78, 78, 80, 82, 82, 84, 86, 86, 96, 100, 104, 104, 108, 108, 112, 112, 116, 116]
def r2sG : List Nat := [88, 90, 60, 92, 62, 94, 98, 102, 106, 60, 62, 110, 114, 60, 62, 118, 60, 120, 62, 122, 98, 102, 88, 90, 106, 92, 94, 110, 88, 90, 114, 92, 94, 118, 98, 102, 106, 120, 110, 124, 114, 120, 118, 124]
def mpG : Nat := 0xfffffffffff
def pool6G : List Nat := [85891531694680, 85959982733410, 50707698964540]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x239d0cbe
  | 6, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x155540001555400015554000155540002a802a802a802a802a802a802a802a8055555555000000005555555500000000aa000000aa000000aa000000aa00000141414141414141414141414141414142222222222222222222222222222222255555555555555550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x26a886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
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
  | 0, 0 => 0xf03f00ff03f0f00fcf0f3fffc000fffc0000000f003fccb8e20eebc0036dbcddf2ffffff00000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfa3f6cff63faf1bfcf6f3fffe493fffd4aa1b6cf663fccb8e25eebc55f6dbcddf2ffffffa99eb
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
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
def pairsG : List (Nat × Nat) := [(13, 77), (15, 79), (21, 53), (23, 55), (24, 88), (25, 89), (26, 90), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (34, 98), (35, 99), (37, 53), (38, 102), (39, 55), (39, 103), (42, 106), (43, 107), (44, 60), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (49, 53), (50, 114), (51, 55), (51, 115), (52, 53), (52, 60), (54, 55), (54, 62), (54, 118), (56, 60), (56, 120), (57, 61), (57, 121), (58, 62), (58, 122), (59, 63), (59, 123), (66, 98), (67, 99), (69, 77), (70, 102), (71, 79), (71, 103), (72, 88), (73, 77), (73, 89), (74, 90), (74, 106), (75, 79), (75, 91), (75, 107), (76, 77), (76, 92), (78, 79), (78, 94), (78, 110), (80, 88), (81, 89), (82, 90), (82, 114), (83, 91), (83, 115), (84, 92), (85, 93), (85, 117), (86, 94), (86, 118), (87, 95), (87, 119), (96, 98), (97, 99), (100, 102), (101, 103), (101, 109), (101, 117), (104, 106), (104, 120), (105, 107), (105, 109), (105, 121), (108, 109), (108, 110), (108, 124), (112, 114), (112, 120), (113, 115), (113, 117), (113, 121), (116, 117), (116, 118), (116, 124)]
def r1sG : List Nat := [13, 15, 21, 23, 24, 25, 26, 27, 28, 28, 29, 29, 30, 30, 31, 31, 34, 35, 37, 38, 39, 39, 42, 43, 44, 45, 45, 46, 46, 47, 47, 49, 50, 51, 51, 52, 52, 54, 54, 54, 56, 56, 57, 57, 58, 58, 59, 59, 66, 67, 69, 70, 71, 71, 72, 73, 73, 74, 74, 75, 75, 75, 76, 76, 78, 78, 78, 80, 81, 82, 82, 83, 83, 84, 85, 85, 86, 86, 87, 87, 96, 97, 100, 101, 101, 101, 104, 104, 105, 105, 105, 108, 108, 108, 112, 112, 113, 113, 113, 116, 116, 116]
def r2sG : List Nat := [77, 79, 53, 55, 88, 89, 90, 91, 60, 92, 61, 93, 62, 94, 63, 95, 98, 99, 53, 102, 55, 103, 106, 107, 60, 61, 109, 62, 110, 63, 111, 53, 114, 55, 115, 53, 60, 55, 62, 118, 60, 120, 61, 121, 62, 122, 63, 123, 98, 99, 77, 102, 79, 103, 88, 77, 89, 90, 106, 79, 91, 107, 77, 92, 79, 94, 110, 88, 89, 90, 114, 91, 115, 92, 93, 117, 94, 118, 95, 119, 98, 99, 102, 103, 109, 117, 106, 120, 107, 109, 121, 109, 110, 124, 114, 120, 115, 117, 121, 117, 118, 124]
def mpG : Nat := 0x3fffffffffffffffffffffffff
def pool6G : List Nat := [59508234999868, 82717568742744, 85895960420943, 49603841516085, 86137518774349, 82597509421133, 93583952470616, 59577308363829, 85960000615778, 59508085580341, 56243860101173, 95912178049589, 85891531694680, 115694326212184, 59628294330428, 91513780845656, 95859900364642, 91583287211352, 95791569058904, 115574035002712, 95859900234850, 31250974204760, 124499126936152, 95859899127906]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 2
  | 6 => 234
  | 7 => 1517
  | 8 => 1130
  | 9 => 60
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xc290400556dc5a71
  | 6, 0 => 0x4aefb83d4a722e714a219f0049518e4648d8159446fb4789442b01ba42b73f0b4239d1c8406b1781404eddfe400e07e33de5acac3dca5a8c3c7165e53ac814093944079d388505fe386e5ce637e1ea7f3701c371358a094732ecdc48314696aa30d6b87e2faa7fae2d7402e62d332ccb2c0753bf2a82de7429d6479c2964e0a22841108f26abcacb2684f6ec232f8d6f202af72b1f8e1c2a1f4951721d17d85e1ca379b11b4fce381a6be950194644c417f6bf5a13cf386b138e6250133958aa11cc76e71063ffc60ff44ca10e387ba30dfdc9e40ba5e8ac0a3cfd460a3af74206dcce9a06a6be380549c06c04becb9e03eb20ac026791d901c6b55200e33282
  | 6, 1 => 0x8ea65f828cf978fa8cdb9e198c9b60248c2bacff8b72df238a3b499b899973838920f373890e09fe87dd490a874ac22a85e73d1185a666f68541c412836b2d9e8141153a7f240cca7ebb9ab77dd076e67dc390fe79c0850c7950d1e778e1058f789afcba769b4f5c75026df272ce7ef5711d1cd77009635a6dbe00926d7e0e756c8893e66c47bdcb6c1df2636747b99c65dbb60565addba5638b36cd62b0377161f71ba2619946db601bba915fac076c5e0cd01e5c711a155b5da3775ab6fbef5a75ad375997217e594311d4591270ca5813bcd4575830ea56654e8f546cde845466ff0f543f391b522fdf424e41ef6b4e0ada9b4d94b7174c68bc324c3f7928
  | 6, 2 => 0xcd75a81dcd345e5fcbcbe275c9439cb4c8a01c90c57362dbc4b40703c4177da0c405e489c34f7e96c31dc0d4c276134ec139ab93c11ed75ac0d4d7a2c0799cbdc001035dbeab4df6be7b06cfbe67bfb3be20813cbdf8c20abcc2567bbbd88afcb9f81189b9d21d47b9cd5992b96108cfb913c502b7ede1d0b795d588b744a18eb6db1f9ab5c54178b3d276a7b36cc8c7b1c169a5b1c02771b0634b72afcd0562af0f671dadf4fb33ace018afa7f283d3a7659d22a72e3c89a6dae61fa2132bd09ee68e8d9c2076fd99c75a939647a35895efa0b59599685f954b39269476ea1393c5c972935434de9298629590f5063290b430178ffa129f8fe938f78f3d1d67
  | 6, 3 => 0xff9c951cff68ba9efed3f6a6fc74ac1afb8a9c1afb1b04e3fa9a7e07fa830bc2fa3e9f97f759c8b8f5d78a13f5606d22f490ecd5f332014bf122a658f11927f1f09832cbed547d35eb10593eeaaa0442e8dffbfae7ac0757e704dad0e508611de4c261bfe1afe99ee0a272b6e04d03bfdf4548b4dd418858dd2ef7eadcd1d533da79a21dd883713ed37b79b5d314e09fd2dfd360d233bf37d1c40c12d12d4ba0d11f36b1d082643a
  | 7, 0 => 0xa8910280a6e173a0a43a2c80a3ba75e0a35e04f0a16031a0a03363809ec861709bd396809af755a0998f67109928d3a098f4acd0975d7d209717e6809380fd4090bc32608ff05a508ec05ad08c240fe089a90f10891d3ec080ed28007b3f6a5077c039807778738076ca8b507689f950752c675072f7f9a072b8fbc06e6a5af0693111506702c4b061fa53005f3e1be05d95f5205576b58053fd1390538722e05315133052b320004efe59204d04f7504c8ed3704c274a20453a716044817e30444882203d1490503b66013037872b202d6b59702af43b60268c7ad0218019b01db182601d9bbc601c0a2e7010f314d00ef0bbb00e3454100bd3370008cadbf
  | 7, 1 => 0x166030cc165ad6cc165248d915ff762c15e7beba15e1007b1557faf4153e33c314e9bf2214a2713214929691146ac20b1451c2091424bc581403919013db80c413cca60e1399e5af137d159a1339c75f12c267c912a986431297dbf812373fbc12244500122291eb1217d218120d0f3e11a581a2115b8623110d86001101aadf10ffcc9c10d7525610c2f5051063ffc61012983e0ffd77280ff44ca10fec53740f4dab8f0e6fa2b50e41ea2f0e150fb00e0131d90d8014360d7142740d69f8b30d3721ed0d1cb5990cd5dd230cd142340ccb350e0cb37f490c52c6710c51f0e90bda75390bd97f010ba5e8ac0b9faaee0b5267ab0b37ca880b0790860a9bb57a
  | 7, 2 => 0x200418631fa05fb21f53d4e01f4709081ed15e401ec9a6f71ec5cdd51e8a09ba1e4bb9171e2ef8a01e14bd7d1e0615001df8bd821debdb6e1d48f2521cf51ab41cbc460c1cb7cc3f1caf01861cadccc41c8e841f1c71e4881c355ec21c1b4f211c0da5871bfb7b761bf9dfd31bf5e1041be5404a1be51b771bc4a2331b56186d1ae869901aa030a61a8ed1bd1a8af6b41a7a4d4019f6988819edad7f19dea58d19a37236195f3bea195324bb193f3be6193520121931313f19011df9188ddd571874ded018673850182592c01815c0da17f731ec17f3691517e67a60179f56e01776e90c17756428175808f017291e961720c06616fee69616ac241d169ee894
  | 7, 3 => 0x287867402822d25f28181b2a28124cda27c49a3a278b7ca52773b8db277030e42757fe68274327e326fc55d826bde4b626aad175268b5817267858ab265d76572650a4c826332fcf2604191425c807b925a9658c259602d1258e4f99254d36b025490c78252993fe250a137524a7126b249ed5922457c97323dc85f723dab2aa23daaaca23daa7b4231f235d2311530a231151c22304fb0d22f80cc922ee679722ee04ba2291958e2290d028227764612273fc402271615e21fdaa3a21b89a862180fbc1214a7dcd21330ddb211c5a1e20daacc320d44a1520c57e8d20b16fa020ae554020a9d5a32095c482208cfc252086e9f02078117a205b4efb2014f6c6
  | 7, 4 => 0x3204fa4d318250eb3164e7e8311bb38730f8a76830ea050630e893b330c1874830be6335309341e8307aa7fa3056d599301b0d462ffe65202fce003c2fbed9f72fa77c282fa440a72f996bda2f8cd8d72f4f3ae72f45eb3b2f3605002f2ce4cc2efc0c8a2ea2529b2e5e87332e31d6302e17c79a2dfeff862df7d7e62dcef4e22d9f33e42d8fa4172d7716ed2d62ead42d3aff422cd197e92cc663a72c76e7bc2c5b9b5e2c5210522c46766c2c0bc31d2be875e42bbf38c12b895bc02b6264c42b4fb9e82b2ee6b12ae907422a9d14172a994cca2a8b64882a7f57d22a6230c029e34875296f7d6829689b07293cc1c128e7344628b48a2f28ab0abf28a985ec
  | 7, 5 => 0x3ea5f0a53e43a00d3df1af803dab0aa53da1925e3d6d90453d3953f53d2e7dc53cabcc2d3c58ab683c2e3a943c26095c3c1464d73bdd40a63b8dcaae3b614e5e3b56b80b3af7f12a3ac53c603a12801f39f0b0df39c3ebeb399d3ed8395d73d239529d45393e297539170b0e390fc92638fe7c86384608913845b196377e35a037235dc336d70d0736c2c61036b585e2366f70bd3652973f364a85543649fda2361b784d35e429ae35d2ac59358a0947356bab40352a8716351f4d2534fd8f9434f5a8ff34b1ebf2349c32e3347febe233fed9d133af252d33a2557d335a973e3350d63c3315346132efd1de3293c93d328181fc327dfa05325fc7243233e70f
  | 7, 6 => 0x4a77870c49e1d71549dd75b749a100fa4982a83a4974c047496638ed495d7fa1494dc8ea493fe198492d7257491384b748eba98648d96bda48d1af4748a6f85548a0f85a485aadf048471d16483e998a4740aba646ccef2a468b8dc14634331746250cd245f0c4dc45d8cf7445cebaee4574402345553f88454df6fc452fd3f8450872be44a83e8944a77520446036eb4424224d43fe618743f9addb43f68e9f43ed5e4243ce907843c39038438a343e432d4a3a42e5da05428bfec1427f1bbf42652395424ae69e4246abff41e127b141af5a814131d7c84128b858406ff8b6406732c94062af3140383abf3fea01423faf4df33f61959f3f0ca2f23ec2225c
  | 7, 7 => 0x54357bce53fe502253da855c53b74a9a535d1a36533f520a533d8a49532dee8452c2d72052bede4352b0354c5283bea75249aa2d522f72ed5205269551f3d5ae51bceae6511e7b25511c35dd50ffbcde50833f635025c54b50216f3b50163bdf50145d9c500371b34fdc9dd44fd24aa64fc893494f9dc3754f9b58fd4f3dc68f4f3155844f0792e54edfaee24ec417a04e50438c4e17f5694e04f6154deb8f024d76db8b4d5727714d3320ad4d00fea84cb89b3b4cafc42b4c83a5fa4c68bc324c2af7bb4be803844bd606374bd466e34bcddd2b4bb054c54ba9c4c84ba183034b96cca04b5bdbda4b49022a4af7ca634ad8304c4ac391134abd17144a8dc97d
  | 7, 8 => 0x5dd449385d81b6995d448e255cc698bc5c8581a55c6f06355c5f392f5c4483305c37febe5c09abb45bf9ce315bf685265bf3cfaa5beaa7ec5bd7019d5bcd3a2f5bc1c96e5bb5aa935bac8a5f5b72c7095b5bdba75b2f385c5b21f82e5b0e71645af9d14a5ae670115ae63bb05acaf7bb5ab41cee5a9e3d925a659f515a3f1ea55a25d20559df749a59b96e7759b2f5d3596dacc05908c12d58ee558458bae348585f81d55801c42a57896fd0577cac4657105f8757070c4f56fefd6556b5173b56b3e7e0566cd1dc56650c99563011c75627727b55e5f96d55d15a345584b287556ef3b35566d9d9550f26235506e36754d1cc66549072755476faa3546c8100
  | 7, 9 => 0x6ac05b686a5d6d8d69aae2a56989a0f669840b4f6974e50a697306c768afb5526884795d67f50e0767ba188f679e92206782860067607f7d67506bad66e53e0866e2dce0669225b2662ec62465f834e665c90ccd65a3f96a65a07173657582666566451d653b971b64e7d4c564e4a61b647e4f74647282f1642b931f63d279b563a10d9563794d07632d2c4362e1516562d1bbfe629bae85627e36556214d49561dffa8f61c56d4a61c4ca0961b8fef361a56128619ef2b8614187b8612176f4610723526105ed1760b4ef9f60927ba86062d4eb602730d05fe8db155fbd65735f7e12cc5f57bf115ef28c9d5ee1b02f5e849fe05e253fc65e0501665de5ef40
  | 7, 10 => 0x75eb62dc75b65fd375ae762f75972010758401bd7567283f7559116d751f57d8750cc31e7480cfe87473effc746f70fc73fad5ba73728860735349eb7318b35072fb49e772c5d439725cb801722e46e5720aae9771f0a601719cff2c719899b9713c407e711d1cd770e818fb70dfdc7e70dab2b370d40c7e70abd6ca709007b3708c04e0705a60a2705096566fc74e8e6ed9ebf36eb8d1a76eb3f09e6eabb4126e93a4626e7d88a06e295eb96def1a866dc9ac696dc3f9396dbdcfcb6d82a8a26d5cf94d6cf2dada6cf2899a6ce793366c4f90426c3955c36c0ef7276bdbbe3f6bc734426b9178b06b7f01cc6b7def1f6b47c2456b34f9f16b12ba756af39715
  | 7, 11 => 0x8266625e82649a2082483f6781ab1ba0818ecbb68159c9f080b0623380761e007f7740317f6643967f0c73637ebd748f7eb5b3787e89b94e7e5e499c7e36f1407e1641fe7e09bf007e0913087ded75287dbea5f77d96e0037d65015a7d58310d7d475ee27d2177ed7d0a8db37c5e952b7c4de4f57bf5e21c7bf4613e7be6b32d7bc7bc8f7b92d5907b87862a7b72c8097b6994847b5f54757b4e07a07b3f20127b2246947b205a2c7b040a537acfe91f79f31e1879a807f879945916794784407911f3f078975718788830f1786ac26e785591a8781672337806fb3477dab3ce7799965377919002776d562d76ffd32076f2570576d780d676287fba760eb67b
  | 7, 12 => 0x8deb1aab8de4625f8da15e9c8d4c72af8d44168d8d32f1478d2739828d1a424e8c384a368c3351a28c1c911a8b7232308b4ec28a8b313f378af0edc38ac96ee18abe55c88a702b08899abba3898eedb2898c180c897e9e5c8973e9a4896d434e890870db88f3d1a288bb8eed88895147884a06e78822531b88177ad287ef607b87e6404787bd0df287629a46875cc5a7875bae1686a577988698f625868e90528645f25585c8c0fd85af16cb85ad787d85ab29b3857a9b8085325e8684b54a5f84931988848f9194847892e484554d61842a2c14840328a083fc51d983d55b4e83bda70983b3d10983af9dc38395fa128386b1e28338b34d83134f6282af60f1
  | 7, 13 => 0x9a552cae9a3d755e9a1ae87b99f0740999d72d4099d39a8b99a96ef699a7df6a998ff080993a63059907b8ee98d5e95c9886f9ef9876011e981c1dba9805368397e1972497bb0c79979656a297332a149727031896ec295d96c3850396b6da38962e593b960ed42695cf48e895ac90399575994b949cb6d393dbdd1893cfc4f893b4f3169393c6f5937bc7e493646bf09306621792cbdb9a928f37499236fb1a91d10b0191704221912d4e199113a2ba910866ae90faa97290f6c0a690c20f4b90bc028e9079741d8ff38e718ff1716e8f9a66c78f4736618f212ce38f1c361b8f0d1f5a8ec5d16a8e51afca8e4a8ecf8e446f9c8e1d882c8e112fb38df3f588
  | 7, 14 => 0xa5131d6fa4dd9dcda4acc873a4a9a228a476667ba458f83ba454e127a450281ba41cfef3a356fa03a3120dc9a2febe36a2d4b0bba2d128c4a29e7d11a27a91eba249654ba20951b7a1ff49c0a1c4a359a1bba7cca14e09a6a144e972a13bc272a1237ddaa0e07800a0c97d86a0ba5741a0aa0458a03607f4a0033c269f73db939f473ef19f2dd7079ef5815a9ebf4db09e9ddfd89e7e74ea9e5a14da9e57715f9e522e459e1e2fe69dede79d9dbfc3e49db3b2ca9d65f69e9d487c209d1992669d0baa739cbee8b19c975c789c542b6c9c1267809c115c8e9b69b2ca9b680f909b0e5f319aff38ec9afd2e339abd2e659a9a9c9d9a8db0ae9a74c3bf9a5a1d33
  | 7, 15 => 0xaff6235bafe89d7eafe2b6a0afc067caafa095e0af7c2f46af6debc9af4ca8e9af2f0684af2ac814af1f112caedc33f9aec2a81dae996afaadf88a58adc0bf04adbefb81ad5ae6cdad5428b2ad49e388ad3a037dad3007c6acf5c393acc4bd5cac9d4b7eac65e7a8ac5bd2c7ac564c50ac52b293ac523555ac2c6002ac2a84c5ac20b071ac16f3faabe451f8ab8d39dcaafa63baaa98bc22aa95e791aa5056b2aa1f6845aa1d5a1caa0b4670a9c70475a9be5ca7a999d69aa92d13a9a80d0559a7df69cca7a52599a7a34756a77a044ca74de5aaa73751cba6f4aca9a6b3d68ea6971700a6672961a659c14ca610798ba5f12649a5ecd2b1a5df2d46a5b70c88
  | 7, 16 => 0xbaf17080bace1b3bbaa00935ba7e2584b966b376b951b987b94cd0e8b9375b9fb9344ae2b9113bbdb9012b50b89a4bd5b864182bb7ae08a2b7abe818b7a1f54db78e6097b777c4cfb71603e4b7103733b6b87180b6a0808bb684474bb678c9cab6783b91b659775cb5f18713b5f12616b5ece8e1b5a4d64fb5a3bbd3b57b861fb574d8fab55bb435b5582c3eb54488cab537b285b50cda0bb4b86120b42bb93eb4098ec8b3839ff3b33f8c24b33107d2b2df2d80b2de4f3db2a1d77eb2789a5bb25f9167b2451aecb1d82ae6b1d6f7a8b1c24a7fb18e2331b17be717b14d5fabb134eff2b12b8a76b10fec96b0a26912b05ddf64b03607c1b032b5edaff90b2b
  | 7, 17 => 0xc7bf2e41c7a5d554c74f970ac7272ac9c671ebdfc647bb61c639282cc61e73d1c5ff39a1c5ee5549c5c6048cc5bbbe75c5ba0898c56630fac55a2346c53386e3c5321e52c506b13dc4e94653c4a55fa2c4a27a40c4a1cf13c45af3f8c4552337c4177da0c3d6a785c3d239f0c3013315c24e5a2fc1ef4465c1e6d52bc1d7e97bc18604b2c1609695c1322c55c0f7b388c0c99b53c0c41093c07bc497c0684832c05b82abc047c27ebfee87bcbf9f4a40bf96f89dbf83f7c1bf7ad17dbf6134c6bf4c849dbf3f0888bea2e00ebe9910eebe4a9776be0edd4dbdaed146bda6d551bd816734bd67066dbd18fb95bcf52ed7bbc864ccbb8b5491bb08f23ebb0557aa
  | 7, 18 => 0xd10a9143d0e5aa67d0942b99d0328d07d02833bad008803ecfcce651cf4c4c6acf407144cf1008b0cf007eb0cefcf6b9cefa377ecec121d0ce98c8f3ce21b05ace143b7dcded8847cdd53e1bcdd1fc9ccdb88d33cd97494dcd88a925cd886acdcd679067cd3d5fe9cd2dcdf1ccf20270ccd5d24dcccb1e18ccba9fc1ccb0237dccab5ddbcc9c318dcc88d239cc478247cc3dd6abcc32499bcc057ca9cb9de560cb8cf8d9cb82671bcb761153cb7526edcb6ad2b8cb5fe99bcb3ef343cb214f4fcb03894cca9be243c9b8d592c9a99984c994b0ecc952a32ec945605bc91f10f5c8c84686c8bc9a67c871f6cbc8677298c861f688c83e3575c825cba5c7e7b523
  | 7, 19 => 0xda208f12d9ec8cf9d9c529f5d9baf25ad969bdaed92f797bd904582ed8c49050d8c02ba6d8b3a6c1d8ab8c6dd896998dd8083958d7d4ee3dd7a57b10d79fc674d74b9fccd739dc77d72631afd6e6c563d6dc6f81d6cf9d79d6cee20ad69e9c4fd69cffafd654ba97d64c5e49d633f60ad63069a2d600ba5dd5fe0f03d5c87293d5be59ddd5669d3bd4fca1f7d4e71ac7d4a27a0dd4a25d6ad4550fcad43ee6d4d42cda16d40d082cd3dcceafd39c51fed345fb93d314e09fd2fc7aced2f06e18d2bf91f9d2bdc401d275bea4d25ed2d9d240b5b8d234f3ead23315a7d22c0c31d202a09cd1e0950bd1d9204fd1b788efd1b12bfdd17678aed14c61b5d140a754
  | 7, 20 => 0xe3cd5a8ae3ae8bf7e36cade1e329c42fe2e37376e2e25028e2a40986e24d3f82e243d4c0e2269ec9e1e899f6e1db59c8e1d7d1d1e16b748fe163807ae13de105e123dac1e0f8803fe0958d46e06867e6e05786c3e0466f40e032c682e02ea024e01c9ac7dfd5d471dfc005fcdfb0ad65df7e4a35df75648adf358e02deea97d0dedfcd84dede61eadebf7683de83f0e0de6f68a2de50faa1de096a95dda7b50cdd749ccbdd6ea5dadd455094dd1950dedc9f5b07dc9a3549dc8abbcedc8733d7dc3e8f5edc203b73dc198727dc185a64dbef145fdbbbd8b2db8b9fa6db8828b0db57c61adb424db0db19108ddb125583daf1cd85dae8fa02da706628da600f6b
  | 7, 21 => 0xee587d50ee10966dee0f2c2aee0badebedc280a3edb1d2a7ed853575ed046031ecfb6a2aece553b0ecc76811eca7257eec953893ec84c87cec1a5c24ec1a55b1ebfda99aebcdba36eba35667eb7388ebeb50b2f4eb477ce2eb31f22aeb1ba777eb10593eeaf3ab7deae39d92eab89a10ea86bbddea72a264ea5ac554ea2c7e8aea267ae4ea010cc7e9d2a346e8bdf12de8b96856e8975068e84fa8d4e825346ae7e1bd1ee7bf7392e776ca17e776c717e74bdd42e73c13c8e668c321e619fd63e603d098e5fb1fdbe5d3c32de5abbc3ae592816be575d4bfe567925ae53031e4e4d3fea7e4cb9d88e4b06ecde485ba91e42b15fce411372be3fe676ce3d9d697
  | 7, 22 => 0xf8b68fc1f8aa079bf85763bff7c4f1aef7aedcd5f7ae3510f7a652a3f7a0f4e2f778a92bf766e720f75ce064f75b0221f6cd4f05f6be1b59f6a6a6fdf6650233f5ef30d3f5c63c0bf55246cef523895df4cad83af4c76597f4a87c20f494a606f48dc47df4628877f4216b0bf3e928d1f3b3e885f35e7998f3412ecff33ec79ef3340a00f31cbe89f2c866d9f2a5904bf28e22a6f287ca2ff264f621f256d183f25253aef25056e8f1ee5b8bf1e5d68df1cc1a80f16413b5f0eb88a8f0c94cbff0b3f493f0af8180f0980234f0771b39f02e46a4eff34a12efb97255ef5f6388ef5ca711ef005496eefdf988eeedbd98ee9f484bee8ec002ee667abeee5c41c7
  | 7, 23 => 0xffef333fffe836c7ffd52eb8ff8e117aff7013abff27f417ff0e5f39fed01455fe9888c1fe3e28e3fdac0e7dfd9c6aa0fd70ca7afcd3209dfc792c06fc6c8787fc6a6169fc5978d2fbdf11d5fbb3eaeffb9fd784fb8547f4fb7b65c8fb763187fb44f4a7fb3c0fc5fb3a3182fb33ed66fb0291e7faa06856fa7ade33fa6d2ca9fa67561afa51a22ffa16eee0fa0eb0fffa009b7ef9ff19d6f9dc8960f9a492cff9573119f95093e6f926833ff921b10ff905cab7
  | 8, 0 => 0xe5a47ce0e0815b50dcb36fc0dadfa5a0d82bce40d3268a60c96cc030c7be21b0c773f860c5d09e50c51f0e90c3965cf0bfe0a830b0609310ab35a530a944c7d0a7c280e0a7b81a90a79ceff0a6e173a0a39349c0a332f510a1fa6d609de22d109d68ccf09c00ece09b19a3509362f25092d7b59090539cd08f35af2084ce464082f42f207db97c807c4f17b078c230207778738074f5184072f7f9a072b4421069910f8068a022605dedabf05576b580542e9eb04f8aa7204c063540449746d03b7b653039fa6b50335e21d030b9f2e02c61e3b029f3d0302211b0c0207384501dbcf08012c952501203cb5011ae94c00ddf2a300cfb35b0028e6e600274461
  | 8, 1 => 0x1e0615001dedaf2f1d6cc1251d48f2521d29cf891cf51ab41cca14431cb620801c4f9d401c429a3b1bfa5e071b7a5e6c1b5837d81b2c93f61b23c1681afe2ed51ac0a6871a8a871e1a69146e1a3c9bce19d9378519cec22119adf713194af0fa191da05119056fde18d249fc17beeb92179e9253168f19c1165c071915ecdf7b15dc6f6415c9f8f41526407d14e4c638143b447a13e03d4013d5d67113b9b2991398ef50137f559c13741cbf13172ba712afea601297dbf812859ef0127e0843120d0f3e1203cd3d12034bf411f2fca411aa665d11a74fbc1134d98b10fb98ac10cf47f7100673930fd78a7a0fc3b1df0f5b4b4d0f3ad1d20f0eb80d0ebf3942
  | 8, 2 => 0x2c1b908a2c07c3d52b7606152b6edaf12b6276682b61d0852b1fd4852adb030f2a92cbe42a7f57d22a709c152a4383fa2a23fcd82a134ad929cf964b29c1469029bd37e2299e18fb2946da27292cd5a028e43b1e28d33cda28c93b4a28c7ba9327b71d742788a41f2770017726bb1858263c19f42629e4ba2617efd52603f20d25b09a14258b0893254a64ef25050bbd24bbdf5924582c84242898c82406283b23d66c0123c8f7f123771c9922a83ace227957f7224ab559216a7a5e213adaef211ed87820fe59dd20e76f1520d53b2f20d44a15209f67772073dbac20413c611f6c42e51f598dcd1f521a9e1f3737ef1f233dd11f1de2f31ec5cdd51e1f0c7f
  | 8, 3 => 0x3ac240543ab903833a93fdb63a5d6d8d3a4adc8f39def1f939b588833958a0f3394fb8b4392c4c5d38e1339038b59803379bce5137839df33758d8c136c21e2336b8da2f36703f8936650291362d840b360b263135d682b2351f28e7351a71ab3517af4534fd8f9434fa3e9534f241283415ef49340a2dc333fa8a6f33af252d3380ffa73320e7c332f7a626326090e2321af598320ae77e31e4c1ee31caa44b31a90883316461b03157935130f8a76830ef0df930be6335309341e82fa0f73f2f407caf2efa42272ee480802ecb0af82eaf12402e8161812e5e87332e5ad0f42e4d59812de250752dc2dfc42d9c2f0a2d8fa4172d85324f2c75d4d22c54b4db
  | 8, 4 => 0x48262bfc47fa03ff47b97a1f47aa8650479eb2bf475dbbe84747e7a84729fcca4719203d467d24f34674aa7a466ebc01465f8381462e36a1460f73274553225e455186bb454ab35b451c491b44fac76444cc331244a1f9124464ac9d4424224d43ef3faf4328eb01431145a443007ac442a966054273a13c426ce2424210a9cf41bedf3841a5e610416b83fa41579f7d4129e34b40fbaa5140bb7374404f1c0b404bf1993ff68f7c3f6bf1183f3c68383f2f8ff33eaffdf93ea9d6383e95daab3e8e344a3e70b6583dd5d1c13db6d5af3d6e44253d64d1663d5b38783d421e443ceb48163c82caf53c5a87423c5548163c1a0eb13bef7fd43b7a38d33b6409d3
  | 8, 5 => 0x582c6ced57897d185709eed656fefd6556f6dacc56cab36256bc14ea5627727b55cccda355b5695755b0691a555817c954faa4b654b439e8547a381d53f2a6e153af9a6d53a138d5536d36bc52f4ce4052d9dbb352c7434052c2d7205288adbf528778155259d3f65214412e51e8ca4851b693ab5184b1505169f3c25146eedb50a4bc874fd860234fb656414f47666b4f3dc68f4f23b3f54f0792e54ef8d9b44eca5aec4ea4dd984d8b8bdc4d654bd94d625a1e4d1f0d0a4d0926484c976bcf4c3413564c197ce34beff0934bb054c54b8bd0864b7de2204a3e12424a0329c54982a83a4979bcf24974c04748c49ed048812873487a726248729a87485d3356
  | 8, 6 => 0x6589e6d0657e3cb1653f8376650d018564ea79b1648b31c7640b0b2163edca6b63e0daa363c0dad363794d07632cf89862e4a82462e1516562df2e226256236e623d59bb61c4ca0961aab76f619d587e615fcb7161437d3a612176f4611f4c9560de9ed7606bdc575ffebdc45fe8db155faa0f485f42f66a5f0aed525f0070025efc72495ee1b02f5ed814615ec4e5225e76f40d5e46c38d5e10b92b5dfdfb1f5df314645d220a4f5cf92bd15cd9d4965ccd19515c99a7b05c5f392f5c4f4d0e5c09abb45bd7019d5b642e405b4549cd5b104e755b03cc9f5b0107145abc8ed05ab1743c5aa50f235a659f515a3189ca5a04d7e258d9d41758afec955843cc14
  | 8, 7 => 0x722f1a6071ed8a39716e180b712eded37124643071219ea570c409cc709f29e0709007b3706ee5426ffb47d66ff842d26fe72bac6fe334a96efb5b9c6ee24f846ecdba586ecbe70b6e9f6f316e6019a66def1a866deb298d6ddf9bf86ddf391b6dc9ac696db13d6a6d7021b16ce1db266ccba2d86c7230226c6fb5386c53776b6c3fb0cc6c2af9786c21c35c6be59fe46bdfc9916bd100ab6bc50eb06ba28d866b6945db6aad1ab56aa6156169a020e96992b6f76990f250698745fb696c7d4d6905f1de68cac957689a8b93686b79bd67fd978d67c38335670c27f966a00faf66963696668492776633c4bb661c891c65a9e55465a3f96a65a07173658d4dec
  | 8, 8 => 0x7eb1fcf27e66cd0b7e439ce07e29b6107e29734e7e1a41d17ddf8e827dbe67387cd1c3137c9d6db97c5139427c35fc257c29ac4f7bf5a68f7be7163e7be224367be06ce07ba151157b71e4607b6994847b560a617b4f81ea7b34b1e67b0689127b0410d47a915ed17a7d51517a73dcc57a72d5957a4a86af79eed83c79eac4a479d6d6de796de2c77947844078bbf1df789c2ad678684b4e781bbe887806fb347761408c775fe21d7703944876f5200b76ce82737656ba3b7610422375ae762f75a33844757c98e9757993917546e97a7506df3b744b2fc67433b9e77432ac4a741e585273f2d57473d6544573c806ee739aba4d72f0848b72973ea3723112c2
  | 8, 9 => 0x8cf9d90f8cf5db518ca08ee28bfe1f158bf9ac1f8bf8ef468bd5dd3d8b44b64e8b313f378af699a08af104c38abc432d8a80765f8a59084f8a31c07589e55ab8896c6154891d8b73890870db88f3d1a288d9bf0888895147887fc3178836d17687eccaff87d44ae6878f7c00873e4523873abcfc873a781286b12f5d869920c38679d8ee866a8faf863e8dca85e9baae85a5fba685618e7785096e7584c7ef0684a4eb09848e733984833e2e84554d618379858d8338b34d8335bccb82bdd06b82912c538245fc6c81a96b4a81825f16817a4a498160916380f8674380bf2f2980761e00805cdfa18059a2527fe33ba27fd0a08c7f4e6f717f3218677f07cb61
  | 8, 10 => 0x9af4a6149ac5a49b9a74c3bf9a6fb1559a24df759a1ae87b99f3538199e605dd99a889eb9980045f99601a5b99563c299953801d98a02c33988a940b9856c76d980b9786973ed5bb971d1063971b78fa971576b396f806e596bfd52d961097e395f6170295beaa369575775e9462b9ff943c37c093ef512a93b4f316936e5d7d92e0a5cc92b76c1d925f47ca924c0e4492271bc392251e76920cf37f9176e311916cbbed913ca0a890f3b9b090e1f93d90ca03d590bff9e990bdf75290bb5efa904481bd9016997d8fd5b8278fac9e2b8f7e85b78f0d1f5a8ebfc4d98ebcff4e8e51afca8e446f9c8e2a5d028d9263128d8d8c8c8d7d2b808d7050208d619613
  | 8, 11 => 0xa9dcb0daa9167427a8b166afa87d0737a854886da850758ba8249728a7d6ccb2a7b45779a7a52599a7a34756a787170ba7451c10a7325707a707e295a6ca2c42a6c36e48a69ea38aa641cd3da6132c8fa5e1048ba5b90342a5979a20a595d4a4a54897d8a5131d6fa4219285a3bc95ada3a5a005a2dc573ea2856c09a22ad984a1f93924a1798e48a1227608a11191f4a0cdf1f5a0996627a0580e3aa02f27bea01ea3699fe86e8d9fdffdca9f9d36f59f7083209f665d639ed6f20d9eb0b8559e7fde839e6b37349e57715f9e3da5289e2ebeaa9ddc40279d99e6009d7dd3be9d74f3089d5b548d9d4346a79cc887c49cc2dcc39c975c789c702a6a9b272991
  | 8, 12 => 0xb873dd03b7f3667ab777c4cfb7304f88b6e81122b6c6f64cb6b9fdb8b6b87180b6ad522db6074455b5f3d32ab574d8fab54ee1f2b5416367b4bc9425b428e0a8b3a73663b398956eb38388a0b36f1e86b359fd8cb3294770b2f97e81b2eae545b2c58594b288bb04b2840b19b270e6dfb1c7f7b8b1b9b89cb1835a13b12b8a76b0ba412eb07cfb78afe6373aafb0ccd5af18598aaedf1bd4ae42d19aae13f666ae0204a9adeac070adb40031ada8e087ad3efc7bacf5c393acd12ef0ac905a35ac857047ac0707d9ac040c56ac03c689aba938e9aba72f48ab8d39dcab8343f3ab623f55ab5143c1ab31a285ab24231eaae6729eaaab0016aa8f5ebaaa83b7fa
  | 8, 13 => 0xc665ab70c647bb61c5d12534c5abd254c57e8c6bc56e85b2c4fea445c4c3a943c4724e40c401c7bcc3de79fcc3c94e1ec397ce49c3951c46c35c2706c31a71ffc2f82f95c25b793ec24a4dcbc2054b3fc1c961a3c1c7c6d9c1a17268c13ca045c1162fb5c0b1d38bc05ae385c01f313fbffa6377bf604b5fbf043721be91cc00be9151c1be46a967be447e4cbe3cff8dbe33af47be137c31bdadf2e6bd29a123bceb6dddbcb2b5c1bca76cc7bc61b383bc493651bbec2fc5bbe65413bb73ec4ebaf6b536bac7e909ba84f501ba7e2584ba6412eaba5dd02cba193071ba0fad65ba0d321fb9b6b765b9797ea2b94a71c2b9344ae2b917cd8fb91526ddb8a6039a
  | 8, 14 => 0xd5785759d56e1b5dd5615f69d54d50f2d544fd3ed4f48d21d4e71ac7d4a43cbbd4950c5cd46d5c29d4555e61d4289873d4029aa7d3dcceafd3c2bc15d3770f2dd3360f72d3261dd9d303e22ad2ef6187d2ef3c3dd2e7ae7fd292fa8ed220727dd2093797d170931fd134612bd0cad57cd0a58c92d0a04b2cd08ef8b3cf7e006acf2bfc21cee4c0d7ce88a557ce21b05acdfdc547cd75390ecd3d5fe9cd12eb77ccf611f9ccaea0ebcc498e70cbc2a3a1cb9ed109cb56f0a8cb4cccc0cb0bf4d2caea6e3dcacc134fcaada87dcaa8a944ca6f605dca247a61c9c2ec3ac95ae30ec93813c2c88e04d1c8056c20c7bf2e41c78ef939c74fc98cc749d4ecc712a95c
  | 8, 15 => 0xe548998ee5439b84e4fa4eb6e4f1973be4ee52bee48b24f7e4491768e3e7eb29e3db6be9e39c45fae2b31bb3e2699555e24d3f82e1daa23be1b418c1e18cd7c5e145aa89e11b01c6e079795be052c65fe02ff8c6e0183b01dffc3c88dff6d8e6dfdc66f4dfdbee33df995cf2df7e4a35df752a01df632782df333469df3041e7deea97d0ded08536dec9a6b6de2301cdddcd7784dd836026dd2676c2dcdb46dbdcae7700dba8f6f6db9cc1d4db22e5a3db1f1e4fdb1011a3dac79d07da67937eda3e4308da3bba91d980a4dad92f797bd8bf007fd8a058a1d886ad6cd7a55292d76b586dd7575791d744e4e4d7202886d70629ebd6d9413cd64c5e49d5a17579
  | 8, 16 => 0xf5d284e5f589f083f50052a3f4ea3e47f4e5aef1f4a87c20f43ab31cf3f7ad9df39a63bcf2d80fa1f2d2750bf2cdd8a2f2becd6af29d48ebf28e22a6f2721ab8f2301733f1b3c92ff1585dc2f1551f9cf0fd7c3cf0fa02bdf0cb414af0ca0198f0c94cbff09436cef07ed1b1efced22eef8f5aa1ef602a22ef56e089ef463ff4ee9ef714ee43f5cfee40ed3bed4cb68cec628b55ec49cb77ec02065ceb9a0147eb6e52dfea5ac554e9c11186e9b0e5b2e98d012ee98519f3e955a311e90c618ae8975068e8509b6ce815afe5e7b46f4be7a23e5ee7919837e7484ecae6dd75bfe6c9add1e6b6c017e646e807e60659a2e5ca1755e5b9d19ce5b3348ae567925a
  | 8, 17 => 0xffa59132ff42f187ff27f417ff1600c5ff11ddb5fea82cddfe9888c1fe2600bafe1aa226fe02d276fdcbb131fdae81a5fcfd74c7fcd07d12fc959272fc6c8787fc481500fbdf11d5fbd7cab9fbb7c077fba678c4fb8c9ad2fb7f6cb6fb443382faea3f8cfa551912fa3b72c5fa15893bf9305a69f921b10ff891dd94f886cad6f8213c27f81e769cf7e6f7f4f7cc7253f7c4f1aef7705476f6ba45b7f6b1a46cf65a6128f5fca222
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f4ea3e47f1b3c92fe0183b01dec9a6b6ddcd7784dac79d07d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2c2f82f95be137c31b777c4cfb398956eb2f317faac905a35aa83b7faaa179779a31aba40a11191f49222e770904481bd85e9baae7be7163e7b9511f56aa615616992b6f763e0daa35c4f4d0e586cdc5d4d8b8bdc475dbbe84328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf12402a92cbe425b09a14227957f719d9378515d5932113753dcd12859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0a0a000f0a0a000f0a0a000f0a0a000ccccccccccccccccccccccccccccccccffffffffffffffff0000000000000000ffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000f0a0a0a0f0a0a0a0f0a0a0a0f0a0a0a0ff00ff00ff00ff000000000000000000cccccccccccccccc0000000000000000
  | 0, 1 => 0xff00ff00ff00ff00ff00ff0000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffff000000000000000000000000ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f00000f0f0f0f0f0f00000f0f0cccccccc00000000cccccccc00000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaff000000ff000000ff000000ff000000
  | 0, 2 => 0xff00aa00ff00aa00ff00aa00ff00aa00f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0aaaa0000aaaa0000aaaa0000aaaa0000cc33cc33cc33cc33cc33cc33cc33cc33ffff0000ffff0000f0f00000f0f00000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a000000000ffffffff00000000ffffffffffff0000ffff0000ffff000000000000
  | 0, 3 => 0xffffffffffffffffffa00000ffa00000ffa00000ffa00000f000f000f000f000f000f000f000f000ff00a000ff00a000ff00a000ff00a000f0f00000f0f00000f0f00000f0f00000ff00ff00ff00ff00f000f000f000f000f0f0f000f0f0f000f0f0f000f0f0f000aaaaaa00aaaaaa00aaaaaa00aaaaaa00
  | 0, 4 => 0xaa00aa00aa00aa00aa00aa00aa00aa00333333333333333333333333333333330ff00ff00ff00ff00ff00ff00ff00ff0f0f0f0f0f0f0f0f0f0f0f0f000000000ff00f000ff00f000ff00f000ff00f000fff00000fff00000fff00000fff00000ffffffff00000000f0f0f0f000000000f0f0f0f0f0f0f0f00000000000000000
  | 0, 5 => 0xfffff0f0fffff0f000000000000000000000ffff0000ffff0000ffff0000ffffffffff00ffffff00ffffff00ffffff00fcfcfcfc00000000fcfcfcfc00000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c000ff00ff00ff00ff0fff0fff0fff0fffff00ff0000ff00ffff00ff0000ff00ffffaa0000ffaa0000ffaa0000ffaa0000
  | 0, 6 => 0xffff0000ffff000000000000000000000f0fffff0f0fffff0f0fffff0f0fffff55555555555555555555555555555555f0f0f0f000000000f0f0f0f00000000000ff00ff00ff00ff00ff00ff00ff00ffff00ff00ff00ff00f000f00000000000aaaaaaaaaaaaaaaaaaaaaaaa00000000ccccccccccccccccc0c0c0c0c0c0c0c0
  | 0, 7 => 0xfffffffffffffffff000f000f000f000f0a0f000f0a0f000f0a0f000f0a0f0000f0f0f0ff0f0f0f00f0f0f0ff0f0f0f0ffff0000ffff00000000ffff0000ffffffff0000ffff0000f0f0000000000000aa55aa55aa55aa55aa55aa55aa55aa55a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5fffffffffffffffff0f00000f0f00000
  | 0, 8 => 0xff00cc00ff00cc00ff00cc00ff00cc00ffccffccffccffcc0000000000000000aaaaa000aaaaa000aaaaa000aaaaa0000f0f0f0fffffffff0f0f0f0fffffffffffffcccc00000000ffffcccc00000000ffcc0000ffcc0000ffcc0000ffcc0000ffa0a0a0ffa0a0a0ffa0a0a0ffa0a0a0ffff0000ff000000ffff000000000000
  | 0, 9 => 0xff00f000ff00f000f000f000f000f000ff00ff00ff00ff00f0000000f000000033333333ffffffff33333333ffffffffa0a0a000a0a0a000a0a0a000a0a0a000aaaaaa00aa00aa00aaaaaa00aa00aa0000ff00ff00ff00ffff00ff00ff00ff00f0f0f0f00f0f0f0ff0f0f0f00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
  | 0, 10 => 0xffffffff0f0f0f0fffffffffaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0a0a0a0a0a0a0a0a0f0a0f0a0f0a0f0a0f0f0f000f000f000f0f0f000f000f00000000000ffffffffffffffff00000000f00ff00ff00ff00ff00ff00ff00ff00f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f00ff0fff00ff0fff00ff0fff00ff0fff
  | 0, 11 => 0xffffffff00000000ffffffff000000ffffff00ffffff00ffffff00fffffff0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0cccccccc88888888cccccccc88888888aaaaaaaa00000000aaaaaaaa00000000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0cccccccc00000000c0c0c0c000000000aaaaaaaa55555555aaaaaaaa55555555
  | 0, 12 => 0xff00ff0000000000ff00ff0000000000f0f0f0f0f000f000f0f0f0f0f000f000ffffffffff00ff000000000000000000aaa0aa00aaa0aa00aaa0aa00aaa0aa00f0a0a0a0a0a0a0a0f0a0a0a0a0a0a0a0cccc3333cccc3333cccc3333cccc33330f5f5f5f0f5f5f5f0f5f5f5f0f5f5f5fffccccccffccccccffccccccffcccccc
  | 0, 13 => 0xfff00000ff000000fff00000ff000000ffaaaaaaffaaaaaaffaaaaaaffaaaaaaf0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffffaaaaaaaaaaaaaaaa5555555555555555000fffff000fffff000fffff000fffffffffffff00000000ffff000000000000ff00ff00ff00ff00ff000000ff000000
  | 0, 14 => 0xfff00000fff00000f0f00000f0f00000c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0f0f0000000000000f0f0000000000000ffffffff00000000fafafafa0000000000ff55ff00ff55ff00ff55ff00ff55fffcfcfcfc00000000f0f0f0f000000000
  | 0, 15 => 0xff00ff00ff00ff0000ff00ff00ff00fff0f0f000f0f0f000f0f00000f0f00000ff00f000ff00f000ff000000ff000000cccccccc000000000000000000000000aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a00f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0cccccccccccccccc3333333333333333ffffffff00000000f0f0000000000000
  | 1, 0 => 0xffccccccffccccccff000000ff00000099999999999999999999999999999999a8a8a8a8a0a0a0a0a8a8a8a8a0a0a0a0a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8aaaaaaaaaa00aa00aaaaaaaaaa00aa000000ffff0000ffff0f0fffff0f0fffffff00ff00ff00ff00fa00fa00fa00fa000f0f0fff0f0f0fff0f0f0fff0f0f0fff
  | 1, 1 => 0xcccccccc80808080cccccccc80808080fffffffffffffffff0f0f0f00000000000ffff0000ffff0000ffff0000ffff00ccccccccc0c0c0c0ccccccccc0c0c0c0cccccccc33333333cccccccc33333333ffff0000ffff0000fafa0000fafa0000aaaaaa00aaaaaa00aaaa0000aaaa0000f0f0f0f0f0f0f0f0f0f00000f0f00000
  | 1, 2 => 0x555555ff555555ff555555ff555555ffffff0000ff000000ffff0000ff0000000055ffff0055ffff0055ffff0055ffffffffffff0000000000000000ffffffffffaaaa00ffaaaa00ffaaaa00ffaaaa00f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0fffff000000000000ffff000000000000ffccccccff000000ffccccccff000000
  | 1, 3 => 0xf0f0f0f0f000f000f0f0f0f0000000000000ffff0000ffffffff0000ffff00000fff0fff0fff0fff0fff0fff0fff0ffff0f0a000f0f0a000f0f0a000f0f0a000aaaaaaaaaaaaaaaaaaaa0000aaaa000000ff00ffff00ff0000ff00ffff00ff00ff0000ffff0000ffff0000ffff0000ff0f0ff0f00f0ff0f00f0ff0f00f0ff0f0
  | 1, 4 => 0xcccccccccccccccccccccccc00000000ffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000fffffffffffffffff0f0f0f0f0f0f0f0ffffffffffffffffffffffff00000000aaaa5555aaaa5555aaaa5555aaaa5555cccccccccccccccccccc0000cccc0000fafafafa00000000fafafafa00000000
  | 1, 5 => 0x33333333333333332222222222222222fffff0f0fffff0f0fffff0f0fffff0f0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0afaaafaaafaaafaaafaaafaaafaaafaaafafafafafafafafafafafafafafafaf33333333333333330000000000000000ffffffffffffffffff00ff00ff00ff00ffffffffff00ff00ffffffffff00ff00
  | 1, 6 => 0xffffaaaaffffaaaaffffaaaaffffaaaaaaaaaaaaafafafafaaaaaaaaafafafaffffffffff0f0f0f0fffffffff0f0f0f033333333000000003333333300000000a0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaffffffff00000000ffffffff0000fffffff0fff0fff0fff0fff0fff0fff0fff0cccccccccccccccc8888888888888888
  | 1, 7 => 0xcc00cc00cc00cc00cc00cc00cc00cc00ccccccccccccccccffffffffffffffff33333333333300003333333333330000f0f0f0f0f0f0f000f0f0f0f0f0f0f000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee88888888888888888888888888888888ccccccccffffffffccccccccffffffffffffffffffffffffffff0000ffff0000
  | 1, 8 => 0xffffffffff00ff00ff00ff00ff00ff0055505550555055505550555055505550ffff0000cccc0000ffff0000cccc0000ccccccccffffccccccccccccffffccccccccccccccccccccccccccccffffffffaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0ccccccccccccccccffffffffccccccccffccffccffccffccff00ff00ff00ff00
  | 1, 9 => 0xf0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0cccccccceeeeeeeecccccccceeeeeeee00000000000000000f0f0f0f0f0f0f0fffffcccc00000000ffff0000000000000f0f0f0f0f0f0f0ffffffffffffffffff0f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5fffffffff000f000fffffffff000f0000000000000000000f0f0f0f0f0f0f0f0
  | 1, 10 => 0xf000f000f000f000f000f000f000f0fcfcfcfcccccccccfcfcfcfccccccccccccccccccccc0000cccccccccccc0000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c00033003300330033ffffffffffffffff0f000f000f000f000f000f000f000f0003030303ffffffff03030303fffffffffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
  | 1, 11 => 0xaaaaaaaaaaaaaaaa0000000000000000f000f00000000000f000f00000000000ccccffffccccffffccccffffccccffff0000cccc0000cccc0000cccc0000cccc00ff00ff00ff00ff00ffffff00ffffff0f0f0f0f0f0f0f0f0f0f0f0f000000003333333333333333fffffffffffffffff0fff0fff0fff0fff0fff0fff0fff0ff
  | 1, 12 => 0xffaaffaaffaaffaa0000000000000000a0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000ffffffffffffffffffff000000000000ff00ff0fff00ff0fff00ff0fff00ff0fffffffcc00000000ffffffcc00000000ffaaffaaffaaffaaffaaffaaffaaffaafefefefe00000000fefefefe00000000
  | 1, 13 => 0xfffffffffffffffffafafafafafafafaffff0000ffff00ffffff0000ffff00ff00000000fffffffffffffffffffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0fffffffffffff0f00000000000000000cccccccccc00cc00cccccccccc00cc00cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
  | 1, 14 => 0xff00ff00ff00ff00ff00cc00ff00cc00ffffffff00000000ffffff0000000000cccccccc0c0c0c0ccccccccc0c0c0c0c0000ffff00ffffff0000ffff00ffffffcccccccccccccccccc00cc00cc00cc00ffffaaaa00000000ffffaaaa000000000000000000000000ff00ff00ff00ff00ffccffccffccffccffccffccffccffcc
  | 1, 15 => 0xcccccccccc00cc000000000000000000ffffffffccccccccffffffffccccccccffffffffff00ff00ffffffff00000000ffffffffffffffff00ff00ff00ff00ff0000000000000000ffccffccffccffcc00000000ffff000000000000ffff0000ccccccccffffffff00000000ffffffffffaaff00ffaaff00ffaaff00ffaaff00
  | 2, 0 => 0xfcfcfcfc00000000fcfcfcfc05050505050505050505050505050505fff0fff000000000fff0fff000000000afafaaaaafafaaaaafafaaaaafafaaaafffff0f0fffff0f0f0f0f0f0f0f0f0f0fcfccccc00000000fcfccccc00000000f0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f0
  | 2, 1 => 0xffff0000ffff0000fff00000fff00000ccccccccddddddddccccccccddddddddffffffff0f0f0f0fffffffff0f0f0f0ff0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e00f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0000ffff0000ff000000ffff0000ff00ffffffffaaaaaaaaffffffffaaaaaaaaf0f0f0f0f0f0f0f0ffffffffffffffff
  | 2, 2 => 0x11111111111111111111111111111111555555555050505055555555505050500000ffffffffffff0000fffffffffffffcccccccfcccccccfcccccccfccccccc33333333ffffffff00000000000000000f0f0f0f0f0f0f0f0f0f00000f0f0000aaaaaaaaaaaaaaaaffffffffffffffff0000000000000000aaaaaaaaaaaaaaaa
  | 2, 3 => 0xcccccccccccccccc808080808080808050505050505050505050505050505050ccccccccccccccccffffccccffffccccffffffffffff0000ffffffffffff0000000000000000000000ff00ff00ff00ffcccccccc00000000ffffffff0000000033333333333333333030303030303030ccccccccffccffccccccccccffccffcc
  | 2, 4 => 0x333333003333330033333300333333fffff0f0fffff0f0ffff0000ffff000055555555550055005555555555005500faaaaaaafaaaaaaafaaaaaaafaaaaaaa00000000ffffffff0000fffffffffffffff0ff00fff0ff00fff0ff00fff0ff0000005555000055550000555500005555f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0
  | 2, 5 => 0xff00f000ff00f000ff00f000ff00f003030303030303030303030303030303ff00fa00ff00fa00ff00fa00ff00fa00ccccccccccccccccccccffffccccffffccccccccccccccccfcfcfcfcfcfcfcfccccccccc00000000cccc0000000000000000ffaa0000ffaa0000ffaa0000ffaaa0a0a0a0a0a0a0a0a0a00000a0a00000
  | 2, 6 => 0xcccccccc00000000ffffffffffffffffccccccccccccccccffccffccffccffccffffaaaaffffaaaa0000000000000000fffff0f000000000fffff0f000000000ffffffffffffffff0033003300330033ffff0000ffaa0000ffff0000ffaa000000000000ffffffff00000000ffff0000fffffcfc00000000fffffcfc00000000
  | 2, 7 => 0x5555555555555555ffffffffffaaffaa0000000000000000ffff0000ffff0000ffff0000aaaa0000ffff0000fff00000ffff0000fff00000ffffaa00ffffaa00ffffaa00ffffaa00f0f0f0f0f0f00000f0f0f0f0f0f00000ffff0000ffffffffffff0000fffffffffffffffff0f0f0f00000000000000000
  | 2, 8 => 0xff00ff00ff00f000ff00ff00ff00f000cccc0000cccc0000cccc0000cccc000000003333000033330000333300003333aaaaaaaaaaaaaaaaffaaffaaffaaffaaffff0000ffff0000fcfc0000fcfc0000ffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000ccccccccccffccffccccccccccffccff
  | 2, 9 => 0xffee0000ffee0000ffee0000ffee0000f0000000f0000000f0000000f0000000a0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaafcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0005555550055555500555555005555550000000000ff00ffffffffffffffffffffccffccff00ff000000000000000000ffff0000ffff0000ffff0000f0f00000
  | 2, 10 => 0xafafafafafafafafaaaaaaaaaaaaaaaaaaaaafafaaaaafafaaaaafafaaaaafafcccccccc0000cccccccccccc0000ccccfffc0000fffc0000fffc0000fffc000000ff00ffffffffff00ff00ffffffffff00000000ffffcccc00000000ffffccccfff0fff0fff0fff0f0f0f0f0f0f0f0f0fafa0000fafa0000fafa0000fafa0000
  | 2, 11 => 0xffeeffee00000000ffeeffee00000000ffffa0a0ffffa0a0ffffa0a0ffffa0a0f0f0f0f0a000a000f0f0f0f0a000a0000f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5ff0f0a0a0f0f0a0a0f0f00000f0f00000ccccccccffffffffffffffffffffffffffff0000ffff0000ffff0000cccc0000ffffffffffffffffaaaaaaaaaaaaaaaa
  | 2, 12 => 0xfffff000fffff000fffff000fffff000ffffccccffff0000ffffccccffff0000ccccccccffffffff000000000000000000ff00ff00ff00ffffffffffffffffffffff0055ffff0055ffff0055ffff005500000000000000003333333333333333fff0fff0ff00ff00fff0fff0ff00ff00a0a0a0a0a000a000a0a0a0a0a000a000
  | 2, 13 => 0xafafafafaaaaaaaaafafafafaaaaaaaaffffccccffffccccffffccccffffccccf0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0ff00ff00ff00ff00cc00cc00cc00cc00ffffffffa0a0a0a0ffffffffa0a0a0a0ffffffff03030303ffffffff03030303ff00ff00ff00ff00ffaaffaaffaaffaaffffeeeeffffeeee0000000000000000
  | 2, 14 => 0xff00ff55ff00ff55ff00ff55ff00ff55ccccccccccccccccccffccffccffccffffffffffffffffffccccccccccccccccff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0aaaaaaaaa0000aaaaaaaaaaaa0000aaaaf0f0f0f0f0f0f0f0f0f0f000f0f0f000
  | 2, 15 => 0xff00aa00ff00aa00ff00aa00ff00aaaaaaaaaaaaaaaaaaaaaaffffaaaaffffff00ff00ff00ff00ff00aa00ff00aa00000000000000000000000000ffffffffcccccccccccccccc00000000ccccccccaaaaaaaaaaaaaaaa00aa00aa00aa00aaf0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0ffff0000ffff0000ffff0000ff000000
  | 3, 0 => 0xfa00fa00fa00fa00fa00fa00fa00fa00ffffffff00000000ffffaaaa00000000ffffff00ffffff00000000000000000000ff00ff00ff00ff00ff00ffffffffff00000f0f00000f0f00000f0f00000f0faaaaaaffaaaaaaffaaaaaaffaaaaaaff0f0f0f000f0f0f000f0f0f000f0f0f00fffffffff0f0f0f0ffffffff00000000
  | 3, 1 => 0xff00ee00ff00ee00ff00ee00ff00ee0033333333333333333300330033003300ff00ff00ff00ff00fc00fc00fc00fc00f0f0f0f0f0fff0fff0f0f0f0f0fff0ff0000fff00000fff00000fff00000fff0ffffffffffffffff0000000000ff00fff0a0f0a0a0a0a0a0f0a0f0a0a0a0a0a033333333333333333333000033330000
  | 3, 2 => 0xffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000fff0f0f0fff0f0f0fff0f0f0fff0f0f0ccccccccfcfcfcfcccccccccfcfcfcfcffcccccc00000000ffcccccc00000000f0f0f0f0f0f0f0f0f0f0f0f0f000f000f0f0f0f0fffffffff0f0f0f0ffffffffffffff0000000000ffffff0000000000
  | 3, 3 => 0xf0f0f0f000000000f0f0f0f0ffffffffffffaaaa0000000000000000ff00ff00ff00ff00ff00000000000000ffffffccffffffcc00000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0accffccffccffccffccffccffccffccff00cc00cc00cc00cc00cc00cc00cc00ccfafafafafafafafafafafafafafafafa
  | 3, 4 => 0xffff0000ffff0000ffaa0000ffaa00000f0f0f0f0f000f000f0f0f0f0f000f00f0f0f0f0fffff0f0f0f0f0f0fffff0f0ffff0000ffff0000ffff0f0fffff0f0faaafaaafaaafaaafaaafaaafaaafaaafffaaaaaaffaaaaaaaaaaaaaaaaaaaaaaf0f0f0fff0f0f0fff0f0f0fff0f0f0ffffffffffffff0000ffff0000ffff0000
  | 3, 5 => 0xffff0000ffff0000ffff0000ffffffff000000000f0f0f0f000000000f0f0f0fa0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaaf5f5f5f5f5f5f5f5f0f0f0f0f0f0f0f0ffffffff00000000ff00ff0000000000ff00fc00ff00fc00ff00fc00ff00fc00f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0
  | 3, 6 => 0xffeeffeeffeeffee0000000000000000cccccccccccccccceeeeeeeeeeeeeeeefffa0000fffa0000fffa0000fffa0000cccccccc00000000cccccccccccccccc00003333ffffffff00003333ffffffff0000ffff0000ffff0000ffffffffffff0f0f0f0f0f0f0f0f0f0f0f0fffffffffffccffccffccffcccccccccccccccccc
  | 3, 7 => 0xa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaffffeeee00000000ffffeeee00000000fff0fff0fff0fff000000000000000000f0f0f0f0f0f0f0f0f0fffff0f0fffffaaaaaaaaffffffffaaaaaaaaffffffff00000000aaaaaaaa00000000aaaaaaaa33333333330033003333333333003300fffffffffff0fff00000000000000000
  | 3, 8 => 0xffaa0000ff000000ffaa0000ff0000000f0f00000f0f00000f0f00000f0f0000ffffffff00000000fffff0f000000000aeaeaeaeaeaeaeaeaeaeaeaeaeaeaeae00000000ffffffff00000000f0f0f0f0aaaaaaaaffffaaaaaaaaaaaaffffaaaa00330033003300330033003300330033ff00ff00ff00ff00ff00ff00cc00cc00
  | 3, 9 => 0xffff0000ffff0000f0f00000f0f0fcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ffff000fffff000fffff000fffff000fffaaffaa00000000ffaaffaa00000000fffcfffc00000000fffcfffc00000000cccccccccfcfcfcfcccccccccfcfcfcf0f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0affff0f0fffff0f0fffff0f0fffff0f0f
  | 3, 10 => 0x555555550000000055555555ccccccccccccccccdddddddddddddddd3333333300000000ffffffff00000000fff0f0f0fff0f0f0f0f0f0f0f0f0f0f055555555555555555050505050505050000000ff000000ff000000ff000000ffffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000
  | 3, 11 => 0xff00ff00ff00ff00ff00ffffff00ffffcccccccccccccccc0000cccc0000ccccff00ff00ff00ff00ff00f000ff00f000cccccccccccccccccfcfcfcfcfcfcfcfaaaaffffaaaaffffaaaaffffaaaaffff0000aaaa0000aaaa0000aaaa0000aaaaff00aa00ff00aa00ff000000ff00000000ff00ff00ff00ff0000000000000000
  | 3, 12 => 0xff00ff00ff00ff00ff00ff00ffffffffffffffff00000000ffaaffaa00000000cccccccccccccccc00cc00cc00cc00ccf0a0f0a0f000f000f0a0f0a0f000f000ffffffff00000000ffffcccc00000000a0a0a0a0a0a0a0a0a0a0a0a000000000ff00ff00ff00ff00ffffffffffffffffccccccccffffffffcccccccccccccccc
  | 3, 13 => 0xf0f0f0f000000000f0f0f0f00000000fafaaaaafafaaaaafafaaaaafafaaaaa00000000cccccccc00000000ccccccccffffffff00000000fff0fff000000000ffffffff00000000fcfcfcfc00000000ffccccccccccccccffcccccccccccccc000f000f000f000f000f000f000f000fffffffffff000000ffffffff00000000
  | 3, 14 => 0xf0f0a0a0a0a0a0a0f0f0a0a0a0a0a0a0ff0fff0fff0fff0fff0fff0fff0fff0fffffffffffccffcc0000000000000000f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffffffff00000000000000000000ff00ff00ff00ff00ff0fff0fff0fff0f55555555555555555555555500000000ffccccccffcccccccccccccccccccccc
  | 3, 15 => 0xff00ff00ff00ff00ff000000ff0000ccccccccccccffffccccccccccccffffffff0000ffcc0000ffff0000ffcc0000f0f0f0f0a0a0a0a0f0f0f0f000000000ffffffff00000000ffffffff0f0f0f0ff0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0ffccccccffcccccc0000000000000000ff00ff00ff00aa00ff00ff00ff00aa00
  | 4, 0 => 0x33333333222222223333333322222222ffffffffffffffffff00ff0000000000ffffffffff000000ffffffffff000000ffffffffffffffff0f0f0f0f0f0f0f0ffffcfffcfffcfffc0000000000000000ffffffffffffff0000000000000000000000ffff0000ffffffffffffffffffffffaaaaaaaaaaaaaaffaaaaaaaaaaaaaa
  | 4, 1 => 0xf0f0f0f0f0f0f0f0f0f0fffff0f0ffff5454545454545454545454545454545433333333333333333333333300000000ff00ff00ff00ff00ff00ff00ff000000ffffffffffffffffff000000ff000000ff00ff00ff00ff00ff00ff00aa00aa00fafafafaaaaaaaaafafafafaaaaaaaaaffffff00ffffff00ffff0000ffff0000
  | 4, 2 => 0x3333333300000000333333330000000000000000ccccccccccccccccffffffffffff0000ffffffff00000000ffffccccccccccccffffccccccccccccf0f0f0f0f0f0f0f0f000f000f000f000f0f0f0f0f0f0f0f0f0f0000000000000aaaaaaaaaaaaaaaaaaaaaaaaffffffff55555050555550505555505055555050
  | 4, 3 => 0xf0f0f0f5f5f5f5f0f0f0f0f5f5f5f5f00000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafaf0000000000ff00ff0000000000ff00ffabababababababababababababababab0f0f0f0f0fff0fff0f0f0f0f0fff0ffff0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c0ffffffff00003333ffffffff00003333
  | 4, 4 => 0xf0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0ff00ff00ff00ff00ff00ff00f000f000ffffffff00ff00ffffffffff00ff00ff00ff00ff0000000000ff00ff000000000000000000000000ffffffffff00ff000000ffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff00000000cccccccc00cc00cccccccccc00cc00cc
  | 4, 5 => 0xaa00aa00aa00aa00aa00aa00aa00aacccccccccccccccc0c0c0c0c0c0c0c0ca8a8a8a8a8a8a8a8a0a0a0a0a0a0a0a0faaafaaafaaafaaafaaafaaafaaafaaa0f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0af0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f50055005500550055005500550055005533333333000000000000000000000000
  | 4, 6 => 0xaaaaaaaaaaffaaffaaaaaaaaaaffaafff0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0ffffff00ff00ff00ffffff00ff00ff000f0f0f0f0f0f0f0f000000000000000033333333303030303333333330303030ff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000ff00ff00aaffaaffaaffaaffaaffaaffaaffaaff
  | 4, 7 => 0xffffffff00000000000000000000ffff000000000000fffff0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a055555555555555555555000055550000f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f555555500555555005555550055555500f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0
  | 4, 8 => 0xeeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaaeecceecceecceecceecceecceecceeccffffffffaaaaaaaa000000000000000000ff00ff00ff00ff00f000f000f000f0fffffcfcfffffcfc0000000000000000ffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000000000000000ffffffff00000000ffffffffffffffff
  | 4, 9 => 0xeeeecccceeeecccceeeecccceeeeccccfffcfffcfffcfffcfffcfffcfffcfffcffff0000ffff0000cccc0000cccc0000eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaafcccfcccfcccfcccfcccfcccfcccfccce0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0eeeeeeee00000000eeeeeeee00000000ffffccccffffccccffff0000ffff0000
  | 4, 10 => 0xffffffffcccccccccccccccccccccccc55555555555555550000000000000000f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8ffccffccff00ff00ffccffccff00ff00fafafafaf0f0f0f0fafafafaf0f0f0f0ffffffccffffffccffffffccffffffccffffffffeeeeeeeeffffffffeeeeeeeeffffffffffffffffcccccccc00000000
  | 4, 11 => 0xffffffaaffffffaaffffffaaffffffaaff000000ff0000000000000000000000ffffffffffffffffffffaaaaffffaaaaffffffffffffffffeeeeeeeeeeeeeeeeeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaffffccccffffccccccccccccccccccccfcfc0000fcfc0000fcfc0000fcfc0000ffffffffffffffffc0c0c0c0c0c0c0c0
  | 4, 12 => 0xf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0ff00ff00ff00ff00aa00aa00aa00aa00fff0fff0f0f0f0f0fff0fff0f0f0f0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0ececececececececececececececececeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaffffffffccccccccffffffff0000000044444444444444444444444444444444
  | 4, 13 => 0xffffffffffccffccffffffffffccffccffff0000ffff0000ff000000ff000000fffffffffff0fff0fffffffffff0fff033330000333300003333000033330000fff0fff0fff0fff0ff00ff00ff00ff00ffffff00ffff0000ffffff00ffff0000ffeeffeeffeeffeeffeeffeeffeeffeeffffccccffffcccc0000000000000000
  | 4, 14 => 0xffffffffffffffffffffffffff00ff00ff00000000000000ff00000000000000fefefefefefefefefefefefefefefefeffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffffffffaa00aa00ffffffffaa00aa00f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0f000f000f000f0000000000000000000eeee0000eeee0000eeee0000eeee0000
  | 4, 15 => 0xff88ff88ff88ff88ff88ff88ff88ff88ee00ee00ee00ee00ee00ee00ee00ee00ffffffffffffccccffffffffffffccccffffff00ffffff00ff00ff00ff00ff00ffffffffffffaaaaffffffffffffaaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaaffffffffffffffffa0a0a0a0a0a0a0a0fffffffffffffffffffffffff0f0f0f0
  | 5, 0 => 0xff00ff00aa00aa00ff00ff00aa00aa00ffffffffffffffffcccc0000cccc0000ffffffffaaaaaaaaffffffff00000000eeeeeeeeeeeeeeee0000000000000000fcfcccccfcfcccccfcfcccccfcfcccccffaaffaaaaaaaaaaffaaffaaaaaaaaaafffffcfcfffffcfcfffffcfcfffffcfcfffff0f0ffff0000fffff0f0ffff0000
  | 5, 1 => 0xffffffff88888888ffffffff88888888fffffffffffffffffcfcfcfcfcfcfcfcffccffcc00000000ffccffcc00000000fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0ffffffffffaaffaaffffffffffaaffaaffffffff00000000cccccccc00000000fffffffffafafafafffffffffafafafaffffffffffffffffffaaffaaffaaffaa
  | 5, 2 => 0xffffaaaaffff0000ffffaaaaffff0000ffff0000aaaa0000ffff0000aaaa0000eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaafffffafafffffafafffffafafffffafaffffffffcc00cc00ffffffffcc00cc00ffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffccccffffccccfafaf0f0fafaf0f0fafaf0f0fafaf0f0
  | 5, 3 => 0xfffffffff0f00000fffffffff0f00000ff00ff00cc00cc00ff00ff00cc00cc00ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff0055005500550055005500550055005500ffffc0c0ffffc0c0ffffc0c0ffffc0c0fafafafafafafafa000000000000000022222222222222222222222222222222
  | 5, 4 => 0xffffffffffffffffaaaaaaaa00000000ffffffffffffffffcc00cc00cc00cc0033003300330033003300330033003300fffffff0fffffff0fffffff0fffffff0ffccff00ffccff00ffccff00ffccff00ffaaffaaffaaffaaff00ff00ff00ff00fcfcfcfcfcfcfcfcccccccccccccccccffffaaaaffffaaaaffff0000ffff0000
  | 5, 5 => 0xeeeeeeeecccccccceeeeeeeecccccccc30303030303030303030303030303030ffffffffffffffffaa00aa00aa00aa00ffff8888ffff8888ffff8888ffff8888ff00ff00f000f000ff00ff00f000f000ffffffffffffffff8888888888888888ffff0000000000000000000000000000fafafafafafafafaaaaaaaaaaaaaaaaa
  | 5, 6 => 0xfafafafafafafafaf0f0f0f0f0f0f0f0ffffcc00ffffcc00ffffcc00ffffcc00f0f0f0f0000000000000000000000000fffffffffffffffffffff0f0fffff0f055555555000000005555555500000000ffff0000ffff0000aaaa0000aaaa000055550000555500005555000055550000ffaaffaaff00ff00ffaaffaaff00ff00
  | 5, 7 => 0xfcfcfcfcfcfcfcfc0000000000000000ffaaffaaffaaffaaaaaaaaaaaaaaaaaaffff0000f0f00000ffff0000f0f00000faf0faf0faf0faf0faf0faf0faf0faf0ffffffffaaaaaaaaaaaaaaaaaaaaaaaafffffffffffffffffff0fff0fff0fff0ffffffffffffffffffffffffffff0000ffffeeeeffffeeeeffffeeeeffffeeee
  | 5, 8 => 0xffffffffcccccccc0000000000000000fc00fc00fc00fc00fc00fc00fc00fc00ff00ff00ff000000ff00ff00ff000000ff00ff00000000000000000000000000ffccffccccccccccffccffccccccccccffffffff00000000aaaaaaaa00000000ffffffffcccc0000ffffffffcccc0000fffffffffcfcfcfcfffffffffcfcfcfc
  | 5, 9 => 0xffffffffffffffffaaaa0000aaaa0000ffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0f0f00000f0f000000000000000000000ffffffffc0c0c0c0ffffffffc0c0c0c0eeeeeeeeeeeeeeeeccccccccccccccccfffafffafffafffafffafffafffafffafffff0f0f0f0f0f0fffff0f0f0f0f0f0
  | 5, 10 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffffffffffffffffffffffccccccccffffffffaaaa0000ffffffffaaaa0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x100801c0601540400c02004005
  | 6, 0, 0 => 0xc0f090060240d60102306c060240560100303002018056010220740901400600c2106806024206010030680604805607c0405c0e0181560101e074060480560101c06c06024056010130680604805601008064060600560101705806054056010030381402405603013018120440560400f038060240d600c0c02c0a024056
  | 6, 0, 1 => 0x1008064060d405600c34028120cc056010030c8060480560400c038060c40d60100c04c300242060100c06c090bc00603021018120b8056010170380a0540560102d0200201805600c0c0b02b04805601003018120a80560881d0180904405600c2903806024056010080381809805601028038270980560100301809094056
  | 6, 0, 2 => 0x10030fc06048016010080f80602405600c0c018090f40560302104c060242060100c038060243c60100c04c0604805600c0c084120140060100c0ec0604805601003038060e80560102805c0e01805607c040200e01818607c040a00e01827601003030060e405601003068300480560100c0e00604837601023018090d8056
  | 6, 0, 3 => 0x10080380612c056010031280e01809600c0c1240602405601017018151200560100311c0e024466010080380611405600c0c0281211005610c420300e02405600c210680604805600c0f038060c40d6010080380a060056010280380a09c056010410301b0180561000c0380a02405607c03030340281260100806409098056
  | 6, 0, 4 => 0x7c0400c0c154066010081500602405614c030300e0180960100314806024056010030080601401600c0c0d00a1440560101b0180914005607c04020190180960100c04c300480560100313c06048056010031380604805600c0c0d01213405601008038061300560102306c060d405601022074060240560100307412004006
  | 6, 0, 5 => 0x10080181812005601028018271200560302104c06048056010080640a02405600c0c1745c16c056010031680900400601003008060cc0560101703815014006010080640604805600c0c084590480560102306c09098056010030300209805600c0c0380616005600c0c0181215c05601003068120980560102207406158056
  | 6, 0, 6 => 0x3034028120b80560100803806190056010281680609c05601003030630180560101c06c0604805607c0408c1b01809607c0400c0c00806600c0c1740a16c0560100c03862024056010030300618405607c0400c1a018126010600200e06005600c0c084060480560300e0180917c05605c0e018150440560100e01818178056
  | 6, 0, 7 => 0x10c030300e0244660100c1b4060240561b00c038060240560102306c0a0240560100303002028056010030300e0186b60101d018091a805601022074060d405601013018120cc0561a46803806024376010030680a0480560102306c06048056010080381801400601028038270140060100c04c1209805600c6719806024656
  | 6, 0, 8 => 0x7c04030130181260102207409098056010600201902405600c0c1c80604805601028038090040060100e018151c405600c0c1c01201400601019018091780560106f074060240560101e07406024056010031b80e0040060200e018180440560a00e0182704405600c0c0843004805601003068061440560100806406130056
  | 6, 0, 9 => 0xc0c0d0120147c607c040881d0180960102306c061ec056010030307a0180960100c04c0a048056010030300e02479600c0c1e00604805601077074060240560300b028090b8056010030307602405601008064090140060100305c0201805600c0c0d00a1d4056010031041d01805600c0c1d00a04805600c0c1cc0a048056
  | 6, 0, 10 => 0x10030300e218056010031800c00805600c0c0d00a21405600c0c0b02b2100560100c008060b805600c670380620c6560100c01812208056010032040604805601008018092000560101a018120b80560100c04c0614405601003038060247f60101b13c060240560201901809044056010081f8060240560107d06c06024056
  | 6, 0, 11 => 0x10030681201400600c230d00a02405600c0c238060480d60100e01809234056010220740a02405600c0c0d08c1d405600c21018120cc056010080380606005600c0c0388b02405601022074060480560100c04c090800060100c2280604805601008038062240561a40c2200602437600c0c084120980560100321c0e024016
  | 6, 0, 12 => 0x25867038060246560100e0182725405600c0c0380602494608c1b01809044056010930200e01805600c0c0080604405607c030302101812600c1a0181204405600c0c1c00604805600c0c0d00a0480560106e020190180560102306c0901400601003030020140060100303006024926244900300e02405600c0c0d08f048056
  | 6, 0, 13 => 0x109e0300e01809600c0c084061440560400c090060240d6010220180927405600c0c0d08c0480560100303055018056010170381509805600c0c0840a048056010080640602405601008270060240561a40c0380626c37600c0e0180926805601099038060240560100c01809260056010080380625c0560100c1dc06048056
  | 6, 0, 14 => 0xc0c0d00a1ec0560100305c5a0180560100c038062880560100c220090dc006010280301601805601028030020180560100c220a102437600c0c2800a04805600c0c27c0a0240560100c04c12014006
  | 7, 0, 0 => 0x400c0c290300480570001f00c0c038210180970000400c0c0244d120057000030302c038060d40570000400ca9018091200170000400c0e018750cc0570000400c410300e018057000a800c6703806048057000030381a018090440570000400c0e29c090cc057000042980e018092940570000400c0c038350147c7000040300e018090b84670000400c0c29009098207000a30400c038060240d7000030380a02433044057
  | 7, 0, 1 => 0x30300e018830440570000400cb1074090980570000400c0e024b00cc0570001f010030300e0480070000400c0c038092bc0570000400c0c07406048057000042b80c06c0a024057000040400c038060480570000400cad07406048057000040300e028120b80570000400c0c058060d4057000042580c018091200570000400c0c038062b00570000400ca4018090cc207000040300e018ab0b80570000400c0c02448014aa7
  | 7, 0, 2 => 0x3038b902433044057000042e00c0380626c3770004300c0c03809098057000042dc17038060540570000400c0c038062d8057000042a40e018090b8017000b500c0c0d08c0240570001f01003030240180970000400c0c018511200570000400c0c038092d00570000400c0c090060c4057000a800c670380a0240570000403013018091200570000400c0e024260cc057000040300e018b30b8057000b200c0c03806024057
  | 7, 0, 3 => 0x40400c0380a0240570001f010030300e0183570000400c0c0385c0d4057000040300e04c063080570000403009098480b8057000c1010030300e024057000040300e0242e014aa7000040a00c168060240570000400cc0038060240170000400c0c038bf0244670000400c0c0380a26c057000be07c0400c0c0244870000400c0c038092f40570000400c0c2f006024057000040300e0244d0b8057000030300e2ecba044057
  | 7, 0, 4 => 0x40300e018510b80570000400c0c328060240570000303034018120140d7000c900c0c0d0060240570004300c0e018090cc0570001f01003030c80181270000400cc7038060240170000400c0c018091200570000400c0c03806318057000033140c0380a024057000000100306806048056000030300e310090440570000400c0c0d4480140070000400c0c038c3024057000040300e1dc060240570000400c0c03806048657
  | 7, 0, 5 => 0x1f010220300e018097000040a00c03809014007000a300c0c090060240d7000000102306c06024056000910300e02809014377000be010030300e0240070000001003030020180560000400c0c0380a024657000be07c040300e0242e70001f0100303019018097000030300e338090440570000401809120330b80570000400c0c018123340570000400c6e0300e014007000033300c03809014007000cb01003030a4018097
  | 7, 0, 6 => 0x403088018090b80570000400c0c15006024057000a300c0c038060d40d7000d3010030300e0180970000400c0c01812348057000030300e018093440570000400c600300e02405700004030d00ac090b80570000400c0c33c060240570000400c0c018120d80570000400c23038060d4057000040300e018090b8057000040305d018090b8057000030300e08406048057000040300e0d42e0140070001f00c0c03806048117
  | 7, 0, 7 => 0x3030060d448044057000040300e374093700570001f00c0c0380a024117000030302c038090980570000400c0e0180936c0570000400c0c01809368057000d900c0c038090440570000400c0c090060480570001f0100303c0e0180970000400c0f038060c40570000400c0c038091180070000400cd80180935c05700003030d60380a024057000032440c038d50240570000400c0c35006048057000031a40c0380626c057
  | 7, 0, 8 => 0x1f010030300e0187570000400c0c04c060480570000400c230d006024057000043900c038060243770000400c0c038ab0140070000400ce303806024057000e200c0c038060240570001f010030300e29c0970000400c0c058090980570000400c0e024330147c70000400c0c038a70c40570000400ce10301601805700003030e0038060240570000400c0c16806014df7000030300e0840a0240570000400c0c37806048057
  | 7, 0, 9 => 0x400c0e018091400570000400c0c018561200570000400c0c0900a0240570000400c0c03806024eb7000030300e0d08c024057000040b40e01809178057000a800c67038ea024057000030b00e018090cc0570000400c0c3a4093a00570000400c0c1680609c0570000400c0c0380939c0070001f01003030e6018097000042dc0c018151200570000400c0c39406024057000040b40801809120057000031b80c03806044057
  | 7, 0, 10 => 0x400cf02fc091200570000400c0c3bc06048057000042e00c038060d43770000400c0c03831098057000043b80c03806024057000ed28c030300e0180970000400ca9038090040070000c038060d42e0440570000400c900300e02405700003030a4084060480570000400c0c06406048057000b503034018090b80570001f010030300e024b07000280300e018090440570000400c0c3b0060480570000400c16018090cc057
  | 7, 0, 11 => 0xf600c0c03806024057000030300e018090444670000400c0c3d409120057000040b4600200e0240570001f00c0c038b9024117000040300e018093d00570000400c0c16806024057000040880c038060480570000400c0c038f30d4057000042580c03809014007000f200c0c0380a0240570000400c0c0d006048057000a300c0f038060240d70000400c0c3c40e0240070000400c0c0380a0d40570001f010030300e024267
  | 7, 0, 12 => 0x30300e028093e80570000400c0c0640a0240570000400c0c038093e4057000043e008038060240570000400c0c038510140070001f0100303806024337000040301b018090142f7000040300e04c09014007000a300c0c038a70240d70000400c0e170090cc0570000400c0c0e0060242070000400c0e018310cc0570000400cf703806024057000032440c02809120057000040300e018560b80570001f010032c41d018097
  | 7, 0, 13 => 0x1f0100c018091202e7000040880c0380a024057000040310306c06024057000030310203806024057000040310101809400057000030300e018ab0440570000400c0c03809194ff7000fe00c0c02809120057000fd00c0c0380a0240570000400c0c038093f00070001f10c030300e018097000043c00e2fc090b80570000400c0f038060480570000400c0c038ea0246570000400cfb0300e0180970000400c0912033014007
  | 7, 0, 14 => 0x400c0c01884120057000910300e028090b8057000a300c0c038090980d70000400c0c038b90d40570000400c0c06c061ec0570000400c0c220a1024057000030300e0180941c0570000400c0c018124180570000400c0c174090140070000400c0c038a7048057000034140c0380a0240570000400c0c354091200570000400c23038090980570000400c0c01904120057000030300e0281204405700003030a00380a024057
  | 7, 0, 15 => 0x30302101809048057000030300e0244d0440570000400c0c0580616c0570000400c0c290060482070000400c0f0380a024057000031a40c038060d405700004038090cc2e0140070000400c0c22009014007000040300e01809428057000032a40e0180904401700003030340740a0240570010900c0c0385b0980570000403017038060540570000400c0c01818120057000a800c67198060240570010801003030c8018097
  | 7, 1, 0 => 0x400c0c0380a1d40570000400c0c0c0091200570000443c0c038060240570010900c0e0185b0cc0570000400c0c0390e0240570010d00c0c0380a0240570000400c0c03812098057000040300e354090b8057000a300c0e018090cc0d70000400c0c038122c00570000400c0c43006024057000960300e01809044057000030300909848044057000030300e02411014aa70000400c0c0180942c057000fe0300e028090b8057
  | 7, 1, 1 => 0x400cb1074060480570000400c6803806024057000030300e028094540570000400c0c2900a0242070001f010030300e0247c70000400c0c4500e024057000030180912033044057000042b80c06c061ec057000030300e2e4120440570000400c0c03809015137000040300e018180b8057000040300e018840b8057000030300e018510440570000c03813018090440570000400c0c0180944805700111010030300e019107
  | 7, 1, 2 => 0x400c0c038094640570001f00c0c0b00e018097000b500c0c0d0090140070000400c0c039180240570000400c68220060240570000400c2207406024057000042e00c038090983770000400ce1038270980570000400c0c198060246570000c038090982e0440570000400c0e018120cc0570000400c08074060480570000400c0c03830308057000be07c030300e0241170000400c0c038ba45c0570000400c0c03806458057
  | 7, 1, 3 => 0x400c0c0391e0980570001f0111d00c0c0380970000403006048480b80570001f01003030160180970011c2440c03806024057000040300e0c0090b805700003030d00ac090440570000400c0e0180946c017000030300e018090440570000400c0c0380900400700004468030300e024057000030305d018090440570004300c0c038060480570000403813068060240570000400c0c038ea0d4057000030300e0d411014007
  | 7, 1, 4 => 0xbe010030300e0d40570000400c0e3cc090cc057000044880803806024057000040300e018154840570000400c0c038560140070000400c0e028090cc057000a800c67018091200570000400c0c480060240570000400c0c0381247c057000042e00e018090cc3770000400cb10740a024057000042dc0c038150140070000e018090cc2e044057000030308801809044057000040b40803809014007000042580c0380620c057
  | 7, 1, 5 => 0x44980c06c06024057000041b8280300e018057000040400c01809120057000040300a024480b80570001f010030300e1700970001f010030300e0183170000400c0c03806494057000a300c0c038090347c70000400c0c4900e0180570000400c0e0191e0cc0570000400c0c0189b120057000000100c04c060480560004300c0c0380a024057000030300e0180948c0570000400c0c290120980570000400c0e06806024057
  | 7, 1, 6 => 0x400c0c0388c0d40570000400c0c0392c0240570000400c0c038120147c7000031a40c038090980570001f010030312b038097000031a40c0392a024057000030300e0d00a0d4057000a819c0e018090b8057000040300e018094a40570000400cf011c0e0240570000400c0c220064a00570000400c17038060d40570000400ca4018120cc0570000400c0c0380949c0570000400c0c084060480570001f0100303009120007
  | 7, 1, 7 => 0x400c0c058060480570001f0100308c0e018097000031a40e018090cc0570013000c0c03806024057000b70300e018150440570002d0200e018090440570001f0100c038090b8007000030302c038060480570000400c0e018094bc0570000400c0c198060d40570000400c0e2e4090cc0570000400c0c018091206570000400c0c0ac094b80570000400d2d03806024057000040300e0189b0b80570000400c0c21c0e024057
  | 7, 1, 8 => 0x400c0c0380a2140570000400c0c404060480570000400c1c03806048057000040300e018090b86570013400c0c0380a0240570000400c0c03806025337000033c00e2fc09044057000044c80c03806024057000030300e018094c40570001f424030300e0185b70010900c0c0385c16c0570000400c0c038180140070000400c0c03884014007000a300c0c038060c40d7000030300e018560440570000400c0c038c4024057
  | 7, 1, 9 => 0x400c0c048480140070000400c0c038352d0057000030302c0382b0240570000400c0e0d4260cc0570001f010030300e01812700137010030300e0240570000400c0c0385c0480570000400c0c0580a0240570000400d360300e02405700091030080380a0240570000400c0e018090a80570000400cd8018120cc0570000400c0c038094d40070000303021018091200570001f00c0c01809120117000030302c0380a024057
  | 7, 1, 10 => 0xc03821018090b8057000044f40c038060240570001f0300e018090b8117000044f00c03806024057000040a00c03806014df7000044ec08038060240570000400c0c4e8060480570000400c0e3a8090cc05700003038090cc1101400700c910300e02809014018000ae00c0c0d00a024057000030300e084063080570000400c0c28006048057001390300e018093e80570000303034018090153870000400c0c27c06024057
  | 7, 1, 11 => 0x1f010030300e3cc097000040300803806060057001420300e01809504057000040a00c0380609c0570000400c0c018351200570001f010030300e0280970000400c0c039400240570000400c0c0388c1d40570011c2440c038d50240570000400c0c064061300570000400c0c0380a0c4057000030300e354090440570000400c0c038064fcdf70000400c0c06c120980570001f010033840e0182770000400c0c038060253e7
  | 7, 1, 12 => 0x400c67038090040070000400d440300e0180570000403143038060240570000400c0c02c060240570000400c23038060480570000400c6e0300e0180570001f010030300e0191e7000033300c038060240570000400c1703809098057000be01003038090cc0570000400ce105c0e018057000030300e01818044057000042b80c06c09014007000040300e0482e014007000030300e018840440570000400c0c0d0061ec057
  | 7, 1, 13 => 0x400c0c0389b014007000040a00c038060240570000400c0c198090980570001f01003030a40181270000400c0c2ac261200570000400c0c0380a025497000045200c038060240570000400d47038060240570000400c1d018120140170000400c0c038a126c057000a300c0c038060480d7000a800c67038090140070000400c1b018120cc057000040300e518095140570000403024018090b8057000000102207406024056
  | 7, 1, 14 => 0x400c0e230090cc0570000400c230380a0240570000400c0c53806048057000030300e0194d044057000030314c0d0060240570000400c0c0380652c057000040400c03809014007000030300604848044057000040880c018091200570000303834028090cc0570000400c0e0c8060240570014a010030300e0180970000400c600300e0d40570000400c0c05806054057000030300e0c009044057000040300e018350b8057
  | 7, 1, 15 => 0x30300e018095480570000400c0f018091200570000400c0e068300240570001f00c690300e018097000d9010030300e0240170000403019018090b80570010900c0c0380a16c057000040300e0e0060243770000400c0c038060244670000400c66018090cc0570000400d5107406024057000a300c0c0380a0240d70000400c0c540060480570000400c062ac480cc0570000453c0c038060240570001f010030300e2e4097
  | 7, 2, 0 => 0x400c0c29c091200570000400c0c039582c0df7000042e00c038060483770000400c0c019571200570000400c0c038062ac057000ae0301b018090440570000c038060482e0440570000400c0c038091940070000400c0c03806558057000030300a024480440570000400c0c07412098057000040300e554090b80570000400c0c0e006048057000045500c03806024057000a800c0e0180954c0570000400c0c0388f048057
  | 7, 2, 1 => 0x1f010030300e0d42670000400c0c574060240570000403c0e018090b80570000400c0c018095700570000400c08038090040070000400c0c56c060240570000400c1d018120cc0570015a010030300e024057000040b46e0200e0180570000400c0c038f30480570000400c0c018751200570000400c0c03958098df70000400c680380626c0570000400c0c0387b0980570000400c0c0380a048057000045640c03806024057
  | 7, 2, 2 => 0x400c0c03809588007000042e00c0380a0243770000400ce10380a09c0570000400d61074060240570000400c0e019580ccdf7000100300e018090440570000c0380a0242e0440570000400c0e024b40cc0570000400c0c024b01200570000400c0c198065800570000400c0e0187b0cc0570000357c0c03806024057000045780c06c06048057000040300e0ec060240570000400ca903806024017000030300e0189b044057
  | 7, 2, 3 => 0x30300e024110156570000400cb101809274057000040300e018750b805700164010030300e0240070000400c0c29006308207000040300e29c090b8057000042580c03806024057000030300e084090140070000400c170380616c0570000400c0c024261200570001f010030300e3a80970000400c0c168060d40570000458c0c038060240570001f00c0c038090440070000400c0c03809014aa7000032440c038090147c7
  | 7, 2, 4 => 0x400c0c038a10d4057000a800c670380620c057000040300e024b00b8057000030300e01809044657001662440c038060240570000400c0c090090140070000400c06024480cc0570000400c17058060240570000400c0c038b904805700004030a4018090b82070000400c0c038c2098057000040300e04c060240570000400c0c0380a478057001420300e028090b80570001f01003038060d433700003030b902448044057
  | 7, 2, 5 => 0xc038b90242e0440570000400c0c174060240570000400cf0038bf0244670000400c0c038350140070000400c0e018c20cc0570000400c0e0fc060240170001f010030301b0181270001f010035a40e0180970000303034028090142070000400c0c03806025687000040300e024260b80570000459c0c06c060240570004300c0c018091200570000400c0c2900a048057000031a40c03806048057000be07c0400c0c038097
  | 7, 2, 6 => 0x400c0c06409014007000031a40c0380a0240570000400c60038090cc057000b81a40c038060243770001f00c0c038340280970000403806024330b80570000400c0c22006024057000040780c038060480570000400c0c0196f1200570001f0100305c0e018097000045b80c039460d4057000042c41d018090b80570000400c0c5b4060240570000400c0c0396c0240070016b00c0c0d0060240570016a00c0c03806024057
  | 7, 2, 7 => 0x400c68038060d4057000045d00e018095cc0570000400c0c290061440570000400c0c0380620c6570000400c0c038ea048057000030300e04811014007000040880c038090140070000400c0c018095c80570001f01003030660180970001f01003030062ac487000040300e019710b80570000400c0c5c0060240570001f010030300e230097000430300e018090b8057000045b8420300e0240570000400c5a01809014017
  | 7, 2, 8 => 0x400c0f038090140070000400d7d03806024057000030300e018095f00d7000030300e024115ec0570000400c0c024480147c70000459c08038060240570000400c0e018335e80570000400c0c5e4060240570000400c0c23806024207000030382106806024057000045e00c03806024057000040300e018092540570000400d77038060240570000303024018090440570000400c0c039760240570000400c0c039750d4007
  | 7, 2, 9 => 0x1f01003038090983370000400c0c018096040570018000c0c0d0060240570000400c0e018095fc057000033900c038060240d7000030302c018091200570001f010030301d018127000be010030300e0480570000400c0c038065f80570000400c0c168090980570011c2440c038060d4057000030300e01835044057000b500c0c0d0060240570000400c0c038350040070000400c0c0d012098057000030300e02809110057
  | 7, 2, 10 => 0x400c0c290090800070000400c17038060480570000400c5a018090cc0570000400c0e068060d4057000040300e0242e0147c70000303019018090440570000400c34018120cc0570000400c0c1f8060240570000400c0c038066080570000000c0c084060480560000400c0c038750140070000400c0e028350cc0570000403008064060240570001f010030300e024b470001f010030300e0187b7000040b40803806024057
  | 7, 2, 11 => 0x403016018090b80570018600c0c038060240570001f01003030060244870000400c0e074090040070000400c0c170091200570000400c0c018311200570000400c0c06c0a0480570000400c0c038096140070000400c0c0388c048057000220300e018090440570000c0b00e018090b80570000400c0e018096100570000400c0c018092000570001f3040400c0c038097000030300e0d00a048057000040301b0180960c057
  | 7, 2, 12 => 0x40300e0180962c0570001f010030300e018c270000400cb1074090140070000303c0e018090440570000400c23038061ec0570000400c170380a024057000032440c0380a0240570000400c6e0380609c057000030300e0d0091340570000400c0c038060258a70000400c0e284090cc0570000400c0c624060240570000400c0c038096200570000400c0c61c060480570000400c0e024fc0cc0070000400c0c19806048057
  | 7, 2, 13 => 0x400c7d038060240570000400d8f038060240570000400c0e13806024057000040200e018090600570001f0100c038060242e70000400c0c1980a024057000045b80e518090cc057000040300e170090b8057000040300e018310b8057000030300e29c090440570004300c0c038090140070000400c0c028ab1200570000400c0c038096380570000400d8d038060240570000400c0c630060240570000400c0e02433014007
  | 7, 2, 14 => 0x400c0e048260cc0570000400c0c3402b21005700003030a401809044207000030319101812044057000040300e04c300240570000400c0e13c060240570000400c0c06c061440570000400c23018091200570000400c6803809098057000100300e018090140d70016e10c0c039460240570019000c0c0380a02405700004030091202e014007000030300e018750440570001f010031800c0380970000400c0c03806410057
  | 7, 2, 15 => 0x690300e0180901437700197011960300e0180970000400ca406806024207000046540c06c060240570000400c0c0740a0480570000400c0e5d4090cc0070011c2440c03809098057000030300e024260440570010900c0c0185b120057000030300e024b00440570004300cf00300e024057000a300c0c018091200d7000030300e650090440570000400d930300e0240570000400c0c038122d00570000400c0c64806024057
  | 7, 3, 0 => 0x400c0c544060480570011c2440e018090cc057000a30300e018090b80d70000303806024330440570000400c0e024330040070000400c0c038060259c70000400c0c0380a560df70000400c0c018ab66c0570000400c17038060540570000400c0e66809664057000a82586703806024057000032c41d018090440570000400c0c0380a1ec0570000400c0c018121200570000408c0e018090b80570000400c0c66012098057
  | 7, 3, 1 => 0x400ce1018271200570000400c0c038066880570001f01003030340181270000400c0c684060240570000c018091202e0440570001f010030300e02835700164010032a40e0180970000400d98018120cc057001a02440c03806024057000030300e0180915c057000030300e0280967c0570000400c0c038060259e7000d9010030300e0d40570000400d9d03806024057001090300e0185b0b80570000400c0e06809098057
  | 7, 3, 2 => 0x400c0c0191e1200570000303034028090480570000400c0c074061440570000400c0c058090140070000400c0c3cc091200570000400c600300e048057000046900c038060240570000400c0c03883098057000042b80c06c06024057000040300e018120b8057000041000c038060240570000400c0c028091200570000400c0c0380668c0570001f010030305a018097000030302c03809014007000042e00c01809120377
  | 7, 3, 3 => 0x400c0c6a0060240570000400c0c198ea024057000043840e018270b80570000400c0e018830cc0570000469c0c038060240570001f010030300e2840970000303024018090140d70000400c0c01809698057000040a00c038060d4057000042580c0380602465700003031a5018090440570000400c0c0380a308057000040200e06406024057000a800c6703806024057000030300e08459024057000040b40803806060057
  | 7, 3, 4 => 0x30300e024110147c7000040300e0191e0b80570000400c0c038060d44670000400c0e2ecba0cc0570000400c0c6b006024057000040300e3cc090b80570000400c0c2200626c0570000400c0c018121100570001f010030300e0240070000400c0c03831014007000040400c038060240570000400cad07406024057000040300e028090b80570000400dab038060240170000400daa038060240570000400c0c6a406024057
  | 7, 3, 5 => 0x400c0c0380602465700004030a4018120b8057000040300e018096c80570000400d2207406024057000040201b07406024057000031a40c018091200570000400c0c018096c40570000400c0c039b0024007000046bc0c038060240570000400c0c06806048057000040301b018120143770001f0116e0300e5180970000400c0c2e4091200570000303034018096b80570000400c0c038090156570001f010030300e019ad7
  | 7, 3, 6 => 0x1f010030300e6d80970001f01003038060483370000400ca9038060d4017000046d40c03806024057000040a00e018090140170001f010031a00e018097000040300e2e4090b80570000400c2303809014007000040302306c060240570001f010030300e6d0097000030300e018096cc0570000400c0c168060480570000c0382104c060240570000303016018090440570001f010030300e0482670000400c6e03806014017
  | 7, 3, 7 => 0x1f470910300e0180970000400c0c0d00a0480570001f00c0c03806024117000030300e170090440570001f0111a00c0c038097000030300e018310440570000400c0c03806025b87000fd00c0c038060240d7000042580c038060d40570000400c0c0d4261200570000400c0c03835014aa70010900c0c0385b014007000690300e018090b80570000400c0c03835134057000a300c0c038090340070000400c0c03806025b77
  | 7, 3, 8 => 0x1f010030380a0243370000400c0c074061580570000400c0c038120140070001f0100303198018127000040300e04c060d4057000d901003038090cc0570000400c0c018096f00570000400c6e0300e0980570000400c0c3a8091200570000303009120110140070000400c0c1680a0240570000400c0c038a1048057000030300e019bb6e80570000400c0c038096e4057000030300e084060240570000400ce11680609c057
  | 7, 3, 9 => 0x400c6e038060cc057000030300e0180970c057000040300e0d4260b8057000040a00c03809098057000045b80c039460480570000400c0f038060240d70001f010030381a0180970000400c0c09006024057000be07c0400c0c038357000030300e019c20440570000400c0e2fc097040570000400dc0038060240570000400c0e019bf0cc057001be00c0c038060240570000400c0c038096f40070000400c060d4480cc057
  | 7, 3, 10 => 0x400c0c0d006144057000042b80c018090d80570000400c0c018127180570000308c0e01809044057001c500c0c03806024057000042e00c038090dc0070000400ce1038270140070000400c0c3402b0d40570000400c0c019c4120057000000101703806054056000040300e3a8090b80570000c038090b8110140070000400c0c174060d4057000be01003030091200570000400c0c23806048057000042e00c038a1024377
  | 7, 3, 11 => 0x400c0c064060240570000303034028091200570000400c0c270060240570000400c0c039750480070000400c68038060480570000400c0c01809724057000047200c018097180570000400c17018091200570000400c0c0391e0140070000400c0c320060480570001f010030300e0188370000471c0c0380602405700004038060d4330b80570000400c0c220060d4057000040a00e018090cc0570000400c0c03809098467
  | 7, 3, 12 => 0x11c2440c03806048057000030300e01812044057000040880c038060240570000400c0c03812004007000040301b018120b80570000400c0c290120140070000400c08038060600570000400c280380609c0570000400c0c23009120057000037300c0380a0240570000400c0e018090cc4670000372c0c03806024057000be0100c038090b80570000400c0c039ca0240570000400c0c038ab0980570001f010030300e2ecba7
  | 7, 3, 13 => 0x400c0c01812274057000042580c038090980570000400c0e068060480570000400c0f03806024057000b500c0c0d0060d40570000c03834028090b80570000400c0e028120cc057000031a40c038a10240570000400c0c738120140070000400ca9038090980170000405c0e018090b80570000400c680380a0240570000400c0e018ab0cc057000047340c03806024057000042e06803806024377000041b80c03806054057
  | 7, 3, 14 => 0x400c0c0380655c0570013707c0400c0c0380970000403066018090b80570001f010034d80c0380970000400c0c018ac1200570011c2440c0380a024057000030300e0280904405700004030062ac480b8057000040200e01809748057000030300e01809745d07000b80300e01809044377000040300e0180973c057000033840e01827044057000040300e230090b805700004030a404c06024207000031a40c03809014007
  | 7, 3, 15 => 0x42580e018090cc0570000400c0c024b41200570000400c0c398060240570000400c0c0187b1200570000400c09098480cc0570000400c0c0380674c0570000400c0e02433014aa70000400c67038060246570000400c0c6600a048057000030300e0191e0440570000400c6e030020180570000400c0e0244d0cc0570000400c0c03851098057000040300e04c09098057000030300e3cc09044057000040b408038060d4057
  | 7, 4, 0 => 0x400c0c039d602405700003030a4018120440570000400c0c03994024057000d907c0400c0c038097000040b408064060240570000400ce1038090040070000400cf0038bf0d405700004754030300e0240570000400c0e0680a0240570000400c0c290060242070000400c0c644060480570000408c0e06c060240570000400c0c750060240570000400c0c01958120df70000400c0c038020180570014200c0c0380a024057
  | 7, 4, 1 => 0x30300e2e4090440570000403809098330b80570000400c0c220090980570001f010035100c038067000032440c0380a0d40570001f010031b80c038067000be07c0400c0e0243370000400c0c0fc06048057000031a46803806024057000040301d018120b8057000045b8030300e0244670000400c0c174090980570001f01003030060d4487000030300e0185b75c0570000400c0e018510cc0570000403813018090cc057
  | 7, 4, 2 => 0x400ddd038060240570000400c0e018090cc057000030300e2e40a0240570000400c5d018090cc0570000400cb1074060240570000400c0c039dc0240570000400ca406806048057000040300e019db7680570000400c0e0d4330140070000400dd903806024057000040880c03806158057000040300e019580b8df70000400c0c0380a20c0570000400c0e018093f1d87000040300e024b40b8057000040300e0187b0b8057
  | 7, 4, 3 => 0x400c0c06c12014007001e1010033c40e018097000030300e780090440570000403006024480b80570000400c0c038d50d4057000030300e084300240570000400ddf038060240570000400c88018090cc0570004300c0c03806024057000040300e0242e778057000b500c0c0d0061d40570001f0100c038060d42e70001f010280300e018097000fe00c0c0380a0d40570000400c0c018c21200570000400cd00ac090cc057
  | 7, 4, 4 => 0x400c0c064060600570000400c0c69406024057000030300e1c0090140070000400c0c020020180570000400c0c40c060480570000400c0e024337940570000400c1703809014007000030300e0d426044057000b500c0c0d009098057000040300e018c20b80570000400c0c790060240570000400c0c038065bc057001e300c0c038060240570000400c0c090067880570000400c6003009120057000a800c6703806024657
  | 7, 4, 5 => 0x3038060d433044057000b500c34018090cc05700003030ec0d0060240570000400c0c198090140070000400de703806024057000041800c038090b8057000042dc0c038150980570000400c0c2ac480140070001f010030300e028127000040b408038090980570000400c0c038300d4057000030307203806024057000037980c038060240570001f010030300e018ab7000030300e3a809044057000d9010030300e048057
  | 7, 4, 6 => 0x3031eb038060240570000400cb107406158057000040300806c060480570000400dea0300e024057000be00c0c038090440570001f010030300e0244d7000042dc0e018150cc05700004030130180901420700000010080380606005600000010280380609c0560000400c0c1740616c0570000400c1a01809048057000fd00c67038060240570000400c1d018097a40570000400c0c03856098057001e800c0c03806024057
  | 7, 4, 7 => 0x400c0c058060240570000400c0c7b8060480570000400c0c008060240570000400c0c0741201400700003030d00b02b024057000030302c03806024057000042b80c06c060d4057000030300e2e4097b4057000030301b01812044057000040a00c038060480570000400c0e018560cc0570001f010960300e0180970000400c0c028351200570001f0100303009098487000037b00c038060240570001f010030300e024aa7
  | 7, 4, 8 => 0x30300e2300904405700004384280380609c0570000400c0c039f00240570000400c0c038060484670000400c0c03958000df70010d00c0c018097bc0570001f01003018091203370000400c0c0387b014007000040400c090060240570000305c0e018090440570000400c0c038ea20c0570001f010030300e018517000a800c67038060d40570001f0100c0381301809700004474030300e0240570000400c6e0300e028057
  | 7, 4, 9 => 0x400c0c1745c0240570000400df2038060240570000400c0c038067c40570000400c0c284091200570001f010030300e0d40070000403034018120b8057000030306601809044057000032440e028090cc0570000400cc003809004007000040400c038060d405700003030062ac48044057000040300e028350b8057000030300e1cc0a0240570000400c1c03806024057000040a00c0380a0240570001f0100c038090982e7
  | 7, 4, 10 => 0xfe00c0e028090cc0570000400c08064060240570000400df8038060240570000400c0c038180980570000400c0c7dc060240570000400c0c038840980570000400df6018093480570000400c0c03806025f570001f01003030d00ac0970001f010030300e0180970000400c0c7d006024057000040305a018090b80570001f010030305d0180970000400c0c6b0060d4057000030314c0d00a024057000910300e01809015f37
  | 7, 4, 11 => 0x400c0c038c20140070000400c0c038060d46570000400c0c4ac0e024057000030300e1d00a024057000045b80c518091200570000400c0c290300242070000400c0e354090cc057000042dc030305a018057001fb00c0c038060240570000400c0c7e8060240570001f0100e018090cc2e70001f01003030880180970000400c0c0380a0244670000400c0c038090047c70000400c0c03809015f970000400c0c02448014007
  | 7, 4, 12 => 0x400e000300e0180570000400c0c03812014aa70000400c0e018097fc0570000400c0c0380a2ac0570000400c0c039fe024057000030301d01812044057000040880c074060240570000400c0c03812134057000040300e284090b80570000400c0c03806025497000047f40c038060240570000400c0c7f0060240570000400c0e018180cc0570000400c0e018840cc0570000400ca9038060480170000400c0c03806708057
  | 7, 4, 13 => 0x400c0c018128100570000400c0c038060260370000400c0c1980620c0570000400c2303806024057000030300e01958044df7000042dc0c05806054057000030300e024b40440570000400c0c03806026027000030300e0187b044057000030380909833044057000040300e0242e01400700201010b80300e018097000042580c038060480570000000c0c0d00a0480560010d00c0c028091200570000400c0c04826120057
  | 7, 4, 14 => 0x1f00c0c038060d41170000482008038060240570001f2d403030340180970000400c0c0380981c057010030200e028090140180000400c06048480cc0570000400e06038060240170010900c0c1740616c0570000400ca90380a0240170000400c0e0c0090cc057000a300c0c038060240d70000400c0c5d409120007002052440c038060240570000400c6801809120057000040400f03806024057000040300e04c06048057
  | 7, 4, 15 => 0x1f010b70300e0181570001f0102d0200e0180970000400c0c01809334207000030300e1e0060240570011c2440c018091200570000303006024480440570000400c0c024480040070000400e0a03806024057000042b80c06c09098057000040400c038a7024057000040300e048260b8057000042580c0380a024057000be07c0400c0c0381270000400c0c82406048057000030300e084060d40570000400ca9038f3024017
  | 7, 5, 0 => 0x400c0c038068380570000400c0a024480cc0570000400c0c03809834057000030300e018c2044057000040300e5d4090b8007000041a00e018090b80570001f010030300e0185670000400c0c090060d40570000400e0c038060240570000400c0c0380a144057000040300e04c0a0240570016b00c0c0d0060480570000400c0c3402b048057000a800c67038090980570000400e0b038060240170000400c0c17406048057
  | 7, 5, 1 => 0xb500c0c018091100570021400c0c0380a024057000040300e0242e0040070000400c0c84c060480570000400c0c848060240570000400c0c03806844057000040400c038090980570001f010033c00e2fc0970000400c0c038068400570000400c1a018091200570000400c0c83c060240570000400c0c0389b098057000042b81b018090cc057001662440c0380a0240570000403806048330b80570000400c0c22006048057
  | 7, 5, 2 => 0x403198018120b80570000400c0e0189b0cc0570000400c0c1680901400700004030a404c060480570000400c0e06806308057000030302c03806210057000030300e0d0090147c7000030300e0280985c057000be010030300e8580970000400c0c0d01201400700003031910180967c0570000400c0c1740a024057000042e00c03806024377000031800c03809044057002152440c038060240570000c038060242e044057
  | 7, 5, 3 => 0x45780c06c060240570000400c6e05c0e0180570000400c0c03809098657000040381a018090b80570000400c0c018098680570000400c0c864060240570001f01003038090cc0070000400c0c038064780570000400c0c064060d40570000400c0c01883120057000040400e018090cc057000040380a024330b80570000400c0c2200a0240570021800c0c038060240570001f00c910300e028097000042e00c22006024377
  | 7, 5, 4 => 0x400c0f090060240570004300c0c03946024057000040300e018098783770000400c0c038068740570001f010030300e354097000040300e018091a80570000400c0c290060480570000400c8103806024057000040880c038060d40570000400c0c2ecba120057000b500c0c0d0060480570000319c0e018098700570000400c0c018ab0480570000400c0c038090bc0070000400c0c0380686c0570001f3f8030300e028097
  | 7, 5, 5 => 0x30300e02835044057000b500c0c0d00a0240570001f00c0c038090981170000400c0f038060d40570000400c0c090a70240570000400c0c038b90240570000400c0c738060480570000400c0c0180987c057000040300e018830b805700003030a408406024207000040b408038060480570001f010030300e0181870000400c0e018090cc6570001f010030300e0188470011c0300e01809454057000040300e01809208057
  | 7, 5, 6 => 0x400c0c038f3024017000040308a03806024057000030305a018090440570000400c0c038a70d405700223010030300e018097000040300e018098880570000400cf0038bf048057000042580c038ea0240570000001008064060240560000400d95074060240570000303034018120440570000400c0e01809884057000040300e2ecba0b80570000400c0e880090cc057000031a40c03806024057000030300e08409098057
  | 7, 5, 7 => 0x22500c0e01809890057000030300e024f90440570000400c0c090090980570000303821018090cc0570000400c0c039e00240570001f00c0e018090cc1170000400c68038a10240570000400c0c1cc06048057000042dc0c0380a054057000040301301809048057000040b4080380a024057000040880e074060240570001f010030300604848700003030340180a048057000031a40c220060240570001f010030300e0c0097
  | 7, 5, 8 => 0x30300e284090440570000400c0e018278a40570000400c0e018091c40570000403101018120b80570000400c0e048330140070000400c0c360060480570000400c0c038b00d40570000400c68038090140070000400c0c03809016287000041bc0c038060240570000400c0c89c06024057000032440c0380a0480570000400e2603806024057000040780c038060240570000400c0c0380a1580570000400c0c290060d4207
  | 7, 5, 9 => 0x32440c038091340570000400c0c038d50480570011c2440c03809014007000030300e2e435044057000030300e024110140070000400c0c0f8060240570001f010ae0301b0180970000400c0c0d0061d40570000400c0c8a8060240570001f0100c038060482e70000400c24018090cc0570001f010030300a0244870000400c0c1d006048057000fe00c0c0380a048057000d901003030091200570000400c0c03835098057
  | 7, 5, 10 => 0x400c0f038a70240570000400c0c018127bc0570000400c0e01a308bc057000030300e238060240d70000400c0c064090980570000400c0c660120140070000400c0e018350cc0570016e0300e518090440570001f2a00319c0e0180970000400c0c024488b80570000400c6e030061200570000400cb1074060d40570000400c0c03a2d0140070000400c0c8b0060480570000400c2306c060240570000400c0c018098ac057
  | 7, 5, 11 => 0x400c0c038098cc0570000400c19018090cc057000038c80e018098c4057000be010030300e02405700004030060d4480b80570001f010100300e018097000042580c198060240570001f0100c0380a0242e7000040a00c01809120057000040400c038060c4057000030300e04826044057000040880c038090980570000400c0e068090140070001f010030300e0189b7000d90100c038090b80570004300c0c038060d4057
  | 7, 5, 12 => 0x30300e5d409044007000042c42207406024057000031a00e018090440570000400c601b80c0380570000400c0c0380a0600570000400c0c0380a210057000042b82306c06024057000040300b018090b80570000400c0c8e006024057000041b80c038060b80570000400c0c038300480570000400c0c038068dc0570000400c0c8d806048057000048d408038060240570000400c0c06c060480570000400c0c01809812347
  | 7, 5, 13 => 0x30300e1c006024057002408fc030300e018097000030300e0d00a024057000030300e46009044057000910300e018098f80570000400c17038060240570000400c0c8f4060240570000400c0c038068f00570000400c0c038830140070000400c0c8ec060240570000400c0c8e8060240570000400c0f03809098057000030380604833044057000040880e018090cc0570000400c0c018091204670000400c0c038068e4057
  | 7, 5, 14 => 0x42b80c06c06048057000030302101809014207000030319801812044057000042dc280300e0180570000400c0c028121200570000400c0c198060240570000400c0e018099100570000400c0c038750980570000400c0c018ab1200570000400c0c03806026437000040308801809014377000040300e0180990a417000030300e02411004007
  | 8, 0, 0 => 0x400c0c0385d018090160002a0030300e018090440580000400c0c0380602405916000010031b80c038060240580000400c0c03806025450160003f80400c0c038060d40580000400c0c3400e02809016000010030300e2e406024058000040300e019db0242e0160000100303209038060240580000400c0c03806025d101600000c0c038062fc090440580000400c0c018090d4480160000113b00c0c038060240580000400c910300e018350160000100303806024480cc058
  | 8, 0, 1 => 0x400c0c03a4702405002000010030300e84c0602405800000010030300e0195837dc00010030300e9180602405800000010030300e024b4015c000000400c0c038061ec05700000010030380909833015c0007c0400c0c03806048058000040300e018090d42e0160000100303806024ba0cc0580000400c0c03888018090160000000400c0c074060480570000400c0c19c0e01809016000010033c00c038090140080000400c0c660060244801600001003030d00382b024058
  | 8, 0, 2 => 0x400c0c03806934090160000100c6600e018090b8058000042e0030300e018090160000001f010030300e0183570000400c0c038060d426016000010030300e93006024058000030300e018090cc11016000010030324b038060240580000400c0c03a4a018090160000100c2900e04c060240580000400c0c03a4901809016000010030300e018098900580000400c0c038340240500200001003031ab03806024058000042dc030300e018350160000124800c0c03809014008
  | 8, 0, 3 => 0x400c0c0380a024120160002d4030300e0d0060240580000400c0c038bb02426016000010030300e01a500240580000400c0c038062ac09016000010030300e93c06024058000a8010030300e0188301600007c0400c0c0380a0240580001f010030300e01809056000010039380c0380602405800000010030300602448015c00010b800c0c22006024058000030300e01809044050020000100c038060242e5040580010900c0c03806024110160000116e00c0c03946024058
  | 8, 0, 4 => 0x100c038060242e015c0001003030060244801420800004948030300e01809016000010032c40c038060240580000400c0e2ec060243301600001003031ce03806024058000be010030300e018090160002a00303067038060240580000400c0c038060261e01600000cf00300e0180904405800251010030300e01809016000010030300e019580d4058000042b8030300e024050020000000400c0c03806308057000040300e018090b9da01600001003030a403806024058
  | 8, 0, 5 => 0x30300e0d00602809016000010030300e01809014468000fe010030300e02426016000010030300e018096b8058000030300e0d0060241101600007ca3010030300e0180980011c00c910300e01809016000010030300e018094fc058000a3010030300e018310160000100303253038060240580001f010030300e01946026000010033840c018091200580000400c910300e024260160000000400c600300e0240570000400c0c0200e01809016000010032a40c038060d4058
  | 8, 0, 6 => 0x400e540300e01809016000010030300e01809014e78000ae00c0c0380602411016000010030300e024350140080000400c0c03806024050360000100c4040e018090b80580000400c0c03806025d701600001003030d8038060240580000400c0c03806026420160003f80400c0e018090cc058000043840c038060242e0160000100c038060242e0142080000400c0c03806024057ce000010032440e018090cc0580000400c0c038730180901600007c0400c0c03806024488
  | 8, 0, 7 => 0x10030303401812015c004340400c0c018091200580000400ca903806024050060000000400c0c0380a0d40570000400c0c03806025e90160000001f010030300e0242670000400c0c038060d40595a000010030322c038060240580001f010030300e018092ea0000100303255038060240580000400c0c038060d4050de000010b700c0c038090980580000400df60300e01809016000010b700ce10300e0180580000400c0c03874018090160000116e00c0c038060d4058
  | 8, 0, 8 => 0x205010030300e01809016000010030300e019460480580000400c0c03806024b40160004200400c0c038060240580000007c0400c0e018090cdc000100303806024260cc0580000400c0c03a5701809016000010032c40c038061580580000400c0c038066ec09016000010b700c0e018090cc0580000400c0c0380a024150160000115e00c0c038060480580000400c0c3c40e01809016000010030300e018097bc05800000010030305a01809015c00010030319803809014008
  | 8, 0, 9 => 0x10030300e02405001c00010033840c16806024058000030300e018090d411016000010032a40c038090980580000400c0c038060240d0060004700400c0c01809120058000be07c0400c0c0380901600001003030060245b12005800000010030300e28409015c00010030300e018093f00580000400c0c0380604848016000010030300e8d8060240580000400c0c0381b01809016000010030300e56009098058000a3010030300e01812016000010030300e560092c0058
  | 8, 0, 10 => 0x400c0c03a5b01809016000011740300e018090b8058000042b80c0381b0180901600000c0c6600e018090440580000400ca90380602433016000010030300e968060240580000400c0c9640e01809016000010030300e02809120058000000116e0300e51809015c000116600c0c0380a0240580001f010030300e2ec0602600028c0400c0c0380a0240580000459c030300e018090160000100303806560090cc0580000400c0c038069600901600007c048fc030300e018098
  | 8, 0, 11 => 0x42dc030300e0185b016000010031800c038060240580000497c030300e01809016000010030300e018090165e80000400c0c038090142000200065c1f010030300e0180980000400c0c03806026170160000125d00c0c03806024058000040b4030300e018090160000000400c0c03812098057000030300e01809045ba016000010030300e9700602405800215010030300e01809016000470040300e018090b805800004850030300e018090160000100c038060245b0b8058
  | 8, 0, 12 => 0xa8010960300e01809016000010030300e5d406024058000b5010030300e0183501600007cfe010030300e0180980000400c0c0381d01809016000010030300e0242601437800000010030380604833015c0001003030d0018091200580000400c0c038060d6600160009000400c0c0380602405800000010030300e5d409001c0001003030a40383002405800000010031a00e01809015c000116e00c0c038090980580000400ce10300e0240500200007c0400c910300e018098
  | 8, 0, 13 => 0x1f010036580c038060260005b84300c0c0380602405800000010030319801812015c000100303806024330143780000400c0c038060d42e016000010033c00c038060244680000400c280300e01809016000010030300e018090140180000400c0c03a62018090160000116e00c0e018090cc0580000400c0c03c0e018090160000011c2440c0380602405700261010030300e01809016000000030300e0180904405700000010030300e02401001c00010b700c0c05806024058
  | 8, 0, 14 => 0x400c0c038060283501600000c0c03806024110142080001f010030300e0180909a00000c0c03834018090140d80001f010030300e320060260000100303264038060240580001f010b700c0c03806026000010030300e98c060480580000400c0c038060d4110160000000400c0e068060240570000400c0c038bb018120160002d40400c0c0d00602405800004030d0038060242e0160004441f010030300e018098000042e0030300e0189b0160000000400c0e028090cc057
  | 8, 0, 15 => 0x400e690300e01809016000010030300e018090166880000400c0c0180904848016000010030300e01a670240580000400c0c038bb02809016000010032440c0380604805800000010030300e01883015c00010030300e01809998058000030300e01809044fa016000010039940c038060240580000400c0c038060ac3501600007c0400c0c018091200580000400c0c038060258301600000ce10300e018090440580000400c0c03806024cd0160002a00400c0c03806024058
  | 8, 1, 0 => 0x400c0c038060240576200007c040300e018090b805800109010030300e018090160004700400c0c0380901400800109010030305d01809016000010030300e0245b0140080000400c0c038d401809016000010030300e018090cc058000b5010030300e01875016000010032c40c0740602405800000010030300e2ecba015c003f80400c0c038060480580000400c0c03806024d201600007c0400c0c038065600980000400c0c03806024360160000126a00c0c03806024058
  | 8, 1, 1 => 0x400c0c03813018090160003f80400c0c0380a024058000b5010030300e02426016000010030326e038060240580000400c0c038060257c01600001003030e9018091200580026d010030300e018090160000100c03806024120b80580000400c0c0380909a6c016000010030300e378060240580000400e6b0300e01809016000010032580c038060240580000400c910300e02809016000010030200e0180909c0580001f010032a40c03806026000010030300e09006024058
  | 8, 1, 2 => 0x400c0c03819018090160002d40400c0e018090cc0580000400c0c3b00e01809016000010030300e018099c8058000040b4030300e01818016000010030300e024260b80580000400c0c03806024054d60000001f010030300e0181270000400c0c0380604826016000010033c00c038060240580000400ce40300e01809016000010030300e01809016718000042dc030300e018120160000100303067038060d40580000400c0c03a70018090160009bc0400c0c03806024058
  | 8, 1, 3 => 0x1f010030300e018090de000010b700c0c0380a0240580000400c0c3400e02405002000010b800c0c038060d40580000400c0c0380909811016000010030300e0d0060240580000400c0c038060263e01600007c045b8030300e0180980000400c0c01809120e80160000124800c0c038060240580000400cc00300e024050020009cc0400c0c038060240580000400c0c0380691c09016000010036540c038060240580000400c0c3bc0e0180901600000c0c2900e08406024058
  | 8, 1, 4 => 0x400ca90300e018120160000100303275038060240580000400c0c2900e018350160000000400c6e0300e0180570000400c0c01809054480160000100303806024330440580000400e740300e01809016000010030300e018090040080000001003030060d448015c00010030300e019580480580000007c0400c0c0380a025c00470030300e018090440580000400c0e018090cc2e016000000d9010030300e024057000030300e0180916c110160007840400c0c03806024058
  | 8, 1, 5 => 0x400c0c5300e028090160009e00400c0c038060240580000400c0c0200e0183501600001003038060ac090cc058000000100c038060d42e015c00010032c40c038060d405800000010280300e01809015c009dc0400c0c038060240580000400c0c0380a56009016000010030300e01809418058000042b8030300e018090160000100303276038060240580000400c6703806024050060000100303806028090cc0580000400c0c06c1d018090160000100c038060242e400058
  | 8, 1, 6 => 0x400c0c0380676c09016000010b700c0c03806054058000040b4030200e0180901600028c0400c0c018091200580000400c0e668060243301600000c0c3400e0180904405800000010030300e01809119c000100303006518091200580000400ca90300e3cc090160002a00400c67038060240580001f010030300e024050020000100c038dd018090b80580000400c0c8180e01809016000010032a40c0380a0240580000400c0c2900e018090820000100c03806024150b8058
  | 8, 1, 7 => 0x400c0c038069e412016000010030200e074060240580000400c0c038060d4050360000000400c0c0380a0480570000400cb10381d01809016000010033140c038060240580000400c0c03806024051960000000400c0c038062ac05700004384280300e01809016000010b10880c038060240580000400c0c03806048050de000010030320b038060240580000400c0c19c0e024260160000116e00c0c038060480580000400c0e018090ce2f016000010030300e02412014008
  | 8, 1, 8 => 0x10030300909848015c000000400c0c03809014aa70000400c0c018092e8480160000000400c0c038091340570001f2d40400c0c03806026000010910300e018090143780000400c0c0380a024050de0000100c03806024480b80580000400c0c08c0e01809016000010030200e0180901401800000010032a40e01809005c00010b800c0c03809098058000045b8030300e028090160000100319c0e018090cc058000a30100c038060242e0160000100c03806518090b8058
  | 8, 1, 9 => 0x16b010030300e01812016000000040300e04c060240570000400e7c0300e018090160009ec0400c0c038060240580000400c0c2900e0242601600007c0400c0c038060242e8000042e00303806024330160005900400c0c038060240580000400c0c038060252e01600007c030300e018090440580000400c0c0380602562016000010030300e018095040580000400c0e018090ce240160000127a00c0c0380602405800000010960300e01809015c00010030319803806024058
  | 8, 1, 10 => 0x400c0c0200e02426016000000040300e024260b80570000400cb10300e02426016000010030300e084060240580000400c0c03a7e0180901600007c0400c0c03806024118000002f81f010030300e025c000100c03806024ba0b80580027d010030300e01809016000010032b40c03806048058000ed010030300e018090160000000400c06024480cc0570000400c0c0381b0183501600001003030d60380602405800000010030300e01851015c0000c0c0380602412044058
  | 8, 1, 11 => 0x400cb10380602433016000010a600c0c038060240580000400ce10300e0182701600007c0400c0c038060ac0980000400c0c03809054050020000128000c0c038060240580000001003030d00ac09015c00010039fc0c0380602405800000010030300e01809015c00010b700c170380602405800000010030305d01809015c00010030300e02426014df80001f010030300e0180a0260000000400c0c038350140070000400ce10300e0180537e000010032900e018090cc058
  | 8, 1, 12 => 0x43c8030300e01809016000010030300e01809294058000b5010030300e01812016000011c800c0c018091200580000400c0c03816018090160000102d00c0c038060d40580000400c0e018090cc0537e000010030300e01809748058000a8010030300e0180919600001003030bb01809120058000030300e0180904405742000010030200e018090cc0580000400c0c038065b0090160000000403806024330b805700000010030308801809015c00010030300e02427098058
  | 8, 1, 13 => 0x40300e2ec060242e016000010030300e5d4060d40580000400e820300e01809016000010ae00c0c06c060240580000400c0c0381d01835016000010030300e018120b8058000040b40303019018090160000100303101038060240580000400c9103006024480160000128100c0c038060240580000400ce10300e018090160000100c038060242e5cc0580000400c0c0380602405082000010030300e024260140d80000400c0c01809120058d20000100303806024270cc058
  | 8, 1, 14 => 0x400c0c038060481101600001003030a0038060240580001f010030306703806026000010030300e024480140080000000c0c038060d411015c002d40400c0c0380a024058000fe0100303006024480160003f40400c0c03806024058000002d4030303401809015c00010030300e018090168480000400c0e018090cc05036000010033600e018090cc0580000400c0c03806025c1016000010030300e018093e80580000400c0ca0c0e0180901600028c0400c0c03809014008
  | 8, 1, 15 => 0x10030300e01856015c000100303034074060240580000400c0c038062fc35016000010030400c03806024058000042440c038060242e016000010030300e028090b805800000010b70300e01815015c00010030300e024262d0058000000102d0200e01809015c00010030300e0180a0480580000400d050300e0180901600000c0c038060241504405800285010030300e01809016000010030300e4e8060240580000400c0c038060d4050060000100c0200e01809054058
  | 8, 2, 0 => 0x400e880300e018090160004340400c0c038060240580000400c0c0180909848016000010030300e01809014aa80000400c0ca1c0e018090160000000400cf0038bf024057000042dc03030060244801600001003030a4018090142080000400c0c0380a024110160002a00400c0c038060d40580001f010b800c0c03806026000010030300602448718058000fe0100c038060242e016000010030300e01a860240580000400c0c038060ac12016000010030300e06c09098058
  | 8, 2, 1 => 0x400c0c038090140d1f200000c0c03806024480440580000001003038090cc05001c00010030300e01a8a0240580001f010030300e01a16026000010030300e018094540580001f01003030a403806026000000032440c0380a024057000a300c0c03806024110160000100303806024fc0cc05800289010030300e0180901600000c0c03806518090440580000400c0e0740602405006000010030300e018090158580000400c0e06c06024330160000001f0100303006024487
  | 8, 2, 2 => 0x400c0c03806026290160000100303150038060240580000400d740300e018090160000001f0100c038060242e70000400c0ca300e0180901600007c0400cb10300e018098000040300e018090982e0160004240400c0c038060d40580000400c0c01958024480160002f81f010030300e018098000003f8030300e02809015c00010030300e538060240580000400c0c038060d4330160000102d00c0c03809098058000042dc0c038060242e016000a2c0400c0c03806024058
  | 8, 2, 3 => 0x400c0c0397502426016000010030300e074090980580000400c0ca380e018090160000102d00c0e018090cc0580000400c0c03838018090160000000400c0c0380606005700000010030300e01884015c00010032a40c018091200580001f010030300e0180937e000010030300e2e4090440580000400c0c038060d4050020000000400c0c038d50240570000400c0c19c0e0181201600001003a340c038060240580011c010030300e0180901600007c0400c0c0200e018098
  | 8, 2, 4 => 0x400c0e5d40602433016000010030381d018090cc0580000400c0c05c0e01809016000010030300e024260140180000400c0c19c0e02809016000010b800c0c03806048058000040300e018090b8dc0160000100c03806560090b80580000000c0c0380909811015c000104300c0c038060240580000400cf00300e01835016000010030300e2ec09014008000030300e018092e81101600000e320300e018090440580001f010030300e0180909e000a3c0400c0c03806024058
  | 8, 2, 5 => 0xa8010030300e02426016000010030300e9300a024058000045b803030060244801600001003030d0038060240580000400c0c2900e018120160000100303806024330140180000400c0c03806024d7016000010032440c038090140080000400cc00300e01809016000010030300e0d0060d40580000400c0ca400e01809016000000030380602433044057000042a40c038060242e0160000000400c0c018121200570001f010030300e018090360000000400c0c03830024057
  | 8, 2, 6 => 0x400c0c0200e018120160000129400c0c0380602405800000010ae0301b01809015c00000040300e018120b80570000400cb10300e018120160000000400c0c028091200570001f01003030f103806026000a4c0400c0c038060240580000400c0c06c060240508200001003038062fc090cc05800292010030300e018090160003f80400c0c038090140080000400c0c01809120050de0000100331c0c03806024058000042e0030300e028090160000129100c0c03806024058
  | 8, 2, 7 => 0x400c0c03809098330160000100c038060242e014378000044d0030300e0180901600001003a580c03806024058000045b80c038060242e0160002d40400c0c0388c0240580001f010030300e06c06026000010030300ea5406024058000002a00319c0e01809015c0001003030a40380a024058000030300e2ec0602411016000010ae00c0c038060d40580000400c220300e018090160002a00400c0e018090cc0580010807c0400c0c03806026000010030300e9400a024058
  | 8, 2, 8 => 0x1f010030300e01809016000010030300e01809870058000032440c0380602411016000010030300e02809014df80000400c0c03806025210160000001f010030300e024007000042440c0200e0180901600001003030080380a02405800000010100300e01809015c00000040300e028090b80570000400cb10300e02809016000010b700c0c0380901400800109010030300e024260160000129700c0c038060240580000400c0c0b00e018090160000000400c0c0380626c057
  | 8, 2, 9 => 0x400cf00300e0242601600001003038060243301400800004a68030300e018090160003f8030300e018090440580000400c0c0380602405a66000010030380602433015d880000400c0c0380a0242701600000c910300e0180a024058001090100303806024330160000120800c0c03806024058000b800c690300e0180901600400c910300e01809014019000042b8030303401809016000010030300e018120140d80000400c0c0380909a980160003240400c0c03806024058
  | 8, 2, 10 => 0x1f010030300e074060260009001f010030300e0180980000400ca90300e02405002000a700400c0c038060240580000400c0c0383402426016000010039500c0380a0240580000400cf00380602433016000010030300e028090140d800225010030300e01809016000010030300e01809a6c0580000400c0c038068c009016000010030300e560090140080011c010030300e3540901600007c040b4030300e01809800000010030300e01809195c00010030300e6c006024058
  | 8, 2, 11 => 0x400c0e0d00602433016000a7c0400c0c038060240580000000c0c0382101809015c00010030329e03806024058000b50100303006024480160000001f00c0c038060241170000400e9d0300e0180901600000c0c03806024260440580000400c0c038060251e0160000100303198038060d40580000400c0c0381b01812016000010030300e01809015d08000a300c0c03806024050360002dc030300e018090440580000400c0c038e90180901600007c0400c0c03975018098
  | 8, 2, 12 => 0x400c0c03806024056f6000010030300e0180940005800000010030302401809015c0001003a880c0380602405800109010030300e0185b016000010030300ea84060240580001f010030300e018bf02600000c0c038060241167c058000a3010030300e018090360000100303006024480b8058000042b8030300e02426016000012a000c0c038060240580000400c0c29006024120160000000400c0c03812014007000040300e018090b80590600007c0400c0c03806024018
  | 8, 2, 13 => 0x400c0c0180a024480160000102d00c0c03806048058000042b80303806024330160000000400c0c038060d40570000400ea30300e01809016000010030300e024050dc0080000400c0c01809120110160000100303187038060240580001f2a00400c0c0380602600001003030d003806210058000b50100c038060242e0160000116e00c0c03809014008000030300e0195802411016000010030300e198060240580000400c0c038062ac48016000010030300e06c0a024058
  | 8, 2, 14 => 0x400c0c038060d40508200007c0400c0c038060243380000400c0c03806aa0090160000100c038060242e0440580000400c0c0397501812016000010030300e01809a9c0580000400c0c03806a9809016000010030300e074060480580000400c0c03806026a50160000000400c0c064060240570000400c0c0182b02448016000010030300e37406024058000045b8033c00c03809016000012a400c0c03806024058000042e00c03806024050de00000ca90300e01809044058
  | 8, 2, 15 => 0x40300e0182b0242e016000508040300e018090b80580000400c0c038060480500600007c0400c0c038060240080001f010030300e018094420000115e00c0c038060240580000400c0c038090d426016000010033840c038060d4058000040300e0180a0242e016000000030300e0181204405700000010220300e01809015c000100303006026041200580000303191038060241101600007d09010030300e01809800109010030300e170090160000102d00c0c0380a024058
  | 8, 3, 0 => 0x1f010033c00c0380602600001003031980380909805800004ab0030300e018090160000100303806024350cc0580000400c0c038060251b01600000c0c0380602411014378000000100303c0e01809015c0001003032ab038060240580000400c0c03806026aa0160000116600c0c038060240580000400c0c0397502809016000010030300e018bf0480580000400c0c0381d028090160005b8030300e018090440580000400c0c0380602405aa600028c0400c0c03806024058
  | 8, 3, 1 => 0x1f010030300e0d006026000010030301b018090480580000400d980380602433016000010030300e0180945c05800000010030300e01875015c00010030300eabc0602405800000010030300e29c09015c00010030300e01809ab80580000400c0c0380a024050060000100303151038060240580000400c0c19c06024480160002a00400c0c038060480580000400c0c03806026ad016000000030300e028090440570000400c0c0d00602405082000010030300e01809120058
  | 8, 3, 2 => 0x13900c0c03806024110160000000400c0c03809098057000b5010030300e024050020000100c19c0e018090b80580000400c0c1a00e018090160000123500c0c03806024058000a8010030300e02809016000010b800c0c018091200580000400ce103806024050060000000400c0c038092c00570000400eb00300e01809016000010038c80c03806024058000032440c03806024050360007841f010030300e0180980000400c690300e018090160000000400c0c29006024207
  | 8, 3, 3 => 0x400c0c0380602444016000012b400c0c0380602405800000010030380602433015c0001003030a4018091200580001f010ae00c0c03806026000010030300e01809acc0580000400c0c038090b8050020000000400cb1074060240570000400d610300e01809016000010030300e018120140080000400c0c018ab02448016000000030300e2e4090440570000400c0c03806026b2016000010030300e01809ac405800109010030300e01812016000010030300e018120cc058
  | 8, 3, 4 => 0x400c0c0200602448016000010030300e06806024058000040300e06c06024050de0000000403006024480b80570000400cb10300602448016000010033840c038090980580000400c0c2900e018c2016000010033c00c0380604805800109010030300e02809016000010030300e024110140080000400c0c0380a02433016000010030300e024260142080000010c030300e01809015c004700400c0c038060d405800004298030380602433016000010b80300e018090b8058
  | 8, 3, 5 => 0xb500c0c03806024110160000100303006024271200580000400c0c0383401812016000010033840e018090cc0580000400c0c03a6301809016000010030300e2ec0602405800004ad8030300e0180901600001003038060243301420800004030a4038060242e016000010030301d01809048058000048fc030300e018090160000100303806024332940580000400c0c0380602405ad6000010030300e018091780580000400c0c018091200537e000010030300e018095cc058
  | 8, 3, 6 => 0x400c910300e01809016000010b800c0c038060243780000400c0c018091200503600065c0400c0c038060240580001f010030300e018090d600000c0c038060242e044058000040300e018090b80537e000010031800c0200e0240580000400c0c03806024058d20000100c0200e018090b80580000400c0cadc0e01809016000010b10300e018090b805800004720030300e01809016000010033c00c0380a0240580000400c0c0385a01809016000010ae00c2303806024058
  | 8, 3, 7 => 0x30300e0180a02411016000000030302c03806024057000cb010030300e0180901600007c0400c0c6600e018098000a8010030300e3a8090160003f80400c0c038060240580000400c0c03809098052aa000ae40400c0c03806024058000042b8030300e018120160000100c03806024270b805800000010030300e024051f1c00010037d80c01809120058000030300e0180904631016000010030300e0d00a02405800004ae0030300e0180901600001003030d0038060d4058
  | 8, 3, 8 => 0x400c0c06c0602448016000010030300e01958014df800111010030300e0180901600001003ae80c03806024058000042e0030300e28409016000010036580c03806024058000042b8030300e02809016000010030300e238060240580000400c0c03806024054e200000c0c038060ac09044058000040300e018090b8050360000000400c0c058060240570000400c0c01809121ef0160000119000c0c03806024058000040300e018099082e016000010030306703809014008
  | 8, 3, 9 => 0x400c0e0180916c3301600000c0c038b9018090440580000400c0c03806025530160000000400c0c02448014007000030300e018097441101600007c0400c0c038060d40580000007c0400c0c03806025c000000400c0c0385c02405700000010030300e01831015c00010030300e32006024058000042e0030300e02405002000010b700c0c038060240580011c010030300e02426016000010030300e018097180580000400c0c0380916c26016000010030300e01abb024058
  | 8, 3, 10 => 0x400c0c6600e01812016000010030300e01abe024058000040b4030300602448016000010030300e01835a6c0580001f010030300e018090820008040400c0c038060240580000400c0c038065600901600000c0c19c0e01809044058000a801003030660180901600001003af40c0380602405800004680030300e0180901600001003032bc03806024058000040300e06c060242e016000010030300e0180967c0580000400c0c2900e024050020004700400c0e018090cc058
  | 8, 3, 11 => 0x400c0c038060249d01600000c0c03806024117b40580000400c0c0d00602412016000010032a40c038060240580000400c0c038090140037e00028c040400c03806024058000000100308c0e01809015c00010030300e028090d40580000400c0c0380602405afe000010030314c038060240580000400c0c0200e02405002000010b800c68038060240580001f010033840c03806026000000040300e0242e0140070000400cb10300e0240500200001003031ce03809014008
  | 8, 3, 12 => 0x400c0c018091219b0160000100303006024480140180000400cd00380602433016000000030300602448044057000040b40c038060242e01600001003038060243335c0580000400c0c6600e02809016000010030300e024270140080000400c0c5d406024480160002e0030300e01809044058002c0010030300e01809016000010030301d0180912005800000424030300e0185b015c00010030300e018354780580000028c030300e01809035c0001003030d003809098058
  | 8, 3, 13 => 0x300e018090b811015c0000cb10300e018090440580000400c0c03806024050de000010030300e01809b08058000045b8030300e01809016000010030300e0fc06024058000040300e5d4060242e0160000100c0381d018090b80580000400c0c018bf02448016000010030300e0240503400800003030a403806024110160000100303806024336640580000400cf80300e01809016000b040400c0c0380602405800000010030300e01812015c00010030319103806024058
  | 8, 3, 14 => 0x400c0c03806026790160000000400c0c038f30240570000400c0c038060480508200000c0c0380602411014df80000400ca90300e018090060000000400c0c0380a0240570001f010030300e024260160000100c038060242e0140180000400c0c0380602405b12000010032900e068060240580000400c0c038060240595a000000042e00c0380602437700000010033840e01827015c0000c0c0200e01809044058000a801003030060244801600001003b0c0c03806024058
  | 8, 3, 15 => 0x400c0c03806024050be00007d1c010030300e018098000a301003030240180901600007c0400c0c038060245b8000a80100c038060242e0160000100303006024483480580000400c0c0381b02405002000010030300e01809016c780001f01003038060243301600001003032c603806024058000030300e0180909c110160000100c038062fc090b805800000010030300e0191e015c00010030300e024120980580000400c0cb140e01809016000010033840c03806048058
  | 8, 4, 0 => 0x10030300e2e409015c0000c0c3402c038060240580016b010030300e0180901600028c0400c0c038060d40580000400c0c40c0e018090160000100303006024480140080000400c0c0380651835016000010033840c0380a024058000044e4030300e0180901600000c0c03806024110140d800109010030300602448016000012c800c0c038060240580000400c0c0380a024050820000100303806024120cc0580000400c0c01809120330160000000400c0c29006048057
  | 8, 4, 1 => 0x400d220300e01809016000010030300e0180901641800004030080381b018090160000100c038060242e014008000040b4030300e0240500200000c0c038066ec09044058001090100c038060242e016000010033c00c01809120058000040300e018090cc2e016000000031a40c038060240570000400c0c038060d448016000010031080c0380602405800225010030380602433016000010032b40c038060240580000400ec90300e0180901600001003038068c0090cc058
  | 8, 4, 2 => 0xa30100303c0e018090160002d40400c0c038060240580000400dcc0300e01809016000010f00300e018090b80580000400c0c7b80e01809016000010ae00c0c038061ec0580000400c0c0380602405b32000010030300e5d40901400800000010030300e0d426015c00010030300e018099b00580000400c0c0381d02405002000010030303401809120058002cb010030300e01809016000010030300eb2806024058000030300e06c060241101600007c0400c0c3400e018098
  | 8, 4, 3 => 0x4b38030300e018090160000100c03834018090b80580000400c0c0380909aa5016000010030300e018090b8058000a3010030300e29c090160000000400c0e018350cc05700180010030300e01809016000010030300e01835acc0580000400c0c0380901401002000b340400c0c038060240580000400c0c03809054260160004700400c0c0380604805800261010030300e024050020000000400c0c038ea0240570000000c0c0380904405001c00010030300e01835ac4058
  | 8, 4, 4 => 0xa3010030300e02426016000010033c00c038bf0240580000400c0c11c0e018090160000000400c0c06c06048057000a8010030300e02405002000010030300e01809b3c0580011c010910300e018090160004700400c0c0380a0240580000400c0c0380602411016000010030300e0280916c058000002f80400c0c03809015c000b4030300e018090440580000400c0c03806026310160000100303806024150cc058000040b40c0200e01809016000010ae00c0c01809120058
  | 8, 4, 5 => 0x400c0c0380909aae0160000100303806518090cc058002d1010030300e0180901600001003030d003806048058002d0010030300e01809016000000030300e0d00a0240570000400c0c03809098480160000000400c1703806024057000030300e5d40602411016000010ae0300e018090b805800004498030300e0180901600000c0c0381d018090440580001f010030300e0180904a000010030300e2ec060d405800142010030300e01809016000010031b80c0200e018058
  | 8, 4, 6 => 0x109010030300e02405002000010030300e6680602405800000010030306601809015c00010030300e018098100580000400c0c038090cc0500200000c0c03806024110140180000001003030062ac48015c000000400c0c0388c024057000a3010030380602433016000010030300e01ad2024058
  | 9, 0, 0 => 0x30300e01809044057010030300e5d406024058010030300e074060240580102d00c0c038060240580000400c0c03809014007010030300e06c06024058010030300e018090140d8010030300e0180909c058010030300e01809014df8010030300803806024058000040300e018090b8057010032c40c0380602405801003030a4038060240580000400c0c01809120057010b800c0c03806024058010030306703806024058
  | 9, 0, 1 => 0x4700400c0c03806024058010030300e0180916c058010033840c03806024058010030300e018090142080000400c0c03806024057010030319803806024058010030300e018090d4058010ae00c0c03806024058010030300e0d006024058010033c00c03806024058010030300e018090140084240400c0c03806024058010030300e018090cc0582a00400c0c03806024058010030300e018bf024058010030300e01809014018
  | 9, 0, 2 => 0x10030300e01809098058010b700c0c038060240583f80400c0c03806024058010032440c03806024058010030300e2ec060240580000400c0e018090cc0570000400c0c03809098057010030300e018092e8058010030300e0180912005828c0400c0c03806024058010030300e01946024058010030300e018090540580000400c0c038060d4057010030300e0180904805807c0400c0c0380602405801003030d003806024058
  | 9, 0, 3 => 0x10030300e0182b024058010030300e0180a024058010030300e01809044058010030300e018090b80582d40400c0c038060240580000400c0c0380a024057010030300e018090143780116e00c0c038060240580000400c0c03806048057010032a40c03806024058010030300e019580240580001f010030300e018097
  | 10, 0, 0 => 0x400c0c03806024057
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 54
  | 6 => 64
  | 7 => 84
  | 8 => 94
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
  | 0, 0 => 0x33000000000019803fc3c00000f1e73e3bf0e778fbf0cafffffffffffffc000000000003fffff00000000ffffffff0000ff0003ffe00003fffe0003fff000038cc00003400006634ff0f00ff00001fff0000000000000000000f1e73e3b000000000000
  | 0, 1 => 0xff00001fff03fc01ff0000038383cfe07c03c00f87f3cff0ffffffc0000000000000000000003fc00007ffc0ff007fc0fff3e0e0f0001f00f003e1fcf0000c0000000000000f0e778fb00001c1ceb3640e6db301b9adb32bc0000000000000ff000000fff0
  | 0, 2 => 0x1c000000e603fc019a03ffcf80038fe00003400f86634ff0f1c000336400003301a000332b3fc03f0e1f3e04f018f8c4f0c6ff0003ffe0000003e00003fc3000038cc00003400006634cc0f000003fffffffc00000003fffffc000fff80000ffff80000000
  | 0, 3 => 0x3fffffffffffc00000cc000000ff000000fffc00e000001f00000001fc03fc0c0000000000000ff006600fff3e00003f800000003e00003fc3003fc00007ffc000007f00ff03e0e003f81f000003e1fc03fc3c70700cd903980cc06e680ccaf
  | 0, 4 => 0x1c000000e60330019a03328ffffff0e18c1c40f1887040f35e01ff3f800fff3ffe003f003f38383cfe07c03c00f87f3c000000e000001f0003fc01fc03ffcf80000fe000000fff80000fffcfffffc0000000003e1fcf000038383cfe07c03c000000000000
  | 0, 5 => 0xffe0f3ffff00f000000000000003fff0007ffff00007fff0003ffff03ffffff03ffffff03ffff8383c00000000f0ff7fff0000000003c01c00e00381e0e3c02bfc03ffff8003fffff80ff00fc00ff03ffe000fffc01ff00003070000cd900000ff068000fffc
  | 0, 6 => 0xff0003ffe000000000000000007ffff01ffffffff07ffff00f3e3e314c9bf1924cfe46524cd438383c0000000000f87f3c0000ff00ffffe000fc03fe00fc003003fc00007ffc000007f0000001c1ceb3640e6db301b9ad8000000000f1e73e3b00e07838f00a
  | 0, 7 => 0xfffffffffffffc0001fc03fc0c03800cc07c00000007f00ff0f1f1f0ff81f00f3fc1e030ffc3ffc000fff8000000007fff0003ff0003ffe0000003e0000000038c70532683989ccf96689cca30303e731a019d4cc0599d7317ffffffffffffff00f80000ff0c
  | 0, 8 => 0x1cf803fc01e303ffc803fc0f1e7fffb0000000000001c000336400003301b980332bc7c7c3ffffffffff0780c3ffffff000000000003ffffe3ec000000000f1e00000ffe70000fff80000e3300000d3fc0198d3fffffc00000000000ffff80000000
  | 0, 9 => 0xe000001f00000001fc03fc0c03fc00007ffc000000000ff00fffffffffffffc3c621c13fffc00000cc00000000006600cc0f1c1c000000e603301b9a03328ffc03ffff8003fff007fc0fff3e0e0f007e0ff0c03e1fcf003c07c7c301f83fc3ff0780c300f0
  | 0, 10 => 0x3fffffffffc1e030ffffc00738cc0039b4cc0066b4ccaf0000e3300000d00001fcd3fc3f838000007c00000f87f00ff03000003fffffffffffffffc00007f80301ffc0030007ff03ff03ffff1ccfffff2ffffe672ccfc3fc7fffff83fff00ff80ff000c
  | 0, 11 => 0xffffffe000000001fffffff3fffffffffffff00ffffff000fe0e0f3300000d003e1fcf3303c00000c1803832f0e778fbc08a1c1ce800000003301b9ad8000003838cc07c03400007f34ff0f000000000000000381e0e000007073a326fc649cc06e6b63350
  | 0, 12 => 0xff0000000003fc01ff0000038383c0007c00000f87f3cff03fffffc001fff0000000000000000700cc003980cc006680ccaf0000e3300000d0000198d3303c03ffff1e0c1c4f0e70704f0c9ffff1ccfffff2ffffe672c03c000000f1e73e3bffe778fbfffa
  | 0, 13 => 0xe0000000000003ffe00003ffc07073acd9039b6ff06e6b6ffffe01f0ff800ff0c03e0030ffc33fc0000007ffffffff800000031c1ceb3640e6d8cfe46524cd407ffff01ffffff0007ffff0003fffffc00000003fffe0000000003fc00007ffc0ff000000fff0
  | 0, 14 => 0xe00003f800000003e00003fc307c7c3f01f01f80fe0f838f03a1c1ceb300000d3301b9adb303f8383cf007003800f87f3cf00ae000000000000003e000000003fffff00000000ccfeffbe0000ffe3ffffff19fc03fe65fc00338383c0000000000f87f3c0000
  | 0, 15 => 0xff00001fff0003fe00fc003383800fe07c00000f80000ff0c00e000001f0003fc000003ffc000000000000000000000000001c00e3364000d3301b98d332bc7c7c301f83fc300f87f3cff0f000003c79cf8ec3c621c103cd7fffff0000000000f800000000
  | 1, 0 => 0x3c79cf8effc000003ffc38f8c5c388f872c31e61b2c39a0000e3300000d300199adb303c00038cd803836c00666b6cc8f1c1ce80000e603301b9adb328c03fff0007ffffff07ffff00f300ff00001fff033001fe03fe8c7c7ff01f83fffff0780ff00f0
  | 1, 1 => 0x3000000c3c39de3ef002bfffffffffffff00f87f3c0000ffff03ffffff0003ffff00003c00000f0070038f0e778fbf00a00000038630713c39de3ec3cd7fc000fff80000ccfe8000ffac1c1c033640e603301a000332b38383cfe07c03c00f80000ff0c
  | 1, 2 => 0xe3e3fcc9bf19fccfe465fccd43fc00000000000ffff8000fff0e3fffcc9bffffc03e5fffc000ffffff0000000000000000ffff1c1c033640e603fc1b9a03ffff8383cfe07c03cff0780c300f0ff000000000003fffe000000000000000000000ffe778fbfff0
  | 1, 3 => 0xe0e0f0001f000003e1fcf0000003fff0007ffffffff8000fffcff1fffffe0fffffffe03fc03f380000fe00000000f86600ff0f1c1ceb3640e6db301a000332b3fc03f0007ffc000ff803ffff30000fc000000fffc0000ffffc07f83c01ffc03cff07ff3c00f3
  | 1, 4 => 0x3c79cf8efc39de3ec0003fc03ffff8003fffff803ffffcff0003ffe0000003fe00000033fffffffffffff00f87f3cff0ffffffffffffffffffffffc0000738c5cd97c649cc069949ccac000003c79cf8efc39c0003c323f3f3e00000000ccfeffbe0000
  | 1, 5 => 0xfffffc38630710300218103097ff83cffffc03cffffff3cffff00ffe3301fffd3fc01ffd3fffc707facd903ff6ff06e6f6ccff1f1fef37e0ffdffc1f9bdf33fffffff0e18c1c4000000000000fffffffffffffffc01ff03ffcffffff0007ffc0fffffffffff3
  | 1, 6 => 0xff1cebffe0e6dbffff9adbfffc7073acdf83ff7cc06e6b6ccfffffffff81f00f3fffffffffc3ffffff000000000f1887040000001ceb3000e6d800019adb303ffffff00000000ffffffff0003e0fff3f81ffff3ffe1fff3fffc00000f1e73e3bc00660b2c08a
  | 1, 7 => 0x1cf803c001e303c30800000f1e73e3bfffffffffffffffffc386000003c621c103cd38383cfe07c00000f87f3cff0f1c1cebf7dcfefff39ffbfff3bc00000c1803832c00660b2c08a000003ffffffffc39de3effffffffffffffffffffff8000fffc
  | 1, 8 => 0xfffffc001fff03fc01ff03ffcf838c43207c64833f819483350ff0003c7800003fffe0003c32000000ffff3e3bf0e778fbfffe000003c79cf8efc39de3effffc7073acd9039b600006634cc0f000003c79cf8efffffffffc32803fc0f1e7fffbff007fc0fff3
  | 1, 9 => 0xe0e0f3f81f00f003e198d3fc3c00000fdf73fbff0e778fbfcef00000000000003fc1e030c03c3fc00000000000ffff800000001f1f0c07e0ff0fffffffffffff838fdfe07c67d00f87f7dff0ffffffc001f0003fffffffffc0c000000000000000f87f3cff0f
  | 1, 10 => 0xe000f3f80000f003e000f000338383cf1e73e3bf0ff7ffff0ca000003c7800003c39de3efc32003800f007c03800e07f38ff0bff00fc38600013fffffffffffc007c000003fc0ff0000c000f01f1f0ffffffffc3c020003ffff8383cffe7fe3ff0ff7fffffcf
  | 1, 11 => 0x1c1ceb3640e6d8000000000000038000000000000007f00000000ffffc79fffffc39dffffc32c0000000073e3b000078fb0002ff00ffffe000fc03fffffc003c7c7c301f83fc3ff0780c30000fffffc38630713ffffffffffffff83fffffc03f00ffff3fff0f
  | 1, 12 => 0x1cffeb365fffd800000000000000038cc00003400f87f3cff0fe0e0f3f81f00f003e1fcf3fc33fffffffffffffffff8000000000ff0c001fff0ffc01ff0fffcffffc000000000fffffffb00001cffeb365fffdbfc1bffdbfffff3f3e00000000fcffffff0000
  | 1, 13 => 0xffffffffffffff33fbfefbfebffc000fff8003fffff8000fffc000003ffffffffffffffffffffffffffe07c03c00f87f3cff0fffffffffff00f00000000000000000000073e00f0e778fbf0c21f1f0fc7fcffefff9fe3efc3e80000001e03e03f00700c300c0
  | 1, 14 => 0xff00001fff03fc01e303ffcbfffff00000000ffffffc000000000000780f80fc39de3ec030003fffffffffff00007fff000f000003c79cf8efc001e303c30bfc73a00000000ffffe6b6000000000000000003fc01ff03ffcc03fc0f1e7fffbffe77ffbfffb
  | 1, 15 => 0x1cf800000000000003ffffff1e73e3bfffffffff0cafffffc001fff03fffffffc0003fffffffffffff00ff803f000c00000000000003ff9dffefffec00000fff8000000000000fffc000003fffffffc00000003fffc73fc0cd97ffc0ff06ffc0ffff
  | 2, 0 => 0x3ff9ff8fc00000003ff3c0c0c100680641330100410050e0fff000000003ffe1fff000007c73acdf839b6ff07e6b6ccffffe0f3ffff00f003e1fcf3fc3f8000000000000f0ff78fb0000e0fffff81ffffc03e1fffffc3c0383c0007c03c00007f3c0003
  | 2, 1 => 0xff0003ffe00003ffe00003fff000000f3effe7bf0e778fbf3dafffffc07e0ff0ffffffffc03c38383cfc07003c00f87f3cfc0fff1f1ccfe0ff2ffffe032c03c003fff0007ffc000007fff0003ffffff3640e6dbffffffff32bf8383cfe07c03cffffffffffff
  | 2, 2 => 0xe3e314082301000c6004000c438f8c53207c00833f91949330000fffffffffffc0001fffffffc00000f1e73e3bf0e778fbffcafffffffffffffc0000000000007c7c301f83fc3ff07800000f01c1ceb3640e6dbfffffffffffc0000000000000cc06e6b6ccaf
  | 2, 3 => 0x3c79cf8ec000180c3002b838043207c00800f819083300000003c79cf8efffffe3effffbffffffff80000fffffffffffc0000000000000003fe00fc00300000000000000ffffffff0000fffffc3863071000601c103c1400000f1e7fffbf0e778fbfffb
  | 2, 4 => 0xfffffc3863071000621c100017ff83cffffc03cffff8000fffce3e314001f1900cfe46524cd407073acd9039b6cc06e6b6ffaf000003fffffffc0001ffffffff83fc0fe07ffc0fff87fc0ffff00e314001f192400006524000383838fe07c03400f87f34ff0f
  | 2, 5 => 0xff00f3ffe000f003fe00f000307c7c3001801c00f008000003000fc00001fe603fc01fe03ffcc00000f1e73e3bf0e77ffff0cb000003c79cf8efc3fdffffff3c0000000000000f0e70000000000ffe8001fffd80001ffd8000c00038cc00003400000000cc0c
  | 2, 6 => 0x3fffffffffffc00000f1e73e3bffe77ffbfffbff1cebffe0e6d8000000000003ff83c00000000ffffff3c0000fffffffffffffc006200100013fc000cd900000ffff8000fffc000003fffffffc00000003fff3ff83c00000000ffffffff0000
  | 2, 7 => 0xcfe46524cd43fffffcd97fff6000000000000ff0003ffe00003fffe000332b3fc000fe000000ffff8000fffcff1c03ffe0e603ffff9a03ffff8383cfe00000000f87f3cff0cff0003fffffffffffe0003ffffffffffe07c03c000000000000
  | 2, 8 => 0xff00001f0003fc01ff03ffcc00000f1e00000f0e70000f0c800fffc0003071000001c1000047073acd9039b6ff06fff6ffffff0003ffe00003c3fc0003ff33fffff0007ffffffffffff000300fffc000000000001fffc000000000ffff3e3ff0e778fbf0ce
  | 2, 9 => 0x1c0003f7c00003ff9e0003fff0000000000000000000000ff000000e33640e6d8000198d332bf8383cfe07c03cf0ff7fffff0fe3e314c9bf192403e46524000000000fff8003fffffffffffff00ff00001fff00000000000003fc000fff80000ffff8000ff0c
  | 2, 10 => 0x1f1fef37e0ffdf301b9adb32bc707fbcd903ff7cc06e6f7ccaf000000001cf8efc39de3ec000b80000ffe00000ffff0000fffcff00fffffffffc03fe00fffffc00000ffff3e3b00000000fffee0fff3f81ffff003e1fcf3fc3ff0000ff900000ccfe8000ffac
  | 2, 11 => 0x1cffe800000003ff9ffffc0003fc038fff80034ffffe634ffffe0e0f00000000003e1fcf3300c7ffc701ffffcbff0799cb00f0e000e3f80000d003e00003fc3000000ffffffffffffffffffffff0003ffe00003fffe0003c323fffffffffffffcc06e6b6ccaf
  | 2, 12 => 0xffe003ffff0003fffffc03fffffc000fff80000fffff8fbfffc000003fffffffc000000000003fc03ffff8003fffffffffffffff0017ffe00027fffe0027fff000000000000000f1887040f35e0fff0001fff03ffe1fff3ffcc000380000000000006634cc03
  | 2, 13 => 0x1f1fef3640e6dbfc1f9bdf32bffc000ffff3e3bfffff8fbfffe00e0e3f01f00f00381fcf3fc3c03fc00007ffc0f00078c0f0c2ffffff300000d3ffffffff303ffffff001801c0ffffffff003000ff00001fff03fc1bffdbfffffc73affff3fbf000000000000
  | 2, 14 => 0xff14001fff27fc01ff27ffcc00000f1e73e3bf0fff8fff0ceffffffffffffffc39de3efc32803fff0007ffffff007ffffff300ff00001fff000001ff00000c707c201903fc2ff0680c200f01c1ce80000e6db301b9ad8000f8383cfe07c03c00f87f00ff0f
  | 2, 15 => 0xff00ebffe000d803fe00d800307073acd9039b6cc06ffffccaf00ff00001fff03fc019a03ffcc000000000000000000000ffff000003c79cf8ec00000003c3287073acd9039b600068036000ce0e0f3301f00d003e1fcf3fc3ffc000fff80000ffff8000fff0
  | 3, 0 => 0xfc00001fe6033001fe03fe8ffffff00000000ffffe6b60000ffff03ffffff00000000000003fc03ffff8003f00ff803fffff001f0c0000ff0c0000030c00007073fcd9039bfcc06e6bfccaf1f1f0007e0ff03fc1e030003c3ffffffe07c03cffffffff0000
  | 3, 1 => 0x1c00001cfe03fc01fb03ffcffffff0e18c1c40f0007000f3100ff00001fff03c001ff03ff0f8383cffffc03f00f87f3cff0f00fff0001ffff00001fff0000ffffffffffffff00000000000c00e0e3300000d00001fcd3303ffffff0e18c1c40f1880000f34
  | 3, 2 => 0xff0003ffe00003fffffffffffc0000000000000ffff8000fffce0e0f3f81f00f3ffe1fcf3fffc00000ffe7fe3ff0e778fbffcf00000000000003ff9de3ec00038383cfe07c03c00f87f3cff03e0e0f3fffffffc03e1fcf3fffffffc000000000ffffffc00000
  | 3, 3 => 0x3f81f00f000000003fc3fffffffff839b600000000000000ff00001fff03fc0000000003fffc0fffffffb0000000000001c1c080640e60b301a02080283fc03fffff3e3ff0fff8fff0ce000003c78000ec039c00ec0023f3f3eff97f9beccfeffbeffaf
  | 3, 4 => 0xff0003ffe00003fc1a0003fff07c7c300003fc0ff0780c300f0e0e0f3ffff00f003e1fcf3fffffc000fff80000ffff80c3fffc1f1cef37e0e6df301f9adf32bc7073acd9039b6cc06e6b6ccafe0e0fff81f00fc03e1fcfffc3fffffffff80000ffff8000fffc
  | 3, 5 => 0xff0003ffe00003fffe0003fffc0000001f83fc30000000000f00000e3300000d3301b9adb32bf8f8fdfe6fc67d00f87f3cff0ffffffc00000003fc01ff000000038000007fe00ff007fc0fff3e000e3f81c00f003e1f8f3fc3f83800fe07c03800f87f38ff0f
  | 3, 6 => 0x1cffebf7dffffc00000000000000000f1e73e3bfce7fefffceffc0003fe400003fffa0003fff00000000000000f0e778fbf0ca00fffffffffffc00001c13fffc03fff0007ffff00007fffffff1f1f0c07e0ff0ffc1e030ffffc03fc0f1e7fffbf0e778fbf0ca
  | 3, 7 => 0x1c00eb364000d8001b98db303ffc73a00000000fffffeff0000e0fff3f81ffff00000000000007c7c301f83fc3ff07ffff00f31c1cebffffffff301b9adbfffc00000cd9039b600000000ccaffffffc000307003c621c103cc7ffffffe07fffc000000000000
  | 3, 8 => 0x1c000000000003fc1a0003ffc07c00001f80000ff07800000f0fffffc00000003fffffcf000007073acdf03fb7fc07e6f7ccef000003fffffffc00000003fc3c7073afff839b6cc06e6b6ffffff00fc3860001000620010001003fc00007ffc0ff007fc0f0c2
  | 3, 9 => 0xfffc001ffffc0001fcf0000f8383cffe7fe3f00f87f3cff0fff000fffe0000ffffe000ffff073ffa00000000ff06fff60000e0fff000000003fffdfffc000000000f1ff3ffbf0e778fbf0fa1f1f0c0640e60bfc1e030c0283fc7c3fff83fc3ffff80c3fffc
  | 3, 10 => 0xc9bf192400000000cd4000000f1e73e3bf3ff79fbf3dafffffc00000003fffffffc00038383cfe07c03c00f87f3cff0fe3e314c9bf192403e06420cc000003f0000003f0000003f0000fffffffffffffc00000003fffc00000ffffffff000000000000
  | 3, 11 => 0xff00001fff03fc01ffffffcc00000f1e73e3b000078fb000200ff00001fff03fc01fc03ffcc00000f1e73e3bffe7f8fbf0fa1cffff365fffff301bffff32bc0073a000039b6000066b60003001c000000e603fc000003ffc3fc03ffff8003f000000000000
  | 3, 12 => 0xff00001fff03fc01ff03fffffffff00000000ff06fff60000000003c79cf8ec039c00ec0020038380007c00000007f34ff03fffffc00000003ffffe3ec000000038cc00003400006634000000ff00001fff03fffffffffffc00000fffffffff0e778fbf0ca
  | 3, 13 => 0x1f1f0c00000003fc1e030c0003f073aff9039b6ccfee6b6ffaf000003c79cf8ec00000003c32bfffff00000000fff87ffc0000fffffc00000003c3fdfffc000000000f1e73e3bffe778fbf0ca1f000c07e0000c001e000c0003fffff00000000ffffffff0000
  | 3, 14 => 0xe000e3300000d003e198d3303c7ffc301ffffc3ff07ffc3fff3ffffffc79fffec0000000000038383cfe07c03c00f87f3cffffffffffffe0000000000000000003fc00007ffc0ff07ffc3fff3e3e314c9bf1924cfe46524000000000f1e73e3bf0e778fbf0ca
  | 3, 15 => 0xff00ffffe000fc03fe0000003000000f1e7fffff0e778fbf0cbff0003c7800003fffe0003ffe38383ccc00003400f87f3c0000fffffc00000003fffffffc03c38383cfe07c03c00f87838ff0e000003c79cf8ec00000000000003fc000003980ff007fc0fff3
  | 4, 0 => 0xfffffc304006103c621c103097fffffffffffffff007fc00000fffffc00000003ffffffffffc3fffffffffffffff0780c300f0e0fff3ff9ffffc000000000003fffffffffffc000000000000000fffc001ffffffffffffffffc7073acd9039b6ff06e6b6ccaf
  | 4, 1 => 0xe0e0f3f81f00f003e1fffffc3f838043267c60930f919493340fffffc386307103c621c10000003fc00007ffc0ff007fc0fff0fffffffffffffffc000003ffc003fc00007ffc0ff007fc0cca3fcfcfb3640e6db33fbfefb32bffffc0ffffffc0ffff8000fffc
  | 4, 2 => 0x38630710000000003cd40000000000000f0e778fbf0caffffffffe00003fffffffc0003fc000f1e73e3bfffff8fbf0cae0e0f3f81f00f00001fc03fc0f8383cfe07c03c00f8000000001c1ceb3640e6db301b9adbffff8f804326fc00833f919083350
  | 4, 3 => 0x1f1f0ccfffff2ffc1e030ccfc0000000000000000007fff00031c1ceb3640e6dbfc1f9bdf33fc00000fff8003f00000000000c1f1fef3660e7db3c1b9adb32fc7c7c3fff83fffff0780c300fce0e0f3c01f00e003e1fcf3fc2ffffff0000c1c4ffffffff0001
  | 4, 4 => 0xe0e0f3f81f00f003e1fcf3c02803fc00007ffc0ff007fc0ff03ffffffffe000fffffffffc0033fc03f0000000000ff803f000000000000000003ffffffffffcc03fff0007ffff00007fff0000ff00ffffe000fc03fe00fc000000000f1e0003bf0e778fb0008
  | 4, 5 => 0x1c00eb364000d8001a00d8003000000f1e73e3bf00700c300c00000e33600e0d8000198d3303c73f3acd97f9b6cc06ffb6ffaf1f1c0807e0e60bfc1e020803c38383cfe6fc67d00f87f3cff5fe30014c9a0002403e400240003fffff00000000000000000000
  | 4, 6 => 0x1c1cebffe0e6ff301b9adb32bf80000fe07003800f87838ff0effff00001fff03ffffff03ffcc7c7c301f83fc3000000000000fffffc380300103c621c103c1403fc0ffffffffff007fc0ffff000000001fff0000000003ffcffc73ffff839bfccffe6bfccaf
  | 4, 7 => 0x3fffffffc0000000000007ffff000000000003e0e0f3f81f00f00001fcd3fc3f8f8c5326fc64933f900003350e0e0f3f81f00f003e1fcf3303f8f83dfe6fc03d00f97f3dff0fe3e300c9bf1900cfe46500cd438383cfe00003400f87f3cff0f
  | 4, 8 => 0x1c1cebf7dcfeff301b9adb32bc00700f1e73fbbfce77efbfcebffffff3640e6d8000000000003fc03ffff8003f00f8003c000cffe0f3fffff8fc000000000003fffffffffffff00007fff000300fffc001ffffc000000000003fffff00000000ffffffffffff
  | 4, 9 => 0x1c0003f7dcf8eff39fe3eff3bb83ffcffe7ffffffff7fffffffff0003ffe00003c39c0003c3207073acd9039b6fce7feffccaf00e003c79ff8efc39dffefff2c00038fc07003c00e07e3cfc0f1c1ce800000003f39ffbfc0003fc000ffff3e3bffff8000fffc
  | 4, 10 => 0xffffffc79cf8efc39de3efc32b8f8c5326fc649000000000000e0e0f3fe1fe0fb03f9fefbfe3c03fc00007ffc0ffe77ffbfff3fcfcfbf81f00f333fbfefbfc3ffffc0fffffffbfffffffbfffffffffff7dcfefffffffffff3bfffffffffffffff0e778fb0000
  | 4, 11 => 0xffffebffffffdbffffffdbfffc0000000000000000000000000ffffffffffffffffff9adbffffffffffffffffffce7fefffcef1c1cebf65ce6fb339bfafbf2bffc000ffff3e3bf0e778fbf0cae00003ff800003c3fc0003ff33fffffffffffff00e07838f00a
  | 4, 12 => 0xe0e0f3f81f00f00381e0e3c02803fc00007ffc0cc006680cca3e0fff3f81f00f3ffe1fff3fc3f8383cffe7c03cf0ff7f3cffcf0000e3f79cf8ffc39dfbfff33c7073afdf039b6fce7e6b6fcefffffffc79cf8effffffffc0000000003067060930e118493040
  | 4, 13 => 0xffffffc79fffefffffffffffeffc000fff80000ff000000fff0fffffff81ffff3fffffffffffffc0000e1800000f1880000f34e0fff3f81ffff3fc01ff03ffcffffc0fff80000ffffffc0fffc1cffebf7dfffffff9ffffffffffc000ffff3e3b000000000000
  | 4, 14 => 0xffffffffffffffffffffffffcc0000000000000ff0000000000fcfcfbffdffefff3ffffffffbc03fc0f007fff8ffe07ff8fffbfffffc0000e603ffffffff328f8383cfe07c03c00006634cc0f00e000001f000000000000000070000fdf00000fce78000fcec
  | 4, 15 => 0xff03061fffcbfc19ffcbffec0070000073f80fc007ec0fce3fffffffffcf8effffffffffffbfffc0ffffffc0ff007fc0fff3ffffffffe0e6dbfffffffffffffc73acd9039b6ffffe6b6ccaffffffffffffffc000198d3303ffffffffffffffffffffffff0f
  | 5, 0 => 0xff000000e603fc01ff03328fffffffffffffff0e70000f0c8ffffff3640e6dbfffffffc00007073afdf73fbf000000000000e00003ff9cf8efc3fde3efff3873ffacd9039b6ff06fff6ccafffe0f3fffff8ffffffffffffffff83cfff80000ffffff3cfffc
  | 5, 1 => 0xffffff0600e0cbffffffff022bffffffffffffff0ff7fffffcf00ff0000000003ff9dffec00038383cfe07fe3cf0f87ffcffcfffffff365fffdbfffffffffffffffff00000000f0e778fb0000fffffffe5fe6fbfffffffffebffffffffffffffff06fff6ffff
  | 5, 2 => 0xff1cebffe00003ffff9adbfff3fc000cd900000ffff8000ccac1c1ceb365cfedbf01bfbdbf3bffff3efffff9beffffffbefffffffffc001cf803ffffffffc30bfffffffffffffffffffffccafffffffffffffffffffe3effffbf383cff97c03cccfeff3cffaf
  | 5, 3 => 0xfffffff8000003fffffffffc3003fc000073e00ff007fc0f0c2ffffffffffffffff9dffefffeffffffffffffc0ffffffffffff00e300001f1900cc006500cd43fc000ffff0038fffff838fffefcfcfbfe5fe6f80000000000007073a0c1001840c0086040c25
  | 5, 4 => 0xffffffffffffff301b9ad80003ffffffffffffff00078c0f0c200ff00000307003c001c003cc7ffffcfffffffcfffffffcffff00ff03c79fff03ff9dff03ffec73ffacd97fff6ff007fc0fff3e0e0f3ff9ff8ffc39de3efc32bfc73afff839b6ffff8000fffc
  | 5, 5 => 0x1c1cebc79cf8eff39ffbffc32b8383c0e00c004001807040f05ffffffffffffff30019a03328ffc000fff83832ffffe0b2fffe00ff00001f0003fc01ff03fc0ffffffffffffffc00660b2c08aff000000000000000000000003f3f3eff97f9becc06e6b6ccaf
  | 5, 6 => 0xfcfcfbfe5fe6f803e1fcf3fc3ffc000ffff3e00fffff8c0fffee0e0f000000000000000000003fffffffffffffffffff3cffffe3e31400000000cfe465240003fc000fff80000cc068000ccace30000c9a00000cfe40000cd4073ffa0007ffc0ff06fff6fff3
  | 5, 7 => 0xe0e0f3ff9ff8fc00000000000073ffacd97fff6cc06e6b6ccafff0003f8000003fffe0003fc3383f3cfe07f9bcccf87fbcffafffffff3640e6db301b9adb32bfffffffffffffffff87ffcfffffffffffffffffffffffffffff3fc73affff3fbffffffeffffff
  | 5, 8 => 0xffffffc79cf8ec000000000000038000007fe00f0007fc0ffc300ff0000000003fc01ff03ffc003fc00000000000000000000000ff03c79cf8efff9dffefc32bfffff00000000cc06e6b60000ffffffc7800003ffffffffc323fffffffe7fe3fffffffffffcf
  | 5, 9 => 0xffffffffffffff301a000332b3fffffffffffffffffffc0ffffffffffffff00f3ffffffffffff80000fe000000000000000000ffffffc01c00e3ffffffffc0287073afdf73fbff0e778fbf0cafcfffbfe5ffffbfffbfffbffffff83cfe07c03cffffff3cff0f
  | 5, 10 => 0x3fc73afff839b6cc06e6b6ccafffffffffffffffffffffffc32bfffffcd900000ffffffffccac
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa8a8c3780f225155ebbc53fc3d1514ff1e73e3bf0e778fbf0cafffffffffffffeaa1553aeabcffffffa944242bffffffff550cff9283ffea4d03fffeac53fff2a2a38de03c8b4557aef34ff0f92ff415affff52a8015302abcd1514ff1e73e3ba08550eba0c2
  | 0, 1 => 0x92ff415affff53fd41ff03ffcfa3a3cfe07c8bc55faff3cff0ffffffea51090aeaa1553ac00024bfd056bfffd4ff507fc0fff3e8e8f2a01522f157ebfcf1543d1514fa144242bf0e778fb50083c3ceb3645e6db30bb9adb32be4a48056ba9340ff502b00fff0
  | 0, 2 => 0x92be415aefef53fd41be03ffcfa2a38fe03c8b455faef34ff0f3c10833640440330ba885332b0a116058a73e10f048f8c4f0c6ff9283ffea4d03fffeac53fff0a0a38cc0148b4442ae634cc0f0000015aef6f5000000002abcffe4a0fffa9340ffffab14fffc
  | 0, 3 => 0x155eaac515432ea4a0deba9340ff7aab14fffc80e841581f22515541fc03fc0e4ae9056bbdbd4ff506f00fff3e88083f80a000157eaac53fc324bfd056bfffd4ff507fc0fff3e8e8c3f81f225157ebfc53fc3cf0f30cd917994cc2ee694ccaf
  | 0, 4 => 0x103c411245e65330019a03328eeaeb00e18c1c40f1887040f357a17b2a2e0dda2aaaa03f003f3a3a3cfe07c8bc55faff3cff0f92fa415aff6f53fd41fc03ffcfea4a0feba9340fffaab14fffcfffffea51090affffffffd5433a3a3cfe07c8bc00805428aa03
  | 0, 5 => 0xfffaf3ffff6ff2aa1550a2abcc01b5f00056cbf000054eb0003ffffc3ffffff53ffffff53ffffb7b7fa944242bf5ffffff550c404033c01c20e14389e0e3c029b402fa940002b00af803f000c92ff4000109003fd41ff015402fa4a0dfba9340ff7eab14fffc
  | 0, 6 => 0xff9283ffea4d02aa140002abc05dfdf01fd7fffaa0554eb00f3c3c314c9ba1924cf446524cd43a3a3ca804002855faff3c550c6d00bea50000ac02be00fc00324bfd056bfffd4ff507fc0fff33c3ceb3645e6db30bb9adb32bd1514ff1e73e3bf0e778fbf0ca
  | 0, 7 => 0xffffffffffffffff55ffafffcea3a30de07c894557aff14ff0f17170d5d0fb25ea814030ea80ffe4a0fffa9340aa850000aaf0ff9283ffea4d03fffeac53fff144f1564d1799dcc816689cca32b2be731a53bd598af99d7317ffffffffffffffffffffffffff
  | 0, 8 => 0x92d7015afefd43fd41ef03ffcb5ffdff7ffffffaa8554ebaaf33c38c33645665330bb985332bc5c5c357fbffd7aa0500c3aaf3ffd7bea51090afffffeffd54335e480f7fa9340fff72b10fff8babae37aef6fd3fdebbcd3fffffe4a0fffa9340ffffab14fffc
  | 0, 9 => 0x92fa415aff6f53fd41fc03ffce4bfd056bfffd4ff507fc0fff3babac17aef6f503c621c12bfdca0a30cc014894442ae614cc0f3c3cc33645e65330bb9a5332bdb402fa940002b55d52b2b5500e8e8f2a2f04da157ebfcf157f05c5c301f83743aa0500c300f0
  | 0, 10 => 0x15aef6f5000000002abcce0f38cc9179b4cc2ae6b4ccaf2828e3300522d155ebbcd3743fa3a30fe07c89455faff14ff0f0000015aef6f5155eaac53fffe17a135747c89755557f03ff03d7d71ccffadd2eef54672ccfc1b416fa940242b00af80ff000c
  | 0, 11 => 0x6d7d5afaddac000153aeabc1b5b7fa9456cbf00afd4ff000fe8e8f3b01522f157ebfcf3743d1514fe1c53c3bf0e778fbd08a3c3cea2400808b30bb9ad91032a3a38de07c8b4557aff34ff0f45453e851090afc39de3ed4020f0f3a9b2aa262cc2ee6b6665c
  | 0, 12 => 0x92ff4000109003fd41ff015403a3a3cfe07c8bc55faff3cff0ffffffffffffffeaa1553aeabcce0f30cc917994cc2ae694ccafa8a8e3300522d155ebbcd3743d14a10f1e25284f0e72c10f0c957571c87f0dd2eaa14432c03c35f5cff7ffbf7bfff77bfbfffa
  | 0, 13 => 0xfa9283faea4d03ffeaac53fff2fafbadfbbfbf6ff7eefb6ffffe8858ff80a900d57eaaf5ffc33fe4a0a9414894ffffab14550f3c3ceb3645e6da6551368a668c15b5f01456cbf000554eb0003fffffea51090affffffffd54324bfd056bfffd4ff507fc0fff3
  | 0, 14 => 0xfa9283faea4d03ffeaac53fff14948cf01f09785ae27838f03a3c3ceb3405a2db30bb9adb303fa3a3cf807083855faff3cf50ee88082a000000157eaac515433fffffa944242bffffffff550c6d41bea51010ac02be41fc0033b7b7fa944242bf5ffffff550c
  | 0, 15 => 0x92ff415affff52a8ab5352abffa3a30fe07c89455faff14ff0f92fa415aff6f53fd41fc03ffcd1514fa144242ba08550eb00003c38e3364566d330bb98d332bc5c5c301f83743ff7fabd755fc45453fc79cf8ee96774fbe971bfffffa944242bffffffff550c
  | 1, 0 => 0xd7d73fdffefdefff55efafffca1a18ac389b872c33661b2c39a2c2ceb3405a2db10bb9adb303cb0b3acd8178b6c42ee6b6cc8f3c3ceb3645e6db30bb9adb32bc01b5f00056cbf000054eb000392ff415affff53fd41ff03ffcc5c5cf01f8376baa0500eb00f0
  | 1, 1 => 0x45453f8514b0efc39de3ef402bfffffffffffffffffffffffff6d6dc2a515b25002bf5350003d1514ff1472c3bf0e778fbf00a45453e9d7397bfc39de3ed68e7fe4a0fffa9340ffffab14fffc3c3cc33645e65330bb9a5332bfa3a3cfe07c8bc55faff3cff0f
  | 1, 2 => 0xc3c33cc9ba19accf4465accd43fe4a0fffa9340ffffab14fffc416d7c8115b2fc020553ac000ffffffa944242baa8554eb0000bebec37eefef53fdfbbe53ffffa3a3cfe07c8bc00805428aa03ff9282a5000003fffeac5154335f5cff7feb76bfff77bfbfff8
  | 1, 3 => 0xe8e8f3f81f22f157ebfcf3fc3c01b5f00056cbf557affff550f7f17bea7e0ddaeaabe03fc03f3a2a30fe03c89455faef14ff0f3c3ceb3645e6db30bb9adb32bdb402ffffbdbff00af803faaff92923d5aea4daffd40acafffc05de9c01fd5bfcaa05542800f3
  | 1, 4 => 0x45453fc79cf8efc39de3efc32bfe4affffa936bffffab3ffffc6d0082a500000002be00500033ffffffffffffffffffffffffffffffffffffffffffffffffffcf1465cd941509cc2eb25dccac45453fc79cf8efc39de3efc32bf3f3ea904202addfeffbe550c
  | 1, 5 => 0xbabac0386307103822181038d7ffebcffffdbfcffffff3cffffbaffe37affffd3fdebffd3fffcf8ffacdb97ff6ee2ee6f6ccff3f3fef37e5ffdfb8bf9bdf33feeaeb00e18c1c40a0004000a31ffffffffffffffff55ffafffcffffffffffffffffffffffffff
  | 1, 6 => 0xffbeebffefefdbffffbedbfffcf0f3acdb97bf6cc2ee6b6ccfffffffffd1fb2fffffffffffc3eeaeb0080000000f1887040504282ceb3005a2d910ab9adb303ffffffa944242bffffffff550cfafff3fafffff3ffebfff3fffd1514ff1e73e3be0a770fbe0ca
  | 1, 7 => 0x4501429cf843c101e303c3091514ff1e73e3bf5fffbfff5cebabac0386205003c621c103cd3a3a3cfe07c8bc55faff3cff0f7d7dfff7ddfefff3bffbfff3bc1010ac1813832c02660b2c08a45453fdfffffffc39de3efebeffffffffffffffffffffffffff
  | 1, 8 => 0xffffffffffffffff55ffafffcf0b0c4322e864833d019483350ff9283e7884803fffeac53d7311514ff7ffbf7bf0e778fbfafa45453fc79cf8efc39de3efc328f0f3acd9179b6cc2ee6b6ccaf45453fc79cf8efd7ffefffd73b5ffdff7ffffffffd57febfff3
  | 1, 9 => 0xe8e8f3f81f22f157ebfcf3fc3d1514ff5f77fbff0e778fbf8eb00000000000000000000000003ff5efa944242bfffffbff550c17170c07e0dd0ffdfeaf5d57f3a3a7dfe07ccbd55faff7dff0ffffffffd1fb2fffffffffffc3c0000000000000557aab14550c
  | 1, 10 => 0x6800b2a00000a002aa00f00033b7b7ff9e73e3bf5fffffff5ce45453fc798d8afc39de3efc32303a1cf607c8bc55f27f38ff0b2800802000000155eaac515430485c000b83740aa0000c000f01212015aef6f5028000002abcfb7b7fffe7febff5ffffffffcf
  | 1, 11 => 0x3c3ceb3645e6da2011128a228e03a100004000055507f005500456d7fc79dfaffc39df3efc32c0114f00052c3b000050eb00026d00bea50000ac02be00fc00305c5c301f83743aa0500c300f0babac0386307117deabc517cf7b7a3fff47c8bf55ffff3fff0f
  | 1, 12 => 0xbeffeb7effffdaa811538aabcca0a38cc0148b4557aef34dd0fe8e8f3f81f22f157ebfcf3fc3ffffffffffffffffffffffffff92ff4d5affff5ffd41ff0fffcffffffa944242bffffffff550cbeffeb7effffdbfdfbffdbfffff7f7fa944242bfdffffff550c
  | 1, 13 => 0xfffffffffffffffffffffffffffe4a0fffa9340ffffab14fffc0000015aef6f5155eaac53fffffffffff47ecbfffffffffff0ffffffffffffffeaa1553aeabcd1514ff1e73e3bf0e778fbf0ca57573fc7fcfdefeb9de3efc3e81414301e03603a00500c300c0
  | 1, 14 => 0x92ff415affff53fd41ff03ffcffffffa944242bffffffff550c45453e8790d8afc39de3ed432001b5f00056cbf000054eb000345453fc79cf8efc315e3afc30bfefbaa9402022ffffefb6550c000000000000015540ac0154035ffdff7fffffffff77ffbfffb
  | 1, 15 => 0x45453fc79cf8ee821543ae830bffffff9e73e3bfffffffff5cefffffffffffffffffffffffffffffffffffffffaaafd4ffaaff0000000000000155c8ac4154200000056ba934000000000aaf045453fdffffffe821543aeabcefbff0dfbfffd4ff7effd4ffff
  | 2, 0 => 0x15a8f6a5000000002ab0c0c0c100680641220100410050fafff2a01090a3ffebfff15430fcfbacdf97bf6ee2fe6b6ccfffffaf3ffff6ff3fffffcf3ffffb716fa944242bf5fffbff550ce8edfff81fb2fd57ebfffffc3c01a1c000548bc000054280003
  | 2, 1 => 0xff9283ffea4d03fffeac53fff11514ff3efbe7bf0e778fbf2dafffffea7f0ddaffffffffd57f3a3a3cfc0748bc55faff3cfd0f57171c87e0dd2eaa14032c03c001b5f00056cbf000054eb0003ffffffb755f6ffffffffff76bfa3a3cfe07c8bc55faff3cff0f
  | 2, 2 => 0x828200082201000c4004000c430f0c53246840933d119493300006d7d5afffffc000153aeabcf1714ff7e7be3bf5f77bfbffcababac17aef6f5028001002abcc5c5c301f83743aa0500c300f03c3ceb3645e6db75fbbedb76bc0000000000000442aa214440c
  | 2, 3 => 0x45453fc79cf8ef829dc3ef832b030043206800811d01908330045453fc79cf8efd7ffefffd73bffffffffeb76bfffffffffffc0000000000000000aa005000311514fa144242bf5fffbff550cbabac0386307103c621c103cd51514ff7fffffff0e778fbfafb
  | 2, 4 => 0x2828c020010210002210100017ffebcffffdbfcffffff3cffffc3c314c9ba1924cf446524cd42f2f3adf93f9b6dd7eefb6ffaf0000015aef6f5000000002abcfebff0febfffd4fffaffd4ffff00411400101024000041240003a3a38fe07c8b455faff34ff0f
  | 2, 5 => 0x6d00b2a50000a002be00f0003048480001801400a000000003092fe415affef53fd41fe03ffcd1514ff1e73e3bf0e778fbf0ca45453fc79cf8efd7ffefffd7391514fa144242bf0e778fb5008006d680015b2d800015388000ca0a38cc0148b4442ae634cc0f
  | 2, 6 => 0x45453e851090afd7ffeffd54311514ff1e73e3bf5f77bfbf5caffbeebffefefdaaa15128aabcfffebca9440028ffffff3c550cfffffffffffffeaa3753beabdffe4a0fffa9340ffffab14fffc0000015aef6f5000000002abcffffffa944242bffffffff550c
  | 2, 7 => 0x454024004403fffffffffffffaa8554ebaaf3ff9283ffea4d03fffeac53fff3fe4a0fffa9340ffffab14fffcffbec3ffefef53ffffbe53ffffa3a3cfe06802855faff3cff0cff9283ffef6f53fffeac53fffffffffff47ecbfaa8554ebaa03
  | 2, 8 => 0x92ff415affff53fd41ff03ffcd14000f1e21200f0e72810f0c800284000010210000010000004f0f3acd9179b6dd7eefb6ddafff9283ffea4d03fffeac53fff3fffffa9456cbfffffffff550f006d7c001090ac000153ac00011514ff1e73e3bf0e778fbf0ca
  | 2, 9 => 0xff9283ffea4d03fffeac53fff2020005602800055502b00ff002828e3324566d110ab98d332bfb7b7fff47ecbff5ffffffff0f414114811010240204412400000000000000000557aab14550cd7ff7fdffffffeaa1553aeabcffe4a0fffa9340ffffab14fffc
  | 2, 10 => 0x3f3fef37e5ffdfb8bf9bdf33fcf0f7bcd917db7cc2ee6f7ccaf45453e8514b0efc39de3ed402bfe4a0fffa9340ffffab14fffc6d00bfffef6ffc02be00feabfc0000056bb9b5000000000aaf2fafff3fafffff3ffebfff3fffff2420ff929100ddfeab14ffac
  | 2, 11 => 0xfffffea51090affffffffd5433feeb8fffbdbf4ffffef34ffffe8e8f3b01522f157ebfcf3743c5d5c701fc374baa0510cb00f0e8a8e3f80f22d157ebbcd3fc3d1514ff7fffffff5fffbffffffff9283ffea4d03fffeac53fff3fffffffffffffeeaff6ffeeff
  | 2, 12 => 0xfffac3ffff6f53fffffc53ffffff5effffeb76bfffffbfffffc45453fdffffffe821543aeabcdb402fa940002b55ffab3f550cff9297ffea4d27fffeac77fff00000000000000051883040504fafff3fafffff3ffebfff3fffca0a38cc0148b4442ae634cc0f
  | 2, 13 => 0x3f3fef3745f6dfb8bf9bdf32bfff5efffffbf7bfffffbfffffee8e8f3f81f22f157ebfcf3fc3e4bfd056bfffd4fa407cc0faf3ffffffb515b2ffffffffff743ffffffa95c256bffffffff553c92ff415affff53fdebff53fffffffffffffffffaa8554ebaaf3
  | 2, 14 => 0x92ff555affff77fd41ff27ffcd1514ff1e73e3bf0eff8fff0ceffffffffffffffeb9df3efebee4bfdf56bfffffff507febfff3006d400015b25000015300000c585c201b83742aa0400c200f03c3cea2405a2db30bb9ad9103fa3a3cfe07c8bc55faff3cff0f
  | 2, 15 => 0x6d00aaa500008802be00d80030f0f3acd9179b6cc2ee6b6ccaf92ff415affff53fd41ff03ffcc000000000000000000000000045453fc79cf8ee821543ae8308f0f3acd9179b6882ec4b688afe8e8f3f81f22f157ebfcf3fc3ffe4a0fffa9340ffffab14fffc
  | 3, 0 => 0x90fc415a5fe6537541fe03fe8ffffffa944242bffffffff550cffffc3ffffff52aa155302abcdb402fa940002b00af803f000c00050c0000900c0000030c0000f0f3fcd9179bfcc2ee6bfccaf17170007e0dd02a814030003c3fffffff47ecbfffffffffff0f
  | 3, 1 => 0x92ff415affff53fd41ff03ffceeaeb00e18c1c40f1007000f3192ff415affff53fd41ff03ffcfa3a3cfe07c8bc55faff3cff0f006d700015b2f0000153a0000ffffffffffffffaa8554ebaaf3a8e8e3301522d155ebfcd3743eeaeb00e18c1c40f1887040f35
  | 3, 2 => 0xff9283ffea4d03fffeac53fff00000000000000557aab14550cfafaf3faff6ff3ffebfcf3fffd1514ff7e7febff0e778fbfacbd7d73e851090afffddefed5423a3a3cfe07c8bc55faff3cff0fe8e8f3faff6ff157ebfcf3ffffffff0a9442400ffffffd4550c
  | 3, 3 => 0x1580f225000000002a80ffffffffffffffaa8554ebaaf392ff415affff53fd41ff03ffcffffffffffffffaa8554ebaaf31414080640c40a201002080281b516ff9e73e3bf0eff8fff0ce45003e850000ac029c00ec0023f3f3eff97f9beddfeffbeffaf
  | 3, 4 => 0xff9283ffea4d03fffeac53fff05c5c301f83743aa0500c300f0e8e8f3faff6ff157ebfcf3fffffe4a0fffa9340ffffab14fffc3d3cef3745e6df30bf9adf32befafbadfbbfbf6ee2ee6b6eeffe8e8fff81f22fd57ebfcfffc3fffffffffeb76bfffffffffffc
  | 3, 5 => 0xff9283ffea4d03fffeac53fff00000000b813400000000000f02828e3300522d110ab98d3303fafafdfe6fcefd77fbff7dff5ffffffea51090afff55ffad54024bfd056bfffd4ff507fc0fff3e8e8f3f81f22f157ebfcf3fc3fa3a3cfe07c8bc55faff3cff0f
  | 3, 6 => 0xfffffffffffffeaa1553aeabcd1514ff1e73e3bf4effafff4cefe9283feea4d03fffaac53fff11514fa144242bf0e778fb50080028415aef6f5000001002abcc01b5f00056cbf000054eb000317170c07e0dd0ea814030c03c35ffdff7fffffffae77cfbfafb
  | 3, 7 => 0x2c28eb340522d910bb98db303ffffffa944242bffffffff550cfafff3fafffff2aa0153a2abcc5c5c301f83743aa0500c300f03c3ceb7eefefdb30bb9adbbbfc00000449159940000000088a3babac0386307103c621c103cd7fffffffffffffaa8554ebaaf3
  | 3, 8 => 0xbe92837eea4d03fdfaac53fff05c48001f81340aa05000000f0fffffea51090affffffffd5430f4f7bcdf17fb7ec2fe6f7ccef0000015aef6f5000000002abccf0f3adfbbfbf6cc2ee6b6eeff280080200000000022001000124bfd056bfffd4ff507fc0fff3
  | 3, 9 => 0x6d7c0015b2fc000153ac000fb7b7fffe7febff5ffffffffcfff928fffea4d0ffffeac5ffff2fbffa89042422ff7efff6550cfffffea51090affffffffd54311514ff1ff3f7bf0e778fbf0fa17170c0740d40ea814030c0283fe5e3fffab743ffffabd7fffc
  | 3, 10 => 0x48aa09000000000089411514ff1e73e3bf1f779fbf1cababac0200000017deabc515433ebebcfebfdbfcfffaff3cffffc3c314c9ba1924cf446524cd400000f0000002b0000002b0000fffffffffffffeaa1553aeabcc0000056bbdbd400000000aaf3
  | 3, 11 => 0x92ff415affff53fd41ff03ffcd1514ff1e73e3ba08550eba0c292ff415affff53fd41ff03ffcd1514ff1e73e3bf0e778fbf0ca3c7dff3655f6ff30bbdbff32bc00b1a000168b6000044a2000392be415aefef53fd41be03ffcdb402fa940002b0085002b0000
  | 3, 12 => 0x92ff415affff53fd41ff03ffcffffffa944242bffffffff550c45453fc79cf8ee829d43ee832aa3a38de07c8b4557aff34ff0ffffffea51090affffffffd5430a0a38cc0148b4442ae634cc0f92ff415affff53fdebff53fffd1514ff7fffffff0e778fbfafb
  | 3, 13 => 0x17170c0500900ea814030c0003f2f3aff93f9b6ddfeefb6ffaf000001428c684000000002830bfffffa944242bffffffff550cfffffea51090affffffffd54335f5cff1e73e3bfff77bfbf5ca05000c0500000c0014000c0003ffffffffeb76bfffffffffffc
  | 3, 14 => 0xe8a8e3b00522d157ebbcd3743e5ffd357ffffd7ff557fc3fff3fffffffffffffeaa1553aeabcfa3a3cfe07c8bc55faff3cff0ffffffffffaddaeaa1553aeabc24bfd056bfffd4ff507fc0fff3c3c314c9ba1924cf446524cd435f5cff7ffbf7bfae778fbfafa
  | 3, 15 => 0x6d00bea50000ac02be00fc00311514ff1e77ebff0e778fbf0cbff9283ffea4d03fffeac53fff3a3a3cec0548bc55faff3cdd0ffffffea51090affffffffd5433a3a3cfe07c8bc55faff3cff0fd7d73fdffefdeeaa1543aeabca4bfd056bfffd4ff507fc0fff3
  | 4, 0 => 0xbabac0304106103c621c103497fffffffffffffffd57febfff3fffffffffaddaffffffffffff3fffffffffffffaa8554ebaaf3fffffffffffffeaa1553aeabcffffffffffffffaa8554ebaaf3006d7c0015b2fd55ebfffd543efafbacd9179b6ff7eefb6ddaf
  | 4, 1 => 0xe8e8f3f81f22f157ebfcf3fc3f070453266860931d119493340babac0386307103c621c103cd64bfd056bfffd4ff507fc0fff3ffffffffffffffff55ffafffce4bfd056bfffd4ff507fc0fff3fcfcfbb655e6fb77fbfefb76bfffff0ffffffd4ffffffd4ffff
  | 4, 2 => 0x186307100000000028c40000000000000506228105008fffffffffaddaffffffffffff3ff5eff9e73e3bfffffbfff5cee8e8f3f81f22f15741fca3fc0fa3a3cfe07c8bc55faff3cff0f3c3ceb3645e6db30bb9adb32bf0f084326e824833d119083350
  | 4, 3 => 0x17170c4feadd0ea814030c8bc000000000000000000000000003c3ceb3645e6db30bb9adb32bc00000000000000000000000003e3eeb3665e7db38bb9adb32fc5c5c301f83743aa0500c300f0e8e8f3f81f22f157ebfcf3fc3ffffffa94464afffffffff550d
  | 4, 4 => 0xe8e8f3f81f22f157ebfcf3fc3e4bfd056bfffd4ff507fc0fff3fffffea51090affffffffd5431b402fa940002b00af803f000c0000000000000155eaac51543001b5f00056cbf000054eb00036d00bea50000ac02be00fc00311514fa144242bf0e778fb5008
  | 4, 5 => 0x2c00aa2400008800ba00d800311514ff1e73e3ba08550eba0c22c2ceb3605e2db10bb9adb323ef3f3adf97f9b6dd7effb6ffaf17160807e0cd0aa814020803c3a3a3cfe2fcafc55faff3cff5f41001481000024020400240002eaeb0080000000a0004000000
  | 4, 6 => 0x3c3ceb3645e6db30bb9adb32bfa302cfe07883855fafb3cff0effffc3ffffff53ffffff53fffc5c5c301f83743aa0500c300f0babac0380302103c621c103c164bfd056bfffd4ff507fc0fff30000015aef6f5000000002abcdf4f3fedd179bfccafe6bfccaf
  | 4, 7 => 0x155eaac5154300000000014894000000000003e8e8f3f81f22f157ebfcf3fc3f0f0c5326e864933d119493350e8e8f3f81f22f157ebfcf3fc3fa7a3dfe47c8bd55fbff3dff0fc3c300c9ba1900cf446500cd43a3a3cfe07c8bc55faff3cff0f
  | 4, 8 => 0x7d7dfff7ddfeffb2bfdbffb3bd55f5ff5f77fbffce77efbfcebffffffb755f6feaa1553ae228db402fa940002b00af803f000cfffffffffffffeaa1553aeabcffffffffffffffaa8554ebaaf3006d7c0015b2fc000153ac000ffffffa944242bffffffff550c
  | 4, 9 => 0x7d55bff7dcfceff3bfebfff3bbfffffffffffffffffffffffffff9283ffea4d03eb9ca043ebe1f5f7fedd57dbffceffeffdcafc5ed7fdf9ffaffd7ddffefff2da1a3cfc0748bc54eafe3cfc0f7d7dfea51090aff3bffbfd5033ff5efffffbf7bfffffbfffffe
  | 4, 10 => 0xffffffe79cf8efeb9df3efc32b0f0c5326e8649228110492250ececfbfe1fe2fb57fbfefbfe3f5ffdff7fffffffff77ffbfffbfcfcfbfc1fa2fb77fbfefbfc3fffffffffffffffffffffffffffffffff7ddfefffffffffff7bfffffffffffffffae77cfbfafb
  | 4, 11 => 0xffffebffffffdbffffffdbfffe4a48056ba9340aa000000aaf0ffffffffffffffffffffffffffffffffffffffffeeffefffeff7c7cfbf65de6fb73bbfafbf2bfff5efffffbf7bfae778fbfafaed8083ff8a4803d7feac53ff33ffffffffffffffae77cfbfafb
  | 4, 12 => 0xe8e8f3f81f22f14389f0e3e82e4bfd056bfffd4ee0076c0eef3fafff3f81fb2f3ffebfff3fc3fb7a3cffe7dabcf5ffff3cffcf6d6dfff79dfaffd3bffbfff33df4f3afdf37bb6fcefeeb6fcefffffffe79cf8efffffffffd739050453066060930c118493040
  | 4, 13 => 0xfffffffffffffffffffffffffffe4a0fffa9340ffd52b00fff0fffffffffffffffffffffffffeea4a00e1881400f1883040f34fafff3fafffff3ff41ffa3ffcfffff0fffeb740ffffffd4fffcffffffffffffffffffffffffffff5efffffbf7baa8550ebaaf2
  | 4, 14 => 0xfffffffffffffffffffffffffe4a48000000000ff502b005500fdfdffffdffefff7ffffffffbf4bfdcf6bffffcfff27ff8fffbffffffb755f6ffffffffff76bfa3a3cfe07c8bc44aaf63cee0f80e841581f225000015002a80df4420fdf21300fcefaa14fcec
  | 4, 15 => 0x96ff6b5effffdbfdd9ffcbffec41f5054b77f94fc407ec0fce3fffffffffefdeffffffffffffbffff0ffffffd4ffd57fc0fff3fffffffffffffffffffffffffffefbaedd179b6ffffefb6ddafffffffffffffffbabfdbffbbfffffffffffffffffffffffffff
  | 5, 0 => 0x92ff411255f653fd41ff03768fffffffffffffffae77cfbfafbffffffb755f6ffffffffff76bdf5f7ffdf77fbfa88554eba8e3edc5bfff9ef8efd7ffefffff3afbffacd957db6ff7efff6ddafffffffffffffffffffffffffffffebcfffe9368ffffff3cfffc
  | 5, 1 => 0xffffffa714f0efffffffff563bfffffffffffffffffffffffffd7ff7e851090afffddffed5423a3b7cfea7febcf5fafffcffcffffffffffffffffffffffffffffffffa944242bfae77cfb5008ffffffff5ff6fffffffffffebffffffffffffffffffffffffff
  | 5, 2 => 0xffbeebffeacd8bffffbedbfff3fe4a0edd01100ffffab14ddac3c7deb76ddfedbf1bbfbdbf3bffffbefffffbfeffffffbeffffffffffe79cf8efffffffffd73bffffffffffffffffffffffffffffffffffffffffffffffffffff3e3cff97d9bcddfeff3cffaf
  | 5, 3 => 0xfffffffd1a90affffffffffc324bfd050a73e10ff507fc0f5c2ffffffffffffffffddffefffeffffffffffffffffffffffffff82c30048ba1900cd406500cd43ff4acffff9b78fffffb3cfffefcfcfbfe5fe6fa221152aaaa8ce0e300c1041840c0886040c25
  | 5, 4 => 0xffffffffffffffbabfdbffbbffffffffffffffffac57cebfaf392ba40186307103c401c003cc7ffffcfffffffcfffffffcffffd7ff43dfffff53ffddff43ffeefbffadfbffff6ff547fe2fff3ededffff9ffaffc39df3efeb2ffefbafffbfbf6ffffefb6ffff
  | 5, 5 => 0x7d7dffe79cf8eff3bffbffd33aa2a300e00c084051887040f05ffffffffffffffba15dbafbbcffe5aafffbbb72ffffebb6fffe92ff41581fb253fd41ff03fc0ffffffffffffffeaa774fbeafbff9282a5000002aa1400000003f3f3eff97f9beccaef6beeeaf
  | 5, 6 => 0xfcfcfbfe5fe6fb77fbfefbfebfff5e0ffffbf50fffffbd4fffee8e8f2a01000a0020150a00003fffffffffffffffffffffffffc3c31481101024cf4465244403fe4a0fffa9340eeafa214eefcc38200c9aa0900cf442400cd42fbffadfbffff6ff7efff6ffff
  | 5, 7 => 0xededffff9ffafe821553aeab0efbffadfbffff6ee2ef6f6eeffff9283fd0a0003fffeac53fc33e3f3cfe97f9bcddfaffbcffafffffffb755f6ffbabfdbff32bfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 5, 8 => 0xffffffe79cf8eeaa1553ae830a03b5056a7fe94f5507fc0ffc392ff415afadd03fd41ff03ffc24bfd000042400aa0054c00000d7ff7fc79cf8efffddffefd72bfffffa944242beeaff6ff440cffffffe798d8afffffffffd733fffffffe7febfffffffffffcf
  | 5, 9 => 0xffffffffffffffbabfdbffbbfffffffffffffffffffffffffffffffffffffffffffffffffffffa2020fe02800000800000aa00ffffffe51cb0efffffffffd439f5f7ffdf77fbff8e77cfbf8ebfefffbfefffffbfffbfffbffffffebcff47c8bcffffff3cff0f
  | 5, 10 => 0x3fefbafffbfbf6eeafe6b6eefffffffffffffffffffffffffffffffffedd4352bffffffffddac
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 102 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 102 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 723 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 723 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 723 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 723 then wireAt i else 0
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
  | 6 => 11
  | 7 => 256
  | 8 => 175
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xc3d6a785a0e078008cf2538770614fc6635dd4a25b5add8753b484b44e6cd2733244a273238466da17cdd2d6
  | 7, 0 => 0x3c5a87423b7ba0d23a13611739b588833976f41c3926d0fb3757743e36fff84636e9b4de34169700341521d832f7a62632607e9c31e4291430fdb59830cc821c2e51cea52dc2dfc42dc2b55f2db8c1c32d3c4e342cb24ee02bb7946e2ba14e5f28d8faf32898237227b71d7427658a0527531fb92616ccf425b09a1424e08d7223d66c0123981680220049b521aab8b820e552501f88a60e1c9b82401c70dd7c18780cfb16d9da461677a17613a9910b12344f2211ed677b0f3ad1d20f352e630c7697f70ae507220ac65b25091783d6080d9ecc07c4f17b074f5184060a6a3f0508f76c04f27c6e04bc78390469870f039d8bc802dd72760285c8da00fe0bba
  | 7, 1 => 0x7966c62c78273e6276e2be9a758fe13d744b2fc6740f8717722f1a6071b9222870c409cc7050e3036cd6c8606b56c2126a77f3216a7398016889e0736770f19466dbb40164b2fce3640b0b2163e67dd563e0daa362ccf2c460fd27c85fc444005f0aed525e542e935d8b50955d2738d75b4549cd5b2b97465b2597be5aa9b19959b50b9858ff5b21583bc269545d04a753877f1851b27c0b51234980508cb8124fee32ef4f794c924f29e0d14f10b6a24d599d444d51dbb64bf172314be2eb4c4a1cc89e49632c64487a7262471f02be44b8afa1449cab7f43c02be143865724421dfd1941c9edef411cef863fa462ac3f22e9563e06d4c33d459d153c7aba58
  | 7, 2 => 0xb44b4698b398956eb34a013ab2d3af00b28eac9cb288bb04b1bad7c1af18598aae42d19aada54cd5ac013418aaa477dfaa2adcf2a9430d46a890d603a84c7657a7d3d57ba7732e94a6daaecca5d11986a49e2640a46037bda257c8cfa11191f4a00a0aa49ee8402f9ec525f09e2165459d693aad99cf7a309845fb4397acbdb19751a6df973c8cc797033c9d96dbb83896d95f659066cae3901edd428eac1c1c8d6196138c5bedf68a6c67b389a815928955c375887a3a62846045eb8422344c82bdd06b8146080f8114bdd57f34ac6f7f16c98d7e1a41d17ddf8e827d6d98b07c7c8b577c35fc257b694c667b3c6fc47b31f1ee7b2df68d7a7d515179f6d084
  | 7, 3 => 0xffa51c9eff17005dfe2600bafcef2995fba17b77fb762a92fb48ea22f88b93dff72cb833f6bc8ae0f5aa601df53ae9b1f494334ef477ebd1f323f456f2eaf353f29d48ebf0efa983efc8a02feb5b6847eab87239ea27aeb4e74e6f55e5fdd998e59e1bbbe3d1af63e3b16424e2989782e11b01c6e0183b01df9f142bdf752a01df1e4874debad3e1dd85be9cdc3ecb7bdc2f9540dc1e7956db126aabdaeafa2fdac79d07d7c9d0fdd70629ebd5f63ab4d53a5323ceb9b6ddcdb5eb8acd12eb77ccf611f9cc76e58bc9c41893c62dc337c4a68e92c3de79fcc11c134cc03691f8bf9f569dbe31eb63bd3559e1bc6a13d8b98de3f4b73af671b5c738d6b5c72fce
  | 8, 0 => 0x60e283725d9313835985c237586cdc5d57071c3855eec6f455ca6f1f53064a7250a5f51e4b68370a4999d4f8493fdda94732c7a146710d204518904744bce07c4127055141063c8740c7e7073f2081f13ef803273ebff62d3d4653de3cecc752378e462f375cae673674907335758c3a353ad8eb343d60ba31cd2cc22f2a78582dbc729b29d9da5e298a64c9281f5435264ef7d724ebbc0223ba19b02337f35b1aea0a4d1a017ca41795e897166637bb15d5932113753dcd1207000811f56dd8113370610fccaf800f3fa5900ebc67fb0dd52f760c0d30c809cffd82089092cb0833f081074f616d053879fc04d9263802aad2c502364b0c00e490f200e34df1
  | 8, 1 => 0xbd803bb0bb57e24fb8d96746b8c5c946b87c35b6b2f317fab1c03c6db074c118aec60e88ad5b52d7ad2b887faa179779a390573ea31aba409f1e214a9ea809f79db428559d88b8ae9c2db8489b53d3019a2e810c96d0746a95cf9faa95a5e40293ed392e92e93b1e9222e7708ed83cbc8e6174548dbb17a38d6ad0bf8d4cfa1f8cbc55858c564a1f8a5c0031878bfb7786ca8c498552cf17847d64f584515c6283f51b858162dfe37e6dab6a7df89e587d7af2fe7b9511f577e7dc9d77cb5356769239d8762e800a7583527674c2d76b74b531aa748f851c73f5bfea73ce2ab66ffad12e6fdeeb236be756ea687be4eb6673a3f364fe0ced62c0d36d61ea5a3f
  | 8, 2 => 0xff4ee851fbb07c3ffad91c3efa8ae9a3f9cf5244f98822def60d202bf4d53b27f4062968f3b5d1abf3481209f27bd459f11ca230f110d2ecf0ec9208f08bbb4af023cf4bed407379eb937f53ea6b2033ea52f08fe6c5ad87e682d354e04b7191def13f23dd4e61d9dbe4cf51d9ce1a0cd8a178c2d85ec19bd3803890d2cc32a8d12c9509cfa4eee7cf539ec1cd087d4bcbf8a2e1cad798a1c7b2b977c6961c3bc28895cfc2838668c23db30dc11ea7c2bf932072bf203be4beaa9bed
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0xc8100c8100c8100c8100c8100c8100c8100c8100c8100c8100c8100
  | 7, 0 => 0x100000000000000000000000010000100000000000000100000000010000000001000000000000001000010000100000000000000000000000000000100000000000000000001000010000100000
  | 7, 1 => 0x100001000000000100000000010000100000000010000000000000010000100000000010000100001000010000000000000010000100001
  | 7, 2 => 0xc81000000100001000010000100001000000000100001000010000100000000010000100000000000000100001000010000000001000010000000000000010000100000000010000100000
  | 7, 3 => 0x100001000010000000001000010000000001000000000000000000010000100001000000000100001000000000100001000000000000000000000000000000000010000000001000000000100001
  | 7, 4 => 0x1000010000000001000010000100001000000000000001000000000000000000010000000000000010000000000000010000100000000000000000001000010000100000c8100000000000100001
  | 7, 5 => 0x100001000010000100001000010000000000000010000100001000010000100001000000000100001000000000100000000010000100001000000000100000000000000000000000010000100000
  | 7, 6 => 0x100000000010000000001000000000000000000000000000000000010000100000000010000100000000010000100000000010000100001000000000000000000010000100000000000000100001
  | 7, 7 => 0x1000010000000001000000000000001000010000100001000010000000000000010000000001000000000100000000010000000001000010000100000c81000000000001000010000000000
  | 8, 0 => 0x1000000000100001000000000000001000000000000000000010000100001000010000100001000000000100000000010000100001000000000100001000010000000000
  | 8, 1 => 0x10000000001000000000100000000000000100000000010000100001000000000000001000000000000001000000000100001000010000100000000000000000000000010000000001
  | 8, 2 => 0x100000000000000000000000010000100001000000000100000000010000000001000000000000001000010000000001000000000000000000010000000000000000000000001
  | 8, 3 => 0x100001000010000000001000000000000001000000000000000000010000100000000010000100000000010000100000000010000000000000010000100000000000000100000000010000100000
  | 8, 4 => 0x10000100000000000000000001000000000000001000000000000000000010000100001000010000100000000010000100000000010000000001000000000100001000010000000000
  | 8, 5 => 0x10000100001000010000100001000010000000000000000000100000000010000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 7 s ws hint
  | 1 => checkCutEntry dom_125 roots_125 7 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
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
private theorem z6_224 : ∀ i, 224 ≤ i → i < 234 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 224 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 234 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split (range_split z6_112 z6_128) (range_split z6_144 z6_160)) (range_split (range_split z6_176 z6_192) (range_split z6_208 z6_224))))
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1504 : ∀ i, 1504 ≤ i → i < 1517 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 1504 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1517 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 (range_split z7_192 z7_208)) (range_split z7_224 (range_split z7_240 z7_256))) (range_split (range_split z7_272 (range_split z7_288 z7_304)) (range_split z7_320 (range_split z7_336 z7_352))))) (range_split (range_split (range_split (range_split z7_368 (range_split z7_384 z7_400)) (range_split z7_416 (range_split z7_432 z7_448))) (range_split (range_split z7_464 (range_split z7_480 z7_496)) (range_split z7_512 (range_split z7_528 z7_544)))) (range_split (range_split (range_split z7_560 (range_split z7_576 z7_592)) (range_split z7_608 (range_split z7_624 z7_640))) (range_split (range_split z7_656 (range_split z7_672 z7_688)) (range_split z7_704 (range_split z7_720 z7_736)))))) (range_split (range_split (range_split (range_split (range_split z7_752 (range_split z7_768 z7_784)) (range_split z7_800 (range_split z7_816 z7_832))) (range_split (range_split z7_848 (range_split z7_864 z7_880)) (range_split z7_896 (range_split z7_912 z7_928)))) (range_split (range_split (range_split z7_944 (range_split z7_960 z7_976)) (range_split z7_992 (range_split z7_1008 z7_1024))) (range_split (range_split z7_1040 (range_split z7_1056 z7_1072)) (range_split z7_1088 (range_split z7_1104 z7_1120))))) (range_split (range_split (range_split (range_split z7_1136 (range_split z7_1152 z7_1168)) (range_split z7_1184 (range_split z7_1200 z7_1216))) (range_split (range_split z7_1232 (range_split z7_1248 z7_1264)) (range_split z7_1280 (range_split z7_1296 z7_1312)))) (range_split (range_split (range_split z7_1328 (range_split z7_1344 z7_1360)) (range_split z7_1376 (range_split z7_1392 z7_1408))) (range_split (range_split z7_1424 (range_split z7_1440 z7_1456)) (range_split z7_1472 (range_split z7_1488 z7_1504)))))))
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
private theorem z8_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1120 : ∀ i, 1120 ≤ i → i < 1130 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 10 1120 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 1130 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112))) (range_split (range_split (range_split z8_128 z8_144) (range_split z8_160 z8_176)) (range_split (range_split z8_192 z8_208) (range_split z8_224 (range_split z8_240 z8_256))))) (range_split (range_split (range_split (range_split z8_272 z8_288) (range_split z8_304 z8_320)) (range_split (range_split z8_336 z8_352) (range_split z8_368 (range_split z8_384 z8_400)))) (range_split (range_split (range_split z8_416 z8_432) (range_split z8_448 z8_464)) (range_split (range_split z8_480 z8_496) (range_split z8_512 (range_split z8_528 z8_544)))))) (range_split (range_split (range_split (range_split (range_split z8_560 z8_576) (range_split z8_592 z8_608)) (range_split (range_split z8_624 z8_640) (range_split z8_656 (range_split z8_672 z8_688)))) (range_split (range_split (range_split z8_704 z8_720) (range_split z8_736 z8_752)) (range_split (range_split z8_768 z8_784) (range_split z8_800 (range_split z8_816 z8_832))))) (range_split (range_split (range_split (range_split z8_848 z8_864) (range_split z8_880 z8_896)) (range_split (range_split z8_912 z8_928) (range_split z8_944 (range_split z8_960 z8_976)))) (range_split (range_split (range_split z8_992 z8_1008) (range_split z8_1024 z8_1040)) (range_split (range_split z8_1056 z8_1072) (range_split z8_1088 (range_split z8_1104 z8_1120)))))))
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

def target (x : Fin 7 → Bool) : Bool := (340183323873898814715368028372882948096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [3, 9]⟩, ⟨.or, [3, 0]⟩, ⟨.and, [4, 11]⟩, ⟨.and, [2, 12]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [5, 15]⟩, ⟨.or, [10, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_100741__k11_aux

theorem PEqualNP.Outside.V_meta_100741__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340183323873898814715368028372882948096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340183323873898814715368028372882948096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_100741__k11_aux.upper, PEqualNP.Outside.V_meta_100741__k11_aux.lower⟩
