import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_100454__k11_aux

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

def dom_120 : Nat := 0x1010101010101010101010101010101
def goal_120 : Nat := 0xffffffffff000000ff00000000000000ffffffffff000000ff00000000000000
def roots_120 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffffffffffcc0000ff00000000000000ffffffffffcc0000ff00000000000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xffffffffff00f000ff00000000000000ffffffffff00f000ff00000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xffffffffcccc0000a0a0000000000000ffffffffcccc0000a0a0000000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffffffff00f000ffa0000000000000ffffffffff00f000ffa0000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffffffffccf000ff00000000000000ffffffffffccf000ff00000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffffffccf000ffa0000000000000ffffffffffccf000ffa0000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_120
def pairsG : List (Nat × Nat) := [(24, 56), (24, 88), (32, 96), (40, 56), (40, 104), (48, 56), (48, 112), (64, 96), (72, 88), (72, 104), (80, 88), (80, 112)]
def r1sG : List Nat := [24, 24, 32, 40, 40, 48, 48, 64, 72, 72, 80, 80]
def r2sG : List Nat := [56, 88, 96, 56, 104, 56, 112, 96, 88, 104, 88, 112]
def mpG : Nat := 0xfff
def pool6G : List Nat := [79337044326496]
def xsM : List Nat := roots_120.map (· &&& dom_120)
def goalM : Nat := goal_120 &&& dom_120
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x6f7a5f78
  | 4, 0 => 0x3ba6780b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x10100000101000001010000010100008000800080008000800080008000804040404000000000404040400000002000000020000000200000002000001010101010101010000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x5184
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 121 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_120 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_120 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_120 == dom_120) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_120 goalM u ys) : RunD dom_120 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_120 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

namespace S_122
def pairsG : List (Nat × Nat) := [(18, 82), (24, 56), (24, 88), (26, 58), (26, 90), (32, 96), (34, 98), (40, 56), (40, 104), (42, 58), (42, 106), (48, 56), (48, 112), (50, 58), (50, 114), (64, 96), (66, 82), (66, 98), (72, 88), (72, 104), (74, 90), (74, 106), (80, 82), (80, 88), (80, 112)]
def r1sG : List Nat := [18, 24, 24, 26, 26, 32, 34, 40, 40, 42, 42, 48, 48, 50, 50, 64, 66, 66, 72, 72, 74, 74, 80, 80, 80]
def r2sG : List Nat := [82, 56, 88, 58, 90, 96, 98, 56, 104, 58, 106, 56, 112, 58, 114, 96, 82, 98, 88, 104, 90, 106, 82, 88, 112]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [81544690677856, 55088598507576, 81579317157970, 88073443620952, 46292404428856, 79337075921504]
def xsM : List Nat := roots_122.map (· &&& dom_122)
def goalM : Nat := goal_122 &&& dom_122
def NN : Nat → Nat
  | 4 => 1
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x8a981bb
  | 5, 0 => 0xefd8dc5fa7ce9e4495745bd494313c4089219d1864925a5d24ac2c94
  | 6, 0 => 0x53eefe43
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa080a080a080a080a080a080a080a0941400001414000014140000141400020202020202020202020202020202020050005000500050005000500050005a0a0a0a000000000a0a0a0a0000000141000001410000014100000141000028002800280028002800280028002805050505050505050000000000000000
  | 0, 1 => 0x5000000050000000500000005000000a0a0a0a080808080a0a0a0a0808080800000001414141400000000141414140000000000000002828282828282828000505000005050000050500000505
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x36c505b36105615a05936155315805367105365405
  | 6, 0, 0 => 0x361505
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 123 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1fb3eff01e07c66ccb3c3f861003ff0001807c780f3dff8000
  | 0, 1 => 0x1e19bffcffe007c00fffe3f87e0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7fb7eff55ea7ce6ccb343d061957ff5355aa7d785f3dffd575
  | 0, 1 => 0x942a9ebdfffdb5400540055142a8560
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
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
  | 4 => 1
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf40aacc1
  | 5, 0 => 0xc2a576ec53eefe433175902120cea5fc
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x40100
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_120 roots_120 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 19 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_122 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_122 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_122 goalM u ys) : RunD dom_122 goalM u (ori ys) := h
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
  scr dom_122 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_122 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_122 roots_122 goal_122 7 := by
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

theorem low_122 : Lower dom_122 roots_122 goal_122 7 := S_122.noCircuit

def isoMv_124 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_124 : Lower dom_124 roots_124 goal_124 7 :=
  lower_iso isoMv_124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122

namespace S_119
def pairsG : List (Nat × Nat) := [(18, 82), (19, 83), (21, 53), (22, 86), (23, 55), (23, 87), (32, 96), (33, 97), (34, 98), (35, 99), (36, 100), (37, 53), (37, 101), (38, 102), (39, 55), (39, 103), (48, 112), (49, 53), (49, 113), (50, 114), (51, 55), (51, 115), (52, 53), (52, 116), (54, 55), (54, 118), (64, 96), (65, 97), (66, 82), (66, 98), (67, 83), (67, 99), (68, 100), (69, 101), (70, 86), (70, 102), (71, 87), (71, 103), (80, 82), (80, 112), (81, 83), (81, 113), (84, 86), (84, 116), (85, 87), (85, 117)]
def r1sG : List Nat := [18, 19, 21, 22, 23, 23, 32, 33, 34, 35, 36, 37, 37, 38, 39, 39, 48, 49, 49, 50, 51, 51, 52, 52, 54, 54, 64, 65, 66, 66, 67, 67, 68, 69, 70, 70, 71, 71, 80, 80, 81, 81, 84, 84, 85, 85]
def r2sG : List Nat := [82, 83, 53, 86, 55, 87, 96, 97, 98, 99, 100, 53, 101, 102, 55, 103, 112, 53, 113, 114, 55, 115, 53, 116, 55, 118, 96, 97, 82, 98, 83, 99, 100, 101, 86, 102, 87, 103, 82, 112, 83, 113, 86, 116, 87, 117]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [78233218667104, 78164767629394, 42980934311989]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x254f94a3
  | 6, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f000f000f000f000f000f000f0aa00aa00aa00aa00aa00aa00aa00aaff00ff0000000000ff00ff00000000ff000000ff000000ff000000ff0000cc00cc00cc00cc00cc00cc00cc00cca000a000a000a000a000a000a000a0ff00ff00ff00ff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x23ca86
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 120 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3c3f03c0fc3ccccb20db6ad800003ffffc0ff000ffc00fc03cf338e33bc0c8000360d3ffffc000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3c3f03d2fc3ccccb25db6adaaabafffffd4ff514ffd20fd57cf338e33bc0c8054b60d3ffffeadb7eb
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 46 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 46 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_119 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_119 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_119 == dom_119) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_119 goalM u ys) : RunD dom_119 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_119 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_119 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_119 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_119 roots_119 goal_119 7 := by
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

theorem low_119 : Lower dom_119 roots_119 goal_119 7 := S_119.noCircuit

namespace S_125
def pairsG : List (Nat × Nat) := [(12, 76), (13, 77), (21, 53), (24, 56), (24, 88), (25, 57), (25, 89), (28, 60), (28, 92), (29, 61), (29, 93), (32, 96), (33, 97), (36, 100), (37, 53), (37, 101), (40, 56), (40, 104), (41, 57), (41, 105), (44, 60), (44, 108), (45, 61), (45, 109), (48, 56), (48, 112), (49, 53), (49, 57), (49, 113), (52, 53), (52, 60), (52, 116), (64, 96), (65, 97), (68, 76), (68, 100), (69, 77), (69, 101), (72, 76), (72, 88), (72, 104), (73, 77), (73, 89), (73, 105), (80, 88), (80, 112), (81, 89), (81, 113), (84, 92), (84, 116), (85, 93), (85, 117)]
def r1sG : List Nat := [12, 13, 21, 24, 24, 25, 25, 28, 28, 29, 29, 32, 33, 36, 37, 37, 40, 40, 41, 41, 44, 44, 45, 45, 48, 48, 49, 49, 49, 52, 52, 52, 64, 65, 68, 68, 69, 69, 72, 72, 72, 73, 73, 73, 80, 80, 81, 81, 84, 84, 85, 85]
def r2sG : List Nat := [76, 77, 53, 56, 88, 57, 89, 60, 92, 61, 93, 96, 97, 100, 53, 101, 56, 104, 57, 105, 60, 108, 61, 109, 56, 112, 53, 57, 113, 53, 60, 116, 96, 97, 76, 100, 77, 101, 76, 88, 104, 77, 89, 105, 88, 112, 89, 113, 92, 116, 93, 117]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [93652253423712, 80630246619212, 54001853554741, 80389661548632, 54002053368888, 93652587667532, 80458447937612, 49603807830072, 80389662849112]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 5 => 19
  | 6 => 62
  | 7 => 27
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xff7ce285f72cfdefde36fb95d6fdc698d56d8f54d0d828cebe07c43eb2b8f789a663d73c7d999eb47b31981975a01cb76e17243b5319f99e32eac24721aca30519b321081791ba4f00bd1eae
  | 6, 0 => 0xfbe9fb57f684b93ef67356c6e863d3c4e04a872ddad52ea2d7ca5fdad0bfe6c2cc8fa5d9cae32824bdc46414b5cae217b4552c65b3e63dffb1657212ac5baa68ab643628a58da79fa418ba4d9ed4e4ef9d952cbd959baac089d5874f85f13fbb8338156981c1113881aa9b917df7bdbe7451403e736902b5731587a7721b09457151dd386fd08d8f6ea831c66b6a8dd46b67b74769a64ff8663b838f5cc76fa45b719aa5520262f64419f04b3beb15943b42634e34ca3c1f34311f753312b03130aaa9962c07dfb32b192e3424a8426a2253daa81835ab3a1818d50e0f7abb9808930b1b062260c705e6eda103616de7026af8bf00cc62f9
  | 7, 0 => 0xf36265a2f0d71c25f0619e8fd61221bdce189fc0cdd223a0cccb0285bcf88b7eab927ca7a916c3b2a3933c6aa22344f890b8d5e98b6345508b1f343282fe925773bf584e7225d74b68cbee9b66f7d17c62c57de85588ceb14962669d459f7b623012a4f720e0c8c413fcf838
  | 8, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c0c0c0c0c080808080808080833333333000000003333333300000000cccc0000cccc0000cc880000cc8800033220000332200003322000033220000cc00cc00cc00cc00cc00cc00cc00cc03030303030303030303030303030303000000000cccccccc00000000cccccccf3333333333333330000000000000000
  | 0, 1 => 0xcc000000cc000000cc000000cc0000030303000303030003030300030303000888888888888888888888888888888880000000000000003333333333333333c080c080c080c080c080c080c080c08003300330033003300330033003300330000cccc0000cccc0000cccc0000cccf3330000333300003333000033330000
  | 0, 2 => 0xcccccccc0000000088888888000000033223322000000003322332200000000cccc0000cccc0000cccc00000000000333333330000000033223322000000000044cccc0044cccc0044cccc0044ccce02020203030303020202020303030308080c0c08080c0c08080c0c08080c0c03030303030303030303030303030303
  | 0, 3 => 0xcccccccc0000000000000000000000000000000000000001111111111111111cccccccccccccccccc00cc00cc00cc033003300330033000000000000000000cccccccccccc0000cccc0000cccc0003322332233223322332233223322332288888888cccccccc88888888ccccccce2223333222233332222333322223333
  | 0, 4 => 0xcccc000000000000cccc0000000000033333030333330303030303030303030cccccccccccccccc888888888888888b3333333333333333322332233223322cccccccc88888888888888888888888b3003300330033003300000033000000cccccccccc00cc0000000000000000033333333333333333333333300000000
  | 0, 5 => 0xcc888888cc888888cc888888cc88888b3330000333300002222000022220000ccc0c0c0ccc0c0c0ccc0c0c0ccc0c0c33330000330000003333000033000000cccccccc00000000cccc0000000000033332222333322222222222222222222cc00c000cc00c000cc00c000cc00c0033333333333300003333333333330000
  | 0, 6 => 0xcc88cc88cc88cc88888888888888888b3333333330033003300330033003300cc00cc00cc00cc00cc00cc00000000033300000333000003330000033300000004400440044004400440044004400473333333330033003333333333003300cc00cc0000000000cc00cc00000000033303330303030303330333030303030
  | 0, 7 => 0xccccc0c0ccccc0c0ccccc0c0ccccc0c33333333303030303333333330303030ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc33223322222222223322332222222222ccccccccc0c0c0c0c0c0c0c0c0c0c0c33333333333333333333000033330000cccc0000cccc000000000000000000033333300333333003333330033333300
  | 0, 8 => 0x33333333333333333030303030303030
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xc2038a00a181822601440324040286080850050c0c88900a182032001430316240286080c5805100c58100a1878e1a014606100c5a86102c50050c0c38900a20187020143050608028406080805
  | 5, 0, 1 => 0x20a0304014606100c3a8c0c101825
  | 6, 0, 0 => 0xc201821a85831a060848060c6820304019008060869f61068182020183080608f0060c20e821a71831b060868060c0c11812018006100c3805181841a06098403046408060c20182300183080608b8060c20b030401831506086806
  | 6, 0, 1 => 0x18184021a2983085a0c68060cb01821a01842b060868060c20182540183085208680600184031601430804945006509c1821a0183080698680618184031a418308069480060c2120304018308060918060c206901401830844086806
  | 6, 0, 2 => 0xc21b021a018403049408060c21a821a018308340c58060cd01821a018308060998060c0868a120184021a2808061818403049583031a4048060c2020304019908620868060c218031a0184031a4008060c217830401830806097006
  | 6, 0, 3 => 0xc2018232018006080c10050c21e03040183083408500606086890201830806ec68060ce81821ae58308340c80060ce07821a0183080694380618181821a258608060868160c0c125120183080609b806
  | 7, 0, 0 => 0x1840304940306100c7821a01c006100868a00c18403043408075018403043403800c2018d20019f06100c10d00e18403043401f70c21e8304340386100c10d1201d006100c10d00e18403043403970c201821a00e386100d8821a01c006106818200cc830806086807
  | 7, 0, 1 => 0x610741821a01c3084e0c10d00e19d080608680700181821a240300100c10d02018338100c10d00e1840304345007181840304340380181840304358308070010d00e19f8806086807
  | 8, 0, 0 => 0x30806086806
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 39
  | 6 => 46
  | 7 => 53
  | 8 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf003c00c0c60600000fffff800ff0001c0007fccc0001c0007fc00fc000ff07fbf003ce0f0e787fffff000007fffffff00000000
  | 0, 1 => 0x7f8f0000e0f00787cce321cccd66600000ffffffffc003000f0c787ff03fff00f80400fff00fff803ff000ff0007fc
  | 0, 2 => 0x1cccd000000001cffd000ff000ff000000000001cffd00033fffe3fff803f003c00c0c787c003c00f0e6070ffc31f0f1878
  | 0, 3 => 0xe3332999fffff00ff07fb00fc000000000ff000ff0007fcccff21cffd7fffffff1cccd7ffccfff1cfffe67
  | 0, 4 => 0xff000000ff03ce0f0e787fffff1cccd666fffff1cffd7ffcce321cccd66600fc0000007f800fc000000000ffffffffff800
  | 0, 5 => 0xcce321cccd7feff0001c000664f003ce0f0e7ff00000ff0007f800000ff000000ffe321cccd6660000000f007fbff000fffffffc
  | 0, 6 => 0xccff21cccd66600fc000ff07fb00fc000ff0000f0000e00007fc3300de300280000fc0fffffffb0000000ff0000f003ce0ffe787
  | 0, 7 => 0xff03cfff0e7fff003cffffff87f0ffce0ffe7ffcce321cffd666f003ce0f0e787fffffff0007fcff00000000000fffc0ffff07ff
  | 0, 8 => 0xfffffe0f0e787
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf027ca4e0e707aa92bfffffaacff480ff5547fcdd4807d5547fc55fd449ff07fbf027ce4f0e787556d400000553fffff92aabd53
  | 0, 1 => 0x55480495507f8f0254e4f04787cce323cccd666000006d5542acd027464f0c787aa02bb600f80400b7f00aab803ff480ff5547fc
  | 0, 2 => 0xaa92bbeeefa24889227dffd2acff480ff5547fcaa92bfffffaac22b7f82aab803d027424c0c707c027c24e0e6070fd831b0f1878
  | 0, 3 => 0xaa92b92aab8000000041110088fffffdbffbffb55fd400aa0553ffdabfffffffcddff67dffd7ffddef63cccd777ccf7f3ceefe67
  | 0, 4 => 0xaa000ff5542acff6fcf6f0e7d7fffffbeeeff77fffffffffffffeef3bbeeefe6655fd449ff07fbfffff92aabd53fffffffffffff
  | 0, 5 => 0xddeb27dddd7feff480be444774f56fcedf5e7ffff480ff5547fcaa92bfffffaacffeb2beccd776556d449f507fbffdabfffffffc
  | 0, 6 => 0xddff63ceed777fffffdbffbffb55fd449ff07fbf5480ed5547fc2200982002800fffffffffffff0090049ff02a8f0b7cedffe7af
  | 0, 7 => 0xff6fcfff5e7fffab7fffffffaff5ffcedffe7ffccf327dffd6eefab7ff6faff87fffffffffffffff48092000550fffd4ffff47ff
  | 0, 8 => 0xffffff6faffd7
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 65 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 65 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 65 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 65 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 10
  | 6 => 48
  | 7 => 21
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfc367617f684b93ec69fc35ea087101c6e99d7ee6640203462654537209632ac07eac548020dc463
  | 6, 0 => 0xfeaf2b45fa0dd59ef56a379ce269e89cdc29082cdbd7da04c3e03a50c3c59946c104253fbff9652cbcc574f4bbf9d0d5b90aa342b59ad30ab598b56bb4cbf2f7a843ace6a61cd310a455e3d39ff5a5989cc79a9796848029954d41449245cfde8dcf15677d9a8d12765548d2721698876fc6b7e66f59a2025eb15bd059add75b46e1023444bcb20b401373de3cc3300e349c0543345f24ad3178ef1d251607302034d4b71a3d0cf512a98a231282103b0ea60ebf0b3484ef06a8ad4204958a0f
  | 7, 0 => 0xfe062aa8f476c5d5f2c48082d19c27b9c3e03a50bdf27411aed23dd2aa938d879b78a8689041d7e28bf79fb687b8ef6b7f48a6dc5d899d4950560ced3979f2f7328aca9e2b929a811a9e14f319fc30e90fb02c82
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x200800008410100000000000000000020080000000000000000000000002884090080000000
  | 6, 0 => 0x200000004000108080000000000000000004840400000008001210100024202000000000003080800061010000c20200000000000108080000000000000020002840400408808000e101001082020000000000000000000000000000002000484040000000800000010018220200000004000508080000000
  | 6, 1 => 0x1c20200018404000000000002101000242020000000400000008000000100014202000000040005080800061010001c2020000000000000008000e101
  | 7, 0 => 0x100000002000000040000000800000010000000000000004000000080000000000000020000000400000008000000100000000000000040000000800000010000000000000004000000000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 1 => checkCutEntry dom_124 roots_124 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 31 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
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
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 19 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 19 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_48 : ∀ i, 48 ≤ i → i < 62 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 62 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 27 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 11 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 27 → Z 7 i = true := (range_split z7_0 z7_16)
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
def pairsG : List (Nat × Nat) := [(12, 76), (14, 78), (18, 82), (22, 86), (24, 56), (24, 88), (26, 58), (26, 90), (28, 60), (28, 92), (30, 62), (30, 94), (32, 96), (34, 98), (36, 100), (38, 102), (40, 56), (40, 104), (42, 58), (42, 106), (44, 60), (44, 108), (46, 62), (46, 110), (48, 56), (48, 112), (50, 58), (50, 114), (52, 60), (52, 116), (54, 62), (54, 118), (64, 96), (66, 82), (66, 98), (68, 76), (68, 100), (70, 78), (70, 86), (70, 102), (72, 76), (72, 88), (72, 104), (74, 78), (74, 90), (74, 106), (80, 82), (80, 88), (80, 112), (84, 86), (84, 92), (84, 116)]
def r1sG : List Nat := [12, 14, 18, 22, 24, 24, 26, 26, 28, 28, 30, 30, 32, 34, 36, 38, 40, 40, 42, 42, 44, 44, 46, 46, 48, 48, 50, 50, 52, 52, 54, 54, 64, 66, 66, 68, 68, 70, 70, 70, 72, 72, 72, 74, 74, 74, 80, 80, 80, 84, 84, 84]
def r2sG : List Nat := [76, 78, 82, 86, 56, 88, 58, 90, 60, 92, 62, 94, 96, 98, 100, 102, 56, 104, 58, 106, 60, 108, 62, 110, 56, 112, 58, 114, 60, 116, 62, 118, 96, 82, 98, 76, 100, 78, 86, 102, 76, 88, 104, 78, 90, 106, 82, 88, 112, 86, 92, 116]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [77198250489952, 59572376194104, 77095438409810, 92488735416408, 50707631202360, 92677984111704, 92548462432864, 77095574321228, 77198517624914, 81561937262690, 77095439710290, 77164292104268]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 4 => 2
  | 5 => 11
  | 6 => 41
  | 7 => 16
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb54f859b993bfaf9
  | 5, 0 => 0xc3ef25e69a6cea5284f4bd3e618efc775f0abb5d43680cb342da0c3c17db4262139d85f305278806022c8dd0
  | 6, 0 => 0xf966e2b4d53f521ed2f2f7e6ae5a0ed7abe7c392a90c8a9da3320498a1ca295c9482782b93a27af19354fe3a90c14e078625ac977d7a4f2c72eecb34721a0e6b712011f8653b719e646b093c5cc835495bd972475204903b4683e52e442820143fbeb21a3e29456d3a9f44d437c11af035b0a3a62aea65b624ddc689233de51b20b6c2f51e7f40b416aba0df1361871f10cc2e1b0bd32a63052925b20474f4880114de3f
  | 7, 0 => 0xef1d8f74caad8994c4b9451aafb03a38a6db65159ea5623e91edaff877c76deb6b3ea21163fab46e635d6ed1606222844900c2cb34e3af232cdfff611007ca6d
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00aa00aa00aa00aa00aa00aa00aa014141414141414141414141414141414000000002aaaaaaa800000002aaaaaaad5005000550050005500500055005000aaaaaaaa00000000aaaaaaaa0000000155100001551000015510000155100002a802a80280028002a802a802800280055555555555555550000000000000000
  | 0, 1 => 0xaaaaaaaaaaaaaaaa01541554015415540154155401541556aaa80002aa200002aaa80002aa2000055445040554450405544504055445040aaaa0000aaaa0000aaaa0000aaaa000155555555555541400000000000000002222222222222222222222222222222200005555000055550000555500005555
  | 0, 2 => 0xa0a0a0a000000000a0a0a0b55555555111111100000000000000002aaaaaaaaaaaaaaaaaaaaaaa8000000055555555000000000000000000000000aaaaaaaa88888888aaaaaaaa8888888955554141555541415555414155554142aa22aa22aa22aa22aa22aa22aa22aa255445444554454445544544455445444
  | 0, 3 => 0xaaaa000088880000aaaa00008888000155555554000000015554000000000002aaaaaaaaaaaaaaaaaaa80002aaa8000555500005555000000000000000000008888aaaa8888aaaa8888aaaa8888aaab41414141414141415555555555555556aaaa828282828282aaaa8282828282855550000555500005555000000000000
  | 0, 4 => 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa0154000001540000015400000154000002aaaa8282aaaa8282828282828282828005500550055005500550055005500550022002200220022002200220022002355551111111111115555111111111112aaaaaaaa82828282aaaaaaaa828282844444444444444445555555555555555
  | 0, 5 => 0xaaaaaaaaaa00aa00aaaaaaaaaa00aa0154015400000000015401540000000002aaaaaaaaaaaa8282aaaaaaaaaaaa82850555055505550555055505550555055aaaaaaaaaaaa0000aaaa0000aaaa000155115511551155100000000000000002aaaaaaaa8282828282828282828282855505050555050505550505055505050
  | 0, 6 => 0x155540000000000015554000000000002a802a802a802a80000000000000000055550000555500005500000055000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc210040c20404
  | 5, 0, 0 => 0x130cb10050d208701432d104050cb404014f0cb10950cb24e014334718050cb30701432c724a50c424801421c61405
  | 6, 0, 0 => 0xe22c718068431c920068032c718060cb7c718060032c424052de1c624063c31c624860dd1c625c60cb1c66c0668f0cb1c960d92c724064cb1c614060d81c624060cb1c95c060cb1c6016654b1c62546
  | 6, 0, 1 => 0xeb1c624060cb1c602a60cb1e924060d22d11c060cba07240648b1c914060e798624060cb44690060d11c620060cb1e524060cb1c424060d22c424061c624814068432c990063c348b1c960cb1c68c06
  | 6, 0, 2 => 0x8530cb1c060c626420060c7c062406bcbb8624063cb1c624564c348b1c06b432c724060cbb0990063e10cb1c96
  | 7, 0, 0 => 0x31c624801832c718914073c32c718901c32c718901470cb1e618901ef0cb1c624070cbc8718901c02c718914060cb1c6240c5c374b1c624070e72c718901c08432c7240600f0cb1c625950cb1c624070cb1c626401c00d22c72406
  | 8, 0, 0 => 0xcb1c62406
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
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
  | 0, 0 => 0x3f0000ff0ff3e00f8f0f0cf0bfffff00000fff0000000f00ff300000fffff00000000cc000ffc0000000ff0f03fffff00000000
  | 0, 1 => 0xfffffffffffffff0ff00c00000ff000ffc000e0ccf08ffffc000ff000ffcfc0f800000000038e6ccccacce03fff00fff003
  | 0, 2 => 0x1ff07000000f4038e600000000ffffffffff0000000000000000038e6fffffccefc0f8fff0cfff03fe6ccffafff038e6ccfcafff
  | 0, 3 => 0xff000ccc00000ff000000fffffff000ffcfc0000000000003fffccfffccfe00f8ffffffffe00f8fff0cf0bfc000ff000000
  | 0, 4 => 0xfff00ffff0fff0000000000ff0fc0f8f0f0cf0bfc0ffff00f00cfc01933005000038e6ffccaccee00f8ffffff0b038e6ffffffff
  | 0, 5 => 0x3f00fffffff30000000ff0000fc0f8fffffffffc0fffff0ff0ffc000ff000ffc03fe600000000e00f8f0f0cf0be00f8f0f0cffb
  | 0, 6 => 0xff00000003f0000000000fc00000000ff0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x4bf2855ff0ff3e09f8f0f0cf0b6db6a00000aaf49b2855f50ff392495fffff5506d242dd550ffc42d2855ff0f53fffffaaaafaaf
  | 0, 1 => 0x55550550b64d7aa0af00cfd242ff550ffc6dbeaddf58ffffd242ff550ffcfffffaaaafaaf278e6ccccacce02dbd00aaf003
  | 0, 2 => 0xd202000000a4b7cf7aaaaf88efffffffffffff92495aaaaf000b7cf7fffffddefdbfafff5cfff6ffeeddffafff6fbeeddfdafff
  | 0, 3 => 0xb5042ff550ddc92495fffff550ffffffffffffffd242aa000aac27dffcceefccfe09f8f5f5cf5bf09f8fff5cf5bfd242ff550ffc
  | 0, 4 => 0xfff6affff0fff4920055550ff0fdbfafaf0cfafb40d7aa00f00c9001122005000b78e6ffddaddef2dfdffffff5b278e6ddddadde
  | 0, 5 => 0xdbfbdfffffff30240055ff0550ffffffffffffff49fffaf0ff0fff6d7fffffffc6ffee88aaaaaff2dfdfafaff0be9bf8f5f5cffb
  | 0, 6 => 0x90000ff5505504bf2800aa0aa3fd242ff550ffc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 51 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 51 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 51 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 51 then wireAt i else 0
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
  | 5 => 5
  | 6 => 31
  | 7 => 15
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xb87d12e05441e0b6473e78fb42a96e172aea65b6
  | 6, 0 => 0xe0d02338b2630033adb1ba19a65c3156a44baa91a419e3219d9a77978d5c9d227cc3d5997cb635c97bebb8af6806fd8b54a7581851dd7faf3ffaa2fb2e62305c2ded25b22cc3c1982c5bddb228dd5a3c25e0acf8220885581ef64d291c041e2e17564313154a00fa14e06d240b71a2b90ab64e8b0794ed70055a1b15
  | 7, 0 => 0xc9dcc0d17435522360b05f565f44859747cb630844996c483b20f4e1313480692faee1db2ebb9d3527880699183a16db17d70c3014e06d24112cbf77
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x51081201a408240144204806902090000048100
  | 6, 0 => 0x30440000000008000a101000142000000000000050800008110100000000000000040060880800121000000000000038400002408000041100000822000001840000070800008110100000002000484000005080000c11010000000200018404000708080000001000142020000000400090808000e101
  | 7, 0 => 0x1000000020000000000000008000000100000002000000040000000800000000000000200000000000000080000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_122 roots_122 7 s ws hint
  | 1 => checkCutEntry dom_124 roots_124 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 31 (i % 32))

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

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_126 == dom_126) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 11 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 41 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 32 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 41 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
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
def pairsG : List (Nat × Nat) := [(12, 76), (13, 77), (14, 78), (15, 79), (18, 82), (19, 83), (21, 53), (22, 86), (23, 55), (23, 87), (24, 56), (24, 88), (25, 57), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (32, 96), (33, 97), (34, 98), (35, 99), (36, 100), (37, 53), (37, 101), (38, 102), (39, 55), (39, 103), (40, 56), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 56), (48, 112), (49, 53), (49, 57), (49, 113), (50, 58), (50, 114), (51, 55), (51, 59), (51, 115), (52, 53), (52, 60), (52, 116), (54, 55), (54, 62), (54, 118), (64, 96), (65, 97), (66, 82), (66, 98), (67, 83), (67, 99), (68, 76), (68, 100), (69, 77), (69, 101), (70, 78), (70, 86), (70, 102), (71, 79), (71, 87), (71, 103), (72, 76), (72, 88), (72, 104), (73, 77), (73, 89), (73, 105), (74, 78), (74, 90), (74, 106), (75, 79), (75, 91), (75, 107), (80, 82), (80, 88), (80, 112), (81, 83), (81, 89), (81, 113), (84, 86), (84, 92), (84, 116), (85, 87), (85, 93), (85, 117)]
def r1sG : List Nat := [12, 13, 14, 15, 18, 19, 21, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 33, 34, 35, 36, 37, 37, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 49, 50, 50, 51, 51, 51, 52, 52, 52, 54, 54, 54, 64, 65, 66, 66, 67, 67, 68, 68, 69, 69, 70, 70, 70, 71, 71, 71, 72, 72, 72, 73, 73, 73, 74, 74, 74, 75, 75, 75, 80, 80, 80, 81, 81, 81, 84, 84, 84, 85, 85, 85]
def r2sG : List Nat := [76, 77, 78, 79, 82, 83, 53, 86, 55, 87, 56, 88, 57, 89, 58, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 96, 97, 98, 99, 100, 53, 101, 102, 55, 103, 56, 104, 57, 105, 58, 106, 59, 107, 60, 108, 61, 109, 62, 110, 63, 111, 56, 112, 53, 57, 113, 58, 114, 55, 59, 115, 53, 60, 116, 55, 62, 118, 96, 97, 82, 98, 83, 99, 76, 100, 77, 101, 78, 86, 102, 79, 87, 103, 76, 88, 104, 77, 89, 105, 78, 90, 106, 79, 91, 107, 82, 88, 112, 83, 89, 113, 86, 92, 116, 87, 93, 117]
def mpG : Nat := 0xfffffffffffffffffffffffffff
def pool6G : List Nat := [82769173887052, 82665760634976, 93781807483992, 93652285608544, 56278220164149, 59572393037112, 93583901872716, 82597375205455, 56209666562104, 78285161128018, 77198267331936, 56209500299319, 49603842036280, 50707580543288, 77095522361676, 82597308293208, 82648579263584, 56192254889016, 93652287109728, 50707647652152, 73886847481952, 93592491679832, 54070539604536, 82666061127756]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 6
  | 6 => 271
  | 7 => 899
  | 8 => 427
  | 9 => 29
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xbbf2e13bb7a22bb986bc239d41e9717e3d98bbfc3c6e99ad
  | 6, 0 => 0x350d72e8348250313319f875319eea1e31194ce02fa987072e9611982db325ee2cebedb02c2a6abb29e7293e297fb650293824c2284c12b3263e5dc1259638ff245df2de242868b7239b21872381e1902210c89c21c5bdb82033376c1f8bc0461e83de8b1e068f561dc6c33b1c95c17618e4cbe417f6bf5a17d1e8d6177e7e7a176e0ed416c44f9915b9206e1539957114d380b114b178431414e1fd13e9573713cce6dc113629181063c2940f8c32a00e85ff850dd5866d0c00229e0afe86b20a8d9c980a30c9070a27e45f083bae3407d328c707af6d1c06d0265c0549c76d04f9c76604e9cd90040c6bae03827345037eaeac031f30ca025c5f7301c6b552
  | 6, 1 => 0x6dbbdc706c2907ca6b6f58726b01a2c0692f0fda692da23368fe8341686ad0dc65f1f03f64dd002d64ab1fbd6244c95c6244b78b6171dc7c616570cb60da4eb85fcc97555db47b395c8999365bd2986059c136e1599829f2594311d458e4915257e91b0f5756e43656e563c455cec6bd5478768353f83c5853b051e6536974c05355aeda53155e8352109a1b51a7c6ea505ff607505971664f5f9c644f4093164f3abfe34f1d40b1491731a948599ce047f04dc64418f5f2432de64f42333587414fcab940fd4c3c40f4029340e4744e3f45516a3f4120793e0096eb3df2c24f3c028b343bdfca733add6534384c915637df2b52376aadf73743915f3701c371
  | 6, 2 => 0xb220fafeb0acc47ab010fe6caf16e2a5adb525ccaa548321a74b81dea5caf22ea53d4025a2c654b6a1a827b2a1905331a00ebe809edb5c279da491449c8c8f2e9c1815049bc0f4a59b3025b49abebb4599dfe77a99c4192b9987f9d797ef8ab2969f313396566d4b928319ca91db589390cdbf5690842cdb8fa189da8dd656998cdb9e198c7663b88b27d2ea8af057a98a0ff7cc8915c10d890e09fe87def62a87768bb285da4a238546c1048533118981452aba812cd78180f60b82806e566f8016c4c27ef33d4d7e59e26a7e5740ad7d33dfb97c65cf307812292677d76b2e7795e54973ddb97d73dafe607198337a7126395e7009635a6fc00df46e773ab4
  | 6, 3 => 0xf2d61fe9f284d521f1e0daebf0071012ef243276ef23659cede46e1ded473d71eaa1b000e704dad0e4c531f4e44672fae3e5d85de3ab0b7ce307f2fee2744099dfb99d06df4548b4deb2323bdcdbf407dc2d213adb6ee088db68e784db638817d9d60712d6e2333dd66ea633d5e8cc24d482d852d3caa69ed2b0c906d2879b8fd1dae6fccff27c6ace13d6b5ce01ac15cd47af05ccb01326cc6d90d2cbdd53ddcb83dca0c8ec9721c6db0491c6d8f083c5aab315c59decfdc3744c4fc320a166c1f91b77c1642446c11ed75ac0442bcdbf293619bb02db3fba78e074ba24c603b9ca7f72b96108cfb8693872b70fdd23b667e2cfb631306ab62f3b00b41882f0
  | 6, 4 => 0xffe3b9e0ff3698dffec072e2fe938d37fe6ae497fdc6daa7fb4e9a77fa20347ffa1040bff8c0646bf67313e6f5d78a13f490ecd5f4905962f30a79fb
  | 7, 0 => 0x11ded80711bc74d31181a7f2110fb50c10f7812610d0e74110c2f50510820ec21058ad2010048b0e0fc21ad20f4dab8f0f4c529b0f00e9b30f00e8f20e6fa2b50e3a65150e150fb00e0377c80df55ab60dc3bf030d3bfd930ca2e5a90c7fb08e0bc6899d0b37ca880aef37990ab2907d0a8a9ccb0a3f68350a3854170a16031a09e8b8d709e815d909928d3a0929abb7092260c9089a90f10891d3ec083bae3407dca6b807b3f6a506e6a5af06da9beb0665b10d05cd0c7905b0d54a0585680905674f4a05566afd04cf7e76049e409403d63cb30350ee2d02d6b59702bd11b1029be8b6024a68570187ef9601701e9d01574ffd010131ed00bd337000086ca6
  | 7, 1 => 0x25c1039625b64e9e24974fb82449b05c23daaaca23d7e80122fa8dcb22c9928a226f8be6223690b122340cba21eb5c1b21aef5ac219409bf214d3cad2039438d200418631faaee2a1f83d1e61e6a217b1e2d3a7e1e22fe391e142fe71e0eed781df8bd821dc56f2a1d73a4101d62e04e1d04ddf91cfaceec1c71e4881c5bf2c51baa94c31a8af6b41a689af61a3cd7d119fe0bd519fd9fed19f6e38119e1f3a119c4bac919011df9188ddd5718784c76185335d21815c0da17f36915175e0d3117496375173fb097163d2d1716311527162398e115e1007b15a62dff1596b807158ea45c14e9bf2214415da413cca60e1385109f134c178f129659da1295148f
  | 7, 2 => 0x359441ce357ed6e1356e6ab7352a871634a6c2d23462df5a34480bfe3407e6ab3403f10633d4889233a2557d337549813315346132c06a0632bdc416328181fc327dfa0532788886318250eb315b24cc31554b2230c187483032fbe92f54374e2f4f3ae72f1cdf502effaede2ee83a8a2e5488252e1c74ad2dfeff862de920fd2de73c532de1a7bd2d926b132d42abed2d0d35552d054bb12ce16d0d2cc663a72c4f33532b9d771d2b895bc02b7c21eb2b7899f42b00135a2ae907422a79db8b2a2a827c29e34875293bf0c228f0bc2c28ccdb7c28b5ac20289969d0282aaa3b28025eef27e6dd3527a47321279c0d67274f2814274327e327085b02267858ab
  | 7, 3 => 0x498de1cf48471d164800f8fb476700174763d512475542734745b749472ee203472c79c2471a17ac46dbfe3246cafe8146b6f1a646115abb46007c0b45d1dfad45b5c21a45a8854c45553f8844c5664a449aec0f4433111844284db54354780642eea78f428bfec1428814b9426d23c94234e402421a610e41ee1c4e41a38352417515c34141bd0540f7fddb406732c94062e7654061a0063ecf1afe3e43a00d3df1af803dc122773d6d90453cabcc2d3c766e513bc6ce883bac22e33b869eb03b0d46bc3af7f12a3a6cd1d93a6769953a4bc6ec39c4b5a9399d831b395d73d2392f979038460891371bbcba36c2c6103674f5543660c11a3615600935a9362d
  | 7, 4 => 0x5ecd89fe5ea0f0055e5e39bd5d71d1135d46a2d75d378f395c6564045c34b5515c1a795b5bce6d9b5b2f385c5a9addfb5a7aa17659b96e7757e3f66c57b3b768577b60b0572a3662570ec13856bd98f5566de424561afe275596417f556ef3b354d16d1a54c17f7654adaf955429d84b541c01f053fe502253c3432c53b74a9a533f520a530a146a52bede4351faa842518a81b55171bdfd510e3f3a50da0ef25044b8935025c54b4ff126864ff0fb434eff78564e13becf4e04f6154d974eeb4d4045134c83a5fa4c7b23be4c7868a14c37c6724c0a31dc4bc4016c4b5bdbda4b4d97c54afd6da54afb74aa4ae021dc4a6c5dec4a2d75e249dd75b749ba94ef
  | 7, 5 => 0x720702d171f0a60171d4fb0671bb6861713c407e70ec57cc70607915705a60a2703e3a6a6f6568216ee57a966ed9ebf36e93a4626e6c0d696e3e16d36e3170506dd475796cf638bd6cf2899a6cc13a4b6c7422766c1996f76b7f01cc6b34f9f16b12ba756aeb45f06acca3e36ab608506a5d6d8d69b666e9698375266931d89668f20d476884795d6849dfc267f8662167a33ad967501ccf6747949566b9042165f834e665cb6ba365b6965d6546d6d46526cf0a64c51370642f99e06403b65763f6989a63e896a26348162062f2ad8e62e40f5e629ec87762750143622c78856119dcfd60d4b51860c2b5c860b4e2815ff310fc5fc99ec35f8e52905f4173ee
  | 7, 6 => 0x847892e48420165c83fff40483af0ef9834dc40283134f6282a38e598266625e82649a20821ad68b81ced8ce81a4018581673100806297bd80564e057f70bf077f6a15a97f570ff07ebd748f7e9994d17e6d32707e6a77537e44617c7d746d6d7d2177ed7d172f8c7d0d2faf7d0c44407cea88a37c37ac1e7bf4613e7bf2df207b0c71ee7ae76db07a5ea1907a2dbd7279bc33b479a8248379945916798cf91f796f7775792ce10d79166a9a78c7fc7178b2141b78a437e778804a33786ac26e780ab247771fa4c476edce1f7678ce5c75ad67497555acf574e94e5574d11cd37487145073ec8ea573dba2437372886072e9199272cd55e772b157127283d817
  | 7, 7 => 0x9699079e9667385796416d52957ad50393fd4e3493fcc32893fa080b93ce2a8693ce17f793cbe0d2937bc7e49360934e92cbdb9a929e47d1929de29c9248521c923af09791fd473891d10b01917a4b4e9162ab0990f1b5b190864efd90243caa901b65d28fd751e68f8198448f3c0d418ef38f198ec54b3f8ec322f78e8f31768e51afca8da333cb8d93fd858d30e9e78d1a424e8cc4bbda8c3df0498c1c911a8c0fcc978be6761c8b4a7bf28b25766d8a5d4af88a3541e58980eeec892ffc6e88de689b88856b3a884a06e7880948ff87ef607b87e2d2c08797d357875cc5a7875bae1687076b2386f9c6708645f255861c2e0f85c8c271852758b6848f9194
  | 7, 8 => 0xa6b750cba664adcfa641fffca5f12649a5ae07a4a55672b6a52e01a8a4dddfcfa4cb275da4c2c051a49337c9a47c2b62a430f6cca3d9a470a37e9414a359989fa3597091a2c5ab50a2836283a209c314a1d567b1a1c4a359a1bba7cca1b19ad6a08d7b9ca03607f49fe3b1b99f07a1fc9eecf1c19ee5e36d9ed2da6d9e4b06549e2701e89e1e2fe69e176ecb9e0b91d79d39eba59d1e86679cc20a7c9cbdc6f39c8b4a339c2486ca9c05d7fc9b8d484a9b86401d9b7673659b46677b9afabf3e9abc16a09a552cae9a3e72399a292eb998dce2479886f9ef97b148d097558bde9743c1999725890996ffd3bf96ec295d96d51fb796cdc56796c8486896c5f825
  | 7, 9 => 0xb64d815cb5c516d5b54488cab530286ab50de9bfb50cda0bb4ccb289b4b86120b45b3c1bb42f5aa3b41882f0b415c00db41304f0b4098ec8b3dd09e5b3b0e699b3393c30b1ea7882b1c24a7fb13fee63b0c05a58b08b6749b061f5bdb032edd5b02ebbaeb0040d53aff5525cafbc9d27afb28417afaa1dc6af9c5338af88469eaf750a15af52cb6aaf1bc730ae44f2e5ae34a141ae0d60c3aded6138adc1bc9cadbe34a5ad5428b2ad49e388ac9d4b7eac65e7a8ac5bd2c7ac2d1129ac1fcc24ab192b4baadd1ef4aabf6592aa9420a4aa8b77f5aa8645b2a9f31830a9e134e3a994c2c5a92d2baba92d13a9a8c8c70fa8ba78a9a84df81ca8069e47a7a23777
  | 7, 10 => 0xc537b917c53154c8c5186684c5001c98c4a27a40c465a25dc45d49c2c43be9b6c42598aac3eaac78c3e7db66c3cbc00ac38757b6c30144a4c2d8d9ffc2c02331c2a73ab7c244f79fc1dcdf04c1c6a856c1af5cdcc0c99b53c0c41093c042572fbfdc2143bfc350b4bf57f4fcbf3f0888beb67797bea16afebe8be309be5ac951bdcc3961bcd10156bcb84041bc21c0afbba7e2a8bb4add57bb34bab4bb08f23ebb016d98bae4bf4cbace1b3bbabbfff4ba3e9c41ba29e291ba28d21aba2102eeb94cd0e8b9375b9fb908a40ab8d0c4b4b8c6f41fb8c5fb2db8adcae5b8a17599b86da8c8b8693872b819a5a7b77241e9b737dee4b6ec5d83b6d3c395b6a0808b
  | 7, 11 => 0xd9653f2fd8d6f9bbd8b84927d82b1f97d78c4370d6e35804d6ccf68dd670a0d3d66f72fcd600ba5dd5fe0f03d5e8cc24d566688fd55aab20d52c3a82d4f3ebffd43ee6d4d3e17c61d3dcf19fd3bf3db6d39c51fed34f0269d2f117bfd275bea4d240b5b8d16d7dc2d140a754d111d838d0c708b2cf6442f3cf38cdaacf007eb0cefcf6b9ced644e2ce98c8f3ce4da72fce2061b1cded8847cd2dcdf1ccb1f89dccb0237dcc731093cc057ca9cbc5e90bcb735301cad384d9cad1201bc9f7080bc9eeb17ac9bb2ccdc945605bc93799a9c906c22ac8c84686c8c49cb4c84616bcc825cba5c813aa97c7b683f0c748471ec6c25750c681d85ec56fb8e0c55a2346
  | 7, 12 => 0xec1a5c24eb870020eb477ce2eab89a10ea5ac554e9f30323e984d8d0e8a85c02e84f7ceae82947f4e7f61a17e7d97a98e7ab29c5e7911db5e74ea068e6ac7296e6753491e668c321e603d098e5dd8716e5d3c32de5cbe1cbe5abbc3ae4e67999e485ba91e4721336e407cce0e3e5fccbe3e02e5be3988f19e35afae6e31ab5a9e2afb99de27f78bfe26e299fe2534f7fe238abade21090ece1fd57a2e1e899f6e13de105e10ba643e0e9f8b1e08e32fbe062fcdbdff79774df87101adf75648adf358e02df12aa53de50faa1dde397fcddbba01fdd777b33dd5f9754dd455094dd3d3700dcae06e2dbbbd8b2db2135bed9ec8cf9d9b69e25d988d2ead969bdae
  | 7, 13 => 0xff3a73d5ff237150febaaa94fd9c6aa0fd3d5f87fce43c25fc792c06fc6a6169fc67ec09fc5978d2fbf145f8fbccd141fbc6e395fb70a0bdfac6a98ffa6d2ca9fa009b7ef9dc8960f9573119f93ef24ef8aa079bf89ec72ff874c9fbf873e710f85763bff7e6c98af7ae3510f7481018f6d0cfe9f59009adf57e4a84f54e4889f4e2068bf4d3bca8f4b1a107f48dc47df447d024f430bb52f4216b0bf3e65ab9f3aafd0ef3a93316f3a53ff6f2f19ae5f273dbfef2536c16f2366f09f1ee5b8bf10f8f43efeb3a30efcfb7edefbd8ddaefa14a5eef4b4c25ef189e53ee573222ee0d9087edd8a7d4edb1d2a7ed970bf3ed4a3ecaed30e0a1ecfba301ec9fdfe5
  | 7, 14 => 0xffd53bdaffd28a94ffb18372
  | 8, 0 => 0x333debc032a3cb59326090e230f8a7682fb4642a2e33970b2de250752d8fa4172d5db3a82cfa0dc62c54b4db2c05ae5b2b61d0852a23fcd82a134ad9299e18fb28e43b1e28a0c1f226e769e826c7b7642603f20d24b7414724582c84242898c822643afd211ed87820d53b2f20d44a151f62a8161d6cc1251d6b14241d29cf891ca7503e1bcad3701b5611741a69146e19cec221191da051179e9253168f19c1155b231b14e4c63813e03d4013d5d67113b0aa691363b45d1297dbf812621fea11afeca810cf47f7105fae6e0c3965cf0b15f2c70b0609310a1fa6d609362f25090539cd07e8d2500703f3cf06e1b52404e2615e039fa6b501701e9d01203cb5
  | 8, 1 => 0x59e3bf5458afec95582b812f56dcfc7456bc14ea561caa3e555817c9546fb41b536d36bc535bbafb52f4ce40529792315259d3f651b693ab4fd860234ef8d9b44d60ad1d4bb054c54b7de2204a80849f48c49ed048812873485d335648262bfc479b573f4763d5124750e8494747e7a846a7880d462e36a1454ab35b451c491b451b37f944542e9c431145a441cdcf1041bf3ebf41bedf3841579f7d4129e34b411db98440c24e1740bb73744004bb263fa2db913f3c68383ee651823ea9d6383e8e344a3e70b6583d5acb853d0801793b6409d339fd135939d18c61394fb8b4392c4c5d38bf936638b598033878e26b379bce513758d8c134ee810e3380ffa7
  | 8, 2 => 0x781bbe887761408c7656ba3b75ae762f73d65445733d97b772b08f16712eded371246430709007b3705be07b6ffb47d66f7703606ece9a516e9f6f316e2fbe2a6ddf391b6d7021b16ca5b7746c7230226bc50eb06ba28d866b6945db69f4777369a020e9694327da68cac9576810f87c676a836c66a00faf6633c4bb65a3f96a6589e6d0635573576256236e61f6fab761da8d7c619d587e6176ff93615cecf961437d3a612176f45ffebdc45fe8db155fcb7c025f9c88fb5ed814615e46c38d5e2929975e10b92b5d220a4f5cd9d4965ccd19515c5e68305c13339a5bbbe13e5b5f44915b104e755b03cc9f5ad63cb15aa362225a659f515a2ad2705a10bfd6
  | 8, 3 => 0x9d74f3089d5b548d9cf57c319c702a6a9c5450049b2729919b2579739a1ae87b99563c299953801d98ede311973ed5bb971b78fa96207c3895a94f0e9579d74f93ef512a9315886a92251e76913ca0a890f3b9b090e1f93d9016997d8fd5b8278e51afca8cf5db518ca426748ca08ee28b313f378a80765f8a59084f8a4cadd08a31c0758a2e6d0188d05816887fc317873abcfc873a7812862c0e78855fe1768494356b84554d618379858d8335bccb814eb2438028538a7f4e6f717edfe1557e29b6107dbe67387d4fed507be224367b71e4607b6994847b4f81ea7adff66a7a8977857a4f051779fe75a079fcbc3979e8677d7922f37978dc266778684b4e
  | 8, 4 => 0xc397ce49c25b793ec24ca125c24a4dcbc2054b3fc1d0a481c1c7c6d9c1905420c0b1d38bc01f313fbe91cc00be9151c1be47eddbbdbf2075bcfc50b1bceb6dddbca76cc7bc99bf6dbc61b383baf6b536bac266c8ba7e2584b8a6039ab7f3667ab78bf1b0b7687b7fb6e81122b4c678f3b3a73663b36f1e86b3294770b2eae545b270e6dfb1c7f7b8b1b9b89cb1835a13af890e33af3dcd76adeac070adb40031ac4113c9aba938e9aba72f48ab8d39dcaa8f5ebaa9167427a90a9eb1a8fc6209a7451c10a69ea38aa6132c8fa5efcd55a4dddfcfa4a1cf37a44f8f04a2dc573ea2856c09a22ad984a1227608a0580e3aa01ea3699fdffdca9ee876949e7fde83
  | 8, 5 => 0xe3db6be9e28d7487e231d891e1e9a166e10fd8a6dff6d8e6dfb16006dfae7212df7e4a35df632782df333469deea97d0ded08536dba22175db9cc1d4da67937eda3bba91d92f797bd8bf007fd86244efd7e537bfd7db7475d7cb2525d7575791d64c5e49d4f48d21d4e71ac7d49761c3d4289873d303e22ad2e7ae7fd2353266d22a196ad220727dd2093797d170931fd134612bd1300d07d051f780d040fdd5cf7e006acdfdc547cb510693cb4a5d35cb10881bcaa8a944ca78034cca247a61c9dc7472c9a9074bc963e4c0c954b4f9c949d226c93813c2c8056c20c74fc98cc749d4ecc6160ec4c5c05a0ac50d2899c4c3a943c4852277c404d970c3a8c66b
  | 8, 6 => 0xff958801ff8781e4fea82cddfe1aa226fdf39789fd6648a9fc9a46a4fc5a1117fc53be82fc1715cdfbb7c077fb820572fb688e2afaea3f8cf9eda84ff8213c27f7c4f1aef7705476f6968bb6f5d284e5f498f3c6f2d80fa1f2a17b2cf2301733f0af7675f06af465ee573222ee43f5cfee18f3a5ed6113afeb6e52dfea5ac554e92179cde81538b7e7a23e5ee6c9add1e6b6c017e60659a2e5b3348ae548998ee5439b84e4fa4eb6e4ee52be
  | 9, 0 => 0xf7e6f7f4f4ea3e47f1b3c92fdec9a6b6d54d50f2cd3d5fe9c2f82f95b777c4cfb34acaf8abfe9dd5aa83b7fa904481bd7be7163e4d8b8bdc3d421e4436c21e2331caa44b30be63352a92cbe429b903241b37b02519d9378512859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ffff0000ffff0000ffff0000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0ffffffffffccffcc0000000000000000ffffffff00000000ffffffff00000000ffff0000ffcc0000ffaa0000ff880000ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000
  | 0, 1 => 0xffff0000ffff0000ffff000000000000ff00ff00ff00ff00ff00ff0000000000ccccccccccccccccccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffff000000000000000000000000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0f0f0f0f0e0f0e0a0a0a0a0a0a0a0a0ffff0000ffcc0000ffff0000ffcc0000
  | 0, 2 => 0xffff0000ffff0000ffff0000ffffffcc0000ffcc0000ffcc0000ffcc0000ffaa0000ffaa0000ffaa0000ffaa0000ffaaffaaffaaffaaffaaffaaffaaffaaffccffccffccffcccccccccccccccccc00ff00ff00ff00ff00ff00ff00ff00ffffffffffccccccccffffffffcccccccc00000000ffffffff00000000ffffffff
  | 0, 3 => 0xffffffffccccccccccccccccccccccccf0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0ffaaffaaf0a0f0a0f0a0f0a0f0a0f0a0ffffffff00000000ffaaffaa00000000ffccffccffccffccffccffccffccffccffff0000ffff0000ffaa000000000000ffffffffff00ff00ff00ff00ff00ff000000000000000000ffffffffffffffff
  | 0, 4 => 0xf0a0f0a0f0a0f0a0a0a0a0a0a0a0a0a0ffffccccccccccccffffccccccccccccccccffffccccffffccccffffccccffffffaaffaa00000000ffaaffaa00000000ffff000000000000ffff000000000000ffffffffffff0000aaaaaaaaaaaa0000a0a0a0a0f0f0f0f0a0a0a0a0f0f0f0f0fff0fff0f0f0f0f0aaa0aaa0a0a0a0a0
  | 0, 5 => 0xf0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0ffff0000ffff0000ffaa0000ffaa0000ffff0000cccc0000aaaa00008888000000000000333333330000000033333333ff000000ff000000ff000000ff000000ffffff00ffffff00aaaaaa00aaaaaa00ffffffffff00ff00ffffffffff00ff00ff00ff0000000000ff00ff0000000000
  | 0, 6 => 0xff00ff00ff00ff00aa00aa00aa00aa00ff00ff00ff00ff00ff00aa00ff00aa00ffff0000ffff0000aaaa0000aaaa0000ffcc0000ffcc0000ffff0000ffff0000ffffffffccccccccaaaaaaaa888888880f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fff00ff0000ff00ffff00ff0000ff00ffa0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f0
  | 0, 7 => 0xffff0000ffff0000f0f00000f0f00000f0f0f000f0f0f000f0f0f000f0f0f00000000000333333335555555577777777ffffffff00000000ffffaaaa00000000ffffffffffccffccffffffffffccffccfffff0a0fffff0a0f0a0f0a0f0a0f0a0ffffffffcccccccceeeeeeeeccccccccffffffffff00ff00ffaaffaaff00ff00
  | 0, 8 => 0xffffffffffffffffffaa0000ffaa0000ffff0000ffff00000000000000000000fffff0f0fffff0f0a0a0a0a0a0a0a0a0ffff0000ffff00000000ffff0000ffffffffffffffff0000ffffffffffff0000f0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c0ff00ff00ff00ff00ff000000ff000000ff00f000ff00f000ff00f000ff00f000
  | 0, 9 => 0xf0a0f0a0f0f0f0f0f0a0f0a0f0f0f0f0ffffffffffccffccff00ff00ff00ff00ffff0000cccc0000ffff0000cccc0000fffff0f0fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0f0f0f0f0ccccccccccccccccddddddddddddddddffffffffffffffffff00ff00ff00ff00ff00ff00ff00ff000000000000000000
  | 0, 10 => 0xffffffffffffffffffffffff00000000ffffffffffff0000ffff0000ffff0000ffff0000ffff0000ffff0000aaaa0000ffffffff00000000aaaaaaaa000000000000ffff0000ffff0055ffff0055ffffff00ff00ff00ff00ff00ff00cc00cc00ffffffffcccccccc0000000000000000f0f0f0f0f0a0f0a0f0a0f0a0f0a0f0a0
  | 0, 11 => 0xa0a0f0a0a0a0f0a0a0a0f0a0a0a0f0a0fff0f0f0fff0f0f0ffa0a0a0ffa0a0a0ffffffffccccccccffaaffaacc88cc88ffaa0000ffff0000ffaa0000ffff0000ffffffffffffffffffaaffaa00000000f0f0f0f0f000f000f0f0f0f0f000f000ffccffccccccccccffccffccccccccccffffffffffcc0000ffffffffffcc0000
  | 0, 12 => 0xff00ff00cc00cc00ff00ff00cc00cc00ccccccccccccccccffffffffffffffffff00ff00ff00ff00ff00ff00aa00aa00ffffffffffccffccffffffff00000000ffffffffffff0000ffffffff0000000000000000ffffffffffffffff00000000fff0f0f0fff0f0f0aaa0a0a0aaa0a0a000330033003300330033003300330033
  | 0, 13 => 0xffffffff00000000ffff0000000000000000ffffffff00000000ffffffff0000a0a0a0a0f0a0f0a0a0a0a0a0f0a0f0a0f0e0f0e0f0e0f0e0a0a0a0a0a0a0a0a0ffccffccffccffcc0000000000000000ffffffffffffffffaaaaaaaaaaaaaaaaffffffffffffffffffff0000ffff0000a0a0f0f0a0a0f0f0a0a0a0a0a0a0a0a0
  | 0, 14 => 0xffffffffffeeffeeaaaaaaaaaaaaaaaaffffffffccccccccffeeffeeccccccccffff00000000ffffffff00000000fffff0a0f0f0f0a0f0f0f0a0f0f0f0a0f0f0fffffffff0a0f0a0f0a0f0a0f0a0f0a0ffccffccffccffcceecceecceecceeccffffffffccccccccff00ff00cc00cc000000000000330033ffffffffffffffff
  | 0, 15 => 0xffffaaaacccc8888aaaaaaaa88888888ff00ff00ff00ff0000ff00ff00ff00ffffeeffeeccccccccffeeffeeccccccccffffffff00000000ffaaaaaa00000000fff0f0f0fff0f0f0fff0f0f0fff0f0f0ffccccccffccccccffccccccffccccccffffff00ffccff00ffffff00ffccff00ffff0000ffff0000ffaa0000aaaa0000
  | 1, 0 => 0xffff0000ffcc0000ffff0000cccc0000ffffccccccccccccaaaa888888888888a0a0a0a0f0f0f0f0a0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f0a0a0f0f0a0a0f0f0ffffff00ffccff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f00000f0f0000000000000ffffffff00550055ffffffffffffffffffcc0000ffffffff00000000
  | 1, 1 => 0xff0000ffff0000ffff0000ffff0000ffffffffffff00ff00aaaaaaaaaa00aa00ffffffff0000000000000000ffffffffffffffff00000000ffaa000000000000ffffffffffccffccffaaffaaff88ff88ffaaf0a0ffaaf0a0f0a0f0a0f0a0f0a00000ffff0033ffff0000ffff0033fffffffffffff0f0f0f0a0a0a0a0a0a0a0a0
  | 1, 2 => 0xffff0000ffcc0000ffff000000000000ffffff00ffffff00ffaaff00ffaaff00ffccffccffccffccaa88aa88aa88aa88ffffff00ffffff00ffffff00ffffff000000ffff0000ffffffff0000ffff0000f0f0f0f0f0f0f0f0f0f0f0f000000000ffffffffffccffccaaaaaaaaaa88aa88fff0fff0f0f0f0f0ffa0ffa0a0a0a0a0
  | 1, 3 => 0x5555555555555555aaaaaaaabbbbbbbbaaaaaaaabbbbbbbb000f0f0f000f0f0f000f0f0f000f0f0fffffffffffccccccffffffffffccccccffffffffccccccccfffffffffffffffffff0fff0f0f0f0f0fff0fff0f0f0f0f000000000000000000055005500550055aaaaffff00000000aaaaffff00000000
  | 1, 4 => 0xfffafffafffafffaaaaaaaaaaaaaaaaaaaaaaaaaafafafafaaaaaaaaafafafafccccffccccccffccccccffccccccffccffffffff00000000ffffffff0000ffffffffffffffffffffffaaffaaffaaffaafffff0f0ccccc0c0fffff0f0ccccc0c0aaaaffffaaaaffffaaaaffffaaaafffffffffafafffffafaaaaaaaaaaaaaaaaa
  | 1, 5 => 0xfffffffff0f0f0f0f0f0f0f0f0f0f0f0ffcc0000ffcc0000cccc0000cccc000000550055005500550055005500550055ffffaaaaffffaaaaaaaaaaaaaaaaaaaaccccccccccccccccccccccccffffffffffffaaaa00000000aaaaaaaa00000000ccccccccccccccccffffffffccccccccaaaaaaaaffaaffaaaaaaaaaaffaaffaa
  | 1, 6 => 0xffffffffffffffffffffffffaaaaaaaaffeeffeeffeeffeeaaaaaaaaaaaaaaaafffffffffffffffff0f0f0f0f0f0f0f0fffffffff0f0f0f00000000000000000aaaaaaaaffffffffaaaaaaaaffffffffffffffaaffffffaaaaaaaaaaaaaaaaaaffff0000cccc0000cccc0000cccc0000ccccffffccccffff0000000000000000
  | 1, 7 => 0xffffffffffffffffffff000000000000ff00ff0fff00ff0fff00ff0fff00ff0fffffffffccccffffffffffffccccffffccccffffccccffffffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f00000000aaaaffaaaaaaffaaaaaaffaaaaaaffaafff0fff0fff0fff0aaa0aaa0aaa0aaa0cccc0000cccc0000ffff0000ffff0000
  | 1, 8 => 0xffffffffffffffffffffffffaaffaaffaaffaaffaaaaaaaaaaaaaaaafffffffffffff0f00000000000000000fffc0000fffc0000fffc0000fffc0000ffffffffaaaaaaaaffaaffaaaaaaaaaaffaaffaaffaaffaaaaaaaaaaaaaaaaaaffaaaaaaffaaaaaaffaaaaaaffaaaaaaffffffffffff00000000000000000000
  | 1, 9 => 0xffffffffffccffccffccffccffccffccffaaffaaffffffffffaaffaaffffffffffffffff00000000ffffff0000000000ffccffccffccffccffcc0000ffcc0000ffaaffaaaaaaaaaaffaaffaaaaaaaaaaffaaffaaffaaffaa0000000000000000ff00ff00ff00ff00ff55ff55ff55ff55ffffccccffccccccffffccccffcccccc
  | 1, 10 => 0xffffffaaffffffaaffffffaaffffffaaffccffccffccffccfffffffffffffffffffff0f0fffff0f00000000000000000f0fff0fff0fff0fff0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f0f0f00000f0f0000ffff0000ffff0000fff00000fff0000000000000333333330000000000000000ffffaaaaffffaaaaffaaaaaaffaaaaaa
  | 1, 11 => 0xaaaaffffffffffffaaaaffffffffffff00ff00ff00ff00ff00aa00aa00aa00aa00000000ffffffff0000ffffffffffff00000000003300330000000000330033fffffffffafafafaaaaaaaaaaaaaaaaaccccccccccccccccffffccccffffccccffffffffffaaffaaffaaffaaffaaffaa000000000000000000ff00ff00ff00ff
  | 1, 12 => 0x5555000055555555555555555555ffaaffffffaaffffffaaffffffaaffffccccccccccccccccccccffffccccffff0000ffff3333ffff0000ffff3333ffff0055005500550055555555555555555500333333003333330033333300333333f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0ffff0000cccc00000000000000000000
  | 1, 13 => 0xfffff0f0fffff0f0fffff0f0fffff0f000ff00ff00cc00cc00ff00ff00cc00cc00550055ffffffff00550055ffffffff000000000f0f0f0f0f0f0f0f0f0f0f0fff000000ff00ff00ff000000ff00ff0000000000ffffffff00000000ffff0000ffaaffaacc88cc88ffaaffaacc88cc8800ff00f000ff00f000ff00f000ff00f0
  | 1, 14 => 0xffccffffffccffffffccffffffccffffcccccfcfcccccfcfcccccfcfcccccfcffffffcfcccccccccfffffcfcccccccccffffff00ff00ff00ffff000000000000ffffffffccccccccffffccccccccccccffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff000000000000333300000000000033330000
  | 1, 15 => 0xccccffffccccffffccccccccccccccccf0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f50000000055555555555555555555555500000000ffffffff55555555ffffffff000000000000ffff0000ffff0000fffff0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5ffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000
  | 2, 0 => 0xaaaaafafaaaaafafaaaaafafaaaaafafffffffffaaaaaaaaaaaaaaaaaaaaaaaa00000000ffff0000ffff0000ffff0000ccccffffccccccccccccffffcccccccc00555555005555550055555500555555ffff0000ffff0000ffff0000f0f000000000000000ff00ff00ff00ff00ff00ffffff0000aaaa0000aaaa0000aaaa0000
  | 2, 1 => 0xffffffff0000ffff0000ffff0000ffffffccffccffccffccffccffcc00000000ff00ff00ff33ff33ff00ff00ff33ff33fffff0f0fffff0f0fff0f0f0fff0f0f0ffffffccffccffccffffffccffccffccffaaffaa00000000aaaaaaaa00000000ffffffffffffccccffffffffffffccccccffccffccccccccccffccffcccccccc
  | 2, 2 => 0xffff0000ffff0000ffff0000ff000000ccccccccccccccccccffccffccffccffff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00f0f0f0f0f0f0f0f0fff0fff0fff0fff0ffaaffaaffaa0000ffaaffaaffaa0000ffffcccccccccccc0000000000000000ffffffffffaaffaaaaaaaaaaaaaaaaaa
  | 2, 3 => 0xf0f0f000f0f0f000f0f0f000f0f0f00ffffffffffffffffffccffccffccffccaaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccffffcc0000ffcc00000000000000000000fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0000000000000000000000000ffffffffffffffffffffffffaaaaaaaaffffffff
  | 2, 4 => 0xf0f0f0f0f0fff0fff0f0f0f0f0fff0ffffccffcc00000000ffccffcc000000000033003333333333003300333333333300003333333333330000333333333333ffaaffaaeeaaeeaaffaaffaaeeaaeeaaffffffffffffffffffaaaaaaffaaaaaaffffffffccccccccffccffccccccccccaaaaaaffaaaaaaffaaaaaaffaaaaaaff
  | 2, 5 => 0xffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000ffffffffff00ff0000000000000000000000000000000000ffaaffaaffaaffaaffffffffeeeeeeeeaaaaaaaaaaaaaaaaffffffffffaaffaaffffffffffaaffaaffffffaaffffffaaffaaffaaffaaffaa00330000003300000033000000330000
  | 2, 6 => 0xaaafaaafaaafaaafaaafaaafaaafaaaffffffffff0f0f0f0fffffffff0f0f0f0ffffffff00000000f0f0f0f000000000f0f0f0fff0f0f0fff0f0f0fff0f0f0ff00000000ffccffcc00000000ffccffccffffffccccccccccffffffcccccccccc00330033003300333333333333333333ffaa0000ffaa0000aaaa0000aaaa0000
  | 2, 7 => 0xffccf0c0ffccf0c0ffccf0c0ffccf0c0ffff0000ffff0000ffff0000ffffffffffffffff00000000ff00ff0000000000ff00ffffff00ff00ff00ffffff00ff000f0f0f0f0f000f000f0f0f0f0f000f00f0f0f0f0fffff0f0f0f0f0f0fffff0f0f0f00000f0f0f0f0f0f00000f0f0f0f0ffffffffccccccccfcfcfcfccccccccc
  | 2, 8 => 0x555555550000000000000f0f00000f0f0f0f0f0f0f0f0f0f0055ffff0055ffff0055ffff0055fffffffffffff0f0f0f0aaaaaaaaa0a0a0a0fff0fff000000000fff0fff000000000ffffffffffffffffaaaaffffaaaafffffffffffffffff0f0f0f0f0f0f0f0f0f00000ffff0000ffff0000ffffffffffff
  | 2, 9 => 0xffffff00ffffff00ff00ff00ff00ff00ffff0000ffff0000ffff0000cccc0000aaaaaaaaffffaaaaaaaaaaaaffffaaaa0000000033333333ffffffffffffffffffccffcccccccccc0000000000000000ffffffccffffffccffffffccffffffccaaaaffffaaaaffffaaaaaaaaaaaaaaaa00550000005500000055000000550000
  | 2, 10 => 0xffccffccffccffccf0c0f0c0f0c0f0c0f0f0fffff0f0f0f0f0f0fffff0f0f0f0ffaaf0a0ffaaf0a0ffaaf0a0ffaaf0a0000f000f0f0f0f0f000f000f0f0f0f0f0000ffff0000ffff5555ffff5555ffffaaaa0000ffff0000aaaa0000ffff0000ffffffff00000000fffff0f000000000ffffffffffffffffffffffffcccccccc
  | 2, 11 => 0xffffffffffffffffffaaffaaaaaaaaaaffffff00cccccc00ffffff00cccccc00ccccccccccccccccffccffccffccffcc000000ff000000ff000000ff000000ffffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000ffaaffaaffaaffaaf0a0f0a0f0a0f0a0aaaaffffaaaaaaaaaaaaffffaaaaaaaa
  | 2, 12 => 0xffaa0000aaaa0000ffaa0000aaaa0000fffcfffcccccccccfffcfffccccccccc0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0affffffffffccffccccccccccccccccccffffffff00330033ffffffff00330033cccccccccccccccccfcfcfcfcfcfcfcfaaaaaaaaaaaaaaaaffaaffaaffaaffaaffffffffffffffffffffaaaaffffaaaa
  | 2, 13 => 0xff00ff00ff00ff00ff00ff00ffffffffffffffffccccccccffff0000cccc00000033003300330033ffffffffffffffff00550055000000000055005500000000ff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0aff00ff00ff00ff00ff00ffffff00ffff
  | 2, 14 => 0xffffffffffffffff005500550055005500000000000000005555000055550000ffffffff00000000fff0fff000000000aaaaaaaaaaaaffffaaaaaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaffaaffaaffaaffaaffaaffaa00000000aaaaaaaaffffffffaaaaaaaaaaaaaaaaffffffffccccccccf0f0f0f0c0c0c0c0
  | 2, 15 => 0xffffffffffffff0000000000000000000000ffff0000ffffffffffffffffffff0033ffff0033ffff0033ffff0033ffff00ff00ff00ff00ff00ff000000ff0000ccccccccccccffffccccccccccccffffffccccccffcccccc0000000000000000f0f0f0f0f0f0f0f0f0f0f0f0ffffffff00550055555555550055005555555555
  | 3, 0 => 0xaaaaaaaaaaaaaaaaafafafafafafafaf0000000000ff00ff0000000000ff00fffffff0f0fffff0f0aaaaa0a0aaaaa0a0ffcc0000cccc0000ffcc0000cccc0000aaaaaaaaaaaaaaaaaaaaaaaafffffffff0f0f0f0f0f0f0f0f0f0fffff0f0ffffffffffffffffaaaaaaaaaaaaaaaaaaaaffaaaaaa00000000ffaaaaaa00000000
  | 3, 1 => 0xffffffffffccffccffffffffccccccccffff000000000000aaaa0000000000000000ffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff0000000000000000333333333333333333333333ffaaffaaffaaffaaffaa0000ffaa00000000ffffffffffff0000ffffffffffff00000000000000000000ffff0000ffff
  | 3, 2 => 0xff00ff0000000000ff00ff00ffccffccffcc0000ffccffccffcc000000330033003300330000000000000000ffaaffaaf0a0f0a0ffaaffaaf0a0f0a0fffffffff0f0f0f0fff0fff0f0f0f0f0ffffccccccccccccccccccccccccccccffffff00ff00ff00ff00ff00ff00ff00fff00000fff00000fff00000fff00000
  | 3, 3 => 0xffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000ccccccccffccffccccccccccffccffcc000000000000ffff000000000000fffff0f0f0f00000f0f0f0f0f0f00000f0f0aaaaaaaaaaffaaffaaaaaaaaaaffaaffffaa000000000000ffaa000000000000ff00ff00ffffffffff00ff00ffffffff
  | 3, 4 => 0xfffffffffcfcfcfcfffffffffcfcfcfc000f000f000f000f000f000f000f000ff0f0fffff0f0fffff0f0fffff0f0ffff000000000f0f0f0f000000000f0f0f0f00ff00ff0000000000ff00ff00000000ffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000000000000000f000f000f000f000f0f0f0f0f0f0f0f0
  | 3, 5 => 0xffff0000ff000000ffff0000ff00000000ff00ff00ff00ff0000000000000000ffffff00ffff0000ffffff00ffff0000fffafffafffafffafffafffafffafffa00000f0f00000f0f00000f0f00000f0f00000000000000000f0f0f0f0f0f0f0fffffffffff000000ffffffffff000000f0f0f0f0f0f0f0f0ffffffffffffffff
  | 3, 6 => 0xff000000ff000000ff000000ff0000fff0fff0fff0fff0fff0fff0fff0fff0ffffffffffffffffff000000ff000000ffffffffffffffffff00ff0000000000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00ffff0000ffff0000ff000000ff000000fffffffffff0fff0fffffffffff0fff0
  | 3, 7 => 0xf0f0f0f0fffffffff0f0f0f0fffffffffffffff0fffffff0fffffff0fffffff0fff0fff0fff0fff00000000000000000ffffffffffffff00ffffffffffffff00ffffff00ffffff00ffff0000ffff0000fffff0f000000000fffff0f000000000ffffff00ffffff000000000000000000ffffffffff00ff00ffffffff00000000
  | 3, 8 => 0xffff0000f0f00000ffff0000f0f00000fffffffffffffffffff0fff0fff0fff0ffffff0000000000ffffff0000000000ffffffffffffffffffffffffffff0000fffffffffffffffffffff0f0fffff0f0ffffff00ff00ff00ffffff00ff00ff00fff0fff0fff0fff0f0f0f0f0f0f0f0f0ffff0000000000000000000000000000
  | 3, 9 => 0xfffffffffffffffffafafafafafafafaffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0fffcfffcfffcfffcfffcfffcfffcfffc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x8080102800a0403808140550201c040902a81010020300140807010180aa040180802005
  | 6, 0, 0 => 0x201c040a0f801808070d8083c0060201c041d0680180e1c010041a006020202802008018080700830240560201c3606090018081a010041a0060201c320a0680183004010340c176020582a0200801808070a008020560201c0413030018220403828240060881c04060800181e0e00834180b6
  | 6, 0, 1 => 0x2058042f060018082e010340c0060201c040116801808070102858006020ac020d1500185207140340c0060c0100e020689d8082603808140060201c04250300180e020f03420006038903201068018460200834440060c0100e020688580e0d030482000602020020c09001808070103440006
  | 6, 0, 2 => 0xc0100e0a0684980836008346a0060c01c040d0304180802008cc2e006020200401060158300404008020c601034421708001830041a008020c6038081a30080018220417008020060201c043319001830040386c040660c04408070102980e3100834180060203c040d03001808070d80860006
  | 6, 0, 3 => 0x201c1c0d0300188623010281a0060201c0442060158382e010041a0060201c820a06801808401f8341800602058043e0600180807010047a0061e008020d1a8018760403808140060201c043a068018082e00834240060201c04390300180e38140041a006020084a300b8018082e008346e006
  | 6, 0, 4 => 0x201ca40106145808070c9401a006038089e0d080018080726808140060c0105c020083580807270041848602134044c0600180e020692c200060200814250b80180807011280c0060201c921e0692180847010041a4660386c0421080018080801108180060201c040d22801808020083418446
  | 6, 0, 5 => 0x20081a210b801808072e808020062e008020d08001808070c804180560396c04010682d822070e008020060201c045a06015808072c8080c0062c08c04010600180807070041851603870040d030018ae560c8041a0c60881004300b8018aa0200834a800602008020d2980180e02008cc20006
  | 6, 0, 6 => 0x2b81c040d0302d82204010282e0060201c040c1901580e1c00834240060201c2c02030018c64d01004180063101c040106831808020689c2e00603870020d1b8018080701034c20060201c040a30001808020697c2e0060201cbc020680180807010180051602020045a060018080d180482e006
  | 6, 0, 7 => 0x20b8041e0680180807011b0006b60201c040135015808070d808420060c010040d1805d8080a068482e006021a4040d031198040d0305c20006020081a680b8018080733804180563306008070102980807328340c00602008020c0b8158c80701004180b60206c04060b801808080103064006
  | 6, 0, 8 => 0x386c04060800183004010281a176020b8040d19001808073880418486380100e02008318220701028200060201c04251800180856010340c006038081a27080018de160100418006039bc040d03001830070e008020d6021342a02008018040106830dc0060202004013500180e02069b420006
  | 6, 0, 9 => 0x3a808020d0600182204038083c00602008e80d0b801808070c8340c00607808020d2a00182204038182400637904020d0611980e0a06848200060205804011a8018080701018006b604008020c080018085c010041a006330100e020300180807011cc1a00603808020c0801580807011c80c006
  | 6, 0, 10 => 0x201cf402030018081b17008020060201c040616001808791580418006020980e02030018220403808600060201c360236001808070f034240060c0100e1b0102980878010041a0060201c04013b8158080f010281a006020b8040a06801808070107c0c006039d838020080180807010284a006
  | 6, 0, 11 => 0x1d8100e020300180e1c01034640060201cfa020500180807070281a0060c0100e020f03583004038340c12603838020d2a00180e1c0c8041a0060201c1a300900185c020083420006039f00401068018de02008346a00603870041e06801830110201c040660c01c040a068418084d3d80818006
  | 6, 0, 12 => 0x20084a060b80180807418041800637809040d0611980e0200835020064001c04010600183004038081a3062188c040d030018220701084200060201c04013f8018080700834187e60202004010600180807208340c0060e008020d0b80180807010cc0c006020d0040106001808070100418056
  | 6, 0, 13 => 0x2154040d030018080701035100060386c3802008018080701028005160221c0401060018040d1805c20006020b892010692180807010050c0060213480010600180807008cc240060201c9a020300180e0206a14200060206c04300b80180e0d1084820006020081a840b80180e1c010281a006
  | 6, 0, 14 => 0x1482050010600180e0200834188d60c0100e02008cd8080701018c000603a300401068018081b010282e0061481c5001060158300701034421062b81c040a0682d808070c804186b60201d1602008018082e010041a00603994020d2a001808070b008140060201c048a06801808020083112006
  | 6, 0, 15 => 0x88100e0213801808020f0342e00602158040a0680180807480081a006020340c120b801808160120818006039bc040a06801822040380842006330600807010198088f008341800602104020d1a80180e28008351c0060201c920d0312182204010182e006021a4040a069198040a0685c20006
  | 6, 1, 0 => 0x80701028006b61e01c040d0300180e1c248041a4860225c04010600180896158041a0060201c0495030018cc0403808140060386c040a0800180894158340c0060201c1a2109001808071b0340c0060224c04010683181e0249034180b60213404011a801808070100522006
  | 7, 0, 0 => 0x10c0807010340c0070000802250605c20007000100e0206a7c64007000100e0200a7858007000100e02068313a0070027008070100418007000100e4906830644870026c08070100418007000440802060c82e0070006008074d0081a0c7000100401061802e007000100e190083418007000100e0200835320070001c042800834a80070015c1e0200834180b7000100e020083530007
  | 7, 0, 1 => 0x1c040106aa020007000102802068c82e0070019830040380818327000100e02008354e007000109a021580418007000100e02008354c007000109201068302e487000000e1c010041a006000100401528302e007000600807012481a0c7002900e0200834180070001c4802008342000700044080751808020070001144070100418007000600807010041aa17000100e020083540007
  | 7, 0, 2 => 0x600807012bc1a0c7000101a0c190482e00700010d207010281a007000100ea3008346e007000100e0200ab818007000100e1b0113018007000440807010055a007000100e1b0100558007000440807011a864007000100e0200aac18007000100e020083554007000100e02009a8c000700010040106a7c2e00700010040d350182e0070001c9a020083020007002a408070100418007
  | 7, 0, 3 => 0x100ea30083424007000100e4900834d4487000440802009a82e007002dc0807010340c007000100e1b010056c007000100e025a83418b470015c0e0249034180b7000100e0206acc6400700010360200a842e007000100e020083564007000100e0200ac41800700198300401004181770006008073d8081a0c70001004010605c00b070001c281c010041a007000600807010f81a0c7
  | 7, 0, 4 => 0x15c0e0257834180b7000100e0d350c82400700010040106acc2e007002f408070100418007002f008070100418007000100e0206831760070004408070100418057000000802050342e00600010040106ae82e007000600807070041a0c70001c044c0683020007000100482068302e0070001c040106ab020007000100e020083572007000100eb80100418007000102a020083400467
  | 7, 0, 5 => 0x100e0106b1824007000100e020083418c5700011881b0100418007000100ec3010041a0070001d461c010041a007000100e0206b084e0070004408080100418007000100e140100400517000600807010340c00700011282b06830640070001d8202008342000700198300403808026a700010d2020083418c07000117e020083418467000100ebe008341800700008020d5085c20007
  | 7, 0, 6 => 0x3340e020083418007000100e160a008020070010cde02008341800700044ae0701004180b7000100ecc010041800700060080765808020d7000100e020503400ca7000100e0106048005170015c0e0e00834180b7000100ec9010041a0070001190070100418007000100e0205034000b7000440807200041800700010020d350482e0070031cae07010041a0c7000102802050342e007
  | 7, 0, 7 => 0x100e1b060c8240070015c0e14010041a0b7000100e5b010041a007000100e3600834d40070006008020683064177000100e160083024007000100e150103464007000100ed0010041a007000100e020983064007000100e1b010053e007000100ecf0100418007000100e1b011a80c0070001d9c020083420007000100e1b0a00864007000440e02060c8200070001c04010618020007
  | 7, 0, 8 => 0x100e0226035580070015c0e0106830240b70001c040106a7c200070001c040d35018200070001c480200834000b7000102a02008342e0070001c2802068c820007000100401098302e007000100e2b2d0341800700011282b00834d400700060080751808020d70004408690100418467000103614010042e0070001c920106830204870004404010605c20007000a40e282d03418007
  | 7, 0, 9 => 0x35808070100418007000600807010041aad70001c040d59884200070000008070d80814006000f00e0200834d400700060080701034d4327000100e025a83418d570001c1a0c1904820007000100ed40683024007000100e02009a92a007000100e0206831a6007000103601060482e007000100e1b0120818007000440807011081800700011a4020083418007000100e020083000d17
  | 7, 0, 10 => 0x1c04820683020007000440e6f01004180070006008da03808020c7000100ed90c8041a007000100e020084cd4007000100e0106831b0487000440e02009a82000700010ac025783418007000100e4141034180070006008072c808020c700011ae07010281a00700010d214010041a4670005004010685c20007000112807010281a0070019830070100418107000100e1b0100566007
  | 7, 0, 11 => 0x100e0106849bc007000002204038080c006000100e15010281a0070001c040106831ba007000100e1b009a824007000100e0200831b8007000000e020503420006000100e1b0a008140070015c0807010340c0070006008070100418517000a40e280683064007000100e0200835b600700010d201068302446700060080200834d4177000100e021283064007000041a0c0905c20007
  | 7, 0, 12 => 0x1c28020503420007000100e0200b9418007000100e0200831c8007000100e0200835c6007000a40807010281a0070001cde14010041a0070006008070b008020c7000a45001068302e007000100e020688420007000100e0200831c40070004408070138418007000101e0206830640070004408560100418007000100e020083000e07000100e0200835be0070019008070100418007
  | 7, 0, 13 => 0x100e0206a846000700060081b010041817700000080706818240060001c040106831d40070004408077480802007000100e1b0a80802007000100e02068d40c007000600807200041a0c70001cde01068302400700010ac14010041a0070025056010683020007000100e0106831d0007000100e0200835ce007000100ee6010041a0070001c020d35048200070006008070d80818327
  | 7, 0, 14 => 0xa40e24010041a007000101e0200834d4007003c8040106831e2007000100e0206a8464007000105c0200834d4007000100e0200831e000700011de4d0100418007000100e0106049dc007000100e0200835da007000600e020683064107000a40e2800834d4007000100e195783418007000100e0206831d80070001dd601068302000700010ac010683024007000100e0200894d4007
  | 7, 0, 15 => 0x4408070c80418007000600401068302e107000100e025787c180070001c2a020083420007000100e022603418007000105c49010041a00700044080701168180070019808070a00802007000100e0200bd818007000113402068302e0070001c0401098302000700011ea0701004180070201de8020083418008000440807010046a0070001c36140100420007003cc0e6f0100418007
  | 7, 1, 0 => 0x100e020083600007000100492068302e0070001046160100418007000100e23010340c0070001004017f8302e007000100e027f034d4007000100e1401004006b70019808070083024007000100e0200835fa007000100e0200835f800700010040106831f6007000100e14013e81a0070006008070d808026a70001c36010604820007003e4040106831f0007000100ef70100418007
  | 7, 1, 1 => 0x10043e068302e0070001004af068302e007000100e5a0683024007000120a020083418007000100e01068d424007000600e0200834d4107000100e0200c1018007000100e140c8041a007000100e9a01034d4007000100e020083606007000ec52071400418007000100e0106048006b70004408070a004240070015c080701004185170001204020083418007000100e010683202007
  | 7, 1, 2 => 0x424084d01004180070001c04011283020007000100e02008e4d4007000003004038081a066000100e14010043e007000100ea3010781a007000100e0200c2018007000100e02008360e007000100ece010041a00700010f2070100418007000100e02578360c007000101e1b010041800700010f602068302e007000100e0e0683064007000100e1b010bc18007000600e6f010041a0c7
  | 7, 1, 3 => 0x100e49010340c007000100f0d0100418007000112815010041a007000100f0c0103418007000100e7b01034d4007000100ecb01034640070001216070100418007000100e0257834d4007000100e027d0355a007000440807010060c0070003c04010683020007000100e010f83024007000100e020083444007000101c01068302e007000100e020083614007000600856010041a0c7
  | 7, 1, 4 => 0x104c0700830240070004408070100584007000100e47010041a007000119602008342e007000100e0e00834d4007000100e02008e4a8007000100401068321e007000100e1b0100542007000100e140100458007000100e020083000b070015cac0200834180b7000100e0206acc42007000600e1b0100418107000104c070a00802007000100f0e010041800700011ae15010041a007
  | 7, 1, 5 => 0x6022040380418127000600807011681a0c7000100e020681800467000100f12010041a007000100e02069500c007000600807010041a357000100e0106c1824007000100ea30103464007001a4de0200834184670001d3402068302000700060080701004186b7000100e010604858007000100e0200830011170006022040385004017000100e1b0124818007000100e020083620007
  | 7, 1, 6 => 0x100e028d03418007000100e02068c95a0070001c040106832320b70001c040106c6020007000114602008342e0070026c300403808020c7000122e0200834180070001c04920683020007000100e0200c5818007000100e1b010f8180070006008070c8041a0c7000100e1b012bc18007000122a010683228007000100e0200928d4007000600807898081a0c70001c040106a8420007
  | 7, 1, 7 => 0xe0206884200060001c043e068302000700010040d350c82e0070001c04af0683020007000100e02008364000700010040112a842e007000600807010043e0c7000100e02068323e0070006008070a0041a127000100f1e01004186b700044080701004a80070001d7e0200834180b7000100e02008363a007000100e0200c7018007000100e0200830011b7000100e590103064007
  | 7, 1, 8 => 0xec08070a00802007000100e0200830000570001c380200834d4007000440807918080200700044080720804180070000008070100466006000100f22010041a00700158de020083418007000100f21010041800700010b202008302e0070015c0e1900834180b700061520403808020c7000100e02060c8005170001cf602068302000700010040106ab42e0070010c084d0100418007
  | 7, 1, 9 => 0x60080701004182c7000100e020083250007000100e010695024007000104602008346a00700060082603808020c70001c3849010041a007000100e029383418007000ec0f2601004180070015c0e020087c180b7000100ea3010281a0070010c22230100418007000100e02008324a007000100e1601030640070001004010605c00517000100e0200832480070001c1c010683020007
  | 7, 1, 10 => 0x100e02050355a007000100e4900834192d70015c0e0206830640b7000100f2c010041a007000102c02008302e007000100e02068182e0070004408070100656007004a80807010281a0070003c040106830000b7000100e5901004d4007000600807010041b067000440e0200acc20007000100f29010041a007000ec080700830240070006008073d008020c70006008075c008020c7
  | 7, 1, 11 => 0x15c0401068302e0b7000100e1b5180802007000100e020083262007000100e020083660007002dc0e0200834a8007000108001068302e007000100e7d1200802007001bc04010683000467004bc092e010041a0c70004408071200802007000100e02009a8005170001d96020083420007000100e0206818200070010c4614010041a007000103602060c82e0070010c0807010281a007
  | 7, 1, 12 => 0x4a80e24010041a0070001c020d5984820007000100e02008366e007004d80e029a8341800700010d2020683064467000102802008942e007000100e1601004d4007000100e029a03418007000081a0c1905c200070001c04010604266007000a40807010041805700158460200834180070015c0e02008360c0b70001264070100418007000600807010041ac270010c46010683024007
  | 7, 1, 13 => 0x101e0200834180070015c0e0200834d40b7000100e240083424007000100e027f0353e007000100e020683276007000100e4d0a00802007000100e4000834d40070001c053a0683020007000100225060482e00700010ac190083418007000a4080801004180070001d46020083420007000100e1b010055a0070001c05390683020007000100e1b011a864007000100e029c00418007
  | 7, 1, 14 => 0x100f3f010041800700060760403808020c7000127c02008341800700010ac020087c180070001c040106ab420007000100e4d00830240070001c040d350c820007000600807010041a547000100e6500834d4007000100e02008351c0070004408070113018007000103602009a82e007000a40f3d00834180070004408070100558007000100e02140340c007000127801068302e007
  | 7, 1, 15 => 0xec08080100418007004d80f43010341800700008020d3505c2000700010040106d082e007000100e02a08341800700010d216010041800700010d207010340c007000600807010281a0070004408076080802007000100ed9010041a0070001004010683280007000100e1b01004180570001cde02068306400700044080200a842e0070001cb2020083020007000ec08070100418057
  | 7, 2, 0 => 0x100e020083690007000608623010041a0c7000100e0106ab0240070016008070100418007000100e02008368e007001bc0401068302e00700010101b01004180070001c0401060400051700358300403808020c7000100e02068328c007000100e02008368a007000600807208041a0c700010d20200834d4467000100e14011301a00700010ac020683064007000100e020083688007
  | 7, 2, 1 => 0x10ac02008360c0070001c040106d342000700010020d508482e007000100e0200bfc18007000100e02068193e0070001c2c0200830200070053008070100418007000100e0200cac00517000100e0200830014b70015c0e1b01004180b7000100e02158340c007000000802068182e006000129416010041800700010040106d242e007000100e080100418007000100e4c0683024007
  | 7, 2, 2 => 0x100e0206818000b7000100e1401004c000700044080724804184870001c040106d482000700060080200894181770001c80010683020007005440e0200834180070001cde0200834d400700540080701004185170019808070103064007000100e0200836300070001c3602060c820007000440807010053c007000100e1ba78041800700044094e0100418007000600e020083566107
  | 7, 2, 3 => 0x60080726808020c7000100e02068d4640070015c0e0200834a8007001980802008302e00700010ac0200834d400700010d21b0100418467000100e0206832a8007000100e025783418007000100e02060c8006b70006c04010605c20007000100e190087c18007000440807010053e007000440807011a80c0070004408070a00864007000100e0200836a600700060080712008020d7
  | 7, 2, 4 => 0x44c6070100418007000100e02009293e007000100e4901004186b700010040106d602e007000100e0200d5c180070001004010605c006b7000100556068302e007000100e190683064007000440814010042e007000100e01840302400700010d2410083418467000100f55010041a007000100e1b011081800700011de021f83418007000440807060c824007000ec08070110818007
  | 7, 2, 5 => 0x100e020f83064007000100e14068c82400700198080701004d4007000100e02009c8d400700010040106a602e0070015c0807010281a0070001c3602009a820007000440801060482e007000440807012081800700010045a068302e007000600807ae808020c700010560106832b80070001c040106832b75a7001a404010683020467000100e0200d641a007000100401068d42e007
  | 7, 2, 6 => 0x8070d8080c006000100ea3010041aca700011282b1f03418007000100e19008360c007000600807011301a0c70019830040385004017000100f5f010041a0070001cde1b01004180070004408070100566007000600807010041aac7000100e0106a7c2400700012bc0701004180070010c0815010041a007000100e0d3501824007000103201068302e0070000022040380814006
  | 7, 2, 7 => 0x4408070a00814007000100e49010781a007000600807b0808020d70001004010f8302e007000102801068482e00700060080760808020d7000100ea3248041a487001983004038041812700012c007010340c00700010ac1b010041800700000080701004180560001128160100418007000112807010340c0070001cde4100834180070006008020083542177000100e02009a8006b7
  | 7, 2, 8 => 0x100f680083418007000100e820683024007000100f67010041a007000104c070103064007000100e1900834d4007000100e2e010041a0070004408941580418007000100f660100418007000100e96010041a0070000008080100418006000100e1401036ca007000100e0200d90180070058c08070100418007000440807009a824007000100e020087e0c007000100e0200d8818007
  | 7, 2, 9 => 0x6022040380818327005b4080701004180070006008070100418607000100e0206c1864007000100e0106acc24007000100e0206818004870015804010683020007000100e7a01030640070000008070503424006000100e0200836d8007005ac0807b50041a0c7000100e02069aad2007000000e020681820006000100e020083266007000100e4e0100418007000100e02060c858007
  | 7, 2, 10 => 0x4408070a8080200700010d202008355846700010040106c182e007000100e14050342400700010d202008346a007000100f6f008341800700010f402008302e007000a40807010340c0070001004010605c58007000100ecf0c8041800700011e6070100418007000100e029d034180070001c460200834a8007000100f6e0100418007000104c02008302e007000100e020087cd4007
  | 7, 2, 11 => 0x100e0200836e8007000100e0200836e60070006008070a0081a327000100e1b0116818007001980e020083020007000100f72010041a007002f40802008302e007000100e0206b08640070001c040106dc420007000100e0200dc018007000ec08070116818007000100e1b010046a007000602204010041817700010d2022603418467000100e02068dc0c007000100e020089542007
  | 7, 2, 12 => 0x100e7a01004d400700010042b008346a00700060080706830641270001c040106040006b7000100e02009a858007000101e024903418007000100e0200836ec007000440e14010042000700011b4070100418007000100e02008358c007000104c0701004d4007000100e1b0c80418007000100e020681824007000100e23010281a00700060080701034d40670001eea020083418007
  | 7, 2, 13 => 0x600807012081a0c7000100e020083454007000100e0200830017a70001c32010683020007000100e150083424007000100e2b1f03418007000100e02bc8341800700060220403808026a70008c04010683000c07000440e0106048200070001c045a0683020007000100e0200836f0007000100e0200836ee007000600814010041a1770001c0401068d42000700010040106b082e007
  | 7, 2, 14 => 0x100e0200834197f70001c04010f83020007000100e38010041a0070001c28010684820007005f80869010041a0c7000a422071400418007000100e0200832fa007000100e0106832f8007000100e0200dec18007000600807010041ab37000100e02008369a007000ec0807010306400700000300403808140d6000100e1c010041a007000100e0206950640070006008010683024177
  | 7, 2, 15 => 0xec08073380418007000100e49010281a007000100e026a0341800700060080700834d41270006008070a008140d70004408070100466007000ec0802008302e007000100f80010041a00700044080f0100418007000100e410683064007000101e0e008341800700000082e010041a006000109a020083000467000100e0200830a2487000100e0200836a4007000100401069502e007
  | 7, 3, 0 => 0x18c46020083418007000100f840100418007000100e020083706007000100e011283024007000101e14010041a0070010c4c2301004180070001c040d598c820007000100e02c103418007000980e02008302000700010282e010041a007000108201068302e007000100e020083702007000600894158041a0c7000100e14010044a007000100e1b010060c0070010c46020683064007
  | 7, 3, 1 => 0x100e02068c02e0070006008070d85004017000100e240103464007000100e020503400467000602207010041810700012c002008346a007000100e0200835bc007000101e01068302400700010d20241034184670004408074d00818007000100425060c82e0070001c040106c1820007000100f3c0083418007000ec080701004d4007000100e405a834180070001cf4020083020007
  | 7, 3, 2 => 0x44080701248180070010c04010683312007000100e0e490341800700044080729004180070001004010683310467000100e4d0103064007000100e02008370e007000100e4100834d40070001c5001068330c0070004408070100542007000100e02009a8660070006008070a808020d7000100e02008370a007000100e0200ad8006b700060080701004260c700008020d5985c20007
  | 7, 3, 3 => 0x1cde024103418007000109a02008302e007000100401068331a007000100e0106833180070001cde02008341800700011cc02008342e007000600e14010041a1070001c040106b08200070010c460200834d4007000104802008342e00700060080796008020d7000100e02008331600700011462e010041a007000100f8a010041a007000100e0200836840070006008070d80418127
  | 7, 3, 4 => 0x11df900103418007000100e0106a8424007000100401129a82e007000100e0200831dc00700010040d508c02e007000100e0200830166b7000100e0206ab06400700010ac0200834180070004408073d808180070063c08070100418007000600e010683024107000100e02008371c007000100e020083692007000440807010f818007000440807012bc18007000100e1b01004a8007
  | 7, 3, 5 => 0x100e24010281a00700010040106ab02e007000100e4d01004d4007000605207140041a0c7000100e14012bc1a007000100e020083001957000100ec10103464007000100f94010041a0070004408070700418007000600807010044a0c70001c0401069502000700010040d508c82e007000100f930103418007000100e0200e4818007000100f910083418007000100e920683024007
  | 7, 3, 6 => 0x10059b068302e007000118202008342e007000100e020083734007000100e023880418007000100e3e0683024007000100f99010041a007000100eaf0683024007000100e02050342e0070001f3001068332e00700011ee02008302e00700060080f010041a0c7000100e0200836e20070010c461b010041800700010044c068302e007000ec0e020083020007000100f960100418007
  | 7, 3, 7 => 0x100401820302e007000100ea3010340c007000100e0226034d40070001004010683345a17000600807016801a0c700044080765808020070067f3c07010041a0c70001c0401ce83020007000100e0200836b00070008c04010683338007000100e7d0a00802007000100e02060c8c0007000100e02ab03418007000100e0205034200070001c360200acc200070001c82010683020007
  | 7, 3, 8 => 0x100e1b1200802007000000802068c02e00600010aa0200834d4007
  | 8, 0, 0 => 0x80701004182c0038000807010041a0cc400200000020980e020083000e00021a40e02410341800800044080711808020c00400008020083418177c00200007010041a0c09040010000201c04010683346008000100e029e8041a0c00400076040386c040106002000000201c04010f83000e00000100e14008342400700011de07010041a6a0040005207010041a0c08002000000201c32010683000e000201c040106832b6008
  | 8, 0, 1 => 0x300403850040106b800000403808020d61001c00040380802250605c010007781c040106830200080001005a50083418170040000807010041a0cd10020000403808020d06001810000201c460106830240080000030110201c04010638000807010041a0cd2002000182b8100e0200834190002181c46020083418008000000807010041b0600380008ef0386c040106002000000201cf4020083000e000201c4614010041a008
  | 8, 0, 2 => 0x100e49008341812004000003b0201c040106001c00110201c0401060008d000000100e0200834a800700060099e03808020d06400008070a124040106802000430201c040d060c8010003306008070100418008000a40807248041a0c004003520403808020d06002001a80201c0401068300100000060080700834181270069c220403808020c0040000807248041a0c00122000110201c920200830010000201c0401068334c008
  | 8, 0, 3 => 0x10c0807010041a6a00400008070d808020c3000200004038041a0c090008d0000010c46020083418007000100ea324808020d00400008070a008020d0011a0019f0201c04010683001000000100e410083418007000100e02008354217004000080751808020d35002000180201c46020083419000088100e020083000518004bc300403808020d064000c60403808020d060020004302008020d0605c01000024540401068302e008
  | 8, 0, 4 => 0x100e02008341800d740003004010041a0c0b802000000201c9a020083000e00088100e02008302e008000135a07010041a0c004000000403890040106801c0136088100e02008300100003808020d06041e2008000100e9a010041a0c0040000807d6050040106802000180201c040d060c801000000100401128302e007000100e020083419ab0040000807010041a0cd50020000003808020d5984000e000c0100f2e010041a0c8
  | 8, 0, 5 => 0x540220403808020c00400008070a008020d0b8020000403afc040106830010000201c372601004180080010c08070d808020c0040000807010047e0d06002000040380b620106830010000201c04010683232008004d808070a008020d00400008070a090040106802001b00201c04010683001000088100e0200830200080010c0869010041a0c0040000807d7808020d06002000b70201c0401069a8010000c0100e49010041a0c8
  | 8, 0, 6 => 0x440807010a0020c004000000403b04040106801c0004038041a0c090400100000010040106a842e0070010c0e0200834181000400008070083418120b8020016b0201c040106830010000c0100e020083418468000600807010041a6a004000000403808980d06001c000403850040106840010000201c04010683338008000000807010041aac00380008073d808020d06002001360201c020d06048010000201c04af0083418008
  | 8, 0, 7 => 0x10d2070a008020d004000ae04010041a0c0b802000047781c04b50683001000088100e025a80418008000100e0200834180096c00030040386c040106002000040380b6a0106830010000004408070103064007000112807158041a0c004000000403808020c30001c00570201c040d060c80100008810d2070100418008000a40807140041a0c0040000807016d0020d06002001b30201c04010683001000d90100e020083418008
  | 8, 0, 8 => 0x100e14012d4020d0040000869038041a0c090020001803808020d06040010000201c040106831f0008000100e010683025a3004000000403808020d4f801c00000201c040d3501800e00000100e14010346400700011de07db0081a0c00400031360201c0401068320000411808020d060008d0000201c04af06830000b8000440807010ac020c004000000403924020d06121c00000881004010605c00e00088100fb60100418008
  | 8, 0, 9 => 0x100fb600834181200400000110201c040135001c000403ad4020d0604801000088100e0200830000b80015c0807010041a6a0040000807010066a0d06002000000205004010685c00e000201f6c14010041a008000600807010041a0c08400000660c0100e0200831c00c70201c04010683001000000100e0d060c824007000100f1e0d808020c0040005204038ac020d060020000403d3c040106830010000c0100e020083418178
  | 8, 0, 10 => 0x6e00807010041a0c00400008070083418120002e0000403808020d350d4010000201c040106831e2008000112807010f81a0c004000080701694020d06002000040388c040d060c8010000201c28020083400ca8000100401068302f1400400008070a008020d0002e0000403808020d066dc01000000100e02008356600700000000403808140d0030000807010041a0cae00200007010041a0c08002b500000010020d060482e007
  | 8, 0, 11 => 0x600807012d4020d064000ae07010041a0c080020000403808020d0600373000000600807010341832700060086903808020d064000220403808020c1600200011022500e0200830010000201c1e02008341800800010460200834181700400000044a0ac020d06001c00570201c360200830010000201e86020083418008000104c0711808020c0040000004038041a6a09001c00180201c04280083419000000100e14010281a007
  | 8, 0, 12 => 0x1128070083418120040000807248081a0c19002000000201c36010604800e000c0100e02158041a0c8000100f15010041a0c004000001802008020d0605dc00180201f6c0200834190000235c0e14010041a0080000008070a808020d003800080711808020d35002000000201c04010983000e00022500e14010041a00800044080701004180024400000040386c280200801c00000881c04010604000e000201c04010683312008
  | 8, 0, 13 => 0x6a0300403808020d06400076110201c040106002000040388c360200830010000c0100e02b50041a0c8000100e0206830640023400008070c808020d06002000290201c28020083401000088100e02008302400800000300403808020d353800000700834181208001c000424808020d0605c010000c0100e0200834180b8000100e140a808020d00400000070a008020d08001c0007cc008020d06040010001484408070100418008
  | 8, 0, 14 => 0x60089403808020d06400000180201c360200831c0004038041a0c090035d000026ec0e020083418008001a40e6f010041a0c0040100e23010041a0c001224000403808020d06618010000388c0401068302000800000080f010041a0c00380008020083418170011a00004039240401069a801000026e80e020083418008000005207140041a0c0038000807c8008020d06002000290201c020d0604801000000100e020089418007
  | 8, 0, 15 => 0x15c0807010041a0c05c00008070103418320b802000047781c2802008340100002008020d0605c01a18000000807010041aa1003800300403808020d06122000040386c92020083001000000600e020083418107000100e02008341800ad4000ae07010041a0c0002e000000201d34020683000e00cf8600807010041a0c8006f00807010041a0c0040000807010041a6a0011a00011023bc0e0200830010000201c0401069a8a8008
  | 8, 1, 0 => 0x1c05bf008341810004000300403808020d0604a00004010041a0c0b84001000000100e7b0103418007000000807012bc1a0c00380008070d808020c0011a000042b008020d0600017000026f80e02008341800800010d2020083418002340000e49010041a0c08002000047781c020d06048010000201c040d060c82000800060520403808020d0640026c04010041a0c0b802000110201c9a0200830010000201c04010683001bd8
  | 8, 1, 1 => 0x100f98010041a0c0040000e23010041a0c0002e0016b0c0100e0200834190000201cde020083418008000100e1b0b008020c0040000807010041a6a08002000040380b820106830010000201c04280683064008000100e0200834d4170040000807010041a0c6c00200007010041a0c080008d000000100e0e0083418007000100e02008341800e04001f204010041a0c0b802001360201c0401069a8010008484408070100418008
  | 8, 1, 2 => 0x133c07010041a0c0040000807010a0020d3500200004038041a0c096dc010000201c042b0683064008000100e1b01004181700400000040103418320b801c000434808020d0605c010000270c0e020083418008004d808070d808020c00400008070c8041a0c0002e00018023bc0e020083419000000100ecb010041a007003c80e020083418100040000802140041a0c0b80200004e101c04010683001000021a40e020683064008
  | 8, 1, 3 => 0x1c0401068302197004000086903808020d0611a0000403808980d060008d0000201c040d060c8000b8004bc0807010041a0c004000086903808020d3500200007010041a0c0b840010000201c040106ab00046800010042b00834181700400009b6010041a0c0b802000047781c800106830010009b01c0401068302000800000080751808020d00380008070d808020c080020000403808021f0600017000020096a01068302e008
  | 8, 1, 4 => 0x100e02158041a6a0040000807010041b060002e0000002008020d3505c00e00950100e14010041a008000100fb6010041a6a0040000807010041a0c002d200004010041a0c0b80017000027140e0200834180080001004010683344170040000807012d4020d35002000000201cb2020083000e000201d4614010041a008007100807010041a0c004000000403808020d56801c0043088100e020083001000000100e02069a864007
  | 8, 1, 5 => 0x8070d80818320038000e02140041a0c08002000290201c045a06830010000201f8e02008341800800010ac07010041a0c0040000807010041a6a0002e000043481c36020083001000000100e1601004180070010c08070083418120040000e0200834195b08002000430201c280200834010000201c2802008355a008000100e0200834d49f0040000807e3008020d06002000000201c040106000a2e000201e5c020083418008
  | 8, 1, 6 => 0x100e02068306400244000000701034183208001c00044a008020d0605c010000c0440807010041800800000081b010041817003800094a0386c0401060020000403ed8360200830010003481c0401068302000800000ae07010041a0c05b800ae0407808020d06002000000201c80010683000e000201c36025a8041800800010d207208041a0c0040000894038081a0c190020017e0201c040106830010000201f901b0100418008
  | 8, 1, 7 => 0x600807008341812004000220403808ce010600200004b001c0401069a801000022500e0200834d40080000008070d808026a003800080200834181700122000040386c040106000170000c0100e14010041a008000000869010041a0c2338000e02158041a0c08002000290201c040d060c80100000008020d0605c200070001f6c0200834181000400008070d808020c001ae00007012d4020d06040010000201c05bf0083418008
  | 8, 1, 8 => 0x100e02008341800d0c000520403808020d3500200000000100e020681800c0002008020d060482e008000000e6f010041a0c0038000807010041a6a001220000003808020d3504000e000201c044c008341800800011e407010041a0c0040000e020083418100002e00004e481c040106830010000201c040d060c824008000100e020083418006ac00030430201c040106832000570201c04920683001000148100401068302e008
  | 8, 1, 9 => 0xec520403808020c00400000110201c280200801c00f90201c040106830010002b8100e14010041a0080010c0823010041a0c00400000660201c040106001c009403808020d06040010000001c36020083020007000139607010041a0c0040000807010041a6a09002001ca0201c040106830010000895c080701004180080015c0807070041a0c0040000807010041a6a1b802000044a01c3602008300100000010ac020083418007
  | 8, 1, 10 => 0x110201c020c09001c01360201f6c02068300100003808020d06040004880015c0807008341812004000000403808020d1a801c00040380b9801069a801000148100e1b010041800800000080701004180035b8026c04038096a0d060020000403808020d5984001000023bc0401068302e008
  | 9, 0, 0 => 0x23bc0e0200834180080201c04010683024008148100e0200834180080201c040106830004880001c04010683020007022500e020083418008000100e1b0100418007000100e0200834d40070201c040106830000b80201c042b0083418008000100401068302e0070201f6c0200834180080201c04b50083418008000100e020683064007021a40e0200834180080201c04280083418008
  | 9, 0, 1 => 0x201c040106830200080201c0401068302e0089b0100e0200834180080201c040106830004680201c92020083418008000600807010041a0c70201c46020083418008000100e010683024007000100e14010041a00700044080701004180072b8100e0200834180080c0100e020083418008218100e020083418008
  | 10, 0, 0 => 0x100e020083418007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 49
  | 6 => 58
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
  | 0, 0 => 0xfff0000000ffff0000003fffff0fc0000ffc00000cc00d8330034a000ffffc3c000000000000000000000000000ffffffffffc0000000000000000039c0000003ffff20000fff00000000ffff003fffc0ffc0000ffc0fc00ff00fc3fc03cfffffffffff00000000000000000
  | 0, 1 => 0xfff0000000ffff0000000000000000fff00000000ffff000000000000fc0fc3ce3e0f0f0e33c3c3bce38e38e332039cccccdab33336a000000000000000000000000000e00000e3000000ff00d83fc034fe00000ff000000cc00d8330034a0000000000ffff0000003ffffb0
  | 0, 2 => 0xfffffff0000ffffffc00000f0000000000e3e00000003ffffb0e380000000039c0000003ffff60e38fffe332039cffffdabffff6f000ffffc3ce3e0f0f0e33c3c3bcfff000ffffffff0000ffc0003f0000fc0fc3cfffffffffffc3c3bcffffffffff00000000003ffffff
  | 0, 3 => 0xfc0fc3ce3e0f0f0e33c3c3bcfc0000ffc00000ff00d83fc034fe00000e3000000ff00d83fc034f0000000000039cffffda8000000000ffffc3ce3e0ffffe33ffffbffff0000000039c0000000000000000fff00000000ffff003fffc0f0000000000fffffffffffffffff
  | 0, 4 => 0xe00000e3000000cc00d8330034a000fc0fc3cfffff0f0e33c3c3bc000fffffffe3e0fffffffc3c3bf0000000000039cffffda80000000000000000ffff0000000000000fff0000000039cccccdab333360fc0000ffc00000cc00d83fc03cffc0000ffc00000ccccd8330034a
  | 0, 5 => 0xfc0000fc00fc00ff00e03fc03cffff0000000039c0000003ffff600000000000039c0000003030320fff03f03c3000000000003c3c43000000000000000000003fffc00ffffff0000039ccccc00333336a000fff0000ffffffffffffffc0f00000000000000ffff000000000
  | 0, 6 => 0xfff00000000cccc00333300a000fff00000000cccc003fffc0afff0000000039c00000033333600000000000ffff0000003fffff0000fc0fc3c039cccccdab03032803ffff003f03ff00ff03c03fc30fff000ffff0000ffff0000003f0e00000ffc00000ff00fc330034f
  | 0, 7 => 0xfff0000000fc000000003fc03c0fc00000000fc00ff00003fc03cffff03f03c3fc633333254fcfcd70000000000ffffccccda8000000000ffffc3cfffffffffffffffbffff000e3000000ff00d83fc034f000fc0fc3ce3fcfcfcfbbc3c3bc000fff0000039cffffdabfffc0f
  | 0, 8 => 0xffffffffff039c0000003ffff60fff000000000000000000000000fff000ffc00000cc00d8330034afff00000000000ffffffc00000ffff0000000ffffffffffffffff0000000fc00fc00ff00fc3fc038f000fff000000000000003fffc0000000000000000ff00003fffc0f
  | 0, 9 => 0xfc0000ffc00000ff00d83fc03cf000ffffc3c0000ffff003fffc0f0000000000ffff0000003c3c3b0fff000ffc0fc00ff00fc3fc03cffc0000ffc00000cc00d83fc03cf000fc0fc3cffe3f3f3e77cfcfbdffffffffff0000ffff003fffc0f000fff000000000000000000000
  | 0, 10 => 0xffffffffffffffffffffc000000fff0000000ffff0000003fffff0fff0000000ffff00000033333600000000000039cccccda8000000000ffffffffc63ffffffc00009f000fff00000000ffff003c3c00c000fc0fc3c00000000000000000e00000e3000000ff00d83fc034f
  | 0, 11 => 0xe00000e3000000ff00d8330034ffc0000ffc00000cc00d83ffff4a000fc0fc3c039cffffdabc3c32cfff0000000039c0000003fffff0ffffffffff039cffffda80000000000000000fc00ff00fc3fc000f000fc0fc3ce3e0ffffe33c3c3bc0000000000fffffffffffffffb0
  | 0, 12 => 0xfc000000000ffff003c3c00c000fc0fc3cfffffffffffffffff000fff00000000ffff00333300a000ffffc3cffffffffffc000000fff0000000ffffffffffc000000ffffffffffffffffffffc000000fc0000ffc00000cc00d8333334afff00003c31c1f00001cc000040
  | 0, 13 => 0xffff0000000000000fff00000000000ffffffffffff0e00000e3000000cc00d83fc034fe00000ff000000cc00d8330034a000ffffc3c00000000000000000ffffffffff039cccccdab33336affffffffffffff0000003fffff0e00000ffc00000cc00d8330034a
  | 0, 14 => 0xe38fffff3e039cccccdab33336a000fc0fc3ce3fcfffffbbc3c3bc000fffffffffff000000000000fe00000ffc00000ff00fc3fc034fe00000e3000000ff00d83fc034f000ffffc3ce3e0fcfce33f3f3be000fc0fc3c0000ffff003c3c00cfff00003c3fffffffffffffffff
  | 0, 15 => 0xe00e030039cccccdab030328000fff0000ffff0000ffc0003f0000fc0fc3ce3fcfffffbbc3c3bc0000000000039cccccda8000000fc0000ffc0fc00ff00fc3ffffcf000fc0fc3ce3e0f0f0e33ffffbc000fff0000ffffffff003ffffbffff0000000039c0000003333360
  | 1, 0 => 0xffff0000003c3c3b0000fc0fc3c039cc0c0c23030328fc0000ffc00000cc00d8330034afc0000ffc00000ff00fc330034f000fff00000000ffff003fffc0ffc0000ffc0fc000000003fc03c0fffffffffffc630000257ffffff0000000000ffffffffffc000000
  | 1, 1 => 0xffff00000000ffffffc00000fff0000039cccccdab33300a000000000000000000003ffffff0000000000039c0000000000000000ffffc3c039cffffdabffff2fe38000e3000000ff00d83fc034fffffffffff0000ffffffc00004ffc0000ffc00000cc00d8330034a
  | 1, 2 => 0xffff0000000000000ffffff0000039cffff003ffff6f000ffffc3c0380ccccc2333332affffff0000ffffffff003ffffff000fffffffffff0000003fffff0fc0000ffc0fc00ff00fc0000000000ffffc3c039cccccdab33332afc0000ffc00000ffffd8330034a
  | 1, 3 => 0xfc633333254cccc95fffe3fe3f3039cccccdab3f3f6b03ffff003f03ff00ff03c000030000fc0fc3cfffffffffffffffbc000fc0fc3cffffffffffffffffffc0000ffc0fc00fffffc3fc03cf0000000000fc6300002540000900000000000039cffffffc000000
  | 1, 4 => 0xff8ffffff2039cccccdab33336ae3ffffe33f039cccccdab33ff7a000ffffc3ce3e0ffffe33c3c3bf0000000000ffffffffffc00000fffffffffff039cffffdabffff6f000000fc00ffffff00fc3c3c3bce38fffffff039cfffffff33336ffffe38fff2039cccccdab33336a
  | 1, 5 => 0xfc0000ffc0fc00ff00fc3fc03cf0000000000e3e00000003c3c3b01c70001ccdfc630000254000090fffe38e332039cccccdab33336a000fc0fc3ce3e0f0f0e33ffffff0000000000039cccccda8000000000fc0fc3cfffffffffffc3c3bce38fffe332039cccccdabffff6f
  | 1, 6 => 0xfffffffffffffffffffff33336ae38fffff3e039cccccdab33336afffffffffffc00ff00fc3fc03cffc0000ffc000000000000000000ffffffffff039cccccdabffffffffffffe332039cccccdab33336a0000000000e3e00000003c3c3b0000fffffff00000000000000000
  | 1, 7 => 0xffffffffffffff0000000000000000fff003f0000ffff03ffffc0f000ffffffffffffffffffc3c3bf000ffffffffffffffffffffffff03ffff003f03ff00ff03c000000e38fffe332039cffffdab33336ffc0fffffc00000ccccd8333334a0000000000ffff0000003fffff0
  | 1, 8 => 0xffffffffffffffffffffffffffffffe38ffff039cccccdab33336afff000ffc000000000000000000fc00000000ffe00000003fffff0e38e38e332039cffffdab33336ae38fffe332039cccccdab33336ae38e38e332039cccccdabffff6afff000000000000000000000000
  | 1, 9 => 0xffffc3ce3e0ffffe33ffffbfffffffffff039cffffdabffffff0000000000ffffffff000000000000ffffc3ce3e00000003ffffb0e38e38e332039cffffdab33336ae38fffe33200000000000000000000fff0000fc63ffff257fffc9f000fc0fc3cfffff0f0e33ffffbc
  | 1, 10 => 0xffffffe332ffffffffdabffffff000ffffc3cffffffffffffffffffff000ffc000000000000000000fff000fffffc00ff00fc3fc03cf03ffff003f03ff000000003fc30fff0000000fc000000003ffffc0fff03f03c300000000000000000fffe38e332039cccccdabffff6a
  | 1, 11 => 0xffffffffff039cffffffffffffffff000ffff039c0000da8000360ffffffffff0000ffffffffffffffff00003c300000000000000040ff8e38fff2039cccccdab33336a000fc0fc3cfffff0f0e33fffffce38fffe332039cffffdabffff6f0000000000ffff0000ffc0003f0
  | 1, 12 => 0x1c71ccdfc633333254cccc95e38fffffff039cfffffffffff6f000fc0fc3ce3e0fffffffc3c3bfffffffffff0000ffffffc3c3c4f1c70001ccdfc633333254cccc95fff03f03c31c1f0f0f1cc000043fc0000ffc0fc00ff00fc3c0038c000000000000000000000000000
  | 1, 13 => 0xfff000ffc0ffffff00fc3ffffff000000fc3cffff0000ffc0003b0fffffffffffc630000257ffffff03ffff003f03ff00ff03c03fc30000fff000000000000003fffc0fffffffffff00000000003fffff0000fc0e030039cffffdabc3c32cfff000ffc0ffff0000fc00003f0
  | 1, 14 => 0xfffffffe3e0fffffffffffbf000ffffc3fe3e0f0ffe3fc3c3bc000fc0fc3cfffffff0ff3c3c3bc000fff0000ffff0000000000000000fc0fc3cfffff0f0e33c3c3bcffffffffffffff0000003fffffffff000000000000000003fffff0fff0000000000000000003c3c40
  | 1, 15 => 0xfffffffe3e0f0f0e33c3c3bcfc0000ffc0fc63ff33fd7fccfdf1c71c71ccdfc633333254cccc95fffffffffffc633333257ffffff000fffffff0000ffffffc00000ffc7000ffcdfc63ff00fd7fc03df000fffffffffffffffffc00000f00000000000000ffffffc000000
  | 2, 0 => 0xe38fffe33f039cccffdbf33336ae38e38e332039cccccdab33336afff0000000ffff0000003fffff0000fc0fc3ce3e0fffffffc3c3bc1c71c71ccdfc633333254000095fff0000000ffff0000003fc03c0fff000ffffffff0000ffc0003f0e380000000039c0000003333360
  | 2, 1 => 0xfffffff0000ffffffc00000f000ffffc3ce3e0ffffe30000000ffffff03c30000ffff003fffc4ffff000ffc0fc00ff00fc3ffffcf000ffffc3cffffffffe33ffffbf0000000000039cccccda8000000ffffc0fc3cffffffffffffffffc000fc0fc3cfffff0f0fffc3c3bc
  | 2, 2 => 0xfff0000000ffff0000003fffc00000fc0fc3cfffff0f0fffc3c3fc000fffffff0000ffffffffffc0f000fff00000000ffff00000000ffc0000ffc0fc00fffffc3ffffcfe380000000039cffffdabffff60000fc0fc3c00000000000000000e38fffe332039cccccdab33336a
  | 2, 3 => 0x3ffff000003ff00ff00003fc30ffffffffffe3e0ffffe33ffffbfe38e38e332039cfffffff33336f000fc0ffffe3e0f0f0fffc3c3bc000000000000000000000000000fc0000ffc0fc00ff00fc3fc03cf000000000000000000003ffffffffffffffff039cccccdabffffff
  | 2, 4 => 0xfff000fffffc00ff00fc3fc03ff0000000000e3e0ffffe30000000fff03f03c31c1f00001cc3c3c43fff03f03c300000f0f1cc3c3c43e38ff8e332039cffffdabf3f36effffffffff039cccccdabffff6a000fc0fc3ce3e0ffffe33c3c3bce38e38ffff039cccccfff33336a
  | 2, 5 => 0xfff0000000fffffffffffffffff0000000000ffff0000003fffff0000fff0000000000000000000000000000000039cffffdabffff6fe38ff8ff3e039cccccdab33336ae38fffe332fffffffffffffff6fffffffe332039cffffdabffff6ffff00000001c1f0000000000040
  | 2, 6 => 0xe3fe38e33f03ffccccdbf33337afc0000ffc0ffffffffffffc03cf0000000000fc00ff00fc0000000fc0000fffffc00ff00ffffc03cf000ffffc3c00000000003ffffbf000fc0fc3cffffffffe33c3c3bcfff00003c31c1f0f0f1cc3c3c43e380000000039c0000003333360
  | 2, 7 => 0xfc00e3e0ff00e03ffffbffff0000000ffff0000003ffffff00000000000000ffff000000000000fff00000000ffffffffffc0f000fff000003ff00ff03c03fc00fff000ffc0fc00ff00fc3fffffffc0000ffc0fc000000003fc03cf000fc0fc3cffe0fff0ff3c3c3bc
  | 2, 8 => 0xfc633333254000000000fff003f03ff00ff03c03fc301c7ffffffffc63ffffffc00009ffc0000ffc0039cccccdab30034a0000000000fc00fffffc0000000ffffffffff039cfffffff33336ffff000ffc0fc00ff00fc3fc03cf000fffffff0000fffffffffffff
  | 2, 9 => 0xffffff00000000ffff003fffc0ffff0000000ffff0000003c3c3b0fffe38e332039cccccdabfffffafff03f03c3fffffffffffffffff000fc0fc3c00000000000000000fffffffc3cffffffffe33ffffffe38fffffff039cccccdab33336a1c70000000fc630000000000090
  | 2, 10 => 0xffffc3ce000ff00e03fc038ffc0000ffc0fc00ffffffffc03cfe38000e300039cff00d83ffff6f03ffff003f03ff000003c03fc30000ffffffffc63ffffffccccc9ffff0000000039c0000003fffff00000000000ffffff00fc0000000fffffffffffffffffffffc3c3bc
  | 2, 11 => 0xffffffffff039cffffdab33336a000fc00000ffffffff003c3c3bc000fc0fc3ce3e0ffffe33ffffbf000000ffff00000000ffc000000ffffffffff00000000003ffffffffffffffff00000000000000000e38fffe3320000ff00d83fc034fe38e38e332039cfffffff33336a
  | 2, 12 => 0xe380000000039c0000003333360000fc0fc3cffe0ffffff3c3c3bc038fff0032039c00ff02803fc20000ffffc3ce3e0f0f0e33c3c3bcfff00003c3ffffffffffc000040000fc0fc3ce3fff0ffe3fc3ffbce38e38e332039cffffdabffff6fffffffffffffffccccdabfffffa
  | 2, 13 => 0xfff00000000ffff003ffffff000fc0fc3cffff0000003c3c3b0fff00003c3fffffffffffffffff0000000000fc630000254000000000fff0000fffffffffffffffff00000000000000ffff003fffc0f03ffff003f039c00cc028033020000fff00000000ffffffffffc0f
  | 2, 14 => 0xfffffffffffc6300002540000900000000000fc630000000cccc900000000000fc00fffffc0000000e38fffffff039cccccdab33336fe38e38e332039cccccdab33336ae38fffe332039cffffda8000000ffffffffff039cccccdab33336a000fc0fc3cfc00ff00fc3c0038c
  | 2, 15 => 0xffffff000000000000000000000000ffffffffffffffffffffffffffffffffff1c1fffffffc00004ffff000ffffffff00000000003f0000fffffffe3e0f0f0e33c3c3bf000fc0fc3c00000000000000000fc0000ffc0fc00ff00fc3ffffff1c71c71ccdfc630000254cccc95
  | 3, 0 => 0xe38e38e33203ffccffdbf33ff7afff000ffff000000000000003f0fff000ffc0039ccc00d8333336a0000000000e3e00000003c3c3b0e38e38e332039cccccdabfffffffc0000ffc0fc00ffffffffc03cffffe38e332039cccccdab33336a0000000000039cccccda8000000
  | 3, 1 => 0xffffc3cfffffffffffc3c3bc0000000000039c0000000000000000fffffff0000ffffffc000000fff000ffffffff0000ffc000000fff03f03c31c1f0f0f1cc3c3c43e38fffe332039c0000003ffff60ffffffffff0000fffffffffffff00000000000000ffffffc00000f
  | 3, 2 => 0xfff000000000000003fffc0f0000000000e3e0ffffe33ffffb0fff00003c300000000000000000e00000e300039cffffdabfc034ffc0000ffc0fc00fffffc3fc03cf000fc0fc3ce3e0f0f0e33c3c3bc000fff00000000ffff003fffc0ffc00000000fc000000003ffffc0
  | 3, 3 => 0xfffffffffffffffff0000000000ffffffffffc000000000ffffc3ce3e0f0f0e33ffffbf000fffffff0000000000000000f000000ffc0fc00ff00fc000000ffffe38ffff039cccccdab3333fa0000000000039c0000000000000ffffffffff0000ffff003ffffff
  | 3, 4 => 0xfc0fc0fffcfffffffffffffc3ff03f000003f03ff000003c000030fc0ffffffffc00ffffffffc03cf03ffff003f0000000000003fc300000000000ffff0000ffc000000ffffffffff0000ffffffc00000f000fffffff000000000000000000000000000fc00ff00fc3fc03cf
  | 3, 5 => 0xffff0000003fffc00fff000ffff00000000000000000fff0000000ffffffff003fffff0ff8ffffff2ff9cfffffebffffef000fff003f000000ff03c000000000000000003ff00ff03c03fc300000000000ffffffffffffffc00fc0000ffc0fffffffffffffffff
  | 3, 6 => 0xfff0000000ffff00000000003f0fc0fffffc0fc00fffffc3ffffcfffffffffff00000000003fffc00ffffffffff0000ffff000000000ffffffffffffffffffffffc03cfffffffffffffffffffffffffc0ffff000000000000000003fffc00fc0fffffc0fffffffffffffffcf
  | 3, 7 => 0xfffffffffffc00ff00fc3ffffffffffffffc0fffffffffc3fffffffc0fffffc000000000000000000ffffff0000fffffffffffffffffffffff0000ffff0000003fffff00000000000ffffff00fc0000000ffffff000000000000000000000000fff0000ffffffffffc000000
  | 3, 8 => 0xfc00000000ffff0000003fc03c0fffffffffffc00fffffc3ffffcf0000000000ffffffff000000000ffffffffffffffffffffffffff0ffffffffffffffff00fc3ffffff000fff0000ffffffff003fffc0ffc0fffffc0fc00ff00fc3fc03cf000000000000000000000000000
  | 3, 9 => 0xffffffffffff9cffccfebff33efffffffffffffffffff003fffffffff000ffc0ffffffffffffffffffc0000ffc0ffffff00fc3fc03cffc0ffffffcffe0ffffff3ffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff4924814ffff5555483fffff0fc0249ffc0b484ee00fc3b803cfffffffffff9252aaaab7eaaaabf92492492abffffffffffd555540fff4924814ffff5555483fffff0492fff25404929ffff003fffc0ffc0249ffc0fc84ff00fc3fc03cfffffffffff9252aaaab7eaaaabf
  | 0, 1 => 0xfff4924814ffff5555483fffff0492fff25404929ffff003fffc0f249fc0fc3ce3e0f0f0e33c3c3bce38e38e332279cccccdab33336a92492492ab9252aaaab7c000000e80249e7406c84ff00d83fc034ffc0249ffc0b484ee00fc3b803cffff4924814ffff5555483fffff0
  | 0, 2 => 0xb6db7eb0000aaaab7c00000f6db4924814ebe95555403ffffb0eba49240106fbd5555483ffff60ebafffe7726fbdffffdabffff6f6dbffffd7ce3e0fafae33ebebbfb6d000dabfb6d60000ffc0003f0b6dfe4febffffffffffffd7d7fc6db6db6d5400000000002aaaabf
  | 0, 3 => 0xb6dfe4febff3f2fafaf7fc3c3bcfc0249ffc0fc84ff00fc3fc03cfea0b6de7626e94ffaadabfc034f92492492abffffffffffd5555406dbffffd7cebe9ffffe33ffffbffff4924814ffff5555483fffff0db6fffb7ebdb7bffffb7ffffc0f00000000006dad5555481555540
  | 0, 4 => 0xe80249e7402484ee00d83b8034fb6dfc0fc3cfffff5f5eb3d7d7fc249fedffffe3e0fafaf7fc3c3bf82092482226fbdffffda95555409240000000ffff5555481555540fffdb6dabfb7deeeeefffbbbbf0ec0249ef402484cc00d83b803cffc0b6dffc0b58ceeeefc3b913cf
  | 0, 5 => 0xfc0249fd40fc84ff00e83fc03cffff4924814ffff5555483fffff0b6d4804814b7de44444839393f049201b014000000000000282803492492000049295555003fffc00ffffff6d54b7deeeee483bbbbffdb6fffb7ebffffffffffffffd4f00092400004929ffff001555400
  | 0, 6 => 0x492fff25400108eeee003bbb80f492fff25404929ffff003fffc0ffff4924814b7de4444483bbbbf06db4924814efed5555483fffff0b6dfe4febfb7deeeeefff9393fc03fdb6003f037b00ff03c03fc3024992448144929ffff0015556b0e00249f7c02484ee00fc330034f
  | 0, 7 => 0xfff4924814fed65500483feabf0fc02496d40fc84ff00483fc03cf49201b0140482111110006c6c0392492492abffffffffffd555540ffffffffffffffffffffffffffffff6dbef54fed6ff00d83feabffb6dfe4febff7fefefefffd3d3fcdb6fffb7ebffffffffffffffd4f
  | 0, 8 => 0xffffffffffffffffffffffffffffff492481492520000002aaaab0fff6dbffd4b6d6ee00fc3baabfffff492481492520000002aaaab0fffdb6dabfffffffffffffffff0fc0249ffc0fc84ff00fc3fc03cf492fff25404929ffff003fffc0f4926db25404929ff55003fffc0f
  | 0, 9 => 0xec0249ef406c84ff00d83fc03cfffffffffffdb7bffffb7ffffebfb6d4804814ffff5555483d7d7f0fff6dbffd4fed6ff00fc3feabfffc0249ffc0b484ee00fc3b803cf249fc0fc3cebe1f1f1e33c7c7bcffffffffffdb7bffffb7ffffebf492fff25400000aaaa002aaa80f
  | 0, 10 => 0xffffffffffffffffffffffffffffffdb6dabfffffffffffffffff0fff4924814ffff5555483fffff092492492abb7deeeeeffd111140000b6db7eb0000aaaab7c00000f492fff25404929ffff003fffc0fb6dfe4febf9252aaaab7e8282bcf80249f7c0fc84ff00fc3fc034f
  | 0, 11 => 0xe00249e7402484ee00d8330034ffd26dbffc0fdadff55fc3ffffcfb6dfe4febffffffffffffd7d7fcefb49248146fbd5555483fffff0fffffffffffffffffffffffffffd80249b7c0fc84ff00fc3fc014f249fe4fc3cebe9ffffe33d7d7bcfffdb6dabfffffffffffffffff0
  | 0, 12 => 0xfe424004929ffff003d7d40c249fc0fc3cefedf5f5eb3d7d7fc492fff25404929ffff003fffc0fffffffffffffffffffffffffffffffdb6dabfffffffffffffffff06db6db6d546dad5555483fffffffd26dbffc0b58cee44fc3bbbbcf9240000283141600001cc000040
  | 0, 13 => 0x92492492abffffffffffd5555406dbdb6dabf0000aaaab7eaaaab0e80249e7402484cc00d83b8034fec0249ff40a484ee00f83b803cf6dbffffd7c8240aaaaa32aaaabfffffffffffb7deeeeefffbbbbfffffffffffffffffffffffffffffe00249f7c02484ee00fc330034f
  | 0, 14 => 0xffffffffffb7deeeeefffbbbbffb6dfe4febffffffffffffd7d7fc9242492540ffff555548155554fe80249f7c06c84ff00fc3fc034ffa4b6df7ebfed6ffaaffffc034f6dbffffd7ce3e8fefee33fbfbbfb6dfe4febfdb7bffffb7fd7d6bc00000000006dad5555481555540
  | 0, 15 => 0xb6dea0ea36b7deccccdab9393f8492fff25402484aaaa482aaa94fa69fe4fe3eeffdfffffbbd7d7fc92492492abffffffffffd555540fd26dbffc0fdadff55fc3ffffcf6dbfd2fc3cebe9f5f5e33ffffbcffffff6d54ffffffff483fffffffff4924814ffff5555483fffff0
  | 1, 0 => 0xfff4924814ffff5555483fffff0b6dfc0fc3cb7dee4e4eb39393fcec0249ef402484cc00d83b803cffc0249ffc0b484ee00fc3b803cfffffff6d54db7bffff003fffebffc0249ffc0fc84ff00fc3fc03cf6db6db6d5400000000002aaaabffffdb6dabfffffffffffffffff0
  | 1, 1 => 0x49249292ab49295555b7ffffc00db6fffb7ebb7deeeeefffbbb94f92492492ab9252aaaab7c00000092492492abffffffffffd555540fffffffffffffffffffffffffffeba6dbe7506e94ff00d83feab6f000b6db7eb0000aaaab7c00000ffe4b6dffebb6d6eeaafffb803cf
  | 1, 2 => 0xfff4924814ffff5555483fffff0ffffff6d54ffffffff483ffffff6dbffffd7ca3c8eeeee33bbbbbfffffff6d54ffffffff483ffffff000b6db7eb6dadffffffd55554ffc0249ffc0fc84ff00fc3fc03cfffffffffffb7deeeeefffbbbbfffc0b6dffc0fdadfffffc3fd57cf
  | 1, 3 => 0x48211111000444400ebae3be372279cccccdab3b3b6b02d924003f025200aa03c000030fffff6febfffffffffffffffffcb6dfe4febffffffffffffd7d7fcfc0b6dffc0fdadfffffc3fd57cf00000000000000000000000000082092492ab279ceeeeffd111140
  | 1, 4 => 0xffaffffff2b79ceeeefebbbbbefe3bebae336279cccccdab33bb7a249fedfd7ce3e0fafae33c3c3bf92492492abffffffffffd555540fffffffffffffffffffffffffffb6d6c0fe94ffffff55fc3d7d7fce38f7df7fb279ceeeefff33336ffffefbfff6b7deeeccfebbbbbff
  | 1, 5 => 0xfe4b6dffebfed6ffaaffffc03cf6db4924814e3e05050403ebebb0145000188d90420000254000090fffebaeb36b7deccccdabbbbbfa249fc0fc3ce3e0f0f0e33c3c3bc9248208222b7deccccda9111140249fc0fc3cefedf5f5eb3d7d7fcebaefbe772279cccccdabbbbb6f
  | 1, 6 => 0xfffffffffffffffffffffffffffefbfffff7ea7dceeeefbbbbbbfffffffffffffed6ffaaffffeabfffe4b6dffeb9252aaaab7ea8028fefbefbef76279cccccdabbbbbffffffffef76b7deeeeedabbbbbffb6d4804814f3f25050403c3c3b0249fedffff8240aaaab7e8282bf
  | 1, 7 => 0xfffffffffffffffffffffffffff492fff256b4929ffff03ffffc0fb6dfedfffffffffffffffd7d7ff249fedffffefedfffffffd7d7ff03fdb6003f037b00ff03c03fc30e38f7de772279ceeeedab33336ffd2fffffc0b58ceeeefc3bbbbcf2494804814efed5555483d7d7f0
  | 1, 8 => 0x6db6db6d546dad5555483fffffff7de38fbbfb7deccccfff3333faffffffffff9252aaaab7eaaaabffdb4924814ffed5555483fffff0f3cf3cf3bbfffffffffff77776aebafffe772279ceeeedabbbbb6febaebae3326fbddddddabffff6afffdb6dabf9252aaaab7eaaaab0
  | 1, 9 => 0xfffffffffffbfbfffff7fffffbfefbfffef766fbdffffdabffffff92492492abffffffffffd5555406dbffffd7cebe9ffffe33ffffbfe38f3ce3326fbdffffdab77776aebafffe7720210aaaa92aaaaa2f492fff25404929ffff003fffc0fffffd2fc3cfffff5f5eb3fffffc
  | 1, 10 => 0xffffffef76ffffffffdabffffff6dbffffd7cefedffffeb3fffffffff6dbffd49252aa00b42aaaabffed249fffffed6ff00ffffc03ff03fdb6003f037b00ff03c03fc30fff4924814ffff5555483fffff049201b014000000000000282803fffebaeb36ffffdddddabfffffa
  | 1, 11 => 0xefbfffffff279ceeeefffbbbbffb6d000dabfb6d60000ffc0003f06db6db6d5400000000002aaaabf000000000000000000000000000ffcf7dfffbb7deeeeefffbb33ef249fc0fc3cefedf5f5eb3d7d7fcfbeffff7fbfffffffffffffff6f000000000024840000480000140
  | 1, 12 => 0x14514c948213333254444405ebaffff7fb6fbdfffffffffff6f249fc0fc3ce3e0f0f0e33c3c3bc492b7fb7eb0000aaaab7c28280f145000188dd863111125444449092402d03c314160a0a1cc000043fc0249ffc0fc84ff00fc3fc03cfb6d4804814925200000028282b0
  | 1, 13 => 0xfff6dbffd4ffffff55fc3ffffffb6d000dabfb6d60000ffc0003f07df6db7ddd90420000256aaaabf01b49200140129005500003fc304926db254049295555003fffc0f6db6db6d5400000000002aaaabfa28fe4e6326fbdffffdabd7d76cb6d000da94b6d60000fc00003f0
  | 1, 14 => 0x6dbfffffffebe9fffff7fffffbf249fe4fc3fe3e0f0fae3fc3c3bcb6dfc0febcfffffff5ff3d7d7fcdb6fff2540ffffffff483fffd4fb6dfe4febffffffffffffd7d7fcfff6db6d54ffff5555483ffffff6db492481400000000002aaaab0492012000000000000000282800
  | 1, 15 => 0x249fedffffe3e0fafaf7fc3c3bffc0249ffc0fca5ff11fc3fc47cf0c30c30c4448211111000cccc956db6db6d5448211111002eeeebf00024925400000000000000000ffc5249ffcdfcc6ff00fd7fc03df924b6db7ebffffffffffd55554f00092492ab0000aaaab7c000000
  | 2, 0 => 0xe38f3ce33b279ccceedbf33336af3cf3cf3bbb7deeeeefff33336a6db49248146dad5555483fffff0249fe4febfe3e0fafaf7fc3c3bc1451451ccd90422222254000095fff4924814ffff5555483fffff02490004814248400004800003f0f3c4104010b7de4444483333360
  | 2, 1 => 0x924b6db7eb9252aaaab7c00000f6dbffffd7cebe9ffffe33ffffbf492fff25404929ffff003fffc0ffff6dbffd4ffffff55fc3fffffffffffffd7cffffffffeb3ffffff8209248222279ceeeeda9111140fffff6febfffffffffffffffffcb6dfc0febff7f6f0f0fffc3c3fc
  | 2, 2 => 0xfff4924814ffff5555483fffff0249fc0fc3ce7e4f0f0eb3c3c3fc492fffb7eb4929ffffb7ffffc0f000b6d25400000aaaa00000000ffc0249ffc0fdadff55fc3fd57cfebadb6c2326fbdffffdabffff60b6dfc0fc3c9252a0a0a328282bcfbeffff7fbb7deeeeefffbbbb6f
  | 2, 3 => 0x3fdb60014037b00ff00003fc30fffffffffffbfbfffff7fffffbfe38e38e332279cccccdab33336a249fc0febfe3e0f0f0f7fc3c3bc6db492481482400000002aaaab0fe4249ffc0fed6ff00fc3fc03cf000000000000000000000000000ffffffffffb7deeeeefffbbbbff
  | 2, 4 => 0xfc9249ffd4fc84ff00fc3fc03ff0009249028ebe9ffffe31555500db601b03c3141600001cc28284349203f03c300000a0a14c282803e38ffce7326fbdffffdabf7f76efffffffffffffffffffffffffffb6dfe4febffbfbfffff7fd7d7bce38e38f3bb279cccccfff33336a
  | 2, 5 => 0xfff4924814ffff5555483fffff000000000006dad5555481555540db6fffb7eb9252aaaab7eaaa80f00000000006dad5555481555540f7dffcffbfb7deeeeefffb3b3fefbeffff7fbfffffffffffffff6fffffffef76ffffffffdabffffff924000000014160000080000040
  | 2, 6 => 0xe3de38e33f27deccccdbf33337afe4b6dffebffffffffffffd57cf92492492abfed6ffaaffd540140fc0249ffebfc84ff00ffffc03cf6db6db6d5400000000002aaaabfb6dfe4fc3cffffffffeb3d7d7fc92400002831c1f05051cc141440eba4924010279c4444483bbbb60
  | 2, 7 => 0x6db6dbfd54ebe9ff55e03ffffbffff4924814ffff5555483fffff092492492abdb7bffffb7d555400492fffb7eb4929ffffb7ffffc0f036db6002b037b00ff03c03fc00fdb6dbffd4fc84ff00fc3feabfffc02496d40fc845500483fc03cfb6dfe4febffff6fffafffd7c3fc
  | 2, 8 => 0x48211111000444400000924002b012900ff03c015400145b6dbfef9042aaaab7c00009ffe4b6dffebb7deeeeefffb913cf9009249280fdadfffffc1555540ffffffffffb7deeeeefffbbbbfffffffffffffed6ffaaffffeabff000b6db7eb0000aaaab7c00000f
  | 2, 9 => 0xffffff6d54db7bffff003fffebffff4924814ffff5555483fffff0efbebaeb36279cccccdabbbbbfa49201b01406dad55554817d7d43249fe4fc3c8240aaaaa328282bcfffffffd7cffffffffeb3ffffffe38f7df7fb279ceeeefff33336f145000080490420000000000090
  | 2, 10 => 0x6dbffffd7ceac0ffaae33feabbffc0b6dffebfc84ffaaffffc03cfeba6dbe7506fbdff55d83ffff6f03f492003f0252000003c02a830000b6db7eb4821bbbbb7c44440fefb4924814279c4444483bbbbf092492492abffffffffffd555540fffffffffffffffffffffffffff
  | 2, 11 => 0xfffffffffffffffffffffffffffb6dfe46c14ffffffff483d7d7fc249fc0fc3cebe9f5f5e33d7d7bc00000092ab00000000b7c000000ffffffffff9252aaaab7eaaaabf6db6db6d5400000000002aaaabfebafffe7726e94ffaadabfeab6fe38f3cf3bb279ceeeefff33336a
  | 2, 12 => 0xe3841040106fbd5555483777760b49fe4febcffedffffff3d7d7fc03adb60032033900ff02803fc20fffffffffff3f2fafaf7febebbf92492492abffffffffffd555540249fc0fc3ce3e9f0f5e33c3d7bce38e38e3326fbddddddab77776afffffffffffffffffffffffffff
  | 2, 13 => 0x492fff25404929ffff003fffc0fb6dfe4febffffffffffffd7d7fc92400002837dbf55555cd555540104000108990420000254000000492fff25406dadffff483fffd4f00000000004929555500155540003fdb6003f035a00ee03c03b830492fff25404929ffff003fffc0f
  | 2, 14 => 0xffffffffff9252aaaab7eaaaabf00000000004821111100044440092492492abffffffffffd555540e38e79e772279cccccdab33336ff3ce38e332b7deccccdab33336aebafffe7726fbdffffdabffff6fefbefbef76279cccccdabbbbbffb6dfe4febffed6ffaafffd683fc
  | 2, 15 => 0xffffffffff9252aaaab7eaaaabf000b6db7eb6dadffffffd55554f924b6db7eb1416aaaabfc00004fb6d000dabfb6d60000ffc0003f0249fc9fd7ce3e0f0f0e33c3c3bf6dbfd2fc3c8240a0a0a32aaaabcfc0249ffc0fc84ff00fc3fc03cf1c70c31ccd90420000254888895
  | 3, 0 => 0xe38e38e33227bdccdddab33776a2490004814000000000000002b0fff6dbffd4b7deee44fc3bbbbff2494804814ebe95555403d7d7b0e38e38e332279cccccdab33336afc0249ffc0fc84ff00fc3fc03cfffffbefbbfb7deeeeefffbbbbfa82082082226fbdddddda9555540
  | 3, 1 => 0xfffffffffffffffffffffffffff9240000000b7de4444481111140000b6db7eb0000aaaab7c00000fb6d000dabfb6d60000ffc0003f049201b01400c0d05050803c3c43ebafffe7726fbdffffdabffff6f6dbfffffff0000aaaab7eaaaabf000000000000000000000000000
  | 3, 2 => 0x4926db254000000000002aaa80f6dbdb6d83cebe9ffffe33ffffb092400002831012000014c000000ea0b6de7626fbdffffdabfd574ffe4b6dffebffffffffffffd57cfb6dfc0fc3cf3f2f0f0e33c3c3bcdb6fff2540db7bffff003fffc0ffd24924800fdad5555483ffffc0
  | 3, 3 => 0x92492492abffffffffffd55554000000000006dad55554815555406dbfdbfd7ce3e0f0f0e33ebebbf00024925400000000000000000f900249b7c0fc84ff00fc154014fe79e38eb36279cccccdab3333fa82000000006fbd55554815555406dbfff6d544929ffff003fffebf
  | 3, 4 => 0xfedfedfffffffffffffffffd7ff02d000003f0252000003c000030fc0b6dffebfc84ffaaffffc03cf01b49200140000000000002a83092400092abb6d60000ffc000140ffffffffff9252aaaab7eaaaabf000b6db7eb0000aaaab7c00000f48024925406c84ff00483fc014f
  | 3, 5 => 0xdb64920000ffff5555483fffd40b6d000dabf92520000b7c0002b0fffdb64814ffffffff483fffff0ffaffffff2ffbdfffffebffffef000924002b000000aa03c000000000000000001290055000015400db6db692abffffffffffffffd40fc0249ffc0fdadff55fc3fd57cf
  | 3, 6 => 0xb6d0004814b6d600004800003f0fd2fffffc0fdadfffffc3ffffcfffffffffffdb7bffffb7ffffebfffffffffffdb7bffffb7ffffebffffffffffffffffffffffffffffffffffffffffffffffffffffffffff4924814db7b5555003fffeb0ff6fffffebfffffffffffffffcf
  | 3, 7 => 0xfdb6dbffd4fc84ff00fc3feabffffffffffd4fffffffffc3fffffffd2fffffc09000aaaab42aaaa8ffffffffffffffffffffffffffffffffff6d54ffffffff483ffffff9240009280ffffff55fc1555540ffffff6d549252aaaa002aaaabfdb6fffb7ebffffffffffffffd4f
  | 3, 8 => 0xfe40004800ffff5555483fd57c0fffffffffffffffffffffffffff9249240000ffffffff481555540ffffffffffffffffffffffffffffffffffffffffffffffffffffffdb6fff2540ffffffff483fffd4ffd2fffffc0fc84ffaafc3feabcf924000000092520000000000000
  | 3, 9 => 0xffffffffffffdeffeefffffbbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffe4249ffc0ffffff55fc3fd57cffdbffffffcffedffffff3ffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 108 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 108 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 461 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 461 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 461 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 461 then wireAt i else 0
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
  | 5 => 1
  | 6 => 182
  | 7 => 1118
  | 8 => 663
  | 9 => 37
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xa22c35b8
  | 6, 0 => 0x57f368ff5792a59856e38e955322f3475302f55b51a655f94f8a455f4ed47b184cfe34a34c6012a14b3336d2495494fa457e6c8c4549d736425d8d00421fec924047cda63e2d48e83dad71da3bf718243b2c7fc6399e4cee39450f7137c30aa63727e8d736039dfc3502832d33d6c24230694a8a2ff112752f4ffad62dcfa2bb2c995f8d2aff4554292d8375276014ca25a086ef2490ac8523d0c4a523415dc7207ec37d1f7bf4f11db37a461ad0a6cd19dbbd3519aa6e4d18c2255b188d5866180a07a117d72e3716e48a3c154817b414ebf92514716fd912d65d240bfb55720ab9286309f6570c08e67ca2079d35fa05bdb12c05b6353102c7bd4c02afa11d
  | 6, 1 => 0xb1cc7a63b00169feaea0a298ad56a50da67553c0a5657956a5297a3fa4628d7aa36e0842a0951ecfa05a13529ecdd7ca97b88b95951bf7d59296c8239150a60790edbfd490afb8a68f9fde3c8ebae8008e3de65289ed30d08766bd138669523f8575d55783ffc6c983846dee80edb84880d996197fbfa4ee7fab7d917f5810a77cd12d097c0e5bb278a0e3fa786cfc7177f27dea756db01f7555acf575548abc750b3c00745c7f217419b07c74167a01714fc056711cfa9d711539bd6f5f39806dbed2d46ce433bb6a9b3ad268e349af676a836c654e72d2632470f9625508b662222748610ee0f760abfac460a4aaf35e6753d35def481a5d5d07bb59bba87a
  | 6, 2 => 0xfd8dddabfd46d31cfb2a693efb046958f9fb67f1f8f88370f79c4ca6f70c97cbf617cb6ff599efc3f3d42023f3ad3711f2aa53b7f1493a41f1334fccf01ee659ed6113afeb450315eaa342adea3528abe968a93de7c84291e705713ae6a28b07e4a4aa8fe451d096e0e979afe002a8aade9ee946dcfb9e4fdb32b517daac459cd8f9859ed7667778d4a4528ace1f9fa8cdb7d596ca0b6da5c8d94e2cc8541d43c53ca68fc4e6aa82c218cf68c1bebd9cc1a24a05c192c7a9c1813e13bf87dc49bdc819e6b96d8388b7c5bba4b7b4bcf4b780cb3fb65ab9e9
  | 7, 0 => 0xe4427690dffa8a60d8014360d71b5260cefce3c0ca0f5270c51f0e90c5044100c451f2e0c33e2950be626c50bb16cc90b6823d50b4e86960ae507220ac65b250a91bd830a74d4000a5779500a35e04f09ff173d09fc4ace09ab03ee0975d7d209451ef7093394830909518d08ff05a508cc92b40877477e085d631f07a8ba9d076ca8b5073101d6072b8fbc06d0221406ce89bb06931115067b72fa0648ba3e062261d505f64e74059368410538722e0536ccb8052e828404f27c6e04c274a2047e33be039d8bc80352193f034829b80313334202f1115b02af43b60285c8da0218019b01dd0ad401d9bbc601c0a2e701adefc00133703400babb9b00957acb
  | 7, 1 => 0x1b80cfc91b5f839e1b37b0251b1e071b1af41d9e1ae869901ad7126d1a27e8a819f69888195744361931313f191b9f8b18fa93691874ded0182592c0181c0ca3180bc521179f56e0177f261c17219a4d16f60d79168d29e016658c1a166030cc163044fe160f47b915e7beba157ca56d152a4a5f1515ef101513d52b14dc0db014a271321479277d143cdd4213db80c413b004451399e5af137d159a136dfdc713608136130fd46b12f79db51268610c1250a6cc124f981e1248e20b12456c1d12344f22122b43041218da5a1217d218120d0f3e11d316a811887d461145afce111cee1b1101aadf1079e5790ffd77280fd4a5750f951dac0f5ad0bb0e56e7f8
  | 7, 2 => 0x2c46766c2c2916912b986fc92b87e9732b0f830c2ad0f0352aba6c822a6230c029ffda8d29ea602029e0b7ed29b90324293a42dd28fb3b4428e7344628a0c1f2287f38ec278b7ca52773b8db27658a0526c7b764268b5817265d7657261946f32604191425b09a14259602d12572e91c255ab8c6252081eb24a7126b249ed59224510b1c23c3d3e6236221852346bf04231151c22273fc40222cbc9921f97daf21b89a8620cc784520ae5540208cfc25205b4efb203dc7d22014f6c61f545e271f4709081f3d62c71f0aba111e7de7211e2e27a11de2f30b1d8ba0af1cf746f51cd68fb91caf01861c4848351c355ec21c1b4f211bf5e1041bf30c731bc4a233
  | 7, 3 => 0x398ac868398866643975eaa039170136390d6cb53878e26b383e24a8380742e137ccf38237c70983377e35a036e9b4de36bd191836a54b32366830343652973f35d2ac5935c8ed5935544d143548f0c9354007b035179ab534f5a8ff34ee810e34b1ebf233c7430733a88a1d33a1d4ea3397d085338cd1a7338ca333336bcf103347b6d53283eaf03283065332607e9c325fc724325058e83238bb093229cf8a31b8a78d30ea050630cc821c30be6335309e59c23099eabe3084f21b3083330030166e86300dcf042fff7d9b2f8d19062f45eb3b2f3605002ea2529b2e51cea52e36f3962e1821642dce62892dc2b55f2d8fa4172d3c4e342cbc75032c9dae69
  | 7, 4 => 0x49fab5e9496e2537494dc8ea491384b748fb6fdc4891a8694727c039471f10cd470a627b46b64bf346b293ca4663f4dc46250cd2459003fa4567e38b453b51c8452fd3f8449f38c6449028304458a0864434ab2043f26a5243c02be143bbe51b42b7951a42aa2aba425cbab841f812fb41795f66415ec5b0412b806d40cbc70d40777f62405f465d3fd7371e3f8887513f61959f3f4384b93f0ca2f23f0028873ed3e4373ea0d5ee3e8a9b433e4be91d3e0eeced3d9558c63d5acb853d3953f53d18ce7a3cc63f523ca71c6e3c5936f63c08f4103bcbb1963b8dcaae3b8214fe3af99c2c3ad32eb03a14a5ed3a1361173a12801f39fd135939c351b3399a680e
  | 7, 5 => 0x56b3e7e056996fef5688b65756650c9955e5f96d55d15a3455ae46e15584b2875578dbed54c5c3a1548a745e547a41505476faa353f4d428538e8c5d5377a57c5339be94528bda6c52569880522f72ed51a655f9517586c75127d968511534a5510967b850ffbcde50216f3b4fc893494fc6afea4f9b58fd4f6d14b64f3b85ba4eeebebe4ee0a3f94ee0995c4ecbfa234eb01f0b4e91e46c4deb8f024dd2f6ac4dab52544d9eef3e4d9b1f0e4d9065bf4d74e13f4d3320ad4d00fea84cfe34a34c9b77ea4c350c634bf7bf074bd466e34bcddd2b4b4b224f4b1ddb444b01ae4b4af7ca634af6c6034ad4bf8d4ab3b23d4a80849f4a77870c4a386e6c4a1e2fb0
  | 7, 6 => 0x66ad9f40662ec62465d1794365cee4de6599a71c653df48664e4a61b646f49c663e0daa363da69666368653462f7163562eabe4862d1bbfe62ccf2c46201cc4d61c90b8661b55607617c7006614187b8612176f4610e0eaf6105ed1760da198d60c749656062af3f5fee74ea5fe2f2035fc3ccf35fc39fa05f57bf115ec60b925e2af37d5e240f755e1f4b115e0501665dbf7c615d448e255d158cab5cc5affb5cb2fe005c75eba05c6f7e7f5c6f06355c69f2f15beaa7ec5bd7019d5b3fd6e45ae63bb05abda2825a7d058d5a5679105a3f1ea55a3bcf3b5a08ae9e58ff5b2158a719bf587d3034585f81d5581f9309581dde975758950457105f8756ef789f
  | 7, 7 => 0x753cd87c74f0820b746f70fc742aaa0b736e5d06735509027340d37b73405c567318b35072f0c8e172395a887208d991719afeef719899b9718fe5f4717cb6c07165625d714fc056710571fe70b89b5770abd6ca708d871c708c04e070833a4e6fdf32616f61bd9c6f4ed3d16eabb4126e295eb96e0f47026df22b9e6d7d4e1a6d5cf94d6d25bd346ce793366c73f33e6c5f0b096c51a8266bfb4b7e6bc7f5d66b828e3b6b35032c6ac5e3956ac05b686a2a681b6a24140c6a09992e69fc764669d17f0b69944ca7690315826889e07368825ff86810f87c67f50e0767bf8cc667ba188f679e92206770f194675ce0b8675cdf69674db09066c92d0466c3e852
  | 7, 8 => 0x8550838c84dd550f84a63bd984948c638438a64b842f35f48422344c8418d0d18395fa1283085bea82c48793828bbd5d81d34bb5812d36fe80b06233809a22398017ad4c7fa386e27f34ac6f7f16c98d7e7520ea7e36f1407e0913087deab6337ddaa5077d58310d7d475ee27cf9946c7c909a017c4de4f57c2253c97bf5e21c7b3c6fc47b34023b7b2246947b205a2c7a9ea1747a8b82d67a8977857a68497c79739b36796ca7a07909d34878d5104f78975718787729be7856e101785591a87814fb1477cacf20776d562d774759987703b2f776963864768856e2767f722f767c4a65763e52c07635c75675b4100475a999bc756f97c57567283f75426400
  | 7, 9 => 0x953a25189539aad994d7cd7594315865940b350f93e0da4192ce3a7a926ace6391a5c6ba91a06b6c915194519126458f9117501e9110daea90faa97290c20f4b90a7af9c908c724c9085ce4d8faa386b8f9cdb348f4736618f212ce38f0d1f5a8eec82708ee289038e9086588e5016ba8e3dd48c8e344ac88de891008d906a3a8d4c72af8d32f1478cafb00e8c41e57f8b33a4318ac96ee18a6c67b38a4cadd089b4ce2489a81592898c180c8985c13e897e9e5c896c9c9e894eb3d189260e2889253d2988f9aedb88da08938896af0c8882b637879cb8be87741d35875e0a18874670d2872c744a86c4cffe8698f6258654e1e88597b3f0857a9b80857885dc
  | 7, 10 => 0xa3e997eaa3120dc9a2d4b0bba2c013dda2754b28a23591f7a14e09a6a0ba5741a0a291f7a010f3e0a00a0aa49fe06cda9fdbda659f8d96e79f8784569f73db939f473ef19f25729f9f0c4dd99ee8402f9ee33ce79e5494c79e522e459db3b86e9d693aad9d56dcac9d4cdf899d39b84f9d35d5f69d2c109c9d1eedb49d1992669cb6c4159c5450049b956f4a9b7335b09b680f909aff38ec9af693239abf43489a847f429a76712c9a3a2cdd9a383f6a99f4be9d99eba47299d39a8b999572f6998e81dc996a544a98ede31198d1cf549871d748983f724e983e43a2981c1dba97bb0c79979656a29791c134975b89c19752cf47971b8fdd96b6da38965f42d8
  | 7, 11 => 0xb2e488ceb2df2d80b2d23b4ab2bc8906b2ab3aa7b29efa65b15b0a64b12eba5eb11c225ab0b93c27b0ac76d7b07f5726b03d9177b032b5edb026f193afa095e0af5fa4cfaf30d320adf88a58adc0bf04ada14042ad8ac0eaacef2883acc4bd5cac8c4250ac2a84c5ac1622fbac124d99abfe9dd5abfc4c20abcaee65ab8f73dfab8d39dcab739c09ab064891aad8b033aabb13fbaab85cb7aa7b3ef3aa5056b2aa1d5a1ca9e4f828a9e05fcaa9cf8fa6a9b9bcbfa9430d46a8b2df49a830697da7df69cca7bcc1fba7504c7ea70ff54ba6f2a527a6d67604a6778070a654f32ba5efcd55a596f8baa58c3994a56db6dba544fc09a5297a3fa4ca2b77a476667b
  | 7, 12 => 0xbff9f808bfc356fabf9eb5febf4c849dbf332672be86551cbe4a9776be47eddbbe3c2c7cbde778f5bdd6c696bdbd99c6bd767ab2bd67066dbd57b953bd5007a4bd42eca0bd339cbebcaeb2babbfe3380bbf0f2a6bbb0548ebb9b624dbb45ae94bb1884c3babe8c3aba83bf59ba80a4a1ba4f1eabba4cdd92b99d2edcb98de3f4b9113bbdb8d73c9cb89f86c5b89c9b0fb89a4bd5b87a7b33b846c6edb81bab46b805080eb7f81430b7c8b347b78e6097b777c4cfb72f2cf1b7223e37b6d16685b6aefbcdb67ec999b60cddb8b5e76f9bb5d52153b5a4d64fb57b861fb56e394bb55bb435b50a61c8b4c8a104b4418de9b3c3bd06b3b4a7e4b34acaf8b30ac071
  | 7, 13 => 0xcd277a05ccf54431ccb9dda5cca9240dcc731cd4cc493475cc478247cbc0b069cb9fec7acb82671bcb761153cb385833cb214f4fca82e4d1ca78034cca427d5fca413250c98068b9c97b1a82c96865f5c961fae3c91b24fdc8f82e7bc8b17495c8a5addec8a0bafdc861f688c799ca83c785e859c77d6521c6e1bd74c6db6c58c67ed741c65511a7c6380503c5fce653c5c6048cc5baed76c5b4b80ac56630fac53960b9c53386e3c48290e4c4731d75c470b142c4484cb1c439c78cc33fde0ec2e1893ec24e5a2fc1ef4465c1b2fdc6c1a029c6c18604b2c1816788c17a63ddc1609695c11c134cc057779fc047c27ec041c7fec03e47a5c03691f8c02e5159
  | 7, 14 => 0xdb126aabdafe5c63dae8fa02da9b2f8cda706628da576289d9c529f5d9351350d8b3a6c1d8726130d8540ed5d8083958d7c9d0fdd79fc674d77898e0d74b9fccd739dc77d72631afd7244ef1d70bc4e8d6cee20ad682427ad654ba97d61e9a62d6076318d5bd402dd58069dad57f5945d512fa53d4fca1f7d4e71ac7d4d97a80d486754ad46a1c4fd44bf036d42cda16d4279a42d40d082cd33c15ccd2b6a24ed260198fd227c0c0d202a09cd1b12bfdd1a4b4c8d14c61b5d126340dd11194d4d0e8f49cd0922614d0463fbbd040fdd5cfe00e55cfcce651cfba7bf0cf8fac33cf426a46ceb2c227ce30afc8cdd59e19cda85886cd955fcccd811539cd3d5fe9
  | 7, 15 => 0xeb0ec2d4eaf3ab7deab87239eaa74662eaa59ab9ea0c0d75e9d2a346e9000c28e8bdf12de8b96856e8a59ddce89776d5e857d366e835be74e7e1bd1ee7c77049e776ca17e776c717e744fa7de6bd7ad1e65905a8e5eb0704e5a5399fe592816be53cb0e6e4ae3a4ae49709d2e32084a6e30f56ece2d72b5fe2bad37ce2a40986e2443485e2269ec9e20e9720e20967a4e1a2fbf1e18d4dece157204de1366727e0f8803fdfc005fcdf5e8ecfde8d753ade770fafde6f68a2de096a95dde30552dda8da39dd9a92e1dc9f5b07dc8abbcedc773f0edc4e494fdc3ecb7bdc1e7956dc185a64dc16dd87dbc2816ddb8b9fa6db57c61adb3a502fdb33a2eadb2d4183
  | 7, 16 => 0xf86e9ce7f84907b6f7c4f1aef7b43823f7aedcd5f77d9447f766e720f7361cbcf6fc0241f6be407ff6be1b59f62ab9b9f5ef30d3f5a78820f55daa45f55cc17ef559bdaaf53d71f8f4959a9af47d0dc4f473714bf436afb4f36e7553f367cc98f350c8c7f3412ecff312f003f2c866d9f264f621f25056e8f1f919cef1e4bf45f14bf770f1116d86f0f93e04f0e53804f0b3f493f06f9b64f042d506efc2e8cbef5f6388ef20aaeeeeaa9cb3ee9f484bee5db8d9ee587d50edc161b4eda63b9ded853575ed828e9eed10be9eed0ec2bcecdf4bdaec95637bec84cd3dec48cf8fec1a55b1ec0c0acfebbf6fd7eba62559eb9112ffeb8d1f50eb8a2c20eb5b6847
  | 7, 17 => 0xff8db104ff6babe3fed634b2fe756fd2fdf39789fde618fefdde9c9bfdacc1effd8d0b63fd11cba7fccf5712fc5a1117fbccd2cafba17b77fb762a92fb44f4a7fb3c0fc5fb3647f0fb28c0b0faf72a31fa82cad5fa73d564fa0eb0fff9fde3c6f986b781f9494da8f946cffaf906bdb1f8b10098f88a04c2
  | 8, 0 => 0x17d0b1b817beeb921795e897165c071915ecdf7b14d87607143b447a13e066d31398ef5013741cbf13172ba712afea60127e084312034bf411aa665d1134d98b1133706110fb98ac100ddd37100673930f5b4b4d0f3fa5900f3ad1d20f0eb80d0e6e27760e0815b50d35e4690c96cc030c773f860c5d09e50c578abe0c0d30c80bfe0a830b907baf0adca4e30ab35a530a7b81a90a6e173a089092cb07db97c807a8ecb8074f5184072f7f9a072b4421069910f8068a022605dedabf04d9263803c5ab7203adfa42033360f9031a46c5030b9f2e030285c302364b0c021425eb0207384501dbcf08011ae94c00e34df100ddf2a3009a68d50028e6e600274461
  | 8, 1 => 0x340a2dc333fa8a6f33dd330932624d2e321af5983209bee4316461b031579351307e3de22f6adf782ee480802ecb0af82e8161812e5e87332d9c2f0a2d964cd22d3767d92c07c3d52b7606152b6edaf12adb030f2a709c1529cf964b29c14690298a64c92946da27292cd5a028d33cda277001772629e4ba254a64ef25050bbd24adcced2433e4f42406283b23d66c0123d4433c23c8f7f123511c7e22e9472922e560392227758f21b11340216a7a5e20e98c79209f67772073dbac20413c611f6c42e51f598dcd1f233dd11e7a9e281e4504de1dedaf2f1cf51ab41c726da01c4f9d401bfa5e071aea0a4d1ab0bdc0194af0fa19056fde18d249fc182316f1
  | 8, 2 => 0x4b1a6c944ad6c4c94a558d76498803884982a83a48f2133348729a8747fe851e47e83f4847aa8650479eb2bf477d573b4729fcca4719203d46a00c7e460f7327455186bb44cc331244bce07c44a1f9124424224d43007ac44273a13c4210a9cf416d3a76416b83fa40fbaa51404f1c0b3ff68f7c3f565a033f4c73e93f22939f3ef803273ed3e4373eb9d19d3e95daab3db6d5af3d79f0be3d4653de3d421e443d4090303cecc7523ceb48163c82caf53bef7fd43b860e3b3a4ff25939def1f939b58883394f07933918c5e2378e462f37839df3375cae673740a3f836703f8936650291360b263135a63ddb35758c3a351f28e73517af4534f241283415ef49
  | 8, 3 => 0x61aab76f616e6cfb611f4c9560e2837260de9ed760c7cc875f0070025ec4e5225e9179445e76f40d5dfdfb1f5df356535d9313835d85382e5d2be6265d2251fb5c99a7b05c09abb45b9300ff5b642e405abc8ed05ab1743c5aa50f235a3189ca58d9d4175843cc14583fe4dd57fb0ff157f54dac57897d185759a0dd5709eed656f6dacc568219115628883b55b0691a55802c5955432b30551bf51d54faa4b654acda40549491a2547a381d53af9a6d52d9dbb352c743405288adbf528778155214412e520cb61851e8ca485169f3c25146eedb4fb656414f47666b4f3dc68f4f23b3f54d654bd94d625a1e4d1f0d0a4c976bcf4c3413564beff0934b8bd086
  | 8, 4 => 0x7583527675799391751a8a697433b9e77432ac4a73f2d57473c806ee739aba4d72de8bd9726882b67265fc27724be98d722f1a6071e3484c6ff842d26fe334a96f18262b6efb5b9c6ecdba586e1c139a6def1a866ddf9bf86dc9ac696d097f346ce1db266caaddd26c53776b6c3fb0cc6c21c35c6be59fe46bd100ab6aef6af06ad2bbe86aad1ab56a971b296a08f33d69df90866990f250698745fb696c7d4d68f2e2c1689a8b93687be4eb686b79bd67c3833567226952670c27f966e9ba7566a83bea668492776673a3f3661c891c65a07173659bd6d4657e3cb1650d018563e72fb763e0daa36388f31c6341849a62e4a824623d59bb61ef8f4561c4ca09
  | 8, 5 => 0x890870db88f3d1a288d9bf0887d44ae6879cb8be878f7c00878bfb77869920c38679d8ee863e8dca85f394f385a5fba685618e7785096e7584c7ef06845f52cd84515c6283a7510f834f78638326c83f82bdd06b82912c538245fc6c81825f1681609163813494a080f8674380bf2f2980761e007fd0a08c7fc58d287fb76cb07f3218677e64327c7e439ce07e1a41d17e1902957cd1c3137cc8d37b7cc55b347c35fc257c29ac4f7b34b1e67b0410d47a915ed17a73dcc57a72d5957a5260d57a4a86af7a32246e79eed83c79eac4a479925e63796de2c779478440789c2ad677666fac775fe21d7703944876f5200b76ccd572769239d87610422375a33844
  | 8, 6 => 0xa0996627a08a9f8f9f7083209f665d639e6b37349e57715f9d9b0b2d9d99e6009d7dd3be9d4346a79d1eedb49c2db8489af4a6149a6434249a24df7599f3538199eba47299e605dd99d191d898a02c33986b230f9856c76d980b9786971d1063971b0b0c96c7ac3d96bfd52d969dce7695f6170295dafd7595a5e4029575775e95244d06943c37c09430861d936e5d7d92b76c1d9292db5692586433924c0e4492239134919acc22916cbbed9117501e90ca03d590bff9e9904481bd8f7b7f1a8f0d1f5a8e8a72468d9f7cfb8d6196138d217f1f8cf9d90f8cac0e998bf9ac1f8bd5dd3d8af104c38aebb8cd8abc432d8a2c30a98a11f00d896c6154891d8b73
  | 8, 7 => 0xbeaa9bedbea0b357be46a967be3cff8dbd29a123bd0b56b6bc493651bbfe3380bbec2fc5bbe65413bb73ec4ebac7e909ba6412eaba193071b9b6b765b9a9397fb917cd8fb91526ddb8fca74cb89cf869b7304f88b6b9fdb8b6b87180b5f3d32ab5ae34cbb428e0a8b4005fd8b38388a0b359fd8cb30751c1b2c3d893b2716118b1b07a29b1979858b12b8a76b0def860b0ba412eafe6373aaf18598aaec60e88ae42d19aade478c5ada8e087ac905a35ac857047ac03c689ab8343f3aaab0016a9dcb0daa8b166afa8adeb37a87d0737a854886da7b45779a7a52599a787170ba7325707a5131d6fa46d1040a3bc95ada1f93924a1b7ccb9a1798e48a09fc588
  | 8, 8 => 0xdcdb46dbdcae7700dc400327dbadbba2dba8f6f6db8f2f5ddb22e5a3da40aaa2da3e4308d9d02d79d9ce1a0cd980a4dad94d664ed8a178c2d8a058a1d85dc771d76b586dd74a8cf3d744e4e4d56e1b5dd56a2110d553ab03d513ef94d4555e61d4029aa7d3dcceafd3c2bc15d3261dd9d2ef3c3dd2cc32a8d0a58c92d0a04b2cd08ef8b3cf2bfc21cee4c0d7ce88a557ce21b05acd75390eccf611f9ccaea0ebcc498e70cb9ed109cb1b126ccb0bf4d2caada87dca6f605dc88e04d1c85c2247c7b2b977c78ef939c712a95cc6961c3bc665ab70c5abd254c520b378c4724e40c401c7bcc3c94e1ec3b2d527c1c961a3c1b2fdc6c1a17268c13ca045bf932072
  | 8, 9 => 0xf76ac41ff6ba45b7f6b1a46cf6775773f65a6128f5fca222f589f083f4ea3e47f4e5aef1f4d53b27f4ae1d67f4a87c20f4873ac1f39a63bcf2cdd8a2f28e22a6f1551f9cf110d2ecf0fa02bdf0f93e04f0cb414af09d6ea6efbf048eef56e089ef463ff4ef20aaeeed4cb68cec628b55ec49cb77ec02065ceb9a0147eb94363ceb693e5beb387d72e9b49d18e98d012ee955a311e92f5526e90c618ae8518078e7b46f4be7919837e65117a9e646e807e605e7c2e5df0074e5b9d19ce4f1973be48b24f7e43e99c8e2b31bb3e2699555e1b418c1e19a597ce11b01c6e052c65fe02ff8c6e0119ff1dffc3c88dfdc66f4df3041e7dd4e61d9dd2676c2dd076f96
  | 8, 10 => 0xff4ee851ff42f187ff27f417ff11ddb5feb4916afe9888c1fe02d276fdae81a5fcfd74c7fc519ce6fbfa4a8afbd7cab9fb8c9ad2fb7f6cb6fa8ae9a3fa7fc083fa551912fa3b72c5fa0434e2f98187cef891dd94f7e6f7f4f7a2cccc
  | 9, 0 => 0xfbb07c3ff98822deebbf6fd7ddcd7784dac79d07d292fa8ecd087d4bcbc2a3a1c56e85b2c439c78cbe137c31b398956eb2f317faac905a35aa179779a31aba40a11191f49222e77090a7af9c85e9baae7b9511f56aa615616992b6f763e0daa35c4f4d0e586cdc5d475dbbe84328eb013f2081f13dd5d1c1343d60ba2efa42272eaf124025b09a14227957f715d5932113753dcd
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x83101620c5400
  | 6, 0 => 0x5c0640e301001d4464813000000000000002001c4204d5301000dc60495301000dc2641530100000354542000000000000003001c420416301000000000a1020000636081300000c563101300000000000e102000dc204d4301001cc4648130000016160153010000a36081301001c4324c8301000d5360813000000000000002001c831416300001d446481300000000004110200000151152000000a6108130100012160153010001216015301000c93608130000000211092000010d160153010000a16015301000dc60495301
  | 6, 1 => 0x11c6049530100000000000020011c26415301000dc604953010019561081301000001600e2000005c0640e301001cc46481300000000000000200000000000020000a16015301000000000000200012160153010000000000002001c42040e3010001236081300001cc46481300000000000e1020000000000001001d44648130000000210c9200000000000000200000000000020005845415301000000004110200000000000010011c604953010005c064123010005c06412301001c460495301001cc46481300000dc20416301
  | 6, 2 => 0xa610813010001216015301000121601530100012620c53000001e36081300001cc464813000000065101200000dc60495301000000000a1020000025041202000000000810400000000000020000000000002001d44648130000000000000020005c054d43010000a16015301000dc204063010005c05495301001d83148130000000000000020000e610813010000000000002000000001210300000000000020001261081301001c4204c93010000000000002000000008410200000000081040000e16015301001c83140e300
  | 6, 3 => 0x11561081301000d843481301000d816015301000d51601530100016160153010001616015301000001601220000184364813010000000000002000000000610200058364153010005c06412301000dc6049530100000000c110200184058813010001236081301000dc204c93010000a160153010000a160153010000000008104001cc60509300001d460509300000000000000200000000000020011c60495301000126108130100016160153010010c36081300000000000810400184434813010000000000002000d861081301
  | 6, 4 => 0x1216015301000c916015301001c420495301001c4324c83010001e3608130100055620c5300000163608130000000000000020011916015301000000001210200058264153010000e61081301000d836481301000d83648130000000250412020011c604953010000a360813000000e160153010000a610813010000000006102001cc625013000005c064123010005c0640e301001c460495301000dc604953010001261081301001d46250130000000000c1102000000000000200000000000020005c064123010000000012102
  | 6, 5 => 0x1c4204163010005c06412301000000000a102000000000e102000000000000200000000000030005c0540a30100000000000020001261081301001cc464813000011c6049530100101620c5300001c420412301001d446481300001d4464c5300000000000e10300000058542000000e160153010005c064123010000e16015301001c4204d43010000a61081301
  | 7, 0 => 0x611152000000000000000000001640e200000002641520100000000000020000042412200000000281620000000614c820000000000000020000004806201000003240620100000631152000000016514200000000288120000000000000000000000006102000006050820100000000000010000043481200000000381620000000455142010000060508200000004140a200000000000000100000425082000000006494200000004540a201000000000000400000620c5201000000640e20000000404122000000000000002
  | 7, 1 => 0x68c5200000006049520100000604c82010000036081200000002641520100000000000020000002806200000000640e20100000350d5201000000281220000000621152000000003812201000002041220100000038c920100000000000010000000000001000004310d20000000364812000000043412200000000180e2010000060416200000000588120000000365142010000000000002000004040a20000000164d4201000004641520100000350d5200000000000810400000064d420100000000000040000065101200
  | 7, 2 => 0x6211520000000054c9201000000688120100000460d520000000000000000000000000002000004551420000000631012000000005406201000004250820000000000000000000000000000000000540620100000000000040000000000002000000000e1020000000000000000000640e200000006501220100000620c5200000000580e200000006500a201000000000000400000164d4200000002040a2010000005812200000004050520000000000161010000061508200000000281220100000204062000000036012201
  | 7, 3 => 0x6041620000000069012000000000000000000003651420100000058812000000000000004000000180e2000000016015201000000000000400000000000040000000000002000000540e201000000000000200000414162000000000084102000000000a100000000540e2010000005915201000000000000100000460d5201000000000000400000028062010000002812200000000480620000000631152000000000008104000000000000400000000000020000000000004000002040e20000000405152000000005412201
  | 7, 4 => 0x400000000000000000000000000000002040e201000000000a1020000062115200000000000a1010000005812200000000280620100000615082000000045514201000004540a200000002140e2000000000000004000000001210200000000000020000000000004000000000000200000404162000000000000001000000681520100000160152010000020406201000000000000200000614c820000000350d5200000000280e2010000025095201000000480e200000000000a102000004140a2000000016514200
  | 7, 5 => 0x38c9200000000004110200000000000020000036514200000000281620100000651012000000036015201000004340e20100000324122010000000000000000000641220100000000000010000061081201000006241620000000048062010000000109101000000000000100000460d5200000000280e201000000000000000000001141000000032406200000000001210200000605082000000045514201000000000000100000610d5201000000540a20100000058122010000000000002000004340620100000620c5201
  | 7, 6 => 0x610812010000020406200000000000000100000324c82010000062501200000000008410000000000000000000041416200000001540e20100000000000010000004806200000000540a2010000036081200000002049520100000615082000000000000001000000580620000000610812010000000000002000000008410200000350d5201000000480e20100000000000000000026514201000000000000200000614c820000000000000000000000000004000000000000100000165142000000036081200
  | 7, 7 => 0x65081200000000480620000000028d420100000404162000000061501200000000640e200000002040e20000000214812000000005412201000006108120100000058062010000000000000000000541220100000455142000000000000004000000591520000000018d5200000000580e200000000000810400000204d420100000620c520000000000000000000060416200000000001210000000028952010000020412200000002040a20100000000411020000016015201000000550d20100000000000040000062115200
  | 7, 8 => 0x6514201000000000000200000350d5200000004050c2000000045514200000000480e2000000021412200000003140a201000000000e10100000265142000000020412201000006108120100000365142010000000000004000000010c101000000580e2010000016015201000004040a200000006050820000000360812010000016015201000000000a10200000038d52000000060495201000000281220100000314812010000005455201000000000000000000460d5201000000010810000000000000020000000000000
  | 7, 9 => 0x610812010000020416201000004310d20100000434122010000063501200000000649420100000360812000000000000001000006310120000000000c110200000610812010000005815201000000281220100000028062000000000000002000000000000100000000000020000000000001000000281620000000000000020000006514200000003248120000000000000010000000000000000000480a2010000061081201000000380620000000204122010000000000001000006510120000000000000000000000008104
  | 7, 10 => 0x1601520100000069012000000000041102000002040e2000000036514200000000000000200000000000040000063115200000003601520100000605082000000002816201000006050c2000000005881200000004551420000000425082010000000000002000003601520100000000000020000036514200000000000000200000620c5200000000280e2000000000000002000004300a20000000324122000000000000002000000000a10000000460d5200000000000e100000000589520100000614812000000000000004
  | 7, 11 => 0x45406201000002040a201000001601520100000350d5200000000000e102000000480e200000000000000200000651092010000016015201000003141620100000360812000000005812200000000000000400000000000000000046015201000000004110200000204d52000000040416200000006510120000000000061020000000000002000004600a2000000026514201000000000000200000000000040000016412200000006311520100000604c820000000000c1102000001541220100000404c520000000058d4201
  | 7, 12 => 0x45514200000000640e20100000404062000000002816200000004310d201000004140e200000000000000100000620c52000000065081200000000000000100000620c5201000004540e2010000000000002000000581220100000000000010000000006102000003140a2000000061508201000000000e10200000620d520100000048d520000000000000020000020406200000000000000000000314552000000004816201000000000000400000360812000000060416200000004045520000000620d52000000004881200
  | 7, 13 => 0x1651420100000000000040000046481200000000000000000000454152010000036514200000000000a10200000048062010000000000000000004040e2000000006514201000000288120000000620c52000000002855200000000000000000000000000040000026514200000000641220100000350d520100000460d5200000006041620000000048062000000042508200000006141620000000430162000000000000002000004040a200000000000000200000038812000000041485200000000000a1020000000000004
  | 7, 14 => 0x62115201000000000000100000654122010000000000002000002041620100000404c52000000000000001000000000000400000064942010000000000001000000005410000000620d5200000000480e20100000028062010000026412201000000281220000000324c820100000364122010000062501200000000000000000000000000020000000012100000000001210200000614c8201000004640e20000000000000020000000000001000000651420000000350d5200000001601520100000038122000000046081201
  | 7, 15 => 0x40000041481200000000000000400000164d420100000064d42010000005412201000006508120000000204d5201000000000a10200000604c820000000460d520000000069012000000000000002000000000000200000631152010000000000000000000000000400000000000020000000012102000006050c2000000031416200000006301620000000028162010000000000004000000280e201000000000000400000165142000000060416200000004310d200000000000000200000000000020000020412200
  | 7, 16 => 0x2000004540e20000000454122010000000000004000006310120000000000c8100000000641220100000000000020000000000004000000540a20100000064d4201000000585520000000604c8201000002651420000000620c52000000000000002000003140a20000000028d5201000000640e20100000000411020000060508201000004140e2000000046015201000004040a200000000001610000000365142000000040416200000000640e200000004601520100000454062000000036081200
  | 7, 17 => 0xe1010000060416200000000641220100000164d42000000065081200000000001210100000000000000000000000001000000000e10200000160152010000000000002000004041220000000405092000000002816200000004310d2010000000000004000006049520100000604162000000000000001000000000000100000204122000000000000002000000000e10200000065142000000000000004000000008410200000620d520100000000000040000000041102000000180e20100000614c82000000041412200
  | 7, 18 => 0x4240a20000000058d520100000028062010000040416200000000540e20100000324c82000000000000000000000640e200000004608120100000000000000000001895201000000000000100000604c8200000000000000000000265142000000063109201000000681520100000464812000000016015201000000690120000000204062010000000000000000004040a2000000000000001000006050c2000000025095201000000000000400000000000040000006881201000004050d20000000000000040000005406201
  | 7, 19 => 0x620c520000000414122000000006412201000006108120100000038d420100000000000020000045481200000000380a201000004040a2000000040406200000004310d20000000000000000000000012100000004340a200000000000e102000006141620000000000000010000006881200000000000000000000000000000000000000001000000389520100000610d520000000000161010000000000000000000651420000000028122010000035006201000002040e201000004148120000000620d52000000031416200
  | 7, 20 => 0x1000000000e100000000540a201000000000000200000604c8201000000480620100000610812010000000000004000006108120100000604c82000000000000000000000640e2010000000000002000000000e1000000045412200000003140e201000000690120000000058062000000000000004000000640e20000000054952010000000000002000006050c2000000045514201000000281620000000250952000000004806201000004040e200000003600a20000000164d420100000620c520100000064d4201
  | 7, 21 => 0x6050c2000000042416200000000280e20000000054c52010000005806201000004609520000000350d5201000000480e2010000060416200000000000a1020000000000001000006510520000000430062000000000000002000004648120000000350d52010000000000004000000580e20000000000000010000000000000000006548120100000610c920100000604162000000063101200000000000000000000324c8201000000480e201000004041620000000054d42010000000000001000000000a1000000002806200
  | 7, 22 => 0x400000204062010000006815201000000000000000000160152010000000000002000000000000100000460d520100000250952010000005412201000006049520100000000000040000000000004000000000000100000028162000000003816201000004310d20000000164d420000000360812010000000000002000000000a1010000043416200000000541220100000610812010000000000004000004300e2000000000000002000000000000000000655012000000000000002000006310120000000620d5200
  | 7, 23 => 0x2816200000000580620000000000000020000035012201000000000000100000000000040000005815201000002040e201000000281220100000028c9201000003600a20100000464812000000016015201000000000000200000365142010000002806201000000640e2000000016015201000000489520100000324c8200000006108120100000064122010000020412201000000000a10200000204c920100000460d52010000006815201000000000e10000000000000010000025041202000001601520100000620c5200
  | 7, 24 => 0x6540e201000004310d20000000000000000000000012100000000580e20000000160152010000031412201000006050c2000000000000004000004250820100000064122010000000000004000000280620000000064942000000061081201000000588120000000000000020000000000002000004041220000000000c1102000000000a1020000000000004000003140e20000000620d5200000000280e2010000000000002000004040620000000631012000000016015201000000688120000000000000000000000000002
  | 7, 25 => 0x40000036015201000000000000000000610c92000000036015201000000540a20100000164d420000000000951000000000000001000006108120100000058122000000016015201000000540a201000001540e2000000000000002000000000000200000430812000000000000002000006150c200000000001210100000650c5200000000000000200000214c5200000000000000200000631152010000025095200000004040e20000000028812000000000000002000004048520000000000000000000000000000
  | 7, 26 => 0x32416201000000000000100000404c9200000000280e200000002140a20000000000161000000061508201000000580620100000631012000000000016101000004310d2000000036081201000000004110200000430122000000000000000000002651420100000164d420100000000000040000000006102000000000a101000000000000100000028122000000000000000000006041620000000000061020000000000001000000640e20000000324c82010000002806200000000000000400000000000000000006412201
  | 7, 27 => 0x314812000000016015201000000000000400000160152010000000000002000000001210000000018d5201000000000000000000434812010000063115200000000000e1020000036081201000000580e201000000000000000000001141010000006881200000003608120100000464c52000000000000002000000000000400000164d4201000000640e2010000061081201000002040a20100000064d42010000016015201000004250820000000000000010000000000002000000640e20000000058122010000036412200
  | 7, 28 => 0xe10200000360852010000005815201000003141220000000651012000000002812201000000581520100000614c8201000003140e200000002045520100000038d520100000028c92000000016514201000002509520000000000c1102000004040e20000000324c82000000061081201000000588120000000000c81010000020412201000004340a2010000040416200000000000000200000164d4200000000000000200000364152010000000000001000000000000200000000000040000000041102000000580e200
  | 7, 29 => 0x20000042508201000000000000400000000000040000006494200000000001210200000404122000000063115201000000000000200000621152010000060416200000000000000000000250952010000002816201000000581220000000000000040000000012102000000000000100000000000020000000000004000006341620100000028552010000061508200000000580620000000000c1102000000651420100000404d520000000204552000000061109200000000008410200000000c1102
  | 7, 30 => 0x2509520000000424062000000016514200000004040e200000000000000400000605082010000061081201000000000610200000028d5200000000000e102000000000000100000000121010000005881201000000000000200000631152010000036081201000000288120000000064942010000000006102000000280e200000003601520100000404062000000000000000000000000000000000154122000000000000004000000580e200000002141620000000000000040000006881200000000580a20000000054d5201
  | 7, 31 => 0x60495201000000008410200000000000010000000000002000000640e200000003148120000000058122010000060416200000006211520000000611152010000061508201000004601520100000000000040000000000000000004240e200000000280620000000324c82000000032416200000000380620100000464812000000036095200000004340620000000464812000000043416201000004040a200000000480a200000000000000200000614c8200000000000000100000000000020000000000004000000580a201
  | 7, 32 => 0x688120100000314122000000000016100000000649420000000048d520100000054062010000036481201000004041220000000620d5201000000000000100000631152000000000000004000000000000000000000000040000000000002000000000e10100000620d5201000000380a2000000000000004000000008410000000000000020000000000001000000000000400000460d52000000005855201000000640e2010000000000000000004340e2000000000000004000000690520000000425082000000000000000
  | 7, 33 => 0x324c820000000634162000000060416200000000280e200000000180e2000000061416200000006311520000000405052000000000012102000000641220100000058d5200000000540e201000006211520100000614c82010000016415201000001641220100000000000040000000000002000001651420100000000000020000000000000000000288120000000058812000000000000004000000641220100000000841020000000054100000004310d2010000000012102000000580e20000000028062000000000000002
  | 7, 34 => 0x42481200000000000000000000000c1102000006050920000000000d41000000000000000000000000000000000454812010000005806200000006108120100000414552000000000094101000004608120100000000000010000000000000000006211520100000028122000000000000000000000000000000000000000040000064016200000000481620000000000841020000000000000000000000000400000000c110200000615082000000064416200000000000e1000000000000001
  | 8, 0 => 0x1210100000000d410100000001151000000000012100000000000e10000000000161000000000000001000000000000200000000000020000000000000000000000a1010000000016100000000000e100000000000a10000000000000020000000000001000000010d10000000000811000000000041102000000000000400000000c81000000000081101000000000000100000000951010000000012101000000000e1000000000012101000000000000000000000061000000000081100000000010c1000000000006102
  | 8, 1 => 0xa100000000000a1020000000000001000000000000200000000121020000000081101000000000e1020000000101100000000011510000000000161010000000006100000000010c101000000009510000000000c9101000000000a1000000000016101000000000000100000000000040000000000002000000001210100000000c510100000000000010000000000000000000000e10000000000000020000000000002000000004110200000001091000000000016100000000008510100000001011000000000000001
  | 8, 2 => 0x1210100000000c51000000000006100000000000000100000000c91010000000000004000000010c100000000000a10000000001011000000000081100000000000e10100000001151000000000000002000000000a101000000011410100000000851000000000012100000000000a100000000000000400000001051010000000081100000000000000200000000161010000000081101000000001610000000000d4100000000000000000000001011000000000000004000000000a101000000000e1000000000016100
  | 8, 3 => 0x1610000000000d510000000001011000000000115100000000000e1000000000108101000000000a1010000000000004000000008110000000000411020000000105100000000001610100000000d4101000000000a10000000000551010000000016100000000008110100000000c810100000000c9100000000000000400000000d51000000000012100000000010c101000000000e10000000000000000000000000002000000001210000000000d41010000000016100000000000a10000000000121000000000095101
  | 8, 4 => 0xe10100000000851010000000000002000000010d10100000000000000000000000001000000000a1000000000015101000000000000100000001051000000000000002000000001610000000000551010000000000004000000010c10000000000000000000000000002000000000610100000000000010000000012100000000000000000000000d5101000000000e1020000000016101000000001210200000000951000000000000000000000001610000000000121000000000000002000000000e101
  | 8, 5 => 0x81101000000010c100000000008110000000000000000000000006100000000008110100000000121000000000015101000000000000400000000d51000000000012101000000000a1010000000016101000000000610100000001141010000000055100000000000000200000000c91000000000000000000000000e1010000000016100000000000000200000001081000000000109101000000008110000000001051010000000006101000000000e1000000000000002000000000a10000000000c810100000000d4100
  | 8, 6 => 0x2000000010c100000000000000400000000d4100000000010d100000000000e1000000000016100000000010810100000000000040000000000004000000000a100000000000e100000000000a10100000000121010000000006101000000009510100000000161010000000105100000000000e1010000000000002000000000e10000000000c8100000000000a101000000000e100000000008510000000000000040000000000004000000000a101000000000a102000000009510000000000551000000000006100
  | 8, 7 => 0x851010000000015101000000000e1000000000000000000000010d10100000000d41010000000012100000000010d10000000000941010000000055101000000000000400000001011000000000000000000000001210100000000951000000000000001000000010c100000000000610100000001011000000000006100000000000a1020000000000004000000000000400000000d51010000000000004000000000e101000000001210000000000811000000000101100000000008410200000000c91010000000114100
  | 8, 8 => 0xd510000000000c510100000000c1102000000000a101000000001510100000001141010000000000002000000000a100000000008110000000001051000000000000000000000000000200000000c91000000000000004000000000a100000000008110000000000d4100000000000610000000000000000000000000004000000000000200000001081000000000000004000000001610100000000000020000000000000000000010910100000000c1102000000001610100000000c81010000000000004000000000e101
  | 8, 9 => 0x610100000000811010000000006100000000000000200000001091000000000000002000000000e10100000000c81000000000041102000000000e1000000000085100000000000000000000000000020000000012100000000000000200000000551000000000094100000000001210000000000000010000000012100000000000610100000000000020000000101100000000000000400000000061000000000115101000000000e10000000001081000000000000002000000000e1000000000015101
  | 8, 10 => 0x1610000000000811010000000055101000000000000000000000000020000000016100000000000e100000000001510100000000000010000000108100000000000e101000000000610000000000161010000000000002000000000a10000000000c510100000000c91010000000114100000000000e10000000001091000000000105100000000000e102000000000a1010000000016101000000000000200000000000040000000105100000000001210100000000c1102000000000000100000000061020000000095100
  | 8, 11 => 0x2000000000e1000000000085100000000000a10100000000000000000000115100000000000000100000000d5101000000010910100000000061010000000101100000000005510000000000000040000000000002000000010c101000000001510100000000000000000000081101000000001510100000000121010000000000001000000000a1010000000006102000000009410100000000d51000000000000004000000000e101000000000e1000000000012101000000001210000000000121000000000105100
  | 8, 12 => 0x15101000000010d10100000000061000000000094101000000000a101000000008110100000000d5100000000001210100000000941000000000081100000000000a100000000001210000000000000020000000114100000000001610000000000c110200000000161010000000081101000000000000200000000000000000000108100000000000a1010000000000004000000000e1010000000012102000000001210000000000c910000000000c51000000000081101000000008110000000000c810000000000c5100
  | 8, 13 => 0xd410100000001011000000000012100000000000000200000000000020000000000002000000000a1000000000016101000000000e10200000000c5101000000000a1000000000000001000000000610200000000c810000000000000020000000095101000000000e100000000001210100000000851000000000012100000000008110000000000161010000000012102000000009510100000001091000000000000002000000000a1010000000055100000000000000400000000811010000000000001000000000a100
  | 8, 14 => 0xc11020000000081100000000000000200000000151010000000012102000000000a10000000000000000000000000000000000000000100000000c5100000000010910000000000061000000000016101000000000a10000000000000040000000012101000000000e1010000000094100000000010d10100000000161010000000016100000000000e10100000000121000000000000002000000001610000000000000020000000101100000000000e1010000000006101000000011410000000000c91000000000081100
  | 8, 15 => 0x1091000000000006100000000000a100000000000610200000000161010000000000002000000001210100000000000040000000006100000000000000400000000000040000000000002000000005510000000000121010000000094100000000010d1000000000000004000000000000200000000121000000000000002000000000e101000000000000200000000061000000000101100000000000a1000000000016100000000010510100000000000040000000015101000000010110000000000c9100
  | 8, 16 => 0x55101000000000a10000000000121010000000000004000000000610100000000161000000000000000000000000000200000000d5101000000010d10100000000000040000000114100000000001610000000000d510100000000121010000000105100000000000000100000000000020000000108101000000000000000000000121010000000016100000000000a10000000000c5100000000000e100000000000000200000001011000000000016100000000000a101000000000e10000000000000040000000000001
  | 8, 17 => 0xa1020000000006101000000010d1000000000081100000000011410100000000c5100000000000a1010000000101100000000000610000000000000020000000000000000000000a1010000000081100000000000000000000000061020000000000004000000000610100000001151010000000105101000000001210100000000c5100000000008110100000000c510100000000c81010000000016100000000000e1010000000085101000000009410000000000121020000000000001000000000a1020000000000002
  | 8, 18 => 0x100000001011000000000000004000000000000400000000851000000000101100000000000a1000000000041102000000011510000000000061010000000015101000000000610000000000000020000000000001000000000a10000000000161000000000000002000000000a1010000000012100000000000e1010000000000004000000001510100000000000010000000012100000000000000400000000811010000000016101000000000000400000001081010000000000001000000000e1010000000015101
  | 8, 19 => 0x4000000000a100000000001510100000000000040000000000002000000000a102000000000e1000000000115101000000000000000000000c1102000000000a10000000000411020000000094101000000010d1000000000012101000000000e101000000000000000000000c5100000000001610000000000000020000000016100000000010c101000000000e10200000000161010000000000001000000000e10100000000c91010000000012100000000000e10000000000061010000000015101
  | 8, 20 => 0x1000000000a1010000000000002000000000a1010000000000002000000000000200000000d4100000000000a1010000000115101000000000000200000000000020000000012101000000000e1020000000016100000000000000100000000151010000000000004000000011510100000000161010000000081101000000010910100000000121000000000000004
  | 9, 0 => 0x1000000000000000000000000010000000000000000000000000000000000000010000000000000000000000000200000000000010000000000000000000000000000000000000000000000000001000000000000100000000000000000000000000000000000000200000000000000000000000000000000000000000000000000020000000000001000000000000100000000000000000000000001000000000000100000000000020000000000001000000000000200000000000000000000000000
  | 9, 1 => 0x10000000000001000000000000000000000000010000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 1 => checkCutEntry dom_125 roots_125 9 s ws hint
  | 2 => checkCutEntry dom_122 roots_122 7 s ws hint
  | 3 => checkCutEntry dom_124 roots_124 7 s ws hint
  | 4 => checkCutEntry dom_119 roots_119 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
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
private theorem z7_896 : ∀ i, 896 ≤ i → i < 899 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 3 896 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 899 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split z7_112 (range_split z7_128 z7_144)) (range_split (range_split z7_160 z7_176) (range_split z7_192 z7_208)))) (range_split (range_split (range_split z7_224 (range_split z7_240 z7_256)) (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320))) (range_split (range_split z7_336 (range_split z7_352 z7_368)) (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432))))) (range_split (range_split (range_split (range_split z7_448 (range_split z7_464 z7_480)) (range_split (range_split z7_496 z7_512) (range_split z7_528 z7_544))) (range_split (range_split z7_560 (range_split z7_576 z7_592)) (range_split (range_split z7_608 z7_624) (range_split z7_640 z7_656)))) (range_split (range_split (range_split z7_672 (range_split z7_688 z7_704)) (range_split (range_split z7_720 z7_736) (range_split z7_752 z7_768))) (range_split (range_split (range_split z7_784 z7_800) (range_split z7_816 z7_832)) (range_split (range_split z7_848 z7_864) (range_split z7_880 z7_896))))))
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
private theorem z8_416 : ∀ i, 416 ≤ i → i < 427 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 11 416 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 427 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)))) (range_split (range_split (range_split z8_208 (range_split z8_224 z8_240)) (range_split (range_split z8_256 z8_272) (range_split z8_288 z8_304))) (range_split (range_split z8_320 (range_split z8_336 z8_352)) (range_split (range_split z8_368 z8_384) (range_split z8_400 z8_416)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 29 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 13 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 29 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 7 → Bool) : Bool := (340282366920876732707130257905480105984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [3, 1]⟩, ⟨.and, [6, 10]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [3, 12]⟩, ⟨.and, [5, 13]⟩, ⟨.or, [11, 14]⟩, ⟨.and, [4, 15]⟩, ⟨.or, [9, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_100454__k11_aux

theorem PEqualNP.Outside.V_meta_100454__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920876732707130257905480105984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920876732707130257905480105984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_100454__k11_aux.upper, PEqualNP.Outside.V_meta_100454__k11_aux.lower⟩
