import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_112154__k11_aux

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

def dom_106 : Nat := 0x505000005050000050500000505
def goal_106 : Nat := 0xffffffffff00ff00cc00cc0000000000ffffffffff00ff00cc00cc0000000000
def roots_106 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_114 : Nat := 0x50005000500050005000500050005
def goal_114 : Nat := 0xffffffffffff0000cccc000000000000ffffffffffff0000cccc000000000000
def roots_114 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_116 : Nat := 0x110011001100110011001100110011
def goal_116 : Nat := 0xffffffffffff0000f0f0000000000000ffffffffffff0000f0f0000000000000
def roots_116 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xfcfc8080a0a00000fcfc8080a0a00000fcfc8080a0a00000fcfc8080a0a00000
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_117 : Nat := 0x330033003300330033003300330033
def goal_117 : Nat := 0xffffffffffff0000f0f00000a0a00000ffffffffffff0000f0f00000a0a00000
def roots_117 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_118 : Nat := 0x550055005500550055005500550055
def goal_118 : Nat := 0xffffffffffff0000fcfc000000000000ffffffffffff0000fcfc000000000000
def roots_118 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffffffffffffff00cccccc0000000000ffffffffffffff00cccccc0000000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xffffffffffffff00f0f0000000000000ffffffffffffff00f0f0000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xfcfccc80a0a00000fcfccc80a0a00000fcfccc80a0a00000fcfccc80a0a00000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xffffffffff00ff00cc80cc8000000000ffffffffff00ff00cc80cc8000000000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xffffffffffff0000fcfc8080a0a00000ffffffffffff0000fcfc8080a0a00000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffffffffffff00f0f00000a0a00000ffffffffffffff00f0f00000a0a00000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffffffffffff00fcfccc0000000000ffffffffffffff00fcfccc0000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffffffffff00fcfccc80a0a00000ffffffffffffff00fcfccc80a0a00000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_106
def pairsG : List (Nat × Nat) := [(8, 72), (10, 42), (10, 74), (32, 96), (34, 42), (34, 98), (40, 42), (40, 104), (64, 72), (64, 96), (66, 74), (66, 98)]
def r1sG : List Nat := [8, 10, 10, 32, 34, 34, 40, 40, 64, 64, 66, 66]
def r2sG : List Nat := [72, 42, 74, 96, 42, 98, 42, 104, 72, 96, 74, 98]
def mpG : Nat := 0xfff
def pool6G : List Nat := [72611290308680, 72713966864480]
def xsM : List Nat := roots_106.map (· &&& dom_106)
def goalM : Nat := goal_106 &&& dom_106
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x52bf0afa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0000000000000a0a0000000140000001400000014000000140202000002020000020200000202505000005050000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 107 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf80c7c36f00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xafa5d7c76fad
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_106 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_106 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_106 == dom_106) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_106 goalM u ys) : RunD dom_106 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_106 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_106 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_106 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_106 roots_106 goal_106 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_106 goal_106 := by
    have h0 : isConstB dom_106 goal_106 = false := by decide +kernel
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

end S_106

theorem low_106 : Lower dom_106 roots_106 goal_106 5 := S_106.noCircuit

def isoMv_114 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]
theorem low_114 : Lower dom_114 roots_114 goal_114 5 :=
  lower_iso isoMv_114 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_106

def isoMv_116 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_116 : Lower dom_116 roots_116 goal_116 5 :=
  lower_iso isoMv_116 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_106

namespace S_55
def pairsG : List (Nat × Nat) := [(5, 21), (7, 23), (7, 39), (17, 21), (18, 50), (19, 23), (19, 51), (20, 21), (20, 52), (22, 23), (22, 54), (34, 50), (35, 39), (35, 51), (36, 52), (37, 39), (37, 53), (38, 39), (38, 54), (48, 50), (48, 52), (49, 51), (49, 53)]
def r1sG : List Nat := [5, 7, 7, 17, 18, 19, 19, 20, 20, 22, 22, 34, 35, 35, 36, 37, 37, 38, 38, 48, 48, 49, 49]
def r2sG : List Nat := [21, 23, 39, 21, 50, 23, 51, 21, 52, 23, 54, 50, 39, 51, 52, 39, 53, 39, 54, 50, 52, 51, 53]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [54027016942642, 24219960685589, 40833079448871, 20921375470101, 41811879007527]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 5 => 5
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xa5e2e6eb2cc02b60236d2b7b2352f7d611927a61
  | 6, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f000f000fcc00cc00cc00cc0000ff000000ffff00ff00000000ff000000ff0000f000f000f000f0aa00aa00aa00aa33003300330033
  | 0, 1 => 0xcc00cc00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432615432815436175426155432105
  | 6, 0, 0 => 0x432615
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf070f018f9d83fc03fff800f00ff01f1e1f0d837f9c189
  | 0, 1 => 0x63800
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5050a0baf9d8148027ffd54fadff75f5ebf1d977d14189
  | 0, 1 => 0x2ebc54
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 23 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 23 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 9 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 9 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 9 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 9 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_55 == dom_55) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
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
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 7 := by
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

theorem low_55 : Lower dom_55 roots_55 goal_55 7 := S_55.noCircuit

theorem low_117 : Lower dom_117 roots_117 goal_117 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x220022002200220022002200220022, 20, 21)] (by decide +kernel) (by decide +kernel) low_116

theorem low_118 : Lower dom_118 roots_118 goal_118 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x440044004400440044004400440044, 48, 50)] (by decide +kernel) (by decide +kernel) low_116

theorem low_122 : Lower dom_122 roots_122 goal_122 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5000500050005000500050005000500, 34, 42)] (by decide +kernel) (by decide +kernel) low_114

theorem low_124 : Lower dom_124 roots_124 goal_124 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x11001100110011001100110011001100, 64, 72)] (by decide +kernel) (by decide +kernel) low_116

theorem low_63 : Lower dom_63 roots_63 goal_63 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00ff00ff00ff00, 34, 42)] (by decide +kernel) (by decide +kernel) low_55

theorem low_111 : Lower dom_111 roots_111 goal_111 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa0000aaaa0000aaaa0000aaaa, 38, 39), (0xf0f00000f0f00000f0f00000f0f0, 35, 39)] (by decide +kernel) (by decide +kernel) low_106

namespace S_119
def pairsG : List (Nat × Nat) := [(5, 21), (7, 23), (7, 39), (16, 80), (17, 21), (17, 81), (18, 50), (18, 82), (19, 23), (19, 51), (19, 83), (20, 21), (20, 52), (20, 84), (22, 23), (22, 54), (22, 86), (32, 96), (33, 97), (34, 50), (34, 98), (35, 39), (35, 51), (35, 99), (36, 52), (36, 100), (37, 39), (37, 53), (37, 101), (38, 39), (38, 54), (38, 102), (48, 50), (48, 52), (48, 112), (49, 51), (49, 53), (49, 113), (64, 80), (64, 96), (65, 81), (65, 97), (66, 82), (66, 98), (67, 83), (67, 99), (68, 84), (68, 100), (69, 85), (69, 101), (70, 86), (70, 102), (71, 87), (71, 103)]
def r1sG : List Nat := [5, 7, 7, 16, 17, 17, 18, 18, 19, 19, 19, 20, 20, 20, 22, 22, 22, 32, 33, 34, 34, 35, 35, 35, 36, 36, 37, 37, 37, 38, 38, 38, 48, 48, 48, 49, 49, 49, 64, 64, 65, 65, 66, 66, 67, 67, 68, 68, 69, 69, 70, 70, 71, 71]
def r2sG : List Nat := [21, 23, 39, 80, 21, 81, 50, 82, 23, 51, 83, 21, 52, 84, 23, 54, 86, 96, 97, 50, 98, 39, 51, 99, 52, 100, 39, 53, 101, 39, 54, 102, 50, 52, 112, 51, 53, 113, 80, 96, 81, 97, 82, 98, 83, 99, 84, 100, 85, 101, 86, 102, 87, 103]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [73749473943632, 40777059611157, 40833079448871, 54181384966240, 38565708845106, 21196285763664, 76077349352016, 18988640919632]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 6 => 18
  | 7 => 18
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xfcb86c3df7f725b7eb787581e76519b7e6b72efbe422cd46df952a18d2e2d68ad20785f6cd5892cd972d9cf2886f96a685c3903d6e45840f68a04e185dac0afb49d7b28a444d6ecd
  | 7, 0 => 0xfee325e5f8739231eda32f29e1bfe3c0dcd4d7f1c5580fd092f883ab7fb503086ad3d4086981f9dd64980b2963548af55fd6c4a34c026c3246782875292c55cc14543f840c0f5fe5
  | 8, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00aa00aa00aa00aa00aa00aa00aa330033003300330033003300330033ff00ff0000000000ff00ff00000000f000f000f000f000f000f000f000f0cc00cc00cc00cc00cc00cc00cc00cca000a000a000a000a000a000a000a00000ff000000ff000000ff000000ffff00ff00ff00ff0000000000000000
  | 0, 1 => 0x330033000000000033003300000000ff00aa00aa00aa00ff00aa00aa00aa0f000f000f000f000f000f000f000fcc00cc00ff00ff00cc00cc00ff00ffff000000ff000000ff000000ff000055005500550055005500550055005500000000ff00ff0000000000ff00ffcc00cc0000000000cc00cc00000000
  | 0, 2 => 0xfc00fc00fc00fc00fc00fc00fc00fcff00f000ff00f000ff00f000ff00f0ff00cc00ff00cc00ff00cc00ff00ccff00ff00f000f000ff00ff00f000f0ff00ff00aa00aa00ff00ff00aa00aaff00ff00cc00cc00ff00ff00cc00ccff00ff00ff000000ff00ff00ff0000ff00000000000000ff000000000000
  | 0, 3 => 0xff00aa00ff00aa00ff00aa00ff00aa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x20ce14818ab230e06591074818ab399a062906a0819643992068c0833819641892062ac877818ae59060658ced48196461d2065906a4818a441c206290e60818a4188206
  | 6, 0, 1 => 0x28ced0818ab41da06
  | 7, 0, 0 => 0x2c833a40c02ac835018abb90670396cb20ce072ac833a40e55c083381cb55906703956419c207014833840d12ac83381c05591070300ab21cc06015641880d42ac83381e655906703c8ab20ce07
  | 7, 0, 1 => 0x558ced03170b20ce07
  | 8, 0, 0 => 0xab20ce06
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 34
  | 7 => 39
  | 8 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 120 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xcccce073901cdc3c3ff1f0638390000fffff80003fc000ff01f807f0f00383e71f1b300001c000007ffff03fff8001ffffc000000000
  | 0, 1 => 0xfc7c1800033333f1ce4073700fffc03f81fe3fffc0e0f9ffff0000fc0007ffe0cccc7e31bf8c8ffff000007fffc00000e0f80000
  | 0, 2 => 0xfff003ffe7ff1ffc03fff01fffff0f0ff83e7fffbfc03ffffff807ccccfffff81cdfc3c3fffffc7c60000ffffffffe00003f00000000
  | 0, 3 => 0x33333f1ce5ffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xcccce0f3913cdc3c3f61b063839aaaafffffa4913fc012ff21f917f0f02793e71f1b300103c204917aaaa02dad80013fffe4929724a8
  | 0, 1 => 0xa0ad86c1840033333f7decdf7700ffb403781ba3d7d49e4f9efff5555fd2527ffeccccc7c31bb0c85555000005b6ee82809e4f88244
  | 0, 2 => 0xfff06fffe7ff5ffd57fff69fffff5f5ffb7e7fffffeabffffffb57eeeefffffb7ddfebebfffffd7c6fffffffffffffc0003f49489240
  | 0, 3 => 0x37777f7dedffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 25 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 25 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 25 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 25 then wireAt i else 0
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
  | 5 => 1
  | 6 => 64
  | 7 => 30
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x46a4c454
  | 6, 0 => 0xfd0d5f43fa3cc45cf84c18bdf3c517bbedbd8510ed727962e7ff289fe69571d9e477c04ce31f2659e18f2df9de988989dad3e392d4318a8ad1b30fc8cdedc9e9ccf1c942c6ff8b21c3c3a895c2f193ceb91d70d1b726baddb70e4865b3932d14a78444039e8b45489d85a9549b61a7c3975879ff9283a9868d9317068618834379e044d4797031356bfe2a846a256b2e66c2c4d1646755625fce0b355fa60edc5abe33c854e35e654edae85f4bd1b66b49811e6347f3807d464772ae4582e7c3442625c73f8c284739e66fce2bb7cfd6238fb0ad235584151bc68d1a1b88201e178a9df516ac5a98164fe4560fbffe330f1db71a0e0204c607fbd8f50011eca8
  | 7, 0 => 0xff3818ebfe93ff06fdf919b2f8ad5c21e37a9bc3da8dfe87d3ddc970b99b7f08b81bd132b16773e6ae8b2317ab989b5c9c3a8c3987baa2dc85e85c638381e5777ec2570e79675eb67364ddb36fad8d066c19aef866c2c4d166920f0a6502e0db5fbc4a4a5b2202473c112976200bb9b715eddc020e7a6fca
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x50808000042420206101070808000090020304101000018000100420200000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 21 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x2b0a724921882502676035333043210
  | 6, 1 => 0x734039308b106b75460982150206b2a9
  | 7, 0 => 0xaa303aaa33a0aa2232a26aa0aaa0aa
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 8 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_114 roots_114 5 s ws hint
  | 1 => checkCutEntry dom_55 roots_55 7 s ws hint
  | 2 => checkCutEntry dom_116 roots_116 5 s ws hint
  | 3 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 4 => checkCutEntry dom_117 roots_117 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_119 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_114 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_116 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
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
private theorem z6_16 : ∀ i, 16 ≤ i → i < 18 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 18 → Z 6 i = true := (range_split z6_0 z6_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 18 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 18 → Z 7 i = true := (range_split z7_0 z7_16)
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

theorem low_125 : Lower dom_125 roots_125 goal_125 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x22222222222222222222222222222222, 20, 21)] (by decide +kernel) (by decide +kernel) low_124

namespace S_126
def pairsG : List (Nat × Nat) := [(8, 72), (10, 42), (10, 74), (12, 76), (14, 46), (14, 78), (16, 80), (18, 50), (18, 82), (20, 52), (20, 84), (22, 54), (22, 86), (24, 88), (26, 58), (26, 90), (28, 60), (28, 92), (30, 62), (30, 94), (32, 96), (34, 42), (34, 50), (34, 98), (36, 52), (36, 100), (38, 46), (38, 54), (38, 102), (40, 42), (40, 104), (44, 46), (44, 60), (44, 108), (48, 50), (48, 52), (48, 112), (56, 58), (56, 60), (56, 120), (64, 72), (64, 80), (64, 96), (66, 74), (66, 82), (66, 98), (68, 76), (68, 84), (68, 100), (70, 78), (70, 86), (70, 102)]
def r1sG : List Nat := [8, 10, 10, 12, 14, 14, 16, 18, 18, 20, 20, 22, 22, 24, 26, 26, 28, 28, 30, 30, 32, 34, 34, 34, 36, 36, 38, 38, 38, 40, 40, 44, 44, 44, 48, 48, 48, 56, 56, 56, 64, 64, 64, 66, 66, 66, 68, 68, 68, 70, 70, 70]
def r2sG : List Nat := [72, 42, 74, 76, 46, 78, 80, 50, 82, 52, 84, 54, 86, 88, 58, 90, 60, 92, 62, 94, 96, 42, 50, 98, 52, 100, 46, 54, 102, 42, 104, 46, 60, 108, 50, 52, 112, 58, 60, 120, 72, 80, 96, 74, 82, 98, 76, 84, 100, 78, 86, 102]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [77095303798864, 72680077157448, 77206838200416, 77155432816712, 74887693742672, 77095404587088]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 6 => 4
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xe20f5ce877c76deb4900c2cb4121a499
  | 7, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaaaaaaaab11111111111111111111111111111112aaaaaaa800000002aaaaaaa8000000055550000555500005555000055550000aa00aa00aa00aa00aa00aa00aa00aa0141414141414141414141414141414142aaaaaaaaaaaaaaaa22222222222222255555555555555550000000000000000
  | 0, 1 => 0x2aaaaaaaaaaaaaaaa82828282828282800000000555555550000000055555555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x5439606432680675432665432106
  | 7, 0, 0 => 0x5432606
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
  | 0, 0 => 0xffffffffffe38001cecd9b6000fffff00000000fc000fffc0000e3e00fe03ffc0039f0f1e38fff001cecd9b6fff0000000000
  | 0, 1 => 0xfff039f0f1e38fff00000fffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6dad654a92e3824bcecd9b6924fffff54a92492fd094fffc0249e3e42fe03ffc04b9f0f1e38fffb6fefefdfffff92529ab56d
  | 0, 1 => 0xfffdbdf9fbf7d6db00000ab56d
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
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
  | 6 => 10
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xfb022fceef1d8f74d37497c9c9dcc0d1a17fd5a8989b570154c670e0317f9f3e14e06d240ed1bd00
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x7883a
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 1 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 2 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 3 => checkCutEntry dom_106 roots_106 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 2 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_106 _ hc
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
private theorem z6 : ∀ i, 0 ≤ i → i < 4 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 0 = true)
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
def pairsG : List (Nat × Nat) := [(5, 21), (7, 23), (7, 39), (8, 72), (9, 73), (10, 42), (10, 74), (11, 43), (11, 75), (12, 76), (13, 29), (13, 77), (14, 46), (14, 78), (15, 31), (15, 47), (15, 79), (16, 80), (17, 21), (17, 81), (18, 50), (18, 82), (19, 23), (19, 51), (19, 83), (20, 21), (20, 52), (20, 84), (22, 23), (22, 54), (22, 86), (24, 88), (25, 29), (25, 89), (26, 58), (26, 90), (27, 31), (27, 59), (27, 91), (28, 29), (28, 60), (28, 92), (30, 31), (30, 62), (30, 94), (32, 96), (33, 97), (34, 42), (34, 50), (34, 98), (35, 39), (35, 43), (35, 51), (35, 99), (36, 52), (36, 100), (37, 39), (37, 53), (37, 101), (38, 39), (38, 46), (38, 54), (38, 102), (40, 42), (40, 104), (41, 43), (41, 105), (44, 46), (44, 60), (44, 108), (45, 47), (45, 61), (45, 109), (48, 50), (48, 52), (48, 112), (49, 51), (49, 53), (49, 113), (56, 58), (56, 60), (56, 120), (57, 59), (57, 61), (57, 121), (64, 72), (64, 80), (64, 96), (65, 73), (65, 81), (65, 97), (66, 74), (66, 82), (66, 98), (67, 75), (67, 83), (67, 99), (68, 76), (68, 84), (68, 100), (69, 77), (69, 85), (69, 101), (70, 78), (70, 86), (70, 102), (71, 79), (71, 87), (71, 103)]
def r1sG : List Nat := [5, 7, 7, 8, 9, 10, 10, 11, 11, 12, 13, 13, 14, 14, 15, 15, 15, 16, 17, 17, 18, 18, 19, 19, 19, 20, 20, 20, 22, 22, 22, 24, 25, 25, 26, 26, 27, 27, 27, 28, 28, 28, 30, 30, 30, 32, 33, 34, 34, 34, 35, 35, 35, 35, 36, 36, 37, 37, 37, 38, 38, 38, 38, 40, 40, 41, 41, 44, 44, 44, 45, 45, 45, 48, 48, 48, 49, 49, 49, 56, 56, 56, 57, 57, 57, 64, 64, 64, 65, 65, 65, 66, 66, 66, 67, 67, 67, 68, 68, 68, 69, 69, 69, 70, 70, 70, 71, 71, 71]
def r2sG : List Nat := [21, 23, 39, 72, 73, 42, 74, 43, 75, 76, 29, 77, 46, 78, 31, 47, 79, 80, 21, 81, 50, 82, 23, 51, 83, 21, 52, 84, 23, 54, 86, 88, 29, 89, 58, 90, 31, 59, 91, 29, 60, 92, 31, 62, 94, 96, 97, 42, 50, 98, 39, 43, 51, 99, 52, 100, 39, 53, 101, 39, 46, 54, 102, 42, 104, 43, 105, 46, 60, 108, 47, 61, 109, 50, 52, 112, 51, 53, 113, 58, 60, 120, 59, 61, 121, 72, 80, 96, 73, 81, 97, 74, 82, 98, 75, 83, 99, 76, 84, 100, 77, 85, 101, 78, 86, 102, 79, 87, 103]
def mpG : Nat := 0x1fffffffffffffffffffffffffff
def pool6G : List Nat := [38548528973866, 30980239208981, 38677139559719, 78130390392904, 42086891263271, 75922730527304, 78310645450848, 29751829014293, 78259189080136, 49607126684980, 78194814693909, 42026844762676, 72680026628424, 78258853333088, 38728477840690, 41911488432426, 78310594463840, 74887306352464, 78181880193104, 33050413446165, 21196253377045]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 5
  | 6 => 52
  | 7 => 573
  | 8 => 429
  | 9 => 37
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x79c0fa96595a0d0f4a9fdd6a3ef7d66e22863d49
  | 6, 0 => 0xf8aa90f6f7407626f685af05ed547d35e709584ae33acb5ce0ed6dabd980f7e7d427def6d3637a30d0838fbfd04dac35cf5f0edec806c271c47bd486c405e489c0889f18b7b0db5ab44cbe70b2dc3529adf4fb33ac7aeb51a7725904a6e3d49da64edceba318a17e9fb41b4a9bda776a97bbe7a793395d9d9304abb99294a3288da3315b8cdb9e1982b1b3f77fb9c8107a83a47378cae98c789afcba75c702356b869b6b6614fd955248afa04d83f7114a219f0049b47cc935da4dc826a4b2a92409a26421c7b2001bb691d308d59979
  | 7, 0 => 0x1ad022891a7e1d461a171147197640ee191b9f8b18e5510c1874ded01776e90c16ac241d166030cc165d42ca165248d91522ccae136081361351cfd3133976fa12b5d2ba129c1f4f12177c8b11ef46d71101aadf10ff583110f54e081066cc860fc78a690f69f3ba0f1780f20ef334d10e9ae28d0e3b936d0e0131d90dfa83430d7c32a80d783e9d0bd989630b9faaee0b37ca880b2abbb60abe48610a8a9ccb0a5779500a56a2dd0a4b7c8c0a35e04f09d6dd59098f4acd09717e68095bac840909518d08c5f60d089a90f1080ed28007d0f22207bd2048078f1ee8077787380695759f053fd139052b320004cf7e76049e26b104905e3703b6601300e74636
  | 7, 1 => 0x351f4d2534e232f4349b6d7c34135129338cd1a7325712c7322d40613204fa4d31d426d331b3a37731b0e48b316ec9ce31400f67311bb38730e893b330e75748308d71053056d59930248cc62fc6405a2f890e292ea2529b2dcef4e22c8965cb2c5b9b5e2c2992942bb5200b2b9fc8202a994cca2a6230c029a82673297ee834296f9c58293bf0c228fcd08328e7344628a985ec2822d25f27e8e7a5267a268c264f2a2625c807b925a38dd3252081eb24a7126b23dc85f723daaaca234f7aa82304fb0d22ee67972175bda5214c1970202b73211fdd55ed1fd22f9c1f989a2d1f83d1e61f732c101f5c86281f40d4091ed15e401e066d8b1c1b4f211b61e0a3
  | 7, 2 => 0x55e266ec55d15a345566d9d954ebf5f854d1cc6651f3d5ae513ee17650ffbcde50163bdf4f475a144e50438c4d61494c4cafc42b4bdc2bbb4ba9c4c84b55af064abd17144a323b8049fd1e33494dc8ea491384b748d96bda485f1f0448471d16484474284819e611459b451e4563981445553f884546a410450e38bb44a83e8943f68e9f433bbc6043180e50428bfec1427466a4405f465d3fe026c93f6084283f0d98863e5784fc3dbcd7213d2edc593d0073ef3c1464d73b989cbb3ab1f0823a9d514939c0a704399419c3390150a338a299ca3845b19637fee34e37da963c37ccf38236b585e2366f70bd35eb4f8235d2f73e35b226313561c0543525aa49
  | 7, 3 => 0x72186c6171d4fb067154a61b70fe065270d40c7e70cca95270abd6ca6f4873c36ed9b0ba6dbdcfcb6d71e4736d6ce8176d28d8196ccbae7c6cb8e6616c64bf5c6c30ddd46c27a52b6b66ef9e6b5c883c6b24d4e16ad1f7ec699281f067f50e0767828600669225b265e53f206566451d644c99156418a93863f7f80763a10d95627e3655619ef2b860c767ce60c1d9315f7e12cc5e849fe05e308a1e5ded0e415de5ef405ddcb2805dc52a045d9fc2ae5d949c5d5d0d16985c6f06355c64ed535b21f82e5ac25ef15a7d058d5a7aa1765a25d20559ddbbe2594ea54058a4eb685844321257bc789e572c19d256f9ffcb56e7dcee56b3e7e05675fb8a55e5f96d
  | 7, 4 => 0x9248a4349113a2ba910866ae90faa9729094177790864efd8e727eb78e6680e88b23b60d8b1613538ad8f9228aaa19238a5c58138972a068895f2ac38946cc80887f83d5880948ff87d3318087629a46875bae1686fba0df86d5f17886a5779886a47f5d85930ce2857a69d7851d46a4850bba198470dbc08469c0f984601dc6834dc402814e4b0480b9fb4580b9885780b062337f1603c37eb5b3787e5e499c7e2fe8827e1cc0b37ded75287d3d40027d16a8c67c45f0547bf5e21c7ba056887b3f20127b205a2c7acfe91f79a21aeb7968ade8788f0fd978860f8276db9df975ab53c2758401bd7559116d74ffc07c737492f273334376727926fc721be5d9
  | 7, 5 => 0xaf7c2f46af2ac814aed6b252ae98a93cae8f5244adb33eccad9779afad3007c6acf5c393ac523555ac1622fbabd702bcabb4d6dfaacb30b6aa693d4ea9964e59a8588960a753b42ca6d67604a6971700a621c07ea5ecd2b1a5df2d46a5b4ef13a4917b8da458f83ba2ac61d5a26a4718a1d88848a1556f3ea1237ddaa033a1cea0033c269fee25ea9f1ea91d9ef5815a9d79ab929d45fffc9d45d37e9cf143809caf28c39c8253ef9c7cc1539c2ce1999b11dea19a552cae9a3d755e99f07409993a630598e464ef982c8bbc97e6953197c0d07d96c5f82596c3850396bb734196416d5296122783949cb6d393f6bf2993dbdd1893a2a9679393c6f5927f35e1
  | 7, 6 => 0xccab5ddbcb761153cb7526edcb214f4fcb03894ccad6874bcaccf284c97b1a82c970e913c806fbc0c61e73d1c5ff39a1c5ee990cc5ba0898c56630fac537b917c5321e52c4a1cf13c19019f2c15db5ccc11b9b0fc0c99b53c0ad224fc05b82abc014ce4dbf83f7c1bece5cbabda6d551bd816734bd1d93f1bd0ec8cabcf52ed7bc910485bc5c52a1bc512c50bbe8989fbbc864ccbb64e91dbb144307ba700658ba1c2499b9b84eddb8f8d12bb89a4bd5b88c586ab83bf28db795b8e6b71603e4b6fad843b6960dfbb665f7e0b5a3bbd3b57cd63cb574d8fab33107d2b2df2d80b2d23b4ab2451aecb1f4b964b111bd77b10fec96b0420868afe89d7eafde529a
  | 7, 7 => 0xe62ddff3e5abbc3ae592816be50bfdfde4bb9820e4b5c37de3fe676ce3d9d697e2a2270fe21090ece1c07c7de03b31cce02ea024dfc005fcdfb0ad65df9af509df6afa26df0df2f6df086da2df0681a5dedefa8add5737c6dc3e8f5edc33dc11dc198727dc185a64dbb721d9db0ef7d7db028047d8c02ba6d8b711f5d8ab8c6dd895c88ed856a84fd81694bbd8020741d7cfe505d7b2e0cad74b9fccd72631afd6e6c563d632cc66d4550fcad44b26c6d42cda16d39f0defd2f06e18d25ed2d9d25b7666d25a6e02d240b5b8d23122e5d2218c4dd0c9ffecd03b7b85cfd213a5cfc95142cfaf94a7cf8fac33cf2c0768cd679067cd58b47accd5d24dccad1827
  | 7, 8 => 0xffb18372ff797c13ff7013abff20228dfee3085cfea131e0fd7f85defce2295cfcbb2118fc6db308fc5978d2fb694212fb626c70fb2c27e1fa3c768df9b12052f8b68fc1f7a0f4e2f75ce064f73aca35f6c7e8b2f65c70c6f5c63c0bf5aa3485f4f61812f494a606f33745bbf2a5904bf264f621f25253aef25056e8f1e5d68df1b5788ff04bb18def2a6966ef237065eddd5b5fecfd6279eced34d5ec991f13ec953893ebfa5a3aebc656c8eb75ab8deae39d92ead19e9bea58daf6ea267ae4ea010cc7e9e04600e9d2a346e9b562fce98a8d23e8975068e88cbd65e84f7ceae7f9ecdfe7e12112e73c13c8e6d22a40e6b84fb7
  | 8, 0 => 0x2adb030f2a7f57d22a6571862a4383fa2a134ad929ea602029cf964b292cd5a028c7ba9327b71d742788a41f2770017726bb18582617efd524582c84224ab559216a7a5e20ffd2cd20e76f151f6c42e51f1de2f31eb50f501e0615001d48f2521cf51ab41cad04911baf34d31b7a5e6c1b0398801afe2ed51a69146e19dac72519adf71315ecdf7b1526407d14e4c638143b447a13b9b29913a62290137a925a13741cbf12afea6010cf47f70fd78a7a0ea2ab780e24f7b50df8ccb50df015170dadfa5a0b0609310ab35a530a6e173a083761580777873806561d7e0650719204e2615e0428183102c61e3b029f3d030286ed4702211b0c0207384501203cb5
  | 8, 1 => 0x50a4bc874fd860234fa6d10e4f3dc68f4ee79c974eca5aec4d3988b54c5ed48b4c197ce34beff0934b6166cb4982a83a4974c04748c49ed04875c71447fa03ff47aa8650479eb2bf4747e7a84729fcca4719203d460f732744a1f9124424224d438943f4431145a441f8ce1441a5e610416b83fa4129e34b404bf1993fa2db913f2f8ff33ee651823d6e44253d4090303ceb48163c5548163b5e58883a6fbaaa394fb8b438ce8fc03842a06a37933a553758d8c136ba1cb136650291351f28e73517af4534f241283415ef49333debc0329b60fb30f8a7682fed1c872ee480802ecb0af82e5ad0f42d9095e52d85324f2d5eedfb2d194d4a2c54b4db2b1fd485
  | 8, 2 => 0x6fbcfbd86ecdba586def1a866deb298d6ddf9bf86dc9ac696ca5b7746c6fb5386c5d9de16c3fb0cc6c3d4dd16c2af9786aef6af06aad1ab568d49d9f689a8b93688437c266ef426166849277650d0185640b0b2163e72fb763794d0762e4a82461c4ca09619d587e616e6cfb61437d3a60de9ed75f4c0a025f42f66a5ed797795ec4e5225e76f40d5e46c38d5e39d9dc5df314645cf92bd15cd9d4965c9213c65c5e68305c1f47f15c09abb45bc117205b4549cd5b104e755a7855765a3189ca5a04d7e258afec95582b812f56fefd655671f2165627727b55802c5954b439e852ffcd5b52f4ce4052f4a70a52eae3c052c7434052bb119b51fdb13b50af687a
  | 8, 3 => 0x8f76f72b8e446f9c8d9f7cfb8d8d8c8c8d7050208c711cae8bf9ac1f8bf8ef468bd5dd3d8af699a08af104c389e55ab8890870db88f3d1a288e3923388895147878f7c0086b12f5d869920c386870b91863e8dca85a5fba6845f52cd834f78638338b34d831979238269d1828160916380f8674380bf2f298083c0ba80761e00805cdfa17ebd698d7eb1fcf27e439ce07e29734e7d6c23487cc55b347c9d6db97c35fc257b6994847b34b1e67b0410d47a7d51517a4f0517796de2c778bbf1df7761408c771805597703944876f5200b75ae762f75799391756a51b374a1af3c741e5852739aba4d72f0848b723112c271a5fb0171219ea5709f29e06fe1d9f3
  | 8, 4 => 0xba0d321fb917cd8fb8a6039ab7f3667ab779d1a4b7304f88b6e81122b574d8fab4b78cccb3a73663b30751c1b2eae545b1835a13b0def860b0ba412eaf6867c2af3dcd76aea6f46eae42d19aad59fbe6acf5c393ac4113c9ac0707d9abb18747ab5143c1ab31a285aaab0016a990779ba90a9eb1a8cdcb30a7b45779a7a52599a787a77ba7451c10a7325707a707e295a6cdad9ba693bdeea6132c8fa5e1048ba53e5d47a35d48d6a1f93924a0580e3a9fe86e8d9fdffdca9f7083209eb0b8559d7dd3be9d4346a79ac5a49b9a24df759a1ae87b99e605dd98a02c33976f1083971a6f75971576b39579d74f95244d06943c37c0924c0e449089b0018fd5b827
  | 8, 5 => 0xe646e807e567925ae5439b84e3c3ef0ae267e2dce24d3f82e231d891e1f929c0e19a597ce0d5b63adeea97d0de2301cddd2676c2dbed03a1db9cc1d4db1011a3da67937ed9d02d79d92f797bd886ad6cd80310c6d7a8729ed76b586dd7575791d744e4e4d66298f4d5a17579d56e1b5dd46d5c29d422d79ed00e7b05cfa4cb5dcee4c0d7cdfdc547cd9824e8cd12eb77cb9ed109cb10881bc9c2ec3ac963e4c0c95ae30ec8b37184c88e04d1c7bf2e41c78ef939c6d1527ac665ab70c5abd254c4c3a943c3b68ee5c3a8c66bc3951c46c35c2706c31a71ffc2935bcdc1c7c6d9be9151c1be388ac1bdfb7090bceb6dddbcceae0abc25a7b5ba7e2584ba193071
  | 8, 6 => 0xff8a339aff350b83fefb13fdfeb4916afe9888c1fe2600bafdcbb131fd6648a9fcfd74c7fcd07d12fc566e63fc53be82fc519ce6fc481500fbd7cab9fb615ed6fa3b72c5f921b10ff9073b8ff8213c27f81e769cf52ca743f4e5aef1f4802d3af43e127df2d80fa1f2cdd8a2f0c94cbfef8f5aa1ef7f5168ef56e089ef463ff4ee5c5056ec49cb77ec06ed34ec02065ceb6b4fc6eab83054e8975068e86d6cd7e81538b7e7b46f4be7ab06f8e6c9add1e6666fb2
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f4ea3e47f1b3c92fe0183b01ddcd7784dac79d07d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2c2f82f95be137c31b398956eac905a35aa83b7faaa179779a4c8726fa11191f485e9baae7be7163e6e80cff65c4f4d0e4d8b8bdc475dbbe83dd5d1c130be63352efa4227227957f71b37b025158a5a4a120d0f3e0ebf39420c51f0e90a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfffffffffffffffff0f00000f0f00000ccccccccccccccccccccccccccccccccffffffff00000000ffffffff00000000ffffff00ffffff00ffffff00ffffff00f0f00000f0f00000f0f00000f0f00000cccccccc00000000cccccccc00000000ffffffffffffffffa0a0a0a0a0a0a0a0ffffffffffffffff0000000000000000
  | 0, 1 => 0xffffffffffffffffccccccccccccccccfcfcccccf0f00000fcfcccccf0f00000ffffffff00000000fcfccccc00000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0ffff0000ffff0000ffff0000ffff0000ff00ff00ff00ff00ff00ff00ff00ff00f0f0a0a0a0a0a0a0f0f0a0a0a0a0a0a0ffffffff00000000cccccccc00000000
  | 0, 2 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffffcccccccc00000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0b0b0b0a0a0a0a0b0b0b0b0a0a0a0a03333333333333333333333333333333300000000ffffffff00000000ffffffffffffffff00000000f0f0f0f000000000aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0
  | 0, 3 => 0xfcfcccccfcfcccccfcfcccccfcfccccccccc3333cccc3333cccc3333cccc3333fffffffffffffffffcfcccccfcfcccccf0f0f0f000000000f0f0f0f000000000ffffffff00000000fcfcfcfc00000000f0f0f0f00f0f0f0ff0f0f0f00f0f0f0ffffffffffffffffff0f0a0a0a0a0a0a0ffffffffffffffffffff0000ffff0000
  | 0, 4 => 0xffffffffffff0000ffffffffffff0000ffffffffffffffffffff000000000000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0000000ff000000ff000000ff000000ff03033333030333330303333303033333ffff00000000ffffffff00000000ffff0000000000000000ffffffffffffffff33333333000000003333333300000000
  | 0, 5 => 0xffff0000ffff0000fcfc0000fcfc0000ffffffffffffffffaaaaaaaaaaaaaaaaf0f0c0c0f0f00000f0f0c0c0f0f00000cccccccc33333333cccccccc33333333ffffffff00000000ffff000000000000c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3ccccccc0ccccccc0ccccccc0ccccccc0fcfccccc00000000fcfccccc00000000
  | 0, 6 => 0xfffff0f0fffff0f0fffff0f0fffff0f00000000000000000555555555555555533333333ffffffff33333333ffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f555555555555555555555555555555550000ffff0000ffff0000ffff0000fffffffffffffffffffff0f0f0f0f0f0f0f0ffffaaaaaaaaaaaaffffaaaaaaaaaaaa
  | 0, 7 => 0xffffccccffff0000ffffccccffff0000cccccccccccccccccccccccc88888888aaaaaaaaafafafafaaaaaaaaafafafaffffffffff0f0f0f0fffffffff0f0f0f0ccccccccc0c0c0c0ccccccccc0c0c0c0afafafafafafafafafafafafafafafafaaaaaaaaaaaaaaaaa8a8a8a8a8a8a8a8fffffffffffffffffcfcfcfcfcfcfcfc
  | 0, 8 => 0xffffffffffffffffccccccccffffffffccccccccffffccccccccccccffffccccccccccccccccccccccccccccffffffff00000000000000005f5f5f5f5f5f5f5ffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcaaaaaaaaaaaa0000aaaaaaaaaaaa0000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a033333333333300003333333333330000
  | 0, 9 => 0xaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0fffffffffffffffff0f0f0f0f0f0000000000000000000003333333333333333bbbbbbbbaaaaaaaabbbbbbbbaaaaaaaaffffccccffffccccf0f0c0c0f0f0c0c0ff33ff33ff00ff00ff33ff33ff00ff0000000000000000000f0f0f0f0f0f0f0fcccccccc88888888cccccccc88888888
  | 0, 10 => 0xfff0ff00fff0ff00fff0ff00fff0ff00ffffffff000000003333333300000000aaaaaaaaaaaaaaaaafafafafafafafafaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0ffffffffaaaaaaaacccccccc88888888fffffffffffffffffffff0f0fffff0f0ffff0000ffff0000f0f00000f0f00000
  | 0, 11 => 0x55554444555544445555444455554444ffccff00ffccff00ffccff00ffccff00cccccccccccc0000cccccccccccc0000ffffffffccccccccffffffffccccccccf0f0f0f0f0f00000f0f0f0f0f0f00000fffffff0fffffff0fffffff0fffffff0ccccccccffffffffccccccccffffffffc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
  | 0, 12 => 0xffff0000ffff0000cccc0000cccc0000fffffffffffffffff0f0f0f0a0a0a0a0ff00ff00ff00ff00ff33ff33ff33ff33a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a855555555505050505555555550505050fffffffff0f0f0f0ccccccccc0c0c0c0ffffffffffffffff0f0f0f0f0f0f0f0fccccccccddddddddccccccccdddddddd
  | 0, 13 => 0xff33ff00ff33ff00ff33ff00ff33ff0003030303030303030303030303030303f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0ffffccccffffccccffffccccffffcccccccc0000cccc0000cccc0000cccc000050505050505050505050505050505050ffffffffffffffffffffffffccccccccffffffffffffffffffffccccffffcccc
  | 0, 14 => 0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0cccccccccccccccccccccccccc0c0c0c0ffff000000000000ffff000000000000ffffffffaaaaaaaaffffffffaaaaaaaaffffffff00000000aaaaaaaa00000000ffffffffffffffffcccccccc88888888ffffff00ff00ff00ffffff00ff00ff00fcfcfcfcccccccccfcfcfcfccccccccc
  | 0, 15 => 0xff00ff00ff000000ff00ff00ff88888888aaaaaaaa88888888aaaaaaaaffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000ffffffffffffffffccccccccc0c0c0c0ffffff00ffffff00ffffff0000000000aaaa8888aaaa8888aaaa8888aaaa88880f0f0f0f0f0f00000f0f0f0f0f0f0000
  | 1, 0 => 0xffffffffffff0000aaaaaaaaaaaa0000ffff0000ffff0000ffff0000f0f00000ffffffffff00ff00ffffff00ff00ff00cccccccccccccccccccccccc00000000ffffffffaaaaaaaaf0f0f0f0a0a0a0a0ffffffffffffffff3333333333333333a0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaa00003333000033330000333300003333
  | 1, 1 => 0xfffffffffffffffff0f0c0c0f0f0c0c000000000ffffffff33333333ffffffff00000000000000000000ffff0000ffffffffffff00000000ffffcccc00000000aaaaaaaaaaaaaaaaaaaaa0a0aaaaa0a0afafafafaaaaaaaaafafafafaaaaaaaafcfcfcfc00000000fcfcfcfc00000000fcfcfcfcfcfcfcfca8a8a8a8a8a8a8a8
  | 1, 2 => 0xcccccc00cccccc00cccccc00cccccc00ffffffffffffffffffffffffaaaaaaaaf0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0ccccccccfcfcfcfcccccccccfcfcfcfcfffffffffffffffff0f0a0a0f0f0a0a0f0f0f0f0fffffffff0f0f0f0ffffffffffffccccffffccccfcfcccccfcfccccc55555555555500005555555555550000
  | 1, 3 => 0xfffffffff0f0f0f0aaaaaaaaa0a0a0a0f0f0f0f0f0f0fffff0f0f0f0f0f0ffff000000000f0f0f0f000000000f0f0f0fffffffffffffffffc0c0c0c0c0c0c0c0ffffff00ffffff00fff0ff00fff0ff00ffffccccffffccccaaaa8888aaaa8888ffffffaaaaaaaaaaffffffaaaaaaaaaaffffffccffffffccffffffccffffffcc
  | 1, 4 => 0xcccccccccfcfcfcfcccccccccfcfcfcf0f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0affffff00ffffff00ffaaff00ffaaff00aeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaefffffffffffffffff0f0f0f000000000ffffffffffffffff5050505050505050f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c000000000000000003333333300000000
  | 1, 5 => 0xaaaaaaaaaaaaaaaaaaaa8888aaaa8888f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0ffffff00ffffff00ffccff00ffccff0055555555555555555050505050505050ffffffffffffff00ffffffffffffff00ffffff0000000000ffffff0000000000cccccccccccccc00cccccccccccccc00ffffff00ffffff00cccccc00cccccc00
  | 1, 6 => 0xfffffffffffffffffafafafafafafafaaaaaaaaaaaaaaaaaaaaaaaaaa0a0a0a0f0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a000000000cccccccc00000000ccccccccaaaaaaaaaaaaffffaaaaaaaaaaaaffffffffffffffffffffeeeeeeeeeeeeeeeecccccccccccccccc8888888888888888ff00ff00ff00ff00ff00ff00ffffffff
  | 1, 7 => 0xffffffffffff0000cccccccccccc00005454545454545454545454545454545433333333333333333333333300000000ffffffffffffffff333333330000000033333333222222223333333322222222ffffffffaaaaaaaaffffaaaaaaaaaaaaccccccccccccffffccccccccccccffff000000000000000033333333ffffffff
  | 1, 8 => 0xfffffffffffffffffffffffff0f0f0f0ababababababababababababababababffffffffffffffffffffaaaaffffaaaaffff0000ffff0000aaaa0000aaaa0000cccccc88cccccc88cccccc88cccccc88ffffffffffff0000f0f0f0f0f0f000000000000033333333000000003333333300000000f0f0f0f000000000f0f0f0f0
  | 1, 9 => 0xaaaabbbbaaaabbbbaaaabbbbaaaabbbb000000000000ffff000000000000ffffffffffffffffffffcccccccccccc0000333333333030303033333333303030300f0f0f0f000000000f0f0f0f00000000f0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5ffffffffffffffffffffaaaaaaaaaaaaff00ff00ffffff00ff00ff00ffffff00
  | 1, 10 => 0x555555550000000055555555ffffffffeeeeeeeeffffffffeeeeeeeefafafafafafafafafafafafafafafafa0000ffff000000000000ffff00000000ffffffffffffffff00000000ffffffffffff0000ffff0000ffff0000aaaa0000f0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3ccccccccccccccccc0c0c0c0c0c0c0c0
  | 1, 11 => 0xffffffff33330000333300003333000033330000ffffffffffffffffffffff00ffffff00ffffccccccccccccffffcccccccccccceeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffffffffffffffffffffffff00000000aaaaaaaaffffffffaaaaaaaaffffffffffffaaaaffffaaaaffffaaaaffffaaaa
  | 1, 12 => 0xffffffffffffffffcccc0000cccc0000ffffffaaffffffaaffffffaaffffffaafffffcfcfffffcfcfffffcfcfffffcfcffffffffffffccccffffffffffffccccffffffffffffaaaaffffffffffffaaaafcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0fefefefefefefefefefefefefefefefe0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
  | 1, 13 => 0xffffffffcccc0000ffffffffcccc0000fffffffffcfcfcfcfffffffffcfcfcfcffffffffffffffffffffffffffff0000ffffeeeeffffeeeeffffeeeeffffeeeefffffffff0f00000fffffffff0f000000000cccc0000cccc0000cccc0000ccccffffcccc00000000ffffcccc00000000fffffffffafafafafffffffffafafafa
  | 1, 14 => 0x30303030303030303030303030303030fffffffffffff0f0fffffffffffff0f0ffffffffc0c0c0c0ffffffffc0c0c0c0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x5040e0c005000b0a0d0c005000b0a090800500050407060150504030201006
  | 6, 0, 0 => 0x50b0a142000600050b0a1f0100600050a171e1500600050b0a1d0c00600050418170601600050b0a0913006000b0a1c080c006000b0a1b0f0c006000b0a1a061500600050b0a190600600050418171615600050b0a1413006000403060c12006000b0a11021000600050b0a0e0c006000504030f0c006
  | 6, 0, 1 => 0x50b0a2a1500600050403291500600050b0a280c006000504030c130060005040306010060005040e17150060027260a170f156000b0a1b060c006000b0a250815006000503060c240060021050b0a1f0c600050b0a090200600050b0a0c2300600220a170615006000b0a0d17150060021050b0a09066
  | 6, 0, 2 => 0x5040b170201007000b0a09061200600050b0a070601600300b0a170800600050a2f0f0c00600050403020c0060005041707062e6000b0a1b06100060005042d021500600050b0a090f006050b0a030201007000b0a172c150060021050403060c6000b2b0a1716156000b260a170815600050407060c006
  | 6, 0, 3 => 0x27260a310615600050b0a1716016000b0a1f0c12006000b0a11020c006
  | 7, 0, 0 => 0x50b0a173e2e00700050b0a313b1500700050b0a17063d007003c0b0a1c3b1500700050b0a170f3a00700050b0a08153400700050b0a31063900700050b0a17152000700050b0a380f0c0070005370a03021500700050a17020c3200700050b0a063634007000504170f15320070005040b062e3400700050b0a15353400700050a170f3332007
  | 7, 0, 1 => 0x5180b0a170601700050a1708153200700050b0a174715007000b0a1746151200700050b0a17451500700050b0a17064400700050a43060c3200700050a17063632007000b0a1706421200700050b0a1f172e00700050417062e3200700050a1513343200700050b0a17024100700050b0a17154000700050a171535320070005043f170615007
  | 7, 0, 2 => 0x5510a50061500700050b0a172e3500700050b0a31152000700050b0a31064f00700210b0a17060c12700050b0a4e061500700050418061534007000b0a17154d1200700050b0a174c2000700050b0a43064100700050b0a4b061500700050b4a171520007002105300b0a1706700050b0a430f0c00700050b0a060c490070005040b174815007
  | 7, 0, 3 => 0x50b0a25062e00700050b57170f1500700040b0615341200700050b0a17155600700050a172e133200700050b0a0655490070021050b0a170654700050b0a531513007000b0a17110215007000b0a063334120070000050b0a090600600210b0a17021512700050b0a250f1500700050b0a2e133400700050b0a02154900700050b0a175215007
  | 7, 0, 4 => 0xb0a17063a12007005c0b0a0215340070005300b0a1702007000b0a3111021500700050b5717062e007000b0a1f17151200700041706153212007000b0a170f331200700272b0a170615007003c0b0a1c0f1500700050b0a5b151300700055a0403061500700210b0a17591512700050b17063324007000a170633321200700050b0a43582e007
  | 7, 0, 5 => 0xb0a43060c12007000b0a1706361200700040b17062e12007000b0a15133412007005c0a17021532007000b0a1715351200700050b0a31023300700050b0a17065f0070005040b31060c00700050b0a17593300700050b5e310615007003c0b0a1c062e00700050b0a5d1534007000b0a17020c120070021050a06153432700040b170f1512007
  | 7, 0, 6 => 0x50b17151324007000b0a2506151200700050b0a66061500700050b65170f1500700050b0a170f64007000a171513321200700050b0a17066300700050b0a176215007000b0a17590c12007000b0a17081512007000b0a061561120070005040b31021500700050b0a17601500700050a175d15320070000050b0a1f0c0060005040b175915007
  | 7, 0, 7 => 0x50b0a310c1300700050b0a0f0c3400700050b0a060c6e00700050b0a6d0f1500700050b0a175d2e00700056c0a316b1500700050417030f1500700050b0a176a13007005c0b0a17022e00700050b260a170f1570005040b17331300700050b0a17163300700690b0a1708150070021050b0a5306157000b0a435815120070005680a176715007
  | 7, 0, 8 => 0x50a170f0c3200700050b0a6d062e00700740b0a1706730070021050b0a5b0615700050b0a17721500700050b0a11060c0070005710b3106150070005041703062e007000b0a172e131200700050a021534320070021050b0a174815700050b0a70060c00700050b6f171513007000b5717061512007000418170615120070005040b171615007
  | 7, 0, 9 => 0x50b0a53021500700050b0a177b1500700050b0a1f060c00700210b0a06153412700050b0a0610490070005370a03062e00700050b0a022e3400700057a0b1706150070005040b173b150070021050b0a170679700050b0a06157800700050b0a06157700700050b0a31761500700050b0a58156e0070027750a3106150070005370a030f15007
  | 7, 0, 10 => 0xb0a170664120070021050b17061524700050b1706157f0070027750a175d15007000b0a175d151200700050b0a030c130070005040b17152000700210a1706153212700050b0a03060100700050b0a31064200700050a17022e32007000b0a17597e12007007d0a1706157c00700050a0615493200700050b0a0e171500700050b0a173320007
  | 7, 0, 11 => 0x50b0a830615007000a17060c3212007000b0a0215341200700050b0a38060c00700050b0a07060c0070021050b0a175915700050b0a158234007000b0a17068112007000b0a060c3412007000b0a6d06151200700050b0a3a13340070004170306151200700050a176b158000700050b0a5b02150070021050b0a17066a7002105040b1706337
  | 7, 0, 12 => 0xa17021532120070005040b310610007000b0a1706411200700050b0a1706870070021050b0a173313700050a31063332007000b0a170f0c120070005860a3106150070005850b17061500700050b17060c240070000050403060c00600050a171582320070005300b0a170f00700050b0a84153400700050a2f31061500700370a03061512007
  | 7, 0, 13 => 0x21050b0a03060c700050b0a31020c00700050b0a31063a00700050b0a170f5400700050b0a17590c00700050b0a17026a0070005040b17023300700050b0a170688007000b0a59153412007002105040b171513700050b6517154d00700050b0a1f31150070005043106153200700050b1702152400700050a1784153200700050b0a385815007
  | 7, 0, 14 => 0x50b0a17064c00700050a0f1534320070005040b170c1300700050b4a17061500700050b0a17160c0070005040b17060100700050b0a3110130070021050b0a063a3470021050b0a173b157000b2b0a17021500700050b0a31153500700050b0a068a34007000b0a17022e1200700050b0a89060c007000b0a06154912007000a1759153212007
  | 7, 0, 15 => 0x740b0a17081500700050a062e343200700050b0a2d02150070005040b1729150070021050b0a171520700050b0a17158e0070021050b0a17064f700050b0a0615614970005041706158d00700050b0a1c0c13007008c0b0a170f1500700050b0a31068b00700050b0a1c0601007000b0a17592e1200700050b0a11061000700050a31151332007
  | 7, 1, 0 => 0x50a17481532007000b0a1784151200700050b0a023a3400700050b0a17011300700050b0a530f15007000b0a3106331200700050b0a17597e007000b0a1b170f15007000b0a1715821200700050b0a48153400700050b0a03020c00700050b0a17069000700050b5731061500700050b0a8f061500700050b0a1707062e700300b0a170612007
  | 7, 1, 1 => 0x960b0a17067300700050b0a5b0f1500700050b0a17334d00700050b0a950f150070027750a17151300700050b0a53062e007000b0a1794151200700050b0a170c2000700050b0a93061500700050b65170615007000b0a92060c1200700050b0a9131150070005710b17151300700040b31061512007000b0a17065412007000b0a171c0815007
  | 7, 1, 2 => 0x50b0a310664007003c0b0a110615007000599040b17060070021050b0a1c060c7000a061534321200700050b0a5b062e00700050b0a315d150070021050b0a170233700050b0a170f790070005043f1702150070005980b179715007005c0b0a310215007002105040b17060c70005040b17154d00700050b0a17482e0070021050b5e1706157
  | 7, 1, 3 => 0x50b0a9e06150070021056c0a176b15700050b0a591534007000b0a1c06159d007000a170f153212007000b0a062e341200700050b0a439c1500700050b9b31061500700050431030615007000b0a31151312007000b0a0f15341200700050b260a3106157002105040b170215700050b0a17069a00700050b0a38061000700050b06153424007
  | 7, 1, 4 => 0x50b0a33133400700050a3102153200700050b17062e240070005040b17020c00700050b0a1715a000700050b0a17069f00700050a17591532007002105710b1706157000a17062e321200700050b0a310210007000b0a5306151200700050b0a170f6a0070021050b0a170c1370005040b170f3300700050a31060c3200700050b170f1524007
  | 7, 1, 5 => 0x50b0aa3060c00700050b0a17592e00700050b0a1d171500700050a173313320070005040b43060c0070005040b17063600700050b0a1706a20070005040b15133400700050b0a161534007000b0a5b06151200700050b0a1708330070005040b17153500700050b0a38a115007002127750a170615700050b0a1c020c007000b0a17481512007
  | 7, 1, 6 => 0x5040b17a91500700050b170fa8150070021050b0a170642700050b0a3b153400700050b0a17020100700050b0a17a71500700050b0a173a13007000504181706330070005181706152400700050b0a0615a60070005041715133200700050a17161532007000b0a1706791200700050ba517062e00700050b0a06a4340070005040b170815007
  | 7, 1, 7 => 0x50b0a1706ac007000b0a17066a1200700040b1706331200700050b0a170f3900700050b0a151361007000b170615241200700abaa0b1706150070027750a170215007000b0a1702151200700050a173b153200700050b0a1736130070005040b172e1300700050b0a43060100700050b0a030f0c007000504315006150070005710b170215007
  | 7, 1, 8 => 0x50b0a171523007002105040b061534700050b0a170faf00700050a1715203200700050b0a173b2e007000b0a1759151200700050b0a2515130070021050b0a063334700050b0aae062e007000b0a31060c1200700050bad170f150070027260a17061500700050b0a92060c00700050b0a0f3a3400700050b0a1520340070005300b0a3106007
  | 7, 1, 9 => 0x517030615240070021050b0a1f171570021050417061532700050b0a174c13007008c0b0a170615007005c040b17021500700050b4a17151300700050b0a170c4d00700050b0a3106ac00700050b0a31065400700050b0a170f4f0070021050a17063332700050b5717151300700050418171513007000b0a31021512007000b0a17590215007
  | 7, 1, 10 => 0xb0a1b1706150070021050b0a171535700050b0a17b2b100700040b17151312007000b0a1716151200700050bb0170615007000b0a17067e120070021050b0a17020c7000b0a315915120070021050b0a17063a700050b0a172e20007000b0a17331312007003c0b0a1c15130070005040b175d1500700056c0b0a430c00700050b0a17068a007
  | 7, 1, 11 => 0x50b0a254815007000b0a063a341200700050a170233320070021050a171513327000b0a173b151200700050b0a3106b600705040b1716021500800050b0ab5062e0070005040b02153400700050a31061032007000b0a175915b4007000b0a03060c120070021050b0a43060c700050b0a0233340070021050b0a151334700050b0a1706b3007
  | 7, 1, 12 => 0x50b0a06013400700050b5e17062e00700050b0a17b9150070021050b57170615700050b0a6d151300700050b0a28171500700050417031513007000b0a1b31061500700050b0a1715b800700050b0a1c0f0c00700050b0ab70641007000504170215320070021050b0a43581570005040b170f0c0070021050b0a250615700050b5e170f15007
  | 7, 1, 13 => 0x50b0a1702360070005040b17022e00700050a170601320070005040b0615490070005180b0a171615700050b0a31481500700210b0a17063312700213c0b0a1c0615700050b0a1715bb00700050b0a17080c007000b0a1715201200700050b0a063349007000b0a17064f120070005ba0b0a170600700050b0a0c133400700050b0a17023a007
  | 7, 1, 14 => 0x5041817060c00700056c0a176b2e0070005710b170f1500700050b0a17bf1500700050b0a1715824d700050b0a17411300700050b0a1706be0070005041707061500700050b0a1715bd007000b0a1706101200700050b0a1715bc00700050b0a0215610070021040b1706151270005370a031513007000b0a1747151200700050a170c1332007
  | 7, 1, 15 => 0xc70b0a11061500700050b0a1706550070021050b0a175d15700050b57170215007000504181702150070005710b17062e00700050b0a1706c600700215c0b0a17021570027750a170f150070005c50a1706c40070005040b17c31500700050b0ac20615007000b0a170215c1007000b0a920615c000700050b0a25021500700050b0a310679007
  | 7, 2, 0 => 0xbc8170615120070074050b0a5306007000b0a17023312007003c0b0a1c02150070021050417030615700210b0a1715131270005040b171582007000a310615321200700050b0a17591500700040b17060c120070027750a17062e00700050b0a5b5d15007000b5e170615120070021050b0a170664700050b0a151349007000b0a31061012007
  | 7, 2, 1 => 0x50b0aca06150070021050a17060c3270021050b0a021534700050a17154d3200700050b0a3106550070005040b17841500700050b0a170f4200700040b170215120070005c90b0a170600700050b0a31066a0070005040b3106330070021050b0a060c34700050b0a154d340070021050b0a6d0615700050b31061524007000b0a1c060c12007
  | 7, 2, 2 => 0x50b0a0f333400700710b17061512007005c0b0a17081500700050b0a1715cc0070021050a170215327000b0a170c1312007000b750a170815007000b0a1706011200700040b1759151200700050b0a060ccb00700050b1706a8150070005300b0a1713007006c0a176b151200700050b0a315915007000b0a17593312007002105370a0306157
  | 7, 2, 3 => 0x5d20a17062e00700050b0ad1061500700050b0a020c340070005040b3115130070005040b0f153400700050b0a6d021500700050a2f170f1500700050b0a38d0150070005041703021500700050b0a1706cf00700750a170615ce00700050b0a31331300700050b0a17cd15007
  | 8, 0, 0 => 0x50b0a17061615008050a17061532d4008740b0a170615120080021050b0a17063370504aa0b17061500800050b0a1715200075c05040b170615008050b0a3106581500805370b0a17062e008050b0a31060215008050b0a170615800085c050b0a170633008050b0a31061512008050b0a43170215008050b0a17590615008050b0a170615d3008
  | 8, 0, 1 => 0x50b0a170615d700821050b0a1706153485c050b0a171513008050b0a1706159d0080b0a171c061512008050b0a17061536008050b0ad517062e00805040b17062e1500821050b0a17066b158050b750a171513008050b0a1706158d008d6050b0a170615008050b0a170f154d008002105040b1706157050b0ad5170f1500805040b17061513008
  | 8, 0, 2 => 0xda050b0a17060c0080005040b170215007050b0a17061520008050b0a1706d915008050b0a170615cb00805046c0b17061500800050b0a1c060c00700050b0a1702330070021050b0a171513700050a310615320070005040b17060c00705d80b0a17151300800050b5e170615007056c0b0a170633008370b0a1706151200800050b0a310610007
  | 8, 0, 3 => 0x5c50b0a17061500800050b0a170c13007050b0a170f0815008050b0a17b2061500827050a1706153200800050b0a17060100705dc0b0a1706150080b0ad517061512008050b0a1702153400800056c0a176b15007053f0b0a17021500821050b0a17db06158da050b0a170215008050b0a17069c1500827050b0a061534008050b0a172e1513008
  | 8, 0, 4 => 0x50b0a170633120083c050b0a1c0615008050a431706153200827050b0a17062e0083c05040b1706150080027750a170615007050b0a38170f150083c050b0a170633008215c050b0a1706158050b0a4306153400827050b0a170f15008056c0b0a1715130080005710b170615007050b0a3103061500821050b750a1706158050b0a170615c1008
  | 8, 0, 5 => 0x50b750a17021500896050b0a17062e00874050b0a250615008050b0a4317062e0083c050b0a1706540085c050b0a17060c008000b0a3106151200705040b170602150080b0a170615127c00805040b1706151200805680b0a170f15008050b0a43170f15008050b0a1706154900805dd040b17061500821050b0a1706151382105d80b0a1706158
  | 8, 0, 6 => 0x5180b0a170633008050b0a17151312008050b0a170615ce00821056c0b0a1706158050b0a061534e0008050b0ab7170615008050b0a171513320080021050b0a17060c700050b0a17154d007050b260a170615008050b0a310615490085c050b0a1702150083c050b0a171513008050b0a170615df008050b0a171513de0082705180a170615008
  | 8, 0, 7 => 0x50b0ae2170215008c7050b0a17061500805040b3117061500800050a17063332007056c0b0a170679008050b0a17022e150080005040b061534007050b0a31500615008050b0ae1170615008050b0a311706330080504180b17061500800050b0a0633340070021050b0a1702157270b0a1706151200874050b0a31061500805d80b0a170215008
  | 8, 0, 8 => 0x56c0b0a170215008da050a1706153200805370b0a31061500800050b0a17020c0070005040b170f1500700050b0a17063a00727050b0a170642008056c0b0a17060c00800050b0a1f1715007da050b0a061534008000504170615320070598040b1706150080b0a431706151200800050b0a170f33007050b0a311c0615008050b0ab7310615008
  | 8, 0, 9 => 0xe3050b0a170615008050b0a3117151300821050b0a170615328050b0a170f1534008050b0a1706156e008050b0a1706154d008050b0a170615d400800050b0a43060c00700050b0a1706360070005040b17062e00700050b0a151334007050b0a170f6b1500800050b0a171535007213c050b0a1706158c7050b0a31061500805180b0a171513008
  | 8, 0, 10 => 0x50418170615007050b0ad5310615008050b0adb06153400821050b0a17065815800050b0a435815007050b0a17062e3400800050b0a25061500721050b0a17060215800050a17151332007050b0a17110615008050b0a17066b2e00821050b0a170615128e4050b0a17061500800050b0a170815007050b0a7017061500800050b0a061561007
  | 8, 0, 11 => 0x50b0a17db0f15008050b0a17060c12008000b0a170633120073c050b0a1702150085c050b0a061534008003c0b0a1c0615007050b0a17062ec4008050b0a1f17061500805e6040b170615008050a17db061532008050b0a31110615008050b0a170f063300800050b0a172e1300705e50b0a17061500800050b571706150073c050b0a17060c008
  | 8, 0, 12 => 0xda0b0a170615120085c050b0a170f15008e8050b0a1706150080b0a17066b15120080021050b0a0615347050b0a06151334008050b0a17db062e008050b750a170f15008050b0a170215120085c050a17061532008050b0a1706e715008050b0a1703151300800040b17061512007050b0a17021532008050b0a1715132000805040b170f0615008
  | 8, 0, 13 => 0x5e90b0a1706150087405040b170615008050b0a170f1513008050b0a38170615008050b0a1707061500805d80b0a170f150085c050b0a17062e008050b0a1759151200800050b0a175d150070021050a170615327050a1706151332008050b0a062e1534008005c0b0a170215007050b750a17062e0080b0a1706153412008050b0a17060815008
  | 8, 0, 14 => 0x96050b0a17061500805180b0a17021500805680b0a17061500827050b0a310615008056c0b0a061534008050b0a3117060c008050b0a17062e13008050b0a17062eb100800050b0a060c3400705d80b0a17062e00800050b0a6d061500705180b0a17060c008050a17061532ea008050a17062e153200800050417030615007000b0a17151312007
  | 8, 0, 15 => 0x56c0b0a170f1500800050a1702153200700050b0a17064100774050b0a171513008050b0a8917061500800050b0a170f0c007056c0a170615320083c050b0a173b1500821050b0a170306158050b0a311702150080b0a17db061512008050b0a171602150080005370a03061500700050a17060c32007050b0a3831061500800050b0a021534007
  | 8, 1, 0 => 0xb0a17061512c000805370b0a171513008eb050b0a1706150083c050b0a06153400800210b0a1706151270b0a1706151312008d80b0a1706151200800050b0a17022e00700050b0a061549007050b0a171c1513008050b0a17062e73008056c0b0a17062e00827050b0a175d150085c0b0a17061512008050b0a433106150080b750a17061512008
  | 8, 1, 1 => 0x5040b170615240080b0a92170615120082174050b0a170615874050b0a174815008050b0a3106d015008050b0a170f1532008050a1706153212008050b0a170f060c0080005300b0a17060073c050b0a170f15008050b0a06021534008050b0a06153412008050b0a431706640083c050a170615320080b0a17062e1512008050b0a17030215008
  | 8, 1, 2 => 0x50b0a17062e1200869050b0a170f1500800050b0a178415007050b0a170f5815008000b0a17021512007050b0a17062e32008050b0ad517151300800050b0a310633007053f0b0a170615008050b0a170f02150086c0b0a17061512008050b0a170f15120083c050b0a17062e00800050b0a171582007050a1706021532008000b0a17060c12007
  | 8, 1, 3 => 0x74050b0a17021500827050b0a17063300805180a1706153200805510b0a17061500805040b17069715008050b0a310615340082105370b0a1706158000b0a17591512007050b0a31066b150087d0b0a17061512008050b0a1706582e00805180b0a061534008050b2b0a170615008050b0a1706022e00821050b0a171c061580005040b310615007
  | 8, 1, 4 => 0xed050b0a17061500800050a170f153200700050b0a062e34007050b0a171c021500805ec0b0a170615008050b0a4317063300805510b0a3106150080b0a17061532120083c0b0a1706151200800050b0a31151300700050b0a0f1534007050a31170615320082705040b170615008050b0a170f671500800050a06153432007050b0a31170610008
  | 8, 1, 5 => 0xb0a17590615120080b0a170615d312008050b750a31061500800050b0a17481500727050b0a171513008050b0a17062e3600805370b0a17021500800050a17062e32007050b0a17a30615008050b0a31db06150080b0a170658151200800050b0a530615007050b0a061534cb00805040b431706150080b0a170602151200821050b0ad51706158
  | 8, 1, 6 => 0x50b0a92170615008050b0a1703062e008000b0a06153412007050b0ad5170215008ab05040b170615008050b0a31061513008050b0a0f061534008180b0a17061512008ee050b0a17061500805d80b0a310615008050b0a431715130080b0a17061512b4008050b0ae2170615008050b0a17030f150085c050b0a31061500800050b0a5b0615007
  | 8, 1, 7 => 0x74050b0a06153400800050b0a31060c0072127050b0a1706158055a040b170615008000b0a170f151200700050b0a17066a00705c50b0a17062e0080005040b170633007050b0a17b2062e00800050b17061524007000a1706153212007050b0a17061573008050a170f061532008050b0a17b20f150080b0a3117061512008ef050b0a170615008
  | 8, 1, 8 => 0x74050b0a170f150080b0a170306151200821050b0a4317061587405d80b0a17060080b0a1706d91512008050b0a170fa11500874050a17061532008da05040b17061500800050b0a31021500700050b0a175915007056c0b0a310615008000b0a17062e12007da050b0a17063300827050b0a5b0615008057d0b0a170615008056c0b0a431715008
  | 8, 1, 9 => 0x50b0a171513340080b0a170f06151200827da0b0a170615008da050b0a17151300800050b0a03060c007050b0a171c0f150082705750a17061500827050b0a17021500874050b0a17062e008da050b0a1784150080005040b17151300700050b0a171615007f1050b0a17061500827050b0a17060c00800050b0a173313007f0050b0a170615008
  | 8, 1, 10 => 0x50b0a3106153200805370b0a170f1500805040b17db0615008050b0a171c062e00800050b0a063a3400700050b0a173b15007050b0a171513f2008050b0ab717062e00869050b0a170615008050b0a4317060c008056c0b0a6d06150083c050b0a310615008050b0a17062e41008
  | 9, 0, 0 => 0x50b0a4317061500827050b0a17061500800050b0a310615007050b0ad517061500805370b0a170615008050b0a171c061500874050b0a170615008000b0a17061512007050b0a170f0615008050b0a1703061500800050b0a17062e00700050b0a170f1500700050a17061532007050b0a3117061500800050b0a06153400705180b0a170615008
  | 9, 0, 1 => 0x50b0a170215007056c0b0a17061500800050b0a17060c007050b0a17062e150080021050b0a1706157050b0a1706151300805d80b0a1706150085c050b0a170615008050b750a170615008050b0a17db061500800050b0a171513007050b0a17061534008da050b0a170615008050b0a17066b150080005040b17061500700050b0a170633007
  | 9, 0, 2 => 0x50b0a17065815008050b0a17060215008050b0a17061512008050b0a170615320083c050b0a170615008
  | 10, 0, 0 => 0x50b0a170615007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 52
  | 6 => 60
  | 7 => 68
  | 8 => 68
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
  | 0, 0 => 0xffffff0000000000fc03f0000007e07e0000001e0fe71f1c7c7c798000003fffffffffc00000000000000001fffff80001ffffffffff80000000000000000fc03f000000000000000001e0fe000000000003fffffc003800e0000000003980ffffffe000000000000000000000
  | 0, 1 => 0xffffff000003c1fce3e38f8f8f3000000000001e0fe7e01f800000000000000000f07f000000000001c70000001c0070000000001cc07000000fff0000000fffffff00000000007e07fe00007ffe0007ffe38e0000003800e0000000003980e00000000000783f800000000000
  | 0, 2 => 0xfff000000fc3fe00fc03f00ff03ffffff800001e0fe0000000000038e38e38e38c0e7880e6039b9b2fc70000001f807c000000001cc0703f03ffffffc3e031c1c707070cffffff80000000007ffffffffffc000000003f0ff80000000000001c71c70001c0070000000001cc07
  | 0, 3 => 0xfc0fc0000003c1fcffe3ff8f8f301f81f8007fe1f01f1f1c7c03867fffffc00000f07f3ff8ffe3e3cc000000001f87fc0000000000000000000000fc3fffc000000000000007ff8007e1ff0001fe07f807e3fffffc003800e0000000003980fffffffffe0000001ffffffe0000
  | 0, 4 => 0xfffffffffffffffff00007ffffffff80000000000000000038e0000003f0ff8000000003980ffffffe000007fffe0000000000703f03ffffffc3e03001c007070cfffffffff800000000000007fffc000003ffffffffffffffffffffe000001fffff87c0600000000000
  | 0, 5 => 0xffe3ff800007ffffff1c7181cf101cc0737365c00000000000f0003f00fc00000007e07e00000783f83838e0e0e19000000fff0000000000000000007e001ffff81fe001f00fc03fc07bf0000000000f00038f8e3e3e3cc00000000000783f800000000000
  | 0, 6 => 0xfff000ffffc3fe00fffffffff038000000e38e7e30efe33f8c8c9a3fffffffffff0f80fffffffffffe001fffffe07803fe07f81fe01f81c71c71c71cfc61dfc67f1919347fffff8007ffffff80000007fffffffffc003f0ff803f00fc03fc0fc71c71fffc6073c407301cdcd97
  | 0, 7 => 0xfff003c1fcfffffff00007e07e0000001e0fe01c00707061b8e3fff8e38c0e7880ff03ff9bffffe001fffffffffff807e01fe07fc0000000003c1fce003800f80371c7ffffff1e1cff81fe07ff37ff8e38e0003800e7800e003839b0ffffffe001f87fff9ffc7ff1ffe7
  | 0, 8 => 0xffffff000003c1fcffffffffffffe07e0000001e0fe7fffffffc79bf03f0000000f07f3ffffffffffe000001ffe3ff8fffffffffe33f8ffffc0000fc3fffcffe3ff8fff380000071c7181cf101cc07300003ffc000003800e0000000003980e000001fffff87c063838e0e0000
  | 0, 9 => 0xe38000e38e00380003980e6e603ffffff8007e1ff007e01f8000000000003fffff0f80c7071c1c1c33c71c71fffff87fc607301cdcd97fc0fc0000003c000fc03f00f8030000007ffffe1f01fffe0007ffe0000003ffc0f007fc0ff03fc03f1c01c0000000783f807001c1c186
  | 0, 10 => 0xfc0ffc0000fffff00fffc0000007ffffe1f018000000000038e38e3fff8f0e7fc0ff03ff9bffc70001c71c6073c40000001cc07e38000000e003800fc03f00e603f1c71c000001e0fe01c00707061bffffffffff0ff803ffffffffc0e0000000000000001f807e000000
  | 0, 11 => 0x1c01c01c7003c01cfc67f1918300000007e07fe00007fffc7c7ffe000000000000f07f38f8e3e00001f81f81ffffffffffc7c71f1f1e6000000000fc3fe00fc03f0000007ff8007fffffff007ffffffffffffffffc00000f07f3ffffffffffff800000000078001c007001f006
  | 0, 12 => 0xe3e38f800007fffff8007e1ff0000000007301c000003fffff0f80ffff1c1ffff3c71c00001c0073c007001c1cd871c70001c71cfc61dfc03f0019007ff800000001e0fe7001c007c01bffffffffc0f007fc0ff03fc03f1f8ff8e00000783f9ffcfff3f3ee
  | 0, 13 => 0xfffffc0000fffc707fffc00001ffff81e0001800e00380063f0000000000f0003f00fc03e00df81f81ffe00783f9ffffffff1e60000000000000000e3e38f800000e38000000e1e3007e01f800c803ffffffffffffffff8f8e3e3e3cdffffffffe00783f9ffffffff1e6
  | 0, 14 => 0xfc0fff00001fc03fc0ff00f07e07e0000001e0fe7001c007c018000003ffc000000000000000001c71c71fffffffffe07301cdcd97000000e38e3039e2000000000007fffff800001e0fe01c007070618000003fffff00003fff0003fff1f81f80001f87fff9c7c71f1f1e6
  | 0, 15 => 0xffffff000003ffff0003fff0003f1c71c00000000f001cc0737365fffffffffc0000003ffffffffffe0000000000000001ffffffe0000ffffff000003c1fce003800f8030000007ffffe00000000000000038038038e000007800e6039b830c000001ffe07803fe07f81fe0000
  | 1, 0 => 0xe38e3039e203980e600000000007ff80000007e01f8000000000003fffff00003fff0003fff1f81f8000000783f800000000000e38e38000fc3fe000000000e603fffffffffffe1f018e0e383838678e38e0003800e0000e6039b9b2e07e07e001ff87c0600000000e19
  | 1, 1 => 0xffffff000003c000fc03f00f8037ffffffffffe1f01fffffffffffc000000003ffffffc0000003fffe000001ffe00783f800000000000e38e38e38e00380003980e6e603f1c71c7fff1e1cff81cc0737365c000000003f0ffff000000000001ffff80001c0073c007001c1cd87
  | 1, 2 => 0xe3e38f8f8f07fffffffffffffff81cc0737365fffc00000000f0003f00fc03e00dffff8000000783f9ffc7ff1ffe7ffffff000e003800fc03f00e603ffffff8007e1ff007ffffffffffff03f0000000f07f3ff8ffe3e3cc00000038e39f8c3bf8cfe320000
  | 1, 3 => 0xfff000e38e3039e20000000e603ffffff8007e1ff007e01f807fffc003ffc00000000000ff03fc03f1fffffe0000078001c007001f006000000fc0ffc0000fffff00fffc7e07e071c00000f001cc0737061b8e38e3fffff0e7880e6039b9b2ff81f81ffffff83f9ffffffffffe
  | 1, 4 => 0xfc0fff000003c1fce3ff8fff8ff00071c7ff81e00ff81cc07300640000003fe3ff00003fff039bfff1c71ff1c71c6073fc07f01fdcdf7ffffff000fc3fe00000000000007fffff8000e1e3007e01f800c803ffc00000000f0003800e003e00c000001fffff87c0600000000000
  | 1, 5 => 0xe38e38e3800001e003980e6e0c37ff8000007e1ff0000000007301c000003f03ff00003fffe3e3fff038e38e0003878c01f807e003200000000ffffffffffffffffffffc0000007ffffe000000000000000000000000000f07f38f8e3e3e3c00000000000000001c7c71f1f1e0
  | 1, 6 => 0xffffffe38ff3ffe2ff9bfe6ffcbf1c71c71c7181cf100000007301fffc000003800e003f00fc03980ff81f800000000001c7c71f1f1e6ffffffe38e3039e203980e6fffffffffff1c719fcff71fdc7f7f7dff03f0000000007800e00383830c000001f81ff80001fffffffffff
  | 1, 7 => 0x3c1fce3e38f800000e38e00000e1e30e7e31f8c0c9800fc0fffffff0f80c00000000001fffffffffff87c0600000000000038038fffffc3e0300180060608f1c71c7fff181cf101cc0737365ffffffc00000f07f38f8e3e3fffe000001fffff87c07fffffffffff
  | 1, 8 => 0xfffffffffffffffffc03f00ff03f1c71fffff1e1cf181ce073f367ffffffffff8c0e78bfffffff9b2e000001c70000000007301cc0000e00e0000000001e0e3e38f8f8f30000000007e1ff007e01f80000000fc0fc00000000007071c1c1c33ffe0000000000001f807e01fe07
  | 1, 9 => 0xe3fe3fe38ffc3fe303980e6e7cfffffff800000000000000007fffffffffc00000f07f38f8e3e0000007e001fffff87c063800e000e01000000fff03c01ff000000000007ff8e38007e1ff007e33f8cff9bffffffffff8c0e7880e6039b9b2e000001f81ff80001ffffffffff8
  | 1, 10 => 0x1c71c70000000000fc67f1919347fc7fc7ffffffffff1fdc7f7f7dffff8e38e3fcfff8bfe6ff9bff2e000000001ffffffe00000000000ffffff0000000000fffffffffff8000007ff800000001cc07300003ffc0fc003ffff80ff00fc03fc3ff81f800000078001c007001f006
  | 1, 11 => 0xfffffffffff8000007ff80000000e0e38380003fffffffffff00003ffffffffff1f81f81ffe00783f9c7c71f1f1e6ff8ff8e38e33f9fee3fb8fefefbffffffffffffffff800000000003ffffff8e38c0e78bfffffffffffc71c71fffc6073c5fffffffcd97
  | 1, 12 => 0xffffff0000000000e3e38f8000071c71c7ffffe1cf17fffffffffffffff03ffff0ffff3fffffffffcff81f81ffffffffffffffffff1e6e38e38fffffffffffffffffe6cbfff8000007e1fffe7e01f807f81fffffe38e3fcffffbffefffbffee001f8000000003f807c01f001e0
  | 1, 13 => 0xffffffffffe3e38f800007fffe07ffffffffffff1ffc7ff9fffffffffffffffffffffffc0001ff1ff1fffc67f3fdffffffffdf7000000fffffffffffc03f0000007e07e0000001e0fe00000007c798000003ffc00f07f000000000001fffc71ffffffffffff37fcdff97
  | 1, 14 => 0x1f8000007e01f000e0038003807ffc003ffffffffffffffffffc0ff80001ffffffffffc007001f006
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffffdb6dab3713fedffb7b7adfe07e012492be4fe71f1c7c7c79a492493fffffffffd24849212148db6db7fffffb2599ffffffffffb4920004924811200fc8bf222201c8048012492be4fe209082424293ffffff4d3ca9f4cedb7b6dfdebfffffff2492544a2724ac92b2b58
  | 0, 1 => 0xffffffb6db7fedfff3f7cfdfdff6c948036db6bedfe7ed5fb53529e492493fffffffffd24849212149c70000821c00f0404911245cc07492492fff4811288fffffff2201924924fe07fe40227ffe0007ffe38e000124ba05e881b226c8b980f2492496db6ffdbfe824209090a4
  | 0, 2 => 0xfff000492fc3fe20fc8bf22ff03ffffffdb6dbff6ffe9bba6eeeff38e38e38e38c1e7889e6279b9b2fc78000925f00fc405911645cc0703f03fdb6da836031c1c707070cb6db6d80000000005b6f6dbdbd6e4924936dbfaffccd20048012009c71c71861c40f2444d3134dcd17
  | 0, 3 => 0xfd2fc06db6d7dbfcffebffafaf3a56a56924c949245f1f1c7c1286bfffffffffffffffffffffffffff248000925f87fc4090024009004924924ffffffffff4921248485249236da497e1ff10252a94aa4573ffffff6dbeadfccffb7fedfdebffffffffffb566f37fffffff6f5b
  | 0, 4 => 0xdb6db6fffffffffffffffff6a53fffffffffed59bcdedbbb6ecad63cf000124bf0ff881b226c8bb80f249248000004da660000000000402d03f92492824030014005050c124924fffa40894424909244ad60000001b6db576bb1b6a6da9a94e048049b6db506c0610004000000
  | 0, 5 => 0x492492fff4811288fffffff2201fffffff9e79d3ef9dbef6fbfbf7f648001249b0f6883f22fc89a80f2372364924af93f8aa7aa9e9ebd924924fffdab379b492124800007e001fc92135e411f04bc12fc07bf01b0092495f23b38f8e3e3e3cd201200db6dafb7f8924249090a4
  | 0, 6 => 0xfff492ffffc3fea8fffffffff03800000061862c106241090404081bfdbff6db6a0d80efb7bededeb6001fff6da07803be06e81ba01f81c71c71c71cf861dd86761919345b6db68005bf76bb80000006eff3ffffff6dbfaffccffb7fedffebfc71c71fffd62f7d4df737ddcd97
  | 0, 7 => 0xd92d92fff6d7dbfcfffffff6a53fe07e012492be4fe71f1c7c7c79b8e3bef8e38c1e7889f727df9bbffff249fffffffffffb57ed5fea7fc0900249257c9fce1a3868f85371c7fffbef1e3cff93fe4fff37ff8e38e38e38c1e7889e6279b9b2ffffffffffffffffffffffffffff
  | 0, 8 => 0xffffffb6db7fedfff7ffdfffffffe97e912492be4fe7bffefffd79ff03f0092495f27f39fae7ebebce0000005961ab0598924249010a0ffffc06dbfd7fffcffebffafff3e1861871c7183cf113cc4f33121fffc001043c09f082d22b48bdc0e06c06db6db506c063838e0e0401
  | 0, 9 => 0xe38410e38e0078a027989e6e603ffffffedb7f5ff99ff6ffdbffd7c00000124920048003020c080803c79c79f7df70ffc65f317cdcd97fd2fd2db66c3db30fedffb7faa3936936ffb7fe5b23fffe1007ffe0000000924050033004801200141e01e004924af93f8c7431d1d1a6
  | 0, 10 => 0x6db249fd2ffd9244fffff22fffdc924926db6d51b898400100000038e38e39e78d1e7b89ee27bb9b6fc71041c71c60f3c44b112c5cc87eba000492e817a20fc8bf22e603f9e79e5b6dbff6ffb1d8c76766dbffffffffffaffeefffffffffebe924925b6c9022401fdbff6e4403
  | 0, 11 => 0x1c21c21c70c7821cd8676191830364b64fe4ffec0667fffc7c7ffeb60360092495f27f38f8e3e1a14dfc9fc9ffffffffffd7c75f1f1e6db6000492fc3fe20fc8bf226a03fffb6dffffffff767ffffffffffff6ff6c92495f27f3dfff7fffffff800000004879041c107041f006
  | 0, 12 => 0x492492b6d0010088f3f7cfd20017fffffedb7f5ff99ff6ffdbffd7c924927f4bff24913fff0c0bfff3c71c00c31c20f3c04f113c5cd871c71041c71cf861dd82360819107ffc925b6dbff6fff8d1e347ea9bfffffedb64f8977e4dd937657f1f87f864924af93f9e7cf9f3f3ee
  | 0, 13 => 0x25b25bff6ffc9244fffc707fffc80001fc920140001800a00280063f48001249b0f6883f22fc8be80ffa5fa5ffedafb7f9ffffffff5e74804802490010088e3e38f820010e38000410e1c3006c01b000c803ffffffffffffffffefdfbf7f7fdfffffffffffffffffffffffffff
  | 0, 14 => 0xfd2b6d01401dc03740dd00f07e07e012492be4fe71f1c7c7c798000003ffd2044a2124849200001e79e79fffffffffedf737ddddb7924924f3cf3a7df3010004040427fffffdb6dbff6fff9fbe7efeff8924927fffff64b33fff4923fff1fc9f80db7faffff9d7c75f1f1e6
  | 0, 15 => 0xdb6db60000026d330002db70003f0c70c10410824f013cc4f37365db6db6fffd2044a23ffffffedeb692492400000000016dbdb6e4403ffffffb6db7fedfff3f7cfdfdff36db6dfffffec9666dbbb6eeefe38438438e184167809e6279b8b0e001b6d6da07803be06e81ba00a0
  | 1, 0 => 0xdb6db6f3cf3a7df3b7dedf76243a492497ffa4089447ffffff9100edb6db7fffffedf7ffff4923fff1f81f804924af93f986c61b1b1e4f3cf3cdb6febff336e99ba6ee8bffffffedb6d51b89cf2f3cbcbd678e1861043801e0809a6269b9a2e05a05a001250480600000000a18
  | 1, 1 => 0xffffffdb6febff33fedffb7ffafb6db6da4924009005f6f7dbdbd6c000000000953219000000012149249249fffffffffe924249090a4e38e38e38e2079a227989e6e68bf1c79e7bef1e3cff93dc4f7736de492401b6ff5ffff124849212149ffff80c31e24fbe16f95be5efc7
  | 1, 2 => 0x6c06c024925580cce3e38f8f8f17fffffffffffffffffffffffffffffc00124bf0ff883f22fc8bfc0ffb7f804924af93f9efd7bf5ffe7ffffffdb6fab7f33fedffb7f7affffb6da497e1ff107f6ffdbffd7ff4bf4bffdb5f6ff3fffffffebce30c30c38e39f0c3bb0cec321020
  | 1, 3 => 0xfff924f3cf3a7df3b58ad62f743fff924a497e1ff107e45f917fd7c001b6c0000000000095025402b1ffffff2496d7da67e5af96bfb5e6db6dbff6ffd9244fffffb7fffdfe97e979e3092cf85bef6fbf971f8e38e3fffff7efb9bee6fbbbb6ffb7fb7ffffffb7f9fffffffffff
  | 1, 4 => 0xfc0fdb249257c9fce3f78fdf8ff00079e5b681e00ef8198066006c1b6db6fff3ff24313fffb7dffff7c71ff1cf3c68f3fc4ff13fdcdf7ffffffdb6febff33da57695ddae7fffffcd34f5d389ed2bb4aced63ffc000002d0fb083c20f083f40c000000924900240010004000000
  | 1, 5 => 0xe38e38e38e3079e227989e6e6cbfff8002497e1ff107e45f917f81db6db6ffb7ff60333ffff3f7fff438e38e30c3970c23b08ec223248fffffffffffffffffffffffffff8000007ffffec966249092424283f03f0092495f27f38f8e3e3e3ccdb6db76db6fb0199e7ef9fbfbfa
  | 1, 6 => 0xfffffffbeffbfff3ffdfff7ffeff1c71c71c7183cf113cc4f37365fffc00124be0df883f22fc8bdc0ed80d80000000000145851616142e79e79e38e3079e227989e6f7effffffffbefbffefffbffeffffffff03f0082084927c28f0a3c3c38c492493f81ff90089fff9245fffb
  | 1, 7 => 0xdb6db6b6db7fedfff3f7cfd68530e38e00618e3c30e6c31b0c0c9800fc0ff6db6a0d80c60518141431ffffffb6db546e2734acd2b2b5803c03cdb6da836030c183060608f9e79e7fffddbffdb7dcdf77365ff27f2492495f27f38f8e3e3f7fc000000924900240059116444403
  | 1, 8 => 0xffffffffffffffffffffffffffff1c71ff9e71c3cf193ce4f3f367ffffffffffeedffeffffffffdfbe924925e7880021016fbdbee4403ec0ec0249255c9ece3e38f8f8f36db6db6db7f5ff99ff6ffdbb501c06c06c0000000000507141c1c32db600000000000016915a456e03
  | 1, 9 => 0xe3de3de38f387de327989e6e7cf924924800000000000000004ad63fffffedb6dffb7ffcfdf3f7f7fc07e049b6db506c063810e040e01000924b6d03c01df012004800507ff861a497e1ff107e67f99ff93ffffffffffeedffeffffffffdfbedb6db7f81ff90089fffdb6ffffb
  | 1, 10 => 0xc30c30000000000904641111247fe7fe7ffffffffff7fddff7f7dffff8e3aebfcfff8bfe6ff9bff2f2492480016fddaee000000090a4ffffff92492a2513b6dedb7b7ada492497ffa4089447ffffff9100fffc0b524bfaff88ff22fc8bfc3ff81f800004879261c587161f146
  | 1, 11 => 0x248892222018090096db24009000e0e38381007fffffffffffedf7fffffffffff7f81f81ffedafb7f9d7c75f1f1e6ff8ff8e79e77f9fee7fb9fefefbffffffffffffffffedbbb6eeeff3befbef8e38c1e78adf7b7dfdfbfd75d75fffd62f7d5fffffffcd97
  | 1, 12 => 0xffffffb6d92b259bf3f7cfdb5ad77df7dfffffefdf77fffffffffffffff4bffff5ffff3fffffffffcffedfedffffffffffffffffff5e7fbefbefffffffffffffffffeedbfffc8036dfebfffe7ed5fb57fa9fffffe3beffdffffbffefffbffee001f8049202803b806c01b001e0
  | 1, 13 => 0xda4da4ffffffffffebe3af868537ffff27ffffffffffff5ffd7ff9ffffffffffffffffffffffffffffff5ff5fffdeff7fdffffffffdf7db6924fffffffffffdabf6a6a53da05a000012b64ba00000006c792402403ffdb5f6ff124849212149fffe79ffffffffffff77fddffb7
  | 1, 14 => 0x1f8002496c01b000e0438103807fff6dbffffffffffffffffffd4ffc9249ffffffffffd3474d1f0a6
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 109 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 109 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 243 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 243 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 243 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 243 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 2
  | 6 => 36
  | 7 => 710
  | 8 => 710
  | 9 => 26
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xc6ad3ddfa2acf349
  | 6, 0 => 0xdc800667db6f6a1dd92db466d7d45b0ed6ecf7dec4897765b34e31a9adeb76beaae4d5dea5b3675b8b9f4e9d7db8d8927d3f109f7d111a5d7b6b22467671a113702cfaae6a8fbe3f69f42cf668a2d51c61d9fb225e1b5b3e5d7bfd255744da9656f1941a56c6cf595327ae8048878b32464b0c8a44a28a863a919c9a29a82673227e5f4f1674e453165d42ca0a03f9c6
  | 7, 0 => 0x153e33c315267ea0150e0c8d13ffcb9c13feeb2a13b0aa69137d159a13093ac912542bc412373fbc122a507612244500122291eb120d0f3e12041d4311ed677b11cf74ed11a581a211925abc1145b3e510d0e74110b46cf9108c6329108117200fd0eae90f6354fd0f160fd70e87643b0e51954f0e150fb00e07e7d70dc8c7980d5877940d3721ed0d03cc140cd582ae0cb37f490c7697f70c51f0e90a91bd830a43a2c809380fd4090bc32608a6c60d086fcdea079d593f077c03980703f3cf05a3fcfc0562d82e04efe59204bc78390488472a0453a716039ca40c02dd727602871b6b01d9bbc6012c01f600e3454100ddacaa00cb95c9008cadbf0076f4bb
  | 7, 1 => 0x2c76e7bc2c70379f2c0bc31d2c09cb8b2be875e42b51879f2b4fb9e82b4a4e5729ea602029689b07295b615628f4d70028124cda27c49a3a279510072757f5d6274d159f26bde4b62650a4c826041914252993fe24b2ba8123f41423233bb5892334d74e22c1d5fb2273fc40226d897321067ec520ae554020a9d5a32086e9f02065e201201c7a391fdb0d441fb48d941d1043301cfaceec1cb7cc3f1caf01861c2ddfdb1bf5e1041b56186d1b37b0251a2db76919a37236197e55111931313f18c4ed0818673850185335d217edc1b717c27b88179f56e0174d7911173fb0971733f6151700d23a16db87d516a2df84165ad6cc162e6cfb15e29782158a5a4a
  | 7, 2 => 0x495d7fa148eba98648c3ef1c48ac8947485aadf047d4fca94763d51246fa7c9546aed44446a7880d468b8dc146401453462bb237446036eb43f9addb43f8f18043c02be14265239540b0f8cf4088dc534062af314049882c40383abf3fb540213f80208d3f48fca23ea5f0a53e4f1a803da1925e3c2e3a943bcbb1963bac22e33b56b80b3b161c453a0948db39fa21cc38fe7c8638b4604b3798d1393610934135fecd0835e429ae35179ab5348a5573341521d833e5cd29338d823f32c06a06328181fc32607e9c31e0d5d031ddb2e43164e7e830be63353096061d2f9746aa2f7afbe22f3605002d94e5da2d62ead42d13142b2d054bb12ce16d0d2cc663a7
  | 7, 3 => 0x5d9a97c35d8b50955d5b06ee5d448e255ce1779f5ca815a85c9213c65c8581a55c539b3d5c16ec3d5bc1c96e5bb5aa935b4549cd5b0e71645abc89d85ab41cee59b96e7759b2f5d359a76ea158344fd157896fd0577cac4657070c4f56d2ddef56c64e4356650c99564a25305627727b55cf1240556012295414b59a53fe5022536a91e2533d8a49531be6ee52ffcd5b5283bea7527949cb522f72ed51bceae651b27c0b5171bdfd51326014512b010a51234980511e2f515022699e4f9dc3754f69438b4ec417a04e7144f74e2939474e04f6154daf738d4d599d444d3320ad4d324cba4cda6d1b4cb89b3b4bd606374bc468224a9105ab4a5d6f9e49dd75b7
  | 7, 4 => 0x79a807f87966c62c786ac26e7827639378273e627814f90a77d14caa77280914763e52c075eb62dc758f6043755bd4ce75524612750cc31e74422f0a73242d157318b35072562a0c71e03f34719cff2c7188c43a7168e67070dfdc7e708c04e07043eebd6fa2b3726f32ed236eaa77906e80cff66e295eb96d71b1516d309e626cf2899a6c951aa06b9d1d1b6af397156abb534b6a8fa54c69ebff5569aae2a5689eb540676adaf166fe5d8366bf3d446599a71c64e7d4c563e9438263e67dd563e0daa362fb681962ccf2c462aa45776200f1186111e7696024a0b2600d27d25f57bf115f4c0a025ef28c9d5eedaccc5ed797795e6694185e4440955e050166
  | 7, 5 => 0x9079741d903084ac90255e5b901edd42901b65d28f1c361b8f0439188f01ead58ef542b48e9fe9448e0bc07a8dfc33d78df3f5888d9f7cfb8d31ab898d003f0a8c5bedf68c46ddba8b7232308b02c9b08abe55c88a6c67b38a6a4006896c9c9e8907695388afa9928850a225881bae0987ef607b876543ae86d3a40d8676cf71860989d78584434b85614da485325e86848f9194847892e4846c584a8447fd4b8422344c83fc51d98386b1e283374c6b8327345182f8317e82af60f18269d1827f7740317ebd748f7e61888a7e1641fe7e09bf007e0913087dd0fff87d814a4c7d6c15fc7d65015a7d421f0e7c35fc257b63ff1f7b4e07a07b0d646779f6d084
  | 7, 6 => 0xa696b787a668c145a651fbc7a60554f0a5b70c88a53e5d47a4f2a2eda4dddfcfa4c8726fa4baddcea4a9a228a49e2640a460e4d3a445b05fa2d4b0bba2b7fc6fa2a366f8a257c8cfa249654ba20f05d6a20951b7a1ff49c0a13bc272a11191f4a0aa0458a013dac59ff2851e9fc947fb9fbf2f459fa9bde39fa5e79f9f25729f9f06181f9e9ddfd89dbfc3e49d1992669d0baa739cbc98229c5cfa4a9c542b6c9c084eca9b2c9cf69a9a9c9d99e8769b99beb85e9984a196996a544a98d142879876011e983f724e97bfb08e97bb0c7997acbdb1973af8de97202e2097111201970f0a47957f471b940c91f193e765279346e56691ea5ae4918b686a91054891
  | 7, 7 => 0xbf9a88d3bf87f530bf76e934bec7264ebe86551cbdd6c696bdb4780bbd67066dbd5007a4bc1796e1b9b1511cb966b376b9012b50b8e2c6edb7f2f586b7ae08a2b7abe818b7a1f54db7103733b69bac16b5f12616b55bb435b44b4698b398956eb36dc083b2e33d5cb2e2f42eb2de4f3db28eac9cb26e81a5b1e0f337b0e010e0b0b35006b03607c1b028fdf2aff5525cafa095e0af2f0684af12edf9aedc33f9aec2a81daeb14435ae42d19aace5c93aacc4bd5cacbd1471ac65e7a8ac5bd2c7ac49ce91ac013418abf99103ab94e7ffab15b541aafa63baaaa477dfaa95e791a9be5ca7a93de178a8cdcb30a88a8f0ba84df81ca7df69cca74de5aaa70ff54b
  | 7, 8 => 0xd613055dd600bbaed5f63ab4d5f04245d5d00441d5be59ddd4a27a0dd4740a49d44bf036d411b917d40d082cd403da13d3d17ad0d2fd7436d28a48fcd2306997d22c0c31d1e0bd08d0ddf4f4d02833bacfcce651cfa4cb5dcf1008b0cf007eb0ced2b277ceb9c2d7ce8714c7ce568438ce143b7dcdb5eb8acd97494dcd3d5fe9cc32499bcb8446cccae227fcca54346ac9e68fbfc9db696ec952a32ec945605bc92fcd1bc8a88f48c8677298c8341cbfc675e280c639282cc62dc337c5baed76c57bcd37c47e3942c47709d4c4204b19c3d239f0c3c238b3c388a574c374aec6c351694ec3376a2fc18604b2c1609695c07bc497c03691f8bfe513cebfce775c
  | 7, 9 => 0xeab159a1ea86bbddea0887d8e8bdf12de840a3c7e825346ae7531280e72f4d8be668c321e625f513e5fe8281e5eb0704e5d3c32de5cf861ae58477b0e567925ae4cb9d88e4b06ecde4a125cde42b15fce3e02e5be3d5c774e24d3f82e1db59c8e1a61f3ee13cfe9de1366727e10370dce0d56411e0183b01e00806dadfbb6003dfb3e33cdf2f56a6dedfcd84ded9db51dec6529ade593c3ddcf67347dc9f5b07dc8abbcedc8733d7dc203b73dbef145fdb93dfc7db8b2296db57c61adb4abb3edb424db0db125583daf1cd85dac79d07da600f6bda208f12d9c529f5d9bfef42d969bdaed9245769d8c97424d8c49050d6cf9d79d6b454b1d69e9c4fd633f60a
  | 7, 10 => 0xfe9edf05fe9888c1fe2600bafe15740bfcef2995fc759ff7fc64b55cfb7b65c8fb70e3a1fb65bd50fb44f4a7fb3c0fc5fb303ff5fae01976facff10dfaa06856fa76bac0fa16eee0f9ff19d6f9959bdbf95093e6f93f3d9ef8d54773f7aedcd5f78595cbf76a831ef6fc0241f5ef30d3f5cfbdb3f5cda1f4f5aa601df53ae9b1f51d45bdf43e127df3cf99bdf383f695f31cbe89f2b52e0af256d183f2132242f1cc1a80f16413b5f0efa983f0771b39effff156ef47096beee682d4ee9f484bee75bcc7ee5c41c7ee573222edb1d2a7eda1b045ed3c9defed07d82fed046031ed00685becfb6a2aeba62559eb7388ebeb5b6847eb1eb0d8eb05faafeab87239
  | 7, 11 => 0xffd52eb8ff95e93fff719462ff487173fede07d0fed01455
  | 8, 0 => 0x13d5d67113172ba7127e0843120700081203cd3d12034bf411f56dd811aa665d11984aaf11337061100673930fe2df3e0fccaf800fc3b1df0f3ad1d20f0eb80d0ebc67fb0e5a47ce0e0815b50dcb36fc0d82bce40caa3b6d0c7be21b0c773f860c5d09e50bfe0a830a944c7d0a7c280e0a7b81a90a39349c0a332f510a1fa6d60a165c0409d68ccf09cffd8209b19a3508f35af2089092cb0833f08107c4f17b074f616d074f5184072f7f9a072b4421069910f8064e1a2f05dedabf053879fc04d9263804c063540455b2390449746d03dfc76103b7b653039fa6b50335e21d02aad2c502364b0c01dbcf08012c9525011ae94c00ddf2a30028e6e600274461
  | 8, 1 => 0x2e4d59812dc2dfc42dbc729b2d3e919c2cfa0dc62b7606152b61d0852a709c1529c1469029bd37e2299e18fb2946da2728c93b4a281f5435276d1af3264ef7d72629e4ba2603f20d25d7a578254a64ef25050bbd24ebbc0224792cd82406283b23771c992337f35b22a83ace21fceae320fe59dd20e98c7920d44a15209f677720758874202a4f9d1fb13e821f598dcd1f521a9e1f3737ef1e1533201dedaf2f1d2594431cca14431c92f1f71c4f9d401c4f95081bfa5e071b5837d81b3c369e1b23c1681ac0a6871a0a904719cec221191da05119056fde18d249fc17beeb92179e92531795e897175364fb168f19c1165c07191519c45213ed5e2f13e03d40
  | 8, 2 => 0x42a966054273a13c426ce2424210a9cf41ee016441bedf38416213764127055141063c8740fbaa5140bb7374404f1c0b3ff68f7c3edd560d3ebff62d3e95daab3e70b6583d79f0be3d4653de3c98140b3c6a999e3c5a87423c1a0eb13bef7fd43b7a38d33ac240543ab903833a93fdb63a5d6d8d3a4adc8f39def1f9399a377a3958a0f3394f079338e1339038b59803379bce51378e462f37839df336b8da2f36703f89360b263135d682b235d1d61335a992d9353ad8eb3532c137351a71ab34fa3e95340a2dc333af252d3380ffa732f7a62632ebe777321af59831cd2cc231a90883316461b031579351304d10ac2fa0f73f2f2a78582e8161812e5e8733
  | 8, 3 => 0x5f2c42f95f0aed525f0070025efc72495e10b92b5d9313835d220a4f5c99a7b05c2d37a15b642e405b0107145ac0cf515abc8ed05ab1743c5a718fc25985c237586cdc5d5843cc14582c6ced5709eed657071c3856cab36255ca6f1f55b0691a54faa4b654c439e7545cd59953af9a6d53a138d55288adbf51e8ca485184b1505169f3c25146eedb4fb656414f47666b4f23b3f54ef8d9b44ea4dd984dc8e0544d654bd94d1f0d0a4c976bcf4c3413564b9cd3284b8bd0864b7de2204b68370a4a3e124249c077444979bcf2493fdda94881287348729a8747e21397479b573f4732c7a1454ab35b4518904744fac76444bce07c4464ac9d43ef3faf43cc6717
  | 8, 4 => 0x757c98e97546e97a75460ab47506df3b74b531aa7433b9e77432ac4a73f5bfea73f2d57473d6544573c806ee72973ea3716e180b712eded37124643070c409cc706ee5426ff842d26fe334a96fdeeb236efb5b9c6ece9a516ecbe70b6e9f6f316db13d6a6c7230226be59fe46bdfc9916bd100ab6ba28d866b6945db6a49ed7c69a020e96990f250698745fb692144766905f1de686b79bd67fd978d67c383356673a3f36633c4bb65b7cff065a9e55465a3f96a658d4dec64fe0ced649c97a1648b31c763e0daa36360efc3632cf898630cd1b06256236e623d59bb61da8d7c61aab76f615fcb71613a5556611f4c9560e28372606bdc575fe8db155faa0f48
  | 8, 5 => 0x8ca426748ca08ee28c7642ed8c564a1f8bfe1f158abc432d8a31c075896c9c9e896c6154891d8b7388d9bf08887fc317884553b4873abcfc86f6d09986ca8c498679d8ee866a8faf86391e87863507488494356b848e733984554d6184515c62843c7a3583f51b858379858d82912c5381a96b4a81825f16817a4a498059a252800819bd7fd0a08c7f4e6f717f3218677ee6df907e6dab6a7e66cd0b7df89e587ddf8e827dbe67387d7af2fe7c5139427c29ac4f7be224367ba151157b71e4607b4f81ea7b0689127a915ed17a73dcc57a72d5957a4a86af79eed83c79eac4a4789c2ad678684b4e781bbe8877e7dc9d77cb5356765d24067610422375a33844
  | 8, 6 => 0xa2856c09a22ad984a1798e48a1227608a0cdf1f5a02f27bea01ea3699ed6f20d9ea809f79e6b37349e2ebeaa9d99e6009d88b8ae9d74f3089d5b548d9d36e4da9cc2dcc39c702a6a9c2db8489af4a6149ae477109a6fb15599f353819980045f99601a5b99563c29995474299953801d988a940b9856c76d980b9786973ed5bb971b78fa96f806e596207c38961097e395cf9faa95ccbce595a5e40293ef512a93ed392e92e93b1e92e0a5cc925f47ca92271bc3920cf37f91890b86916cbbed90bff9e990bdf7529073265d904481bd8fac9e2b8f7e85b78ed83cbc8ebcff4e8e7323a88e6174548e2a5d028d6ad0bf8d4cfa1f8d3fc2168cf9d90f8cf5db51
  | 8, 7 => 0xba5dd02cba0fad65b9797ea2b94a71c2b8d96746b87c35b6b873dd03b73e5207b6ec6992b6e1f9a3b6ad522db63c66bbb6074455b5f3d32ab54ee1f2b523ad4db4bc9425b428e0a8b36f1e86b359fd8cb3294770b2f97e81b270e6dfb1c03c6db1b9b89cb12b8a76b07cfb78b074c118afe6373aafb0ccd5af18598aaec60e88ae13f666ae0204a9adbaaf93adb40031ada8e087ad5b52d7ad2b887fac905a35ac857047aba72f48ab8d39dcab8343f3ab24231eaaf8f363aae6729eaa8f5ebaaa7a4ec3a9dcb0daa9167427a8b166afa854886da8249728a787170ba6ca2c42a6c36e48a69ea38aa595d4a4a54897d8a4219285a3bc95ada390573ea2dc573e
  | 8, 8 => 0xd12c1989d0a58c92d0a04b2ccf7e006acd75390ecd2c68a3cd087d4bcce12fcccbf8a2e1cb82b72ccb56f0a8cb4cccc0caea6e3dcacc134fcaa8a944c9dc7472c949d226c93813c2c8056c20c7b2b977c77f12c8c749d4ecc6b2f67dc6961c3bc6160ec4c567de5cc51ebd74c4fea445c4724e40c42f1e97c401c7bcc3c94e1ec39c7c4bc397ce49c28895cfc2838668c25b793ec24a4dcbc23db30dc217ba22c1d0a481c1c961a3c1a17268c1162fb5c0b1d38bc068b8e9c01f313fbffa6377bf604b5fbf203be4beaa9bedbe46a967be447e4cbd930d4dbc99bf6dbc7ca9c1bc493651bc234ea6bbe65413bb73ec4ebb57e24fbaf6b536bac7e909ba6412ea
  | 8, 9 => 0xe60659a2e605e7c2e5e6e061e5ca1755e5b3348ae548998ee4f1973be4ee52bee48b24f7e402520ce3e7eb29e3d5c774e39c45fae37423f2e2b31bb3e2699555e1e9a166e1daa23be1b418c1e079795be05891e7e052c65fdffc3c88dff6d8e6dfed4645dfdf8bdfdf7e4a35df632782df333469ded08536dd4e61d9dd32efe1dcdb46dbdcae7700dc3c4b8bdbe4cf51da3e4308da3bba91d980a4dad8bf007fd85ec19bd7dd553cd7202886d70629ebd6d9413cd64c5e49d58cc4afd5615f69d5489e97d4faffb6d4a43cbbd4950c5cd4029aa7d3803890d3360f72d30a7f3cd303e22ad2ef6187d2cc32a8d220727dd170931fd136118ed1300d07d12c9509
  | 8, 10 => 0xfb8c9ad2fb7f6cb6fb443382faea3f8cfad91c3efa7fc083f9cf5244f9305a69f7e6f7f4f7cc7253f7705476f6ba45b7f6775773f5fca222f5d284e5f589f083f50052a3f4ea3e47f4d53b27f4d26aa8f4a87c20f498f3c6f3f7ad9df3daafc6f3b5d1abf3481209f2d2750bf2721ab8f2301733f1551f9cf0fd7c3cf0fa02bdf0f93e04f0ec9208f0cb414af0ca0198f0af7675f09436ceefced22eeeeb9debee9ef714ee4e9137ee43f5cfee18f3a5ed77f201ed4cb68ced407379eb9a0147eb94363ceb6e52dfeaff2f45ea52f08fe9c11186e9699c09e955a311e92179cde86b9dcae7919837e7484ecae6dd75bfe6c5ad87e6b6c017e682d354e65117a9
  | 8, 11 => 0xff4ee851ff1600c5fea82cddfe1aa226fdae81a5fbb7c077
  | 9, 0 => 0xdec9a6b6d54d50f2b777c4cfb2f317faa31aba409222e770904481bd7b9511f56aa615616992b6f763e0daa3586cdc5d4328eb013f2081f13d421e4436c21e23343d60ba31caa44b2eaf12402a92cbe419d9378515d5932113753dcd12859ef011f2fca40542e9eb
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x868838000004841c000001c206000008010700014091028000004840c002c82440a001548020500000030818000000001c000020020600000c41030032a8210280000000020000702440a006111520500000000010000001841c0000000006000014410700208091028000002841c006498840600604c4203e299040182f2181430c140000010204000008010200000000020000000000400000000000000085101
  | 1 => 0x12a4010280098008814000301c40a0015406205000000b08380099154814008aa0840a000000210300310869028000010440c008a90040a000080e205003088090280000000018002a80440a000540e205000002a88180188304814000a82440a0000000005000006488180055038814000a81440a0015412205000000000480059054814004a80c40a001540a205000000a88180181154814000501c40a0000002107
  | 2 => 0x2c401028001a154814008c82a40a000000e10500000000050010d43081400c292a40a00200062050032a40102800c5310814008a82440a0042080205002080110280016018814004a82440a0060095205002080710280016008814002aa0840a0046006205001000710280115038814008a81440a000640a205003088490280119154814000b01c40a003208020500004031028000005840c004a81c40a0025504205
  | 3 => 0x3028610280015410814000d12a40a0045402205001300a902800c9320814008201440a0020012205001000510280188314814006c8aa40a006110d2050020a8210280016048814000b01440a00425082050002a0310280085210814000302440a0062101205002302a90280195028814004290040a00068152050000c051028001a410814008210040a00614c820500004091028000041040c000101440a0005904205
  | 4 => 0x204414000019220a00000c4105000008408280000434414000020220a00000d5105000008a88280000210414000021220a0000080105000000a88280000058414000018220a0000104105000008288280000154414000021820a0000002105000006288280000104414000012a20a0000085105000000308280000320414000002420a000000a1050012a0110280195018814008a80c40a0046495205
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x100
  | 6, 0 => 0x205000803080003070302030404060202020305030301020402010203030200
  | 6, 1 => 0x2090204
  | 7, 0 => 0x1e1d03021c0c1b03151a1903180a17161502140d1203131211100f0e0d0c0b0a
  | 7, 1 => 0x22720032616201901030e0204110c12250324021623030a0d1603092221201f
  | 7, 2 => 0x1f0d1f3231302f2016032e2d1f022c021f03162b130c2a291f0f020c0f0a0328
  | 7, 3 => 0x216033b1a3a32320d0216001c390e0a3238020e3232023703363523340c332c
  | 7, 4 => 0x322304243f161d02283e0d1c120d3d1e11121f170311033c0f0e020c1e0a161b
  | 7, 5 => 0x32420a2b0f13162f021602032c43151e12320e424241152a031c14401a19032d
  | 7, 6 => 0xf15030f0c024847123b322f12020314461c0a0e0f03121c4503440f3b02030f
  | 7, 7 => 0xc122003032c361c164d0e0c124c4b144a020f320238320d181c1a4832120c49
  | 7, 8 => 0x3b1c2f2012030c2f0f0d201f0c3201122c160d3b161f0e4f1e0c32030a28034e
  | 7, 9 => 0x2c12550f1200030f42030e020a32031f030f0f5402165352410f021f5103500c
  | 7, 10 => 0x1e033d1d5a1e16590d15321c030f3802170a0358323b035702142b122f561e12
  | 7, 11 => 0x30203125d02165c510d2a0f021c325b12213202020d030d0223240f0a2c0f16
  | 7, 12 => 0x45322c616003204202301a0d3b0f0a32321c195f0d125e1c032a2f0f1c321f32
  | 7, 13 => 0x640f3102420f03162c3b1c12030334021312620c0f033263621f2b0f0302121e
  | 7, 14 => 0x1117696867150d6638030c0e03283b3b3212020c32020c6548020e230f030402
  | 7, 15 => 0x25e1f036f3b000302203232020c1f32026e6c021d3d126d0e6c6b1a126a4f12
  | 7, 16 => 0x31c192b020302710f0c420a00020d201f03030362002c0303166370380d2b1f
  | 7, 17 => 0x1c76120d03021a320e166d1e03201675321f0203740202450331031e73123272
  | 7, 18 => 0x2c0f02120c7a447a4b02791e1c0f2c6b1562327862420a160338322c771f620a
  | 7, 19 => 0x7d1d0f7c04022a0c0f0f32021e020e2f17022317035c0d4f2f027b08360b1802
  | 7, 20 => 0x20c0d02323b021f02320d04032c162c4120167212023b04301503320d0c7e12
  | 7, 21 => 0x20212040d01820202038178620e233b0f32020202807f0316001c10161c1212
  | 7, 22 => 0x1a5c03830c32
  | 8, 0 => 0x23320d320d12870d120d871c1d86020d12020f020f02851638120f0285170384
  | 8, 1 => 0xf848c150a8b128a0f2c8589120d0d1d1215023202030c42883b0f0f03323285
  | 8, 2 => 0x89161f91150d2f02890d89428e2084160290020f0f8f5c1e16128e8d0f163616
  | 8, 3 => 0xd160d239391161a1d325c020f0d0f129316161a870d16170212029332169287
  | 8, 4 => 0x2c89320a032c85323b16030f2c0d890d0d1690160d0d030d328b2c8603150e94
  | 8, 5 => 0xd8c0f8f160f89120d02951d2c8912021e0d1203890d2c160f8a161702320316
  | 8, 6 => 0x161d8c968c9702892c9003948e17851296160d125c1a891616950d020d163223
  | 8, 7 => 0x160d1a0d980d3b0316170c1f032c0d0c8c0f0d20120f0d1c87232b0f0d030f90
  | 8, 8 => 0x5c0e0a8e0302028c0d3b022c5c870d23032c0f382f898716872c121d0d948402
  | 8, 9 => 0x216892c120316128c1603328c0f0f0d321a020d8c930292160f0f8c030f030d
  | 8, 10 => 0x1f1a85921612870d0d84122094920f5c920d162c8c870399160f1612942b8693
  | 8, 11 => 0x93030f0d0f03160d94039492030a8e0d8732032f1602850d16875c8e2c87908c
  | 8, 12 => 0x9a90160c0d161292120d870316908e991c38169215030e90030d90900d99871e
  | 8, 13 => 0x1685949d9c2c920212020d92121603032f1e129b162c8e0d02162b1602169216
  | 8, 14 => 0x2902f84940d8c84923b2c2c948e90161f030f94423802902092942c020f129d
  | 8, 15 => 0x8794900e2c87021f8e239b971c020f160d945c2c8d90850d921614909e320d0d
  | 8, 16 => 0x8e85120d160a128916421d165c165c02900d0d84022f932b1616172c0c842c84
  | 8, 17 => 0x1f0f029a2093871612160f38020d899393161e128e0f5c0d1689230e038e5c84
  | 8, 18 => 0x5c848e0d1784885c1616840d0d160d62890d151692120d2b848c12850f2f1612
  | 8, 19 => 0x3938e0c8416425c842b165c2c8e855c93382c1c8e1a0e5c892c168584851616
  | 8, 20 => 0x16121616930f028e86981693031e1284935c0f0d02169e938e0a32900d3b1216
  | 8, 21 => 0x85420d0f1293122c8515852c16039803875c0d8e8c930d2b0d12380d975c0203
  | 8, 22 => 0x160285979c03
  | 9, 0 => 0x162c2c0d0d0d160d2c162c0d2c162c2c2c2c2c2c162c0d2c2c2c
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_114 roots_114 5 s ws hint
  | 1 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 2 => checkCutEntry dom_111 roots_111 7 s ws hint
  | 3 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 4 => checkCutEntry dom_106 roots_106 5 s ws hint
  | 5 => checkCutEntry dom_119 roots_119 9 s ws hint
  | 6 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 7 => checkCutEntry dom_63 roots_63 8 s ws hint
  | 8 => checkCutEntry dom_125 roots_125 7 s ws hint
  | 9 => checkCutEntry dom_55 roots_55 7 s ws hint
  | 10 => checkCutEntry dom_117 roots_117 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_114 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_106 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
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
private theorem z6_48 : ∀ i, 48 ≤ i → i < 52 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 52 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48))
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
private theorem z7_560 : ∀ i, 560 ≤ i → i < 573 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 560 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 573 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)) (range_split (range_split z7_208 z7_224) (range_split z7_240 (range_split z7_256 z7_272))))) (range_split (range_split (range_split (range_split z7_288 z7_304) (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 (range_split z7_400 z7_416)))) (range_split (range_split (range_split z7_432 z7_448) (range_split z7_464 z7_480)) (range_split (range_split z7_496 z7_512) (range_split z7_528 (range_split z7_544 z7_560))))))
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
private theorem z8_416 : ∀ i, 416 ≤ i → i < 429 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 13 416 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 429 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)))) (range_split (range_split (range_split z8_208 (range_split z8_224 z8_240)) (range_split (range_split z8_256 z8_272) (range_split z8_288 z8_304))) (range_split (range_split z8_320 (range_split z8_336 z8_352)) (range_split (range_split z8_368 z8_384) (range_split z8_400 z8_416)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 37 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 5 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 37 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282366920938458759237794806634643456 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [8, 5]⟩, ⟨.and, [2, 0]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [12, 11]⟩, ⟨.or, [10, 7]⟩, ⟨.and, [15, 14]⟩, ⟨.or, [13, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_112154__k11_aux

theorem PEqualNP.Outside.V_meta_112154__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938458759237794806634643456 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938458759237794806634643456 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_112154__k11_aux.upper, PEqualNP.Outside.V_meta_112154__k11_aux.lower⟩
