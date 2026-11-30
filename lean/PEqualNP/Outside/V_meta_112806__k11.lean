import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_112806__k11_aux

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

def dom_121 : Nat := 0x3030303030303030303030303030303
def goal_121 : Nat := 0xffffff00aa0000000000000000000000ffffff00aa0000000000000000000000
def roots_121 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffffff00cc000000cc00000000000000ffffff00cc000000cc00000000000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffff00ee000000cc00000000000000ffffff00ee000000cc00000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffff00fe00f000fcf0000000000000ffffff00fe00f000fcf0000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_121
def pairsG : List (Nat × Nat) := [(25, 89), (40, 104), (41, 105), (48, 112), (49, 113), (56, 120), (57, 121), (72, 104), (73, 89), (73, 105), (80, 112), (81, 89), (81, 113), (88, 89), (88, 120), (96, 104), (96, 112), (97, 105), (97, 113)]
def r1sG : List Nat := [25, 40, 41, 48, 49, 56, 57, 72, 73, 73, 80, 81, 81, 88, 88, 96, 96, 97, 97]
def r2sG : List Nat := [89, 104, 105, 112, 113, 120, 121, 104, 89, 105, 112, 89, 113, 89, 120, 104, 112, 105, 113]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [106967525322856, 107001750841456]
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
  | 0, 0 => 0x7807e0f8f218f9f0daafff80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7d6feafaf2baf9f1daafffff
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_121 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_121 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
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

namespace S_122
def pairsG : List (Nat × Nat) := [(26, 58), (26, 90), (40, 104), (42, 58), (42, 106), (48, 112), (50, 58), (50, 114), (56, 58), (56, 120), (72, 104), (74, 90), (74, 106), (80, 112), (82, 90), (82, 114), (88, 90), (88, 120), (96, 104), (96, 112), (98, 106), (98, 114)]
def r1sG : List Nat := [26, 26, 40, 42, 42, 48, 50, 50, 56, 56, 72, 74, 74, 80, 82, 82, 88, 88, 96, 96, 98, 98]
def r2sG : List Nat := [58, 90, 104, 58, 106, 112, 58, 114, 58, 120, 104, 90, 106, 112, 90, 114, 90, 120, 104, 112, 106, 114]
def mpG : Nat := 0x3fffff
def pool6G : List Nat := [81544691202664, 107933370839144, 108071348760680, 96997983533672, 108105574279280, 55157621549114, 107967596357744]
def xsM : List Nat := roots_122.map (· &&& dom_122)
def goalM : Nat := goal_122 &&& dom_122
def NN : Nat → Nat
  | 5 => 5
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x94313c4053eefe433175902124ac2c9420cea5fc
  | 6, 0 => 0x53eefe43
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x20202020202020202020202020202030101010101010101010101010101010028002800280028002800280028002d050505000000000505050500000000a0a00000a0a00000a0a00000a0a000140014001400140014001400140014020200000202000002020000020200005050505050505050000000000000000
  | 0, 1 => 0x505050505050505
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x843265432605432705436505432105
  | 6, 0, 0 => 0x432605
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0x3c9c930d8dbf38383c03fc0f8f8c31f1f03030fffc00
  | 0, 1 => 0x3ff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3898931d9dba28283eb7fdafafad75f5f87272fffeb6
  | 0, 1 => 0x149
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 22 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 22 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_122 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_122 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_122 == dom_122) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_122 goalM u ys) : RunD dom_122 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_122 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

namespace S_123
def pairsG : List (Nat × Nat) := [(25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (40, 104), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (48, 112), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (56, 58), (56, 120), (57, 59), (57, 121), (72, 104), (73, 89), (73, 105), (74, 90), (74, 106), (75, 91), (75, 107), (80, 112), (81, 89), (81, 113), (82, 90), (82, 114), (83, 91), (83, 115), (88, 89), (88, 90), (88, 120), (96, 104), (96, 112), (97, 105), (97, 113), (98, 106), (98, 114), (99, 107), (99, 115)]
def r1sG : List Nat := [25, 26, 26, 27, 27, 40, 41, 42, 42, 43, 43, 48, 49, 50, 50, 51, 51, 56, 56, 57, 57, 72, 73, 73, 74, 74, 75, 75, 80, 81, 81, 82, 82, 83, 83, 88, 88, 88, 96, 96, 97, 97, 98, 98, 99, 99]
def r2sG : List Nat := [89, 58, 90, 59, 91, 104, 105, 58, 106, 59, 107, 112, 113, 58, 114, 59, 115, 58, 120, 59, 121, 104, 89, 105, 90, 106, 91, 107, 112, 89, 113, 90, 114, 91, 115, 89, 90, 120, 104, 112, 105, 113, 106, 114, 107, 115]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [109209397586032, 96873947490394, 109037194211432, 91478967270000, 62789609222202, 96873949510234, 82708910467161, 56261445052986, 109175172067432, 107967613200752, 91583255963737, 47396228261946, 96998000376680, 97183623377000, 47396446365754, 97114465658970, 82581004511322, 91377097533530, 55157638392122, 109071419730032, 62858328698938, 47396632422458, 62789609220154, 56192455503930, 56192539387962, 109174232595048, 108105592035696, 97183489157232, 97080105922650, 62892688435258, 56261042268218, 97114367094873, 56192725444666, 47464645745000, 96873947492442, 82709044684889, 109208592333424, 97079873136729, 91505003489369]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 3 => 3
  | 4 => 60
  | 5 => 427
  | 6 => 1127
  | 7 => 533
  | 8 => 33
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd6e6f2eed0fe5088363080cc
  | 4, 0 => 0xfbefea22e5b4d1a0df0dbad7dc8bf35ed8bf1b3bcfa1195ac7516a1ac6fd0c64b9b89590b7d9eacbb5957506b40ec8b5b32975d6a9d5abfaa4abbc14a19a3dc896647b0b95137118923888698adc66418a7747cf795e63df782d963267f48ccf6729502c6220d57960b69a255faae2de5bca0d1651060c38509dbc1a47031924450e77483e5890c83a0f18cc3907a14837357d8136e0e50735bb3e562cccc31d2c2f3ca82a5171c1283f3d44232acfb72153fe092053a65e2013a1a61b1ed9a41ac7a54a17f0a5df17d4e75e17a07bc40ddc83f50c5710870a284cdb09ddec5806d30bb303983104036610df0255e8ae
  | 5, 0 => 0x19558f751911e85718fb3fad18413bc717ff1e7d175bdfd61741921c1672634a1651b5b616153c3515f11e3115bb0ff4157836f0151b2cc8149bfab81405847113f978d113a065ff13708da6135449d01312ff9e1220bf8e11f1be3c119a75ad119603eb116679f110df663d101409380ff9bf300fceac680f81717f0f2dd0660ed95de00ea0812f0d536b0c0cdc2d120c8b522e0c36fcee0c29ee2a0c29c0c20bc426540a6af6b90a47c03d09b959fb093dacf708c84f6e07fb6aeb07bda8c907b4be8e07634d070662d26706161e6a050e58c703d5f271036b7937036273ec035d16670348650902b91944023824a6019b07550113b375006d2b5600689e16
  | 5, 1 => 0x326b8802326b793a31f4bcc8319f4c38310c087130fa033b30baf3852d99b5a62d6f9d2c2d4f072f2cc65e8e2cb54dba2c9137e32b4d5f962b19ffea2ac8d39d2aa10d2f29cddbe829c62c11293c15c12903ca4d281713b426e0d9fa264769442553118f2544a2352522612224ff29ea24b9b04224b377c4249f2aec248aa7eb23fb413e23e5ac4123a0c84d232970892306c64522ecc0a421fce9e021ac3263214b6257207281ea203d104f20246f3720218498201558e11fee3bd41fc96f281f9e77a21f9e3bd51f8bdbb01ed517731e8fb4711dd9d9f21d7c183b1d63f7241ced83ef1ce30e971cbbbb461c066ab61bafe5dc1ba9e18519be789c198b59a8
  | 5, 2 => 0x4cf0c90f4cde53d24c96adba4c4ebd944b7353754b49b2464a5afdc348a54c79485017294814c5d147f1b0c047b3098e4704c814467b096f466819e3462edb9b44cd7839436c08c443525224422ac26541f6b5234100ddb840e9705f409bac563fb96f223f4f21733e7afc333e16fa6e3de434af3d199d3d3bacc8493b0f00993aa326c43a5182683a0f18cc395e8d23394c7e0c393e03eb3932ec09381d465437e7781837437c9f371e27eb36bcd18a367c85ff366354d03655bb02362e80f935dd2c7e35ad5174359d30b6355183b234e8d4c934d7b60934330f543431957f33dc3ee333d8f29833bfe92233ae2c6d333edaa9332f0497332e6f2132f0a183
  | 5, 3 => 0x6be9fcd86b08dec76b034e836a14d67869639d4868cc09476831d14366e8ee0c66ac4c33669229f66639e7ea65dbfaf565c955fe64530d0d63379ae3620057ea61e8396b61d4d14160e54e3f60802fcd604f87bd5f42bb5d5ef2534b5ea83c695e92ec8c5cafd1515c4b82305c36bc375bc160d75b74b0e05a55f8935a19f0525852851b58012d6757c73b2f578b714356fa48b556ea6bab5651bc5a564c2c16562ae99955a50647557bf858557aa8e054bc4ce653f9501453c7f53153ad8710538c879952e01085524de28c51f1f77051ee229551c0859f5045b0ce50262a944f63057e4f1de1f14e0ce8174de688924de12eab4d30bc3e4d18cdeb4cf41387
  | 5, 4 => 0x9808fd8f97446dde96ef825496e31d0096d17c7c963ef68c95f915f894c54f999423c04f90904f288fbdc9ba8ee7465d8e8a83078e3c2a558e09ddcc8df5eeda8cca01ac8c59ba1a8bfff89589ef30f289180d6e890515a086d557e1869b21dd867213f1861a11c88519085284fb9f6c84de5a0a840747b783c8577981fb1ad481e5b193819f24477fb258ee7f3fc6e57ed808c07e6dab7d7d56b22d7cd570a87ca15c797c8e101a7c2d336a79cd023e7929b65b78ffe7817812c14376da6e1e765e8ff17541fb82753c6b3e751035367506aa2a74d6482074ca8caf73069bc97292654b71d3be9371a61c1a70f2e56b709fa6076f8866f66ef1b9836d3fad6e
  | 5, 5 => 0xce9242f5ce122058cdab9717cd12ff63cbe55897c8d95ff9c8c4b904c621fc18c32eb1c3c2351d06c0a683cbbe19c617bdbb8545bd98fcd0bd383314bb645276b9211f6fb7bb53abb6ecf909b5b18730b5585ad8b4ef1114b40ec8b5b387b479b17c1218b1141fd4b0b8a526b0b77b52b09e30eeb088bee7afac96f9aec80339aec7488dadcc6b4bace14f34aca32ea2abbb04dfab724872a9ecf3c9a9c22437a9c16d20a97ef578a9724863a8f239f2a8cfee6aa8819c05a6651433a5fcdf4da518519ca4f82434a46d9ec1a20b6dd8a1ff7bbda19a5d4ba0def88da04130dd9d50e61a9d1ab36e9d05f4629c2902179c0465089b95d4489b03220c9adf81b8
  | 5, 6 => 0xff47beacfec4011efaaaa2f7fa6a76bafa49f0c3f61b2b67f59bca86f54c211cf477ca1cf33c0e10f2eabee2f0903a9cefc8c3c9eed5f809ee3751a7ec3b2a5beb7f144aea233ea7e9393b0de78c3bb2e73c4fe9e69b32dce5ad19c7e3fd6700e26fe134e2617f78e24439d9dffbdb95de2021e0dd44f187dcc484dfdc621621db73fd0cd8dc0888d62e1aabd510e6f0d4e5a0d9d4b80cdbd3125a91d2a86224d1f8d220d1d21cc5cff68fab
  | 6, 0 => 0x8bddadf08a222fb0868e515084b484a083f47b40822b2620802628e07ed151907d5e89d07ca7a0407bf462407a38f39079a51a30796c9ad07897bc90746f169072c75ba070f8b3007088a6c06f8bd64068994520687bccb06393ade06360eb7061b319b05d47eb905b8247e05b66430059fb07d0581c18c04e4f99c04c90d2004ab083e04884faa04870c4b040ef20703bc40e903bab94c038106bf030f579a02f1b0e902cf468c02ab3d6302a7ba0a029c5caa02693c9801ff6e9701f8010801ec32ce0180e95e017678990160088101399b6c012ff42d010ac30d01071bb50103a95300f7c60500e5da7e006bb0cc004cd8630030a98500142eab0006692b
  | 6, 1 => 0x11bae6ef10c68f3a10ac0ec2107b57a910742c2d104a7f731046b6ef102dd5e81015aa4e100c454c0ffe76110fd24a1c0fb480bb0f8f3d9d0f394ae60f0fde950f05d05a0f04fd810ef175ed0ec029060e99a8c70e6ddefd0e11997c0de27ef80d994a400d8d6ad30d4befcd0d2208d70cea015b0cbee0020cb8b9740cb143380cb0a62d0caa71f00c994c190c8599e50c5f76530c5ea3000c50236a0c4709700bea981c0bb639720baed0a30b1aacb90b088e700acd85b50aa227f00a95eded0a9368e50a8b978c0a2eaca60a2c09220a2421a009cc187109bb57d809b0559309aeef5b097d3ef8095d3cca094d579d093fb7cc093e5b76092fc9eb08ef71df
  | 6, 2 => 0x1b8cc1121b84cd501b66da291b4677341b4349b91ae1b88d1ad7e6741a92e2401a8a0a2f1a839c2e19fa1ca619cb83dc1990e8d9194fd9ec1933cd55191d5aa6189736fc187e23401873635618710c98182f3a88182e4cb817c07dff17a388d0178b3636178763c917824ed516a83d5316a0f088169315f6169221611679db571627f1631627cf3915e7169a15d19e001522d339151f7c2f151d1bde1506a27014fd8a9d14e8d2df14d4b22514cec67414cb5118149ff3531493b9501468466514519a7f13fa28f213a50aaf13a1a6ea138abb09137aad3513554fed13360da2130a649112fe1c8612e1514f12d09df012c7aebf127f0205127671c0120194a7
  | 6, 3 => 0x2495d28e248a6ffc246c70752453f32624089fe823a0d7c62390c3ff235fa4152354ede322cbaba822b6fa4a2291a59622715be0221bae5921e1f01121d6a3ef21a310ad2162623021571e2b213b149f21321bbf210eb7d820ebb29220dc6f7720c2e50d20a1ba89205f407b205047a9200eea851ff75add1ff2183c1fcf69631fc3bc8b1f99b9ed1f95bad51f67c0621f5beff41f1ae7411f046dd31ee32b8f1ed517731ec733981ea1d04a1e6611c81e3e87d91e32362a1e07a5031e077b601dbfe5c81d7d15151d61d45f1d0db0121cde1a011cd9d4cf1cb984fb1cb0ecd11c9940ae1c8e27361c858c9d1c5906dc1c3601ef1c055b221c01f9671ba27d12
  | 6, 4 => 0x30557bc4302a871f2fd1e4382f993c9d2f3be7ab2f2f42172edca0ce2ed04d9c2ecff2352ecf043d2e6e0c072e0a15652d9e40102d96bcf12d846f9f2d4dd0f32d2ff8ff2d1433ad2d026a9c2c9017ea2c8d99912c6bca552c5aa4582c3735b52bc8a20a2baae9082ba73dd62b5812f52b4ad0582b19ffea2a8e50812a5f8fc32a2af71429d8846c29c187ee298afee7292976952928a2042908bcec28e0917428b14b5f283c533c27d0d735273bdcf32712f18a27091b2426ea6fa82699fecf2657b0612656d23f26022cde25f8c9942591e3842576899b2553118f25501606253e1c48253531852516e04d2514016524d40e0524c2f75824c0193a24a92399
  | 6, 5 => 0x392392e23908f6b33906f89138acfab438438be63835cb8838259aae37c30f5b37be914a37abcd05377dca3437743cef375b4d0437565e50370835ac36fd4a8236fb2b7d36bd2ff136b85b6636586fbb362f0b3535f794d535e679a135df29be35912fb0354ba35b34f3007434e8d4c934bda0ab348c1be4344663413436315c340f18aa340d5b0633d5f4b8337e56053341d9a7330be09132ea681a32e787b232de5cd732d8b33232c18fa232bec7703281074e327118f432591c0c323f5f2c3239c0e8321384123210749431e587da31de534631cea29831ac721631a7938831a1c3ad317eeb3731577c4c311ac2d030f29ab830bf37023097264a306e8320
  | 6, 6 => 0x4328bd5d42f68ce942e26ed942d52bda42a125e2428530084217a25b41e4e9c041d7925941c29fa1419355b2415429b3411883f24111c6c541053d5540f15ce940c1abf940a07e20409c718b408e7842403c469c401f965c3fe9c6623fd23c203f84a7f03f7cf9793f5a4caf3f4450073f167e983f0663ba3eabca753e5df7193e0b26693de92aa33de099023d67337d3cd40f433ccf0bb33ca66ef83c8734ba3c8670dd3c61c0f83c54b2c33c21d4ad3be67d0f3be1a4353bdc1ea93b605b0e3b6009d83b5cd85a3b4642843b0eb1033ae57fcc3ad683293aa428a63a8e3de63a3cdaea3a398bf83a26e70339dd264f39cdcb2f39b01ab9398b307239604606
  | 6, 7 => 0x4d86ff3f4d78d07e4d73d5954d7333684cd066f04cceb88d4cae1d8b4c9f8daf4c8530e64bf536974bebf57d4bd4af4f4bb24dea4b941ebd4b8620354b7963754b42c1af4b0f92284af7ca624a7620ad4a7601ca49df7a3249d4e4fe4982902b4913dfcb490f600648e9baaf48d051b548584cab483a66c2480e663647e3731647995a03479158a94745424b47451b31473829bb472c726f46e82e8b4657b59146394406462019b345fa9df845fa763245f95a4c45f3f920455e1f4c453f059245157ac24503c41144f662a844b8a4e2448117ab44421df0443ee95643eaa26043e9740a43d89c6543d087ee43a1bf6643771317435caf9d4355becb433ab8da
  | 6, 8 => 0x57f2b48e579063e2574fe464571575d6570b1a5c56f167bf56acc4e5569c0c2d56639786564c06af563d06985626e46255fb55e155f2f22255b280305591ea205585e61f557cbfef55640e325528ec2e550db61555054a3954f00bfc54ec084b54b4269054af1e8554837ddb5476937b544b76bb53f3af8753c7f53153bb93f4537f1cda537a4d1d5315198652f33a5552b750bc527dd23f521e55ea52148ae3520c31995208f38d51c63c40518dc5ba51486dfe5140a8d45120264450172c454ff999624f973c074f95822e4f820cd64f69ee704f00d2814efc7cb64ec2be2e4e9bd3634e7e7eac4e682d4a4e2d37fd4e24b9e44e11b9204df58be34d9ef6ee
  | 6, 9 => 0x664ff1a36623b1aa660042c965cc7d7364f166936477d82664530d0d6450e60c644bab1a6445a2bb643c86ce642ac2e3640a53dc63900c85636a158762f7e7dc62b78d13620057ea61856cbd617c07b86156b01c6112442c60a6838560478595603e0a5a603d682d603460735fb3e3c25fb09eb45fa9aaf75f36683f5efc6a705e4b27485e428df65e27dd905e1ed2e65de12b0b5dab46af5dab42d55d4bca5a5d218ec55cde3fdf5ccc408f5cb6eefa5ca572a65c8b05d55c407bc55c31c2335bd7035b5bccf40e5b3bacfd5b1d89fb5ae3ea825a531aa95a43f17f5a3ebb6b5a182d6d59bb2991595ca7ad58b32b1958a9ed665878ed5d582f498a581f1c4c
  | 6, 10 => 0x730249b572f4152d72d5f55372c9e94f727cfbae71d8b132717eb76c7164994a70e869b670e4084270c9fb0670b80859708e25c8708bca626ffe0e2c6fdec10e6f83dcec6eff8d696ebd80f56eb1f70c6eb1bb676e951d5b6e75a3896e5a2d986e436e1e6e11e58d6dc929406dc299176d74d1d66d632fac6cebd70b6cb08e756c855e566c6adabe6c4b46d46c484bf96bd08c5a6b9e5cb36b812f796b7d3c876b4070556ab847876a5a98a76a4b866b69e8098a69c29c7969b1af25696640f268fce02668fa35d368d7cac468cc094768a53d36689c2691688a87796874e19a68096e8767ee595767e3f6bc67a37a08675f05416737389b66e8ee0c66b67d2c
  | 6, 11 => 0x80935e058057f4fb7fadc44f7f9868e47f8fab4d7f89baee7f6d0b1f7f3fc6e57f347c347ec4e8b67e8a830d7e7bcd717e37461a7e31b68f7e2fbe257db648687d3b66707d18cb5b7c5c3e3a7c1828db7c0a6c857be6be387bab4a8e7b2e75867b0506af7aa3a4d97a7686bf79ff42ee79d223b979bfbea879bad18379ae37e8795ddd25789a4e19789501137844490c77ec420f7746525f7692da677665d0d9764912377646175c75f5333c75d5a63c7595da71757efadc757c3edd75586ec37541fb82753e3bb8753c6b3e74b9908b74adc2be7493b562746814b87464170e740b734273d7bf5c73ac35bd738af2ab737abe10736f298b733d9b0d7335fce1
  | 6, 12 => 0x8ee9a4c48e79b4388e51120b8e2dc6118de164808dcc7b5c8da77c1a8d855c838d72c5778d3e73ac8d39fbf88d0f25158cc927948cc0d2ff8cbe99fd8c6a72248c29bfa68ba7a6c58b6017398b494b7c8b2e995e8b0c3cb28b01fa368af23f708aadbace8aa0da168a5c8b1489d1859f896f16808933299489287521890515a088e177038820f34f87ed1f4e87d816d68709384686f9520d8676bd21864b2d78860c24e685ca329985b2ce5e85a5ba04851b0c5b84ed2c4584c93636848cc2a284385fa98429e315840747b783f4a956834c3fc8833e2464831783a382f8af3382f2f85082ba34bb828988db8261defa822bf443815d120080fa885280a21c04
  | 6, 13 => 0xa04f9148a04bac70a046ea8da02111349fdb0ea29fd12ad89f8eb7299f6f322b9f5933b09f53a39c9f1a3c619edcd3239e9f217a9e9a4b819df86d5d9df179a09dcc08bc9d9f1c0f9d8c5b2e9c9bba649c1292919c0100a79be7da9c9b1492fa9ac783f29ac36bb799f1076a99e6c2e498b4791d983b546b9821f3b797c03c17977dbdab97639b86970f706f97058e19968232429662dc61963a03e9962c778c95ba3d19959e9900956afda894e40c2c94a3b668946e577894284dad9417f38993e613f8939c7a67936f898893377f5f92a7d36e929015ef927b31d39154b7d290f71d7090c6453a8fe830248fd946d38f5684558ef76c298ef303988ef15dba
  | 6, 14 => 0xb33a8d37b2e34aa0b2629710b2029734b1a707e8b0fd4a43b09e30eeb0039a92afd9b5fdafac67f3af52e2a9af482b98af2c130baf1e1f1eaec021e4ae29c769ad59476dad44e82fad230a89ac01a12cabf679b4abd3d8bcab428620ab0576e7aac0f4d9aab64721aa6d0be4aa5d0d59aa587e44aa1b47c1aa0c0c19aa05859ba9bf45a9a9a5e146a945c227a92d1126a8d83e35a88bf988a8372eeda7ea3c94a7c08d75a6b08fcca6a93675a682ca30a5ce6cfba5456698a52dad65a4eb2b92a4b57b37a46e9cfaa4476123a41b0856a3f0aaaea3a80cc2a3146fb0a2a74577a27ed801a1d73a00a1b34da9a1b01d60a159ebfca11d8050a0f7fad6a0659447
  | 6, 15 => 0xc7da8404c7b3ef82c6b16b94c69526a9c663a0abc64a92acc643c7d1c5afef0bc541b835c4c8d7efc4c3def5c4554b57c3cc44f4c3b67ea1c301806cc24612bfc0f3fc2ec0e75c32c0d863ecc0b5c300c072df3ac04eb3c0bf4e78bdbf3dc265bf2994cdbf27a363bf259ea8bed66fa4be875c3dbe86cf9dbe58567ebe469d19bd93d617bd152898bcb603debca42d94bc9bb3cbbbb483f9bba272fabb90b43dbb2298c0bb16bc49bac3c0b7ba0e2a99ba06f639ba01096eb999ef4cb922b32cb8f93e9fb80f1e21b7aad28cb77e04eab727ce17b71ac66cb6a6a657b64af085b6298457b5b50d24b48784fbb4733697b3fa1bccb3e3e03fb3996be6b35ee227
  | 6, 16 => 0xe534f360e524e7cde4ea7f07e4264766e3d52045e24e1404e225a0bfe1d275e3e188f6b5e0a5a5d0e0386beae016cb46dfa8e9fedf7ada8adf4f4114dea6fa61ddec6d8ddc751bf7dbf4ac7dda295156d9fc22dcd9c7b2ded9a150dcd8d8f705d81bcf7ed717d1f4d655ec7bd64cbbded61a61f0d5cf5e09d5bfbc38d5162459d4c39c19d4a10299d47ec6f1d3f27742d390df4dd32d1867d29a1bb1d298a4afd1d21cc5d1906bd2d0f653bfd02de644cffa97afceef7d01ced15b06cdd7b940cdd642b3ccdeb539cc2e13b1cbef814bcbdbfd9acbd685c2cba4b284cb8d06becb01783fcaca898ccaa8baddc9e4fb31c9a488b7c9551f0ec8948b7ec7ef7f52
  | 6, 17 => 0xfff7dcc1ff3c51d0fefb92acfec4011efe9714fffe2fc85afcbfa0a9fc8cf4cffc5b4091fc58a00bfb3feefdfa0656cff8c2f0bff8b1cc7ef81a7cf3f5cd4c70f5ca5195f5033515f4c275f1f404ccbef351bb1af2c55599f2b78cc7f109eb8fef824865ece477f8eb656042eb16fd9fe9e206b9e9b6660fe86bd98de7e5e327e7d9fb6be72f40d4e700eae5e6c30653e69b32dce5d8981ce5ad19c7
  | 7, 0 => 0x12d358fd12cd6c3212a4e63111d9147d10c68f3a10877f10107caf470fe501130fc770d10f88683f0edc6b6e0ec029060e816fe80e642ff20e3f29530e31fe6c0e2c145f0e0bfe4b0de813b90de7df710d8d18330d6fd83d0cdcbfac0cc883210c76b6b20c40a1d30bc379b30bb2a70b0b5cbab70a5fdce00a154df509eedb4308fd1dd908d58d9a0868e51506f8bd6406d6c49806b4283b06af378406a815230652e9280613e09605f6a0a004f9368d04c94bf804c3c981049b149b044b9a710438395403b933c8037d81cf03691b930353fb780336bb82028facb1012ff42d0103a95300d6ba3900c7368e006bb0cc0060a4f100410e930006692b00036e50
  | 7, 1 => 0x2712f18a26f2a1b626ba81f025ad09a324a8605e24a3494223d7bcc423b408a9239ed24f2344337222dc2a9122d3c242229b70a4224e2fc920574cf8203a0d022020335520170cbb2013dd241ff75add1f5d98951f5beff41f5895b51f046dd31ebbc7fe1ea163201d500fcb1d01a1091cce6d5a1c7fd4ed1c3ad10c1b1cd72c1b1275831b06a7491ac3ec721ac18ce01ab474641a839c2e1a1e1dce1a176ff719a3f21b197aebee195ac5ff18aca1a818a6fbb818a376aa17f5f791174e619717019fdc16da8b0f15fc966e15e7169a159fdd6e1591b07a157f5514155ce7de1506a27014ae4bed145d3e5b14501b7e13f04d2b13a4c8d91368e6a612e3eec3
  | 7, 2 => 0x39f6e6713977a1dc38de045d384236a83817ed593808f66537abcd05378e14463752931137390c443733800436f5cea4367e3d6e35912fb03584744b35417ebb351050aa3500f0fa34f079c034ce2f283458409a344d270633d950b2337b0b9e3341d9a732ea681a32c885a03293deb73219026631d42deb316df3dd314494fb30ebf21430608bdb2fbdc9b62fac95dc2eb0c5532e8e2d512e6a0a942e36356d2d761d3f2d16e4f92cf6ead22ce852932cd3ef692cc06d712c9017ea2c3c2ef52be8f0792adad7442aa341192a64c9092a5af64e2a4cf9df2a4789132a140a4b29cc76da29cbd4a129c7015929566118291c484a289f2e8327d4c270279b1130
  | 7, 3 => 0x51714676513237be5124d7dc50ae45ee50a43cf64fcdd1c44fbc899c4f22d4904ed43b7f4eabdec14e9cd5044dcf08c24db83a234d73d5954cc11b364bfb4c3b4be729fa4b6f30ef4b4ae3804b30b7fc4b27b88f48b394a24852b2fd4819b5bd4724aab547175bcb46ecf04046c0f05745899ee445855553454f66e144e8fe0744beabab449e62b04463b84943c44d2d439962c1435caf9d432a279e4293be18428007814260b939425eb76941e4e9c041224f00408bb97f407147b03ffba3983fdb71ed3f074be33efebc5d3ede2b543ed2bc743ec0eb5e3db772c03d6d75de3d172ea43cf7e42b3c999f173bf723813b016e093acd987f3a7deab83a3d4bce
  | 7, 4 => 0x723995be722bbb9d7181400770ad54ce70585f046ffe11716f0a91e26ec29a046e51e6666e28f4d16e1f086e6dc929406db1976e6d8a14846b7485da6a4add8f69fb6e68696640f267d51b3e66cac203659e3a2764c2274763f7cd666325410c62b20a1861c9809d616709c96106e5dd5fe2ec705ef734cc5ebc9a965eb59f145e5e55825dc9f9d05d4e36415cd79dab5cb6eefa5c5772a55bdefcb95b75927c5a50490059bb2991597afee259206ba1590d583a589270d957e84f3b57ce4385579063e256ce9747569c0c2d562bc53255eb6aa555d9716d55b28030555c741c554acb825548aee355286a1d55051bca54af1e85536e2b0c536b73b751d180a8
  | 7, 5 => 0x9018c96f9015f7a19009f16c8f89111b8f28ea918f084f948ea719558e89078f8e2dc6118d855c838d4448e88d0ffddc8bbdf5228b7e43008a8805ea89d1859f88da8ed0881bbd8988071dbe87ed1f4e86e590be8638627485dcdae6852166c184385fa98412bd0f83cfc13f831f807982937ba981e3825081d68e23802ffdab8014f4177fede8257ea131737e4a996a7e42ec5f7e1df2267e007b527d4e94aa7d3b66707d0f120e7c3937ae7bd4566e7b422a8c7ae7160d7ac7428379d1f5dc79b4b5e67826c03477bf137f75d55d0d74ba5f8974ad09507493b562739f5dad737d85327373bd037335fce1731577ef72ecf2cc72dcc2ed725ec2797257cebc
  | 7, 6 => 0xb55abffeb549f4efb4080fc1b3997487b36216c8b313b80cb27e03f5b1f9aa30b03219afb0050adaaf5ae4b6ae9fa7cbae84dfb4ae29c769adf49517ad3b9333ad061b83ac111ef4a99fd440a936e612a8da9b51a8d83e35a816d6f7a651f3fda63bc41aa60b72aaa5771cdaa54f0acfa33532b4a22e20d5a1e4e598a18c39b8a1488d2aa108f444a0659447a02431939fa2f9879f6f7c129edcd3239e5110449be5b8609ab7efac9a3a991f9a26458099f6b1b599afc58399ac9e57998fa110984efabd980b8431970475319691d788968970e39662dc61965ec54895327ccb936c464f931a93be93043836927b31d39257933692263c0991b101dd9060c6da
  | 7, 7 => 0xedbb1116eaff1a92eabab195ea063cdae9e206b9e8a0c683e7793745e6f22dbbe464cb2de369d59be2ff1316e237fda9e1832cd0dfb21990df679b93df4f4114de8ca654dd9263c7dcced7c4dc0fbc7eda70bb82da3681c8d969283bd9183f98d9151f8dd717d1f4d6553734d64caa49d645b68cd5a42fe4d4e50f83d4cce91cd1e8f524d12a0bb5d1241eeacfeb68e2ceeffb72cd28a3efcce7e4cbccdeb539ccd822a0cb728c7ecaba6a23c9a4c1e7c71efc50c5ed1731c5ddecd1c4dd5b2fc48117bec0d024f1c09dea4ac005c7f8be6110fdbde62b99bdd29142bd3828d2bc9bb3cbb8f93e9fb8be47cbb7ce58d8b71ac66cb6fb7880b6970836b5ff6779
  | 7, 8 => 0xff3c51d0fefb92acfe79b710fe525650fb7f7199fb1ab734f9bb6520f99db6f8f7aafa6df7476b78f5f9d2caf4b6c0eaf43f5995f3ef82caf3983173f3913db6f2b78cc7f184d398f11f3858efc39b57edf9ddc2
  | 8, 0 => 0xdf0605d7d717d1f4b313b80ca097e2039c90aff192263c097dacd9be7d4e94aa739f5dad61c9809d60d528e860128e285f6186d85ae762a9595bf14b569c0c2d4e9cd50441e4e9c0418bafcc3f074be339f6e671344d270631d42deb2a4cf9df23b408a9202033551a1e1dce17019fdc11d9147d0d8d18330d6fd83d05e26ce301e41728
  | 9, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f000f000f000000000000000000f000f000e000a000c0000000c000000f0f00000f0f00000000000000000000f0f0f0f000000000f0f0f0f00000000f0f0f000f0f0f000000000000000000f0f0f00000000000f0f0f0000000000e0000000e0000000c0000000c000000f0f0f0f0f0f0f0f0000000000000000
  | 0, 1 => 0xf000f000f000f000f000f000f000f00f0f0f0f000000000c0c000000000000e0e0a0a0e0e0a0a0000000000000000e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0ef000f000f000f000c0000000c000000f0f00000f0f00000f0f00000f0f0000f0f0f0f000000000f000f0000000000e0c0e0c0e0c0e0c0c0c0c0c0c0c0c0c
  | 0, 2 => 0xf000f000e000e000e000e000e000e00f0f0f0f000000000c0c0c0c00000000f000f000f000f000f0000000f000000e0e0e0e0e0e0e0e0c0c0c0c0c0c0c0cc0000000c0000000c0000000c000000a0000000a0000000a0000000a000000f000f000e000e000c000c000c000c00f0f0f0f0e0e0e0e0000000000000000
  | 0, 3 => 0xe0e0e0e0e0e0e0e0000000000000000e0000000e0000000e0000000e000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ce0f00000e0f00000c0c00000c0c0000e0e0a0a0e0e0a0a0e0e0a0a0e0e0a0af0f00000e0e00000c0c00000c0c0000e0f00000e0f00000c0f00000c0f000000f000f000f000f000f000f000f000f
  | 0, 4 => 0xf0f00000f0000000f0f00000f0000000000000000000000f0f0f0f0f0f0f0ff0000000f0000000f0000000f000000e0e0e0c0e0e0e0c0c0c0c0c0c0c0c0cf0f0000000000000f0f000000000000f000f00000000000f000f00000000000000f0f00000f0f00000f0f00000f0fe0e00000e0e00000c0c00000c0c0000
  | 0, 5 => 0xf0f0f000f0f0f000f0f0f000f0f0f00f000f000f000f000c000c000c000c00e0e0e0e0e0c0e0c0c0c0c0c0c0c0c0cf0f0f0f0f000f000000000000000000f0f00000e0e00000f0f00000000000000f000f010f010f030f030f030f030fe0e0e0e0e0e0e0e0c0c0c0c00000000f0f0f0f000000000000000000000000
  | 0, 6 => 0xf000f000f000f000f000f0000000000e0e0c0c0e0e0c0c0000000000000000f0f0f0f0e0e00000000000000000000f0f00000e0a00000c0000000c000000f000f000e000c000c000c000c000c00f0f00000f0f00000c0c00000c0c0000f000f000e000e000f000f000e000e00f0f0f0f0e0e0a0a0c0c00000c0c0000
  | 0, 7 => 0x1010101010101010f0f0f0f0f0f0f0fe0e0e0e000000000c0c0c0c00000000f000f000f000f000c000c0000000000f0f0f0f000000000c000c000000000000000000f0f0f0f000000000f0f0f0f00000000f0f0f0f030303030f0f0f0fe000e000e000e000c000c000c000c00f000f000e0000000f000f000e000000
  | 0, 8 => 0xe000f000e000f000e000f000e000f00f0f0f0f0c0c00000c0c00000c0c00001010101010101010303030303030303f0f0f000f0f00000f000f0000000000c0c00000c0c00000c0c00000c0c0000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0af0f0f0f0f0f00000000000000000000e0e0c0c0e0e0c0c0c0c0c0c0c0c0c0c
  | 0, 9 => 0xf0f00000a0a00000f0f00000a0a0000c0c0c0c0c0c08080c0c0c0c0c0c0808f0f00000f0f00000f0000000f000000c000c000c000c000c000c000c000c0000f000f050f050f000f000f050f050ff0f0f0f0e0e0e0e0c0c0c0c0c0c0c0cc0c0c0c080808080c0c0c0c08080808a0a0a0a0a0a0a0a0000000000000000
  | 0, 10 => 0xe0a00000e0a00000c0000000c000000c000f000c000f000c000f000c000f00a000a000a000a000a000a000a000a00f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0ce0a0e0a0e0a0e0a0e0a0e0a0e0a0e0af0f00000f0f00000c0000000c000000a0a0a0a0a0a0a0a0a0a00000a0a0000f0f0f0f000000000f0f000000000000
  | 0, 11 => 0xf0f0f000f0f00000000000000000000e0e0e0a0e0e0e0a0c0c0c000c0c0c00c0c0c0c0c0c00000c0c0c0c0c0c0000f0f0f0f0e0a0e0a0c000c000c000c00f0f00000f0000000f0000000f000000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cf0f0f00000000000f000f0000000000f0f00000f0f00000f0f000000000000
  | 0, 12 => 0xf000f0f000f00000f000f0f000f003030303030303030303030303030303e000e000e000e000e000e000e000e00f0f00000e0e00000f0f00000c0c0000000000f0f0f0f0f0000000f0f0f0f0fc0c08080c0c08080c0c08080c0c080800000000f0f0f0f000f000f0f0f0f0f1010101010101010101010101010101
  | 0, 13 => 0xf0f0f000f000f000000000000000000e0e0a0a0e0e0a0a0c0c00000c0c0000e0c0e0c0e0c0e0c0e0c0e0c0e0c0e0cf000f000f0000000f000f000f000000f0f0f0f0f0f0a0a0000000000000000e0e0e0e0e000e000c0c0c0c0c000c00f0f00000e0e00000f0f00000e0e0000f000f000e000e000f000f000a000a00
  | 0, 14 => 0xc0c00000c0c00000c0c000000000000f000f000a000a000f000f000a000a00f0f00000e0e00000e0e00000e0e0000f0f0f0f0c0c0c0c0c0c0c0c0c0c0c0cf0f0f0f0f0f0f0f0c000c000c000c00c0c0c0c0c0c0c0c0000000000000000e0e00000e0e00000e0e00000e0e0000f0f0f0f0f0f0f0f0c0c00000c0c0000
  | 0, 15 => 0xf0f0f0f0a000a000f0f0f0f0a000a00c030c030c030c030c030c030c030c03c0c0c0c0c0c0c0c0c0c0c0c00000000a0a0a0a0a0a0a0a0a0a0a0a000000000000000000f000f0f0f0f0f0f0f0f0f00f000f010f010f000f000f010f010ff0f0f0f0a0a0a0a00000000000000000000f0f00000f0f0f0f0f0f0f0f0f0f
  | 1, 0 => 0xf0e0f0e0e0e0e0e0c0c0c0c0c0c0c0ce0e0e0e0e0e0e0e0c0c0e0e0c0c0e0ef000f000e000a000f000f000e000a00f0f0a0a0a0a0a0a0f0f0a0a0a0a0a0aa0a00000a0a00000a0a00000a0a0000f000f000f000a000f000f000f000a00f000f000f000f000f000f000a000a00f0f0f0f0a0a0a0a0c0c0c0c08080808
  | 1, 1 => 0xf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0ae0e0f0f0e0e0f0f0c0c0c0c0c0c0c0c1010000010100000303000003030000a0a0a0a0a000a000000000000000000f000f000e000e000f000f000c000c00f0f0f0f0f000f000f0f0f0f0f000f00f0f0f0f0f0f0f0f0c0c0c0c00000000c0c0c0c000000000c0c0c0c00000000
  | 1, 2 => 0xf0f0f0f0f0f0f0f0f000f000f000f00c0c00000e0e00000c0c00000e0e0000f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0cf000f000e000c000f000f000e000c00f0f0f0f0a0a0a0a0f000f000a000a00105010501050105030f030f030f030ff0f0f0f00000000000000000f0f0f0fa000f000a000f000a000f000a000f00
  | 1, 3 => 0x5050505050505050505050505050505c0c0c000c0c0c000c0c0c000c0c0c00a000a000a0000000a000a000a000000f0f0c0c0f0f0c0c0c0c0c0c0c0c0c0cc0c00000e0e0a0a0c0c00000e0e0a0ae0e0e0e0e0e0c0c0c0c0c0c0c0c0c0c0000000000000000303030303030303f0f0f0f0c0c0c0c0000000000000000
  | 1, 4 => 0x10101010f0f0f0f0f0f0f0f00000000f0f0f0f0f0f0f0f0f0f0f0ff0f0f0f0a000a000f0f0f0f00000000e000a000e000a000e000a000e000a00a000a000a000a000000000000000000f0f0f0f0a0a0a0a0a0a0a0a0a0a0a0ac0c0c0c0e0e0e0e0c0c0c0c0e0e0e0e0000000010101010303030303030303
  | 1, 5 => 0xe0e0e0e000000000e0e0e0ef0f0f0f000000000f00000000000000f0f0c0c0e0e0c0c0c0c0c0c0c0c0c0cf000f000f0000000f000f0000000000e0e0e0e0e0e0e0e0a0a0a0a0a0a0a0a00f000f0f0f0f0f000f000f0f0f0f0ff0c0f0c0e0c0e0c0f0c0f0c0e0c0e0ce0e0e0e0e0e0e0e0c0c0c0c0e0e0e0e
  | 1, 6 => 0xf0f0f0f0f0f00000f0f0f0f0f0ff0f0f0f0f0f0f0f0f0f00000f0f00000000f0f00000f0f00000f0f0f0f0f0fa000a000a000a000a000a0000000000c0f00000c0f00000c0f00000c0f0000f0f00000e0a00000f0f00000e0a0000f0f00000f0f00000f00000000000000c0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f
  | 1, 7 => 0xc0c0c0c0c0c0c0c0c0c00000c0c0000c0c00000c0c00000c0000000c000000e0f00000e0f00000e0f00000e0f0000f0f000000000f0f0f0f000000000f0ff0f0f0f0e0e0a0a0000000000000000f0f0f0f0f0f0f0f0f0f0f0f00000000f0f00000a0a00000000000000000000e0a0e0a0e0a0e0a0c000c000c000c00
  | 1, 8 => 0xa0a0a000a0a0a00000000000000000010f010f010f010f030f030f030f030fa0a0a000a0a0a000a0a0a000a0a0a00f0f0f0f0a0a00000000000000000000a0a0a0a0a000a000a0a0a0a0a000a00f0f0f0f0e0e0e0e0f0f0f0f00000000a0a0a0a0a0a0a0a0a000a000a000a00e0a0a0a0e0a0a0a0c0000000c000000
  | 1, 9 => 0xc0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f00f0f0f000f0f0f000f0f0f000f0f0fe0e0f0f0e0e0f0f0c0c0f0f0c0c0f0ff0f0f0f0e0e0c0c0c0c0c0c0c0c0c0cf0f0f0f0f00000000000000000000000000f0f00000f0f0f0f00000f0f0000f0f00000f0f000000000f0f00000f0fe0e0e0e000000000e0e0e0e00000000
  | 1, 10 => 0xf0f00000f0f000f0f0f000f0f0ff0f0f0f0e0e00000f0f0f0f0e0e0000f0f0f0f0e0c0e0c0000000000000000f0f0f0f000000000e0e0e0e00000000f0e0f0e0f0e0f0e0f0c0f0c0f0c0f0ca0f00000a0f00000a0f00000a0f0000c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0fc000c000c0000000c000c000c000000
  | 1, 11 => 0xf0f0f0f0a0a0a0a0f0f0a0a0a0a0a0af0f0f0f0e0e0e0e0e0e0e0e0e0e0e0e000000f0000000f0f0f0f0f0f0f0f0fe0e0e0e0e0a0e0a0c0c0c0c0c000c00e0f0e0f0e0f0e0f0c0f0c0f0c0f0c0ff0f0c0c0a0a08080f0f0c0c0a0a0808f0f00000a0000000f0f00000a000000c0c0c0c0c0c0c0c0c000c000c000c00
  | 1, 12 => 0x30f030f030f030f030f030f030f030f3000300030003000300030003000300e0e0e000e0e0e000c0c0c000c0c0c00a0a00000a0a00000a0000000a000000e0e0e0e0e0e0e0e0c000c000c000c00f0f0f0f0e0e0e0e0f0f0f0f0e0e0e0ec0c0c0c0c0c0c0c0c0c0c0c080808083030303010101010303030301010101
  | 1, 13 => 0xf0f0f000a0a0a000f0f0f000a0a0a00e0e0c0c0e0e0c0c0e0e0c0c0e0e0c0ce0e0e0e0e0e0e0e0e0e0e0e00000000f000f000f000f000f00000000000000f000f000c000c000c000c000c000c00f0f00000a0a00000a0a00000a0a0000e0a0e0a0e0a0e0a0c080c080c080c08f0f0f0f0e0e0e0e0f0f0f0f0c0c0c0c
  | 1, 14 => 0xa0a0a0a0a0a0a0a0808080808080808c0c0c0c0e0e0e0e0c0c0c0c0c0c0c0c00f000f000f000f030f030f030f030f00f000f000f0f0f000f000f000f0f0fc0c0c0c0c0c0c0c0303030303030303f0f0f0a0a0a0a0a0f0f0f0a0a0a0a0a00f0f00000f0f00000f0f00000f0f00f000f000a000a000f000f0000000000
  | 1, 15 => 0xf0f0f0f0f0f00000f0f0f0f0f0f000050505050505050500000000000000000000000050505050000000005050505a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0fa0a0a0a0a0a0a0a0b0b0b0b0b0b0b0bf00000f0f00000f0f00000f0f00000f00000000f0f0f0f0f0f0f0f00000000c0c0c0c030303030c0c0c0c03030303
  | 2, 0 => 0xf0f0f0f0e0e0e0e0f0f0f0f0a0a0a0a0000f0f00000f0f0000000000000000c0f0c0c0c0f0c0c0c0f0c0c0c0f0c0cf0f0f0f0a0a0a0a0e0e0e0e0a0a0a0a3030000030300000303000003030000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c000000000000f0f0f0f0f0f0f0f0f0fc0c0c0c0c080c080c0c0c0c0c080c08
  | 2, 1 => 0xf0f00000c0c00000c0c00000c0c0000f0a0f0a0a0a0a0a0f0a0f0a0a0a0a0a0000f0f00000f0f03030f0f03030f0fc0c0f0f0c0c0f0f0c0c0c0c0c0c0c0ce000e000e000e000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0f0f0f0f0000000000000000f0f0f0f0f0f0000e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0f
  | 2, 2 => 0xf0f0f0f050505050f0f0f0f00000000c080c080c080c080c080c080c080c08a0f0a0f0a0f0a0f000f000f000f000ff0f00000f0f00000f0f00000f000000a0a0a0a0a0a00000a0a0a0a0a0a0000f0f0c0c0c0c0c0c0c0c0c0c0c0c0c0cf0f0f0f0a0f0a0f0f0f0f0f0a0f0a0fa0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f
  | 2, 3 => 0xa0a0a0a0a0a0a0a0a0a0f0f0a0a0f0f00f000f000f000f000f0000000f0000c0c0c0c0c000c000c0c0c0c0c000c00f0a0a0a0a0a0a0a0f0a0a0a0a0a0a0aa0a0a0a0a0a0a0a000a000a000a000af0f0f0f0a0a00000f0f0f0f0a0a0000f0f0f0f0f0a0f0a00000000000000003030f0f03030f0f03030f0f03030f0f
  | 2, 4 => 0x50505050505050505050505e0e0e0e0e0e0e0e0e000e000e000e003030303020202020303030302020202f000f000f000f000f000f000c000c00f0a0f000a0a00000f0a0f000a0a0000a0a0f0f0a0a0f0f0000000000000000f0f00000f0f00000f0f000f0f0f000f2020202020202020202020202020202
  | 2, 5 => 0xf0a0f0a0a0a0a0a0f000f0000000000f0f0f0f0f0f0f0f00000f0f00000f0ff0f00000f0a00000f0f00000f0a0000c0c0f0f0c0c0c0c0c0c0f0f0c0c0c0cc0c0c0c0c0c0c0c0c0c0c0c0f0f0f0fe0e0e0e0a0a0a0a0e0e0e0e0a0a0a0a0000f0f00000f0000000f0f00000f003030303030303030303000003030000
  | 2, 6 => 0xa0a08080a0a08080a0a08080a0a0808f0f0f000f000f000f0f0f000f000f0010f010f010f010f010f010f010f010f000000000000f0f0000000000000f0ff0f00000a0a00000f0f000000000000a080a080a080a080a080a080a080a08a000a000a0a0a0a0a000a000a0a0a0a0000f0f00000f0f00000c0c00000c0c
  | 2, 7 => 0xf0f0f0f0f000f000f0f0f0f00000000f0f0f0f00000f0f0f0f0f0f00000f0f0000f0f0000000000000f0f00000000f0f0f0f0a0a0a0a0f0f0f0f000000005050000050500000505000005050000a0a0a0a0a0a0a0a0f0a0f0a0f0a0f0a00000000f0f0f0f00000f0f0f0f0f0fa0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f
  | 2, 8 => 0x3000000030000000300000003000000f000f000f0000000f0000000f000000f0f0f0f0f0000000f0f0f0f0f000000f000f000f000f000f0f0f0f0f0f0f0f3030202030302020303020203030202e0e0e0e0e0e0e0e0f0f0f0f0f0f0f0f50005000500050005000500050005000000000030303030000000003030303
  | 2, 9 => 0xf0f0f0f000000000f0f0f0000000000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0af000a000a000a000f000a000a000a00c0d0c0d0c0d0c0d0c0d0c0d0c0d0c0df0f0f0f050500000f0f0f0f05050000f0f0f000f0f0f000f0f00000f0f00000000000050505050000000000000000a0a0f0f0a0a0f0f00000f0f00000f0f
  | 2, 10 => 0xe0c0a000e0c0a000e0c0a000e0c0a00f0f0f0f0a0a0a0a0f0f0f0f0f0f0f0f0000000000000000f000f000f000f003030303030003000303030303000300f0f0f0f0a000a000a000a000a000a00f0f0f0f0f0f00000f0f00000f0f0000f0f0f0a000000000f0f0f0a00000000a000a000a000a000f0f0f0f0f0f0f0f
  | 2, 11 => 0xf0f00000f0f0f0f0f0f00000f0f0f0f00000000f0f0000000000000f0f0000c0f0f0f0c0f0f0f0c0f0f0f0c0f0f0fc0c0c0c0c0f0c0f0c0c0c0c0c0f0c0ff0f0f0f0f0f0f0f0f0f0000000000005040504050405040504050405040504a0a0a0a0e0e0e0e0a0a0a0a0e0e0e0ea0a00000a0a00000f0f00000f0f0000
  | 2, 12 => 0xc0c00000c0000000c0c00000c000000f0f0f0c0f0f0f0c0000000000000000f0f0f00000000000f0f000000000000f0f0f0f010101010f0f0f0f01010101f0f0f0f000000000f0f0a0a00000000f0f00000f0f00000f0c00000f0c000000000000a0a0a0a000000000a0a0a0aa000a000a000a000a0a0a0a0a0a0a0a
  | 2, 13 => 0xf0f0f0f0e0a0e0a0f0f0f0f0e0a0e0af000f0f0f000f0f0f000f0f0f000f0f0000f0000000f0000000f0000000f00f0000000f0000000f00000000000000f0f0f0f000000000f0f0f0f0f0f0f0f0000000000000000f0f0f0f0000000000000000f0f0f00000000000f0f0f00f0f0f0f0f0c0f0c0000000000000000
  | 2, 14 => 0x5050f0f0000000005050f0ff0f0f0f0a0a0a0a0f0a0f0a0a0a0a0af0f0f0f0e0c0e0c0f0f0f0f0e0c0e0c2000200020002000200020002000200f0f0f0f0a0a0a0a0f0f00000a0a00001010101050505050101010105050505e000e000a000a000e000e000a000a00a0a0a0a0a0a0a0a0e0e0e0e0e0e0e0e
  | 2, 15 => 0xf0e0f0e0e0e0e0e0f0e0f0e0e0e0e0e00000000000000000000f0f00000f0ff0f0f0f0f0f0f0f0f0000000f000000a0a0a0a0a0a0a0a0f0f0f0f0a0a0a0aa000f0f0a000f0f0a000f0f0a000f0fa0a0f0f0a0a0f0f0a0a0a0a0a0a0a0ac0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f0000000000000000c0c0c0c0c0c0c0c
  | 3, 0 => 0xf0c0f0c0f0c0f0c0c0c0c0c0c0c0c0cf0a0f0a0e0a0e0a0f0a0f0a0e0a0e0a5050505050500000505050505050000a0a0e0e0a0a0e0e0a0a0e0e0a0a0e0ea0f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0000000030303030303030303030303f0f0f0c000000000f0f0f0c00000000e0c0e0c0e0c0e0c0000000000000000
  | 3, 1 => 0xa0f0a0a0a0f0a0a0a0f0a0a0a0f0a0a00000000c0c0c0c000000000c0c0c0cf0f00000f0f00000f0a00000f0a0000e0c00000e0c00000e0c00000e0c0000f0f0f0f000000000a0a0a0a00000000f0f00000f0f00000f0f00000a0a0000c0f0c0f0c0f0c0f0c0c0c0c0c0c0c0cf0a0f0a0a0a0a0a0a0a0a0a0a0a0a0a
  | 3, 2 => 0xf0f0f0f0f0f0f0f0e0e0e0e0e0e0e0ef0f0f0f020202020f0f0f0f02020202f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0ec000f0f0c000f0f0c000f0f0c000f0fa0a0f0f0a0a0a0a0a0a0f0f0a0a0a0ac0f000f0c0f000f0c0f000f0c0f000f5050500050505000505050005050500f0f0f0f0f0f0f0f0000000000000f0f
  | 3, 3 => 0xc0c0c0c0c0c0c0c0c0f0c0f0c0f0c0fe0e0e0e0e000e000e0e0e0e0e000e00a0a0a0a0a0a0a0a000000000a0a0a0af0f00000f0f00000e0e00000e0e0000e0e0e0e0a0a0a0a0000000000000000e0e0f0f0e0e0f0f0e0e0f0f0e0e0f0fa080a000a080a000a080a000a080a00a0a000a0a0a000a0a0a000a0a0a000a
  | 3, 4 => 0xe0c0e0c0e0c0e0c0a000a000a000a00f0f0e0e0a0a0a0a0f0f0e0e0a0a0a0af0f0f0f000000000f0f0f0f0303030320202020202020200000000000000000050005050505050005000505050505f0a0f0a000000000f0a0f0a00000000e0a00000e0a00000e0a00000e0a0000f0f00000f0f00000a0a00000a0a0000
  | 3, 5 => 0xf000f000f000c000f000f000f000c00f000f000f000f000f000f000f0f0f0f00f000f000f000f0f0f0f0f0f0f0f0fa0a0a0a0a0a00000000000000000000f0f0f0f0a000a000000000000000000a000a000a000a000f000f000f000f00a0a00000a0a000000000000000000000000000000000000f0f0f000f0f0f00
  | 3, 6 => 0xa0a0f0f0a0a0f0f0f0f0f0f0f0f0f0fe0e00000e0e00000a0a00000a0a0000c0c00000c0c00000c0c0c0c0c0c0c0cf0f0c0c0f0f0c0c0000000000000000c0c00000c0c0c0c0c0c00000c0c0c0cf0c0f0c0a080a080f0c0f0c0a080a08000000f0000000f0000000f0000000f1050105010501050105010501050105
  | 3, 7 => 0xf0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a00f000f000f000f000f000f0000000000000000f0f0f0f000000000c0c0c0c80808080a0a0a0a080808080a0a0a0af0a0f0a0a0a0a0a0000000000000000b0b0b0b0a0a0a0a0b0b0b0b0a0a0a0ac000c0c0c000c0c0c000c0c0c000c0cf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a
  | 3, 8 => 0xa0f000f0a0f000f0a0f000f0a0f000fc0c0c0f0c0c0c0f0c0c0c0f0c0c0c0f3030300030303000303030003030300f0f0f000f000f000f000f000f000f00f0f0f0f0000000f0f0f0f0f0000000f0000000010101010000000001010101a0a0a0a0a0a0a0a08080000080800003000f0003000f0003000f0003000f00
  | 3, 9 => 0xc0f0c0f0c0c0c0c0c0f0c0f0c0c0c0ca0a0a0a0a0f0a0f0a0a0a0a0a0f0a0f5050505050505050505000005050000f0f0f0f0c000c000c000c000c000c00f0f0f0a0f0f0f0a00000000000000000000f0f000f0f0f00000f0f000f0f0f1030103010301030103010301030103a0a0b0b0a0a0b0b0a0a0b0b0a0a0b0b
  | 3, 10 => 0xa0a00000a0000000a0a00000a000000f0f0f0f0f0f0f0f0000000f0000000f0000f0f05050f0f00000f0f05050f0ff000f000f000f0f0f000f000f000f0f000000000000000000000000f0f0f0f30303030000000003030303000000000000000050500000000000005050000f0f00000f0f00000f0f03030f0f0303
  | 3, 11 => 0x1010000010100000101000001010000f0f0f0f000000000f0c0f0c00000000f0f0f0f000000000f0f0f0f000f000f0000303000003030000030300000303a0a0a0f0a0a0a0f0a0a0a0f0a0a0a0f1010101010101010505050505050505a000a000a000a000800080008000800a0f0a0f0a0a0a0a0a0f0a0f0a0a0a0a
  | 3, 12 => 0x5050505050505050505050500000000a0f0a0f0a0f0a0f0a0a0a0a0a0a0a0af0f0f0f0e0e0e0e0a0a0a0a0a0a0a0ac000c000c000c000c0000000c000000000000005050505000000000f0f0f0ff000f000a000a000a000a000a000a00d0c0d0c0d0c0d0c0d0c0d0c0d0c0d0c0000c0c00000c0c00000c0c00000c0c
  | 3, 13 => 0x5000000050000000500000005000000f0f0f0f0f0f0f000000000000000000e0e0e0e0a0a0a0a0c0c0c0c00000000f0f00000c0c00000f0f00000c0c0000f0f0f0f0f0f0f0f000000000f0f0f0f00000000f0f0f0f0000000000000000f0000000a0000000f0000000a000000e0e0c0c0a0a00000e0e0c0c0a0a0000
  | 3, 14 => 0xd0d0d0d0d0d0d0d0c0c0c0c0c0c0c0ce0e0e000e0e0e000e0e0e000e0e0e0010101010101010100000000000000000000000050505050f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a00000000f0f0f0f000000000f0f000030303030303030303030303000000005050000050500000000000000000000
  | 3, 15 => 0xf0f0c000f0f0c000f0f0c000f0f0c00a0a0a0a0f0f0f0f0a0a0a0a0f0f0f0ff0f0a0a0f0f0a0a0f0f0a0a0f0f0a0af0f0f0f0f0f0f000f0f0f0f0f0f0f00f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c00000000a0a0a0a00000000000000005050505050505050404040404040404c0c0c0c0d0d0d0d0c0c0c0c0d0d0d0d
  | 4, 0 => 0xf0f0f0f000f000f0f0f0f0f000f000ff0f0f0f0c0c00000f0f0f0f0c0c0000f0f0f000f0f00000f0f0f000f0f0000f0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a00c000c000c000c000c000c000c000cf0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0000000000000000505050505050505f0c0f0c0f0c0f0c0f000f000f000f00
  | 4, 1 => 0xf0f00000f0f0000f0f00000f0f00000f0f0f0f0f0f0f0ff0c0f0c0f000f000f0c0f0c0f000f0000f0000000f0000000f0000000f0000f0c0c0c0f0c0c0c0f0c0c0c0f0c0c0cf0f0f0f0f0f0f0f0f0c0f0c0f0c0f0cf0f0c0c0c0c0c0c0f0f0c0c0c0c0c0cf0f0f0f0c0c0c0c0f0f0f0f00000000
  | 4, 2 => 0xf000f00000000000000000000000000f000a000f000a000f000a000f000a00f0c00000f0c00000f0c00000f0c0000f0f0f0f0f0f0f0f0f0f0f0f0f0f0000f0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c00f000f00000000000f000f000000000000505000005050000050500000505f0c0f0c000000000f0c0f0c00000000
  | 4, 3 => 0xf000f000c000c000f000f000c000c00f000000000000000f000000000000000000000000f000f00000000000f000ff0000000f000000000000000000000000000000f000f00000000000f000f003030303030303030000000000000000f0a0f0a0f0a0f0a0a0a0a0a0a0a0a0af0f0a0a0f0f0a0a0000000000000000
  | 4, 4 => 0xf0f0f0a0f0f0f0a0f0f0f0a0f0f0f0af0a0a0a0f0a0a0a0f0a0a0a0f0a0a0af0f0f0f0f0f0f0f0f0f0f0f0c0c0c0cf0f0f0f0f0f0f0f0f0f0f000f0f0f00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x40180530100100cc02004003
  | 4, 0, 0 => 0x406c0b015000010110840040000203c20001000028160601f4000020781d0010000101c0600040000f06c0e0150000101a04400400004064180010000281705800400004054140150000081304800400004028110410000280f0380d4000040300b01500002809020074
  | 4, 0, 1 => 0x403c300150000102f004004028220202801d400028160b81f40000a0882d0b10000ac0f0742840000a03c1607d0000100a0a80040000a03c290a10000100f07000400027088140010000100f064004000020941400100009804028114000040942400d0230881e074005
  | 4, 0, 2 => 0xa0303c01d000028110ec0040000404c1200d0000280f0e81f40000a03c0e07d0000100a0e4034000230e01d001000028370502840000a0241401d000010310c80040000a03c160d900008c0f0743540000403c340010000100a0cc004000040c82e07d00002831058004
  | 4, 0, 3 => 0x2303c141050000281604400400004054400150000280f058104028220502801d4000fc0a03c1640000a03c3e041000010250500340000a0303d0a10000100a0b8104000040781d00d0000100a044004
  | 5, 0, 0 => 0x403c53148005000040541d14405500050074420600550000413c0f138005000041340c0740750002609c22074425000040284c12c005000040280f1281050000f0740e1080550000a03c1b038005000040280f124105000020941d0004850000411c1d0840050000403c461080550000403c450840050100f11043108006
  | 5, 0, 1 => 0x413c0f174005000040280f1700050002216c1d108005000040740b108055000040284a04400500004028311680050000a1641d1080750005807442060285000270881d000485000260100a03c4550000a03c530580050000a03c09050005000040280f15c00500004158550840050000a03c161081f5000041500f080005
  | 5, 0, 2 => 0x20284c1540050000a0240c07407500004028680740050000a0744219c0050002303c421984150100a03c20000286000500541d10805500004130521080750000403c650c8005000041900f050005000250744218c0050000413c0f1880050000a074421840750000403c32180005000040941d1085f5000040280f178005
  | 5, 0, 3 => 0x403c0c1c00550000a0881d1086f5000260100f0303250000a03c5a0581f50000403c6e084005000040941d1540350000403c6d0c8005000231b05d1080050000413c0f0746b5000040280f1a800500004028140b8005000041a40f1240050000402817074005000040bc0a0e400500025074420ec0350000a0dc0c074285
  | 5, 0, 4 => 0x402837074795000781400f0744250005803c77108285000040941d10803500004028390000750005003c1d1540550000403c6e000055000040287604c00500002094131080050000403c4a084005000590941d1080050000403c751d0005000040280f1cc1f500004134431080750000a03c161c84850000a03c71058005
  | 5, 0, 5 => 0x403c530c80050102303c711300060005803c1d154285000040280f068005000040280f1c00d5000040280f074355000260100a03c6e500004028390600050000405442198055000040287e1080050000a03c7d1f02850007b028220744250000402811000795000040281d1e800500004028760742c5000040944c108035
  | 5, 0, 6 => 0xa0dc4310828500004028850740050008408c6c0740050000403c400c8005000270881d1082c50000402831198005000260100a03c4a50005003c4c1080550005003c1d108055000041341d20c0750000413c820740050000402881074795000040280f168365000040bc13048005000040280f2007251fc0403c43000056
  | 5, 0, 7 => 0xa03c0c0f0005000040284c2400050000403c5a0c81f50008f01025074035000040280f238005000040280f2340050000a0881d0b08c5000040280f10c105000231b01d154005000040288b0740050008a02822050005000040280f2241f50000402831220005000040280f21c0050005803c1d1082850000403c86084005
  | 5, 0, 8 => 0x231b04c108005000040280f050035000040bc1e0740050002303c5d108415000231b01d108005000230744206041500095028312200050000a03c7d0a048500004028940740050000a0dc7d1082850000416c1d10807500004028930740750000403c710c8005000040280f248005000040280f0a40050000a03c1d108915
  | 5, 0, 9 => 0xa03c14058005000040ac0f074005000000280f0581f4000231b01d2740050000a03c0c0581f50000403c712700050000a03c9b0ec0050008f1400f074055000040280f2684150000403c1b1c005523c040941d014076000040280f2641f50000403c321089850000a03c390ec00500004028970500750000a03c960ec005
  | 5, 0, 10 => 0xa602837074425000040280f26c00500002094421980050005003c1d27c055000020941d0480050000403c32080005294040284c000076000041a40f10c0050100a088a410c006000041341d01ca350000a0dc1d2882850000f284210ec0050008f1600f074285000040280f280005000040941d27c035000040949e108035
  | 5, 0, 11 => 0xa0dc1d1f028500027088421980050100a088080000760002303c1d154415000041a40f0741050000f10c0e1080550000a074422a82c50008408c0f0744150000403ca1084005000260280f2843b50005803c1d27c2850008f08c6c074005000040bc2505000500004028a91300050000a03ca80ec005000a70100a03c1d5
  | 5, 0, 12 => 0x42c41d1080750000403c5a0841f5000260100a03ca150000403c1d084105000041341d01c485000231b01d27c0050000a03cb02bc005000040940c0740350000f2b81d1080550000a0881d1542c5000040280f2b40050000a2b01d1082850000a0241d01ca3500004028380740050000203c71074005000040282e2ac005
  | 5, 0, 13 => 0xf074422d42850280f0881400028600015074420ec0550000a0884c1082c50000a0dc1d2d02850000409c7607400500004050180840050000413c4306000500004028220e4005010250301d01407608c0f0887107400600004028650740350002303c4c1084150000403cb320c0050002303c1d108415000042c80f130005
  | 5, 0, 14 => 0x28220301d0a0076000040280f074bb50000a0dc1d0a04850000a0241d01c485000260100a050185000ba0280f0502850000403c43000b950000403c431085f50000a0c41d0ec0050000a03cb80ec00500078010150744250006c074422dc005000040280f0501050000403c431e4055000042d80f1000550000a0302e0ec005
  | 5, 0, 15 => 0x260100a03c2050000f050210ec0050004f03c430ec0050000a03016060005000040280f30000500004028310740050000a03c880a01f5000040280f2e00050005003cbf1080550008f08c0f074415000231b00c07400500004134be1080750000403cbd074005000040280c0b8005000bc03c1d108005000040541d108055
  | 5, 1, 0 => 0x100a03c400a00560000403c140840050000413c0f10c0050100a03c4c000c46000260280f0503b50000a03c1d0581f50008f010150740550005803c43108285000040282e0001f50000a0881d30c2c50000a03c162ac005000c20280f0742850002303c1d27c4150000a0241d304075000260106903c1d50005003c43108055
  | 5, 1, 1 => 0xa0dc74108285000043280f0744250000a03c0c224285000260100a03c145000040541d27c0550100a03c140a00760000403c1d108c95000231b0431080050005803c1d20c285000020941d1540050003f0100a03c5a50000a03cc8074105000040941d00cc75000040280f318005000040941d3140350005003c1d20c055
  | 5, 1, 2 => 0x40286e0600050100a03c1e220006000040280f3300050000a03c450ec005000040280f1681050000a03c0c05800500004028370500050002303c1d108cb50000403c0c148005000270881d1540050002303c0c074415000020944c108005000040280f1d0105000020941d10800500004030320600050000402811108005
  | 5, 1, 3 => 0x40286c0500050000a03c160001f5000040280f090035000040280f074d550008f008250740050000a03cd40741f50000a030160b80050008f0100a04400500004028d30e40050000410cd20600050000402865344005000232b01d108005000231b0d0108005000040284733c0050000407442338035000040280f334005
  | 5, 1, 4 => 0x4028db060005000040280f198105000040280f0502c5000043680f10c0050000a0dc421982850000a02442198075000020941d27c005000020949e1080050000403c8e084005000043640f10c005000040941d00c485028220742801ca3600004134d8108075000040744235c075000d608c0f074005000020280f050005
  | 5, 1, 5 => 0x40284c154035000042f4d10600050000403c390840050000a03c882604850000a03ce00ec005000df1400f07405500004054431080550000a03cde058005000040280f10cbb5000dd01025074425000040280f220105000580dc1d108285000270881d30c0050000a0582e1087250000a03c4a0ec005000040280f370005
  | 5, 1, 6 => 0x40280f3940050000409413108035000041341d390075000040280c0f4005000020940c074005000040280f38c005000000100a044004000040541d20c055000e20100a0b8005000950280f220105000040283110c005000020941d108035000040280f128005000040280f38479500004030320b8005028220742801c486
  | 5, 1, 7 => 0x41a431074005000040280f0509850000a3b01d1082850100a03c1d31007600004028eb1540050102303c1e0740060000403c433a80050007f028221300050000a0743d108285000040c82e1087250000403c1b0c8005000040280f3a400508c220940c074006000e80280f0f8005000040287639c0050000402865398005
  | 5, 1, 8 => 0x4074423c40050000409442198035000020941d314005000040941d0480350000a03c5a0ec1f50000a03c1d0ec105000040286d0b8005000e20280f058005000040c41d08400500004028f01300050100a08814000076000043bc250740050000a03cee0580050002303c1d1044850000a03ca10ec0050000a03ced074285
  | 5, 1, 9 => 0xa03c0c0e80050000a03cf8108005000040281d0440050000a03c163dc7250000404c42014075000260104f03c4350000a03cf60ec005000040280c3d400500023074423d0005000040280f108f35000040280f1681f5000040280f074105000040280f004005000f200825074005000040280f1d01f50000a03c4a058005
  | 5, 1, 10 => 0x260280f0301650000a03c140ec005000043e81d108005000f90280f07442500026008250744250000a03c161800050000402815050005000040280f0581f5000040280f1287250000207442338005000040280f1f4795
  | 6, 0, 0 => 0x4029021941d0018003fc2303c5d108006001010100a03c1d1098000100a130fc0600060008f0100a03d000018000100a108660600060000413c0f074210018003fc2307442060006000040280f1941d0018000100a03c4c000fe6000040280f10cfd0018000100a074fc060006000040280f074fb0018000100a03c4c180006000260100a10c420618000100a03c74108006
  | 6, 0, 1 => 0x40280f4201d0018000100a03c432880060000a03c1d1083b10580041c040280f0740060000402871074180018000100f10c42001066000040280f1f4830018000100a03c141980060000402905108180018002280a0881d0004860008f0100a1b01d0018000980403c421982160000a03d04074160018000100a03d03000486000040280f10cc50018000100a03c65130006
  | 6, 0, 2 => 0x40280f130510018000100a36042000076001110100a07418001800440040280f074006000040280f43c420018000104f03c1d0000560008f0100a03ce60018000100a4380f10c0060000403c1d1090d0018000100f108e7084006000040280f430420018000100a03c1d0010b6000040280f0750a00180023c020280f074006001090100a03c1d1098000100a03c0c1c0006
  | 6, 0, 3 => 0x260280f074161098002e80a03c1d20c286000260100a03c0c07580403c2210c42000057000ba0280f1f4420a18000105807442060006000040284306000121800440040280f130006000044500f074420018000100a03c4c44c0060008f0280f3201d0018000100a03c6d130006000040280f448420018040280f0301d0a0077000040280f050880018000100a03c1d154416
  | 6, 0, 4 => 0x40291c03c1d0018000100a0741846c006000040280f030320018000100a360420600060000a03c531303b0018004680a08c0f074006000040280f074424658000100a03c1d240006000260100a0748306180023c040280f460006000260100a03c0c1318000285003c1d154006001170100a03c1d001800098040280f4584260000a03c530743b0018000100a03c1d454006
  | 6, 0, 5 => 0x40292303c1d0018000100f074210001f60000a03ca10743b00180023c040280f04c006000041500f10c830018000100a25c1d01c486000040280f074004898000112103c1d1080060000402866480180018000100a03c1d00c486000040280f0751f0018000100a07442478006000260100a13c0f07580003c43108210ec0060000403d1d108210018000100f19821000486
  | 6, 0, 6 => 0x40280f075270018000102303c1d108416000020280f278420018000100a03c1d108416000042d80f0301d0158000280f154660ec006000040bc1d108ce0018000100a03d26074006000040280f074000358000100f10c5508400600095028881081800180008c0f1b01d108006000040280f199250018000100a05442198006000040286c0749f0018000100a4901d108006
  | 6, 0, 7 => 0xa1400f130420018000285003c1d1080060000a03c1d058001218000280f4a81d0ec0060100a03c221c41d001c0003c431083b000056000040280f27ce60018000100a03c0c2700060000403c1d1092900180408c250744200007700004028370301d001800098040280f108e76000040280f130421058000080a03c1d27c006000040280f1092800180023c040280f0742c6
  | 6, 0, 8 => 0x409c1d1081800180023c04028660600060000403c1d109300018000100a03d2f074006000040280f27d1800191a0100a03c1d0000770000403c1d1092e4198000280f1f4420002860000403c43154000158000100a03c431f0006000ba0280f074a20a180023c040280f1d0006000044b40f074420018000100f4b0420840060000403c32108001c98000100a03d2b108006
  | 6, 0, 9 => 0x2303c1d109340018000100a4cc0f0740060000a03c421983b0018000100f075320840060000a03c1d3f03b001800098040bc250744260000434442060210018000100f10c42084006000042100a03c660018000280f075310ec006000ff2102303c1d0018001e00403c43108006000260280f10c420ed800098040280f474426000260100a03c6612180003c1d20c210ec006
  | 6, 0, 10 => 0x13602822074420018003fc2303c1d1540060000a03c710743b001800098040280f2fc426000dd0100a03c1d1098a50100a03c1d000077000040280f39c001218000100a03c1d4d4006000260100a03c431558000100f33c83084006000040280f074c30b1800098040280f0741f6000040280c168180018000100a03c1327c00600004028221941d0018000100a03c140001f6
  | 6, 0, 11 => 0x40280f074800018000105803c771080060000402897074c101d8000100f134d8108006000260100f075380858000100a03d3b1980060000403c1d108d70018002540a03c16108006000260100a4e80f0758000100f10c420000560000a03c1d109390018000100a07538060006000040280f10d370018000100a03cd120c006000a62e80a03c1d1098000100a03c1d27c2c6
  | 6, 0, 12 => 0x4028a903c1d0018040280f1941d0002870013f0280f074420a18000102f0941d000486000040280f1d09f0018001600f074420ec0060000a03c430ec001218000100a03c4a0007960011a0100a03c660018000100a03d1d0004860008f0100a03c1d4658000100f06c1d084006000040280f1f47c0018004f80f074424f4006000040280f1d8660018004f0040280f198006
  | 6, 0, 13 => 0x403c1d3dc210018000105803c1d1540060000403c4c20c210018000080a03c1d108036000040280f074fc00180009804028d1108186000260100a03c431098000280f360420ec00600000010250744200d4000100a07541060006000042d80f2fc420158000980a03c1d20c3b60000403c7d108210018000100a03c5a2ac006000040289f198180018000280f22042500006
  | 6, 0, 14 => 0x40280f360550018000100a03c5a0741f6000ba0280f0747c0a1800510040284c108006000040286c0301d0018000100a03c4250c006000ff08c0f130420018000280f02442198006001420100a03c1d0018000280f199200ec006000040280f2fc001218000100a03c4c3f00060008a02822074420b18003fc2303c1d1080060100a03c4407442001c00098040280f075326
  | 6, 0, 15 => 0x40280f074005258000100f07548084006000260101d108180858000102507442014076000020280f0301d0018000100a03c711300060008f0285003c1d0018002e80f07442084286000040280f109470018000100f07470108056000040280f06c7000188f0100a0941d000077000260100f074321098000100a5181d108006000040280f414420018005142303c1d108006
  | 6, 1, 0 => 0x403c1d31421001800098040280f06c1d6000040280f53042001800444040280f0740060008f0112d03c1d0018000100a03c14000286000001400f0744201540052c040280f0740060000403c1d084fd001800010b603c431080560100a0881d1540001dc000114a03c1d1080560000402814074180018002540a03c88154006000040280f030e60018000100a18842060006
  | 6, 1, 1 => 0x40280f290430018000280f024d8108006000260100a03c1d3dd8000100a53876074006000040285a108181c98000100a03d4d0740060002703c1d1083b0018000100f074a20840060008f0280f1983b001800098040280f1f44260008f0100f10c21001800388040280f10c006000041600f074420018000100a344180004860100a03c2503088001c000100a0dc43108006
  | 6, 1, 2 => 0x45480f074420158000100a0b842198006001510280f07442001804028220744200007700150098040280f07580a08c0f0880c07400700004074180840012180053c0a03c1d1080060000409c0f074550018002540402831074006000041500f10d370018000280f0305a0ec00600004028d1130420018000005803c1d108285000044380f074210018000100f07432000486
  | 6, 1, 3 => 0x260100a03c1d3158000100a03c7d00048600004028371f4420018000100a03c42550006000260100a03c1d3f58042102303c1d000057000040280f075530018000280f0881d1082c6000042d80f074830158000102f0284c154006000040280f1b84300180a03c22074000a04870000a1400f0749f0018000100a03c0c0742c60100a0884c1080001dc0023c0403c43000056
  | 6, 1, 4 => 0xa03c1d5643b001800388040280f074106000040295803c1d0018000100a03d570740060000403c4327c210018000988f0100a03c4360000a03c7405842001800558040280f074006000040280f33d380018005100402955074426000040280f03074001800098041500f10c426000041341d1080001d8000bc020941d1080060000a0881d1082801d8000100a03c1d080006
  | 6, 1, 5 => 0x41341d108180018000100f344420840060015f03c1d1095e0018000280f075410ec0060000409c0f074420018000100a03d5d1080060008f0100a03c660018000100a03d5c108006000260100a03c1d28980408c0f07455000057000ff23c2303c1d0018000280f27c660ec006000040280c198180018000295b03c1d108286000040280f0755a0018000100a0302e108006
  | 6, 1, 6 => 0x40280c220180018000280f10c0e108006000040283107442001800098040281d0604860000403c4d074e40018000fc040280f0740060000a03c430ed61001800098040280f075606000040280f0305a0018002e80a03c1d0a0486000ba02837074420a1800000231b01d10800500004028d303c14001800098040290e03c1d6000950100f0c8420018000102703c4c108006
  | 6, 1, 7 => 0x2603c1d108210ed8000105403c43000486000040280f074425a18000102703d67108006000040284c1540001d8000100a03c1d1096660000a03c5d1083b0018000102f094131080060000a5940f074420018000281d108180ec006001640100a03c1d00180058c0a03c1d1080060000403c4327c000158000100f0747c084006000040280f0200001d8000116203c1d108006
  | 6, 1, 8 => 0x40284c154180018000100a03cc31980060102303c4c10800015c000116e074425b4006000040280f174550018000280f2b81d108006000020280f10c42001804028375b01d1080070016b5a80a03c1d1098000100f0541d1080560000a03c1d1096900180023c041600f074006000040280f474420b18000100a03c4c4e00060000a03c140743b0018000280f188420ec006
  | 6, 1, 9 => 0x260100a03cd11098000100f075370840060000a03c5a1083b1c98004f0040281d060006000040297303c1d0018003fc2303c1d27c006000040281d4ec180018000100a03c1d5c800600110098040280f1998000100a03d710740060016f0100a03c4c001800098040280f5c01d60008f0100a03cd80018000280f0743c108006000260100a03c4327d8005bc040280f074006
  | 6, 1, 10 => 0x40280f075770018000100a03c5a154726000000100a03c390014000297603c09074006000040284302c420018000100a03c435840060000a0dc1d108000a18000100a5d80f0740060000a0241d1080001d8005d4040280f07400623c04028220740001dc00010020941d108006000040280f399740018002548f0280f220006000040280f13141001800468040281d060006
  | 6, 1, 11 => 0x413c0f10c420018000115b03c1d108056000040280f074000418000100a03c1d1e47260000a0241d108180018000100a0305a0b80060000a1400f0301d0018000100a074420600060100a03c1d0a00728dc00010ef0280f074006000040280f0744232d800098040280f0747c60100a0940c0740001dc0003c1d0843b000486000040280f0c41d0018005e4040280f5e0426
  | 6, 1, 12 => 0xe20106903c1d0018000100a03c14114006000040280f20ce60018000100a03c141300060017c0100a03c1d0018000100a03c0c058006000020280f074830018000105803c1d27c0060008a02822108660018000280f0743b2bc006000040280f1680007d8000100f0757b0840060000403c1d5e8210018000980403c1d1082160000a03c742204200180002815074420ec006
  | 6, 1, 13 => 0x40280f075830018000100a03cbf144006000ff03c1d108b70018000100a03c426080060000a03c0c1983b0018006040a03c1d108006000040280f10c001e58000100f03043084006000040280f074006018000100a5fc0f0740060000402815074550018000100f074425f8056000040280f344001218000100a03cd827c0060000a03c0c2c03b0018000100a5f41d108076
  | 6, 1, 14 => 0x40280f04c830018000980a03c1d0ec48600004028b3108180018000100a61c4c1080060008f0281d0603b0018000100a2b01d108006000040298603c1d00180023c0402831074006000950280f2209f0018000100a03c1d61400600004028370747c001800010270881d10800600004028433f0180018000100a03c834600060000403cee074210018000100f07584084006
  | 6, 1, 15 => 0x8f0280f0758b0018000100a25c421980760000402815074420018000118a03c1d108006000040280f1086600d8000100a624420600060000402908344180018000100a07520060006000040280f075880018000080a03c1d3140060007f0100a074180018000100f030430000560000a03c0c2203b0018003880403c1d0840060000403c4d074550018002100a03c1d0ec006
  | 6, 2, 0 => 0x40280f074426418000100a03c0c2c0006000044d825074420018000280f33c420ec006000040281d63c180018000280f2c042638006000046340f074420018000100a03c4344c006000040280f1b4430018000102703c1d30c0060000402815130420018000100a03d8c074006000040280f10c510018000100a03c1d2bc0060008a0100a1d81d0018000100a03c1d494006
  | 6, 2, 1 => 0x40280f06c5a0018000100a648420600060011a0280f0743b0018000100a0dc1d2d00060000402883198180018000280f1d81d0ec0060013c0280f0743b0018000100a03cde1d0006000260100a03cee0758003a0040280f0500060000a03c16108660018000100a03c7420c006000ff08c0f0301d0018000100a03c1d644006000f20080a03c1d0018000280f130550ec006
  | 6, 2, 2 => 0x40280f10c000358000100a1d825074006001960100a03c6600180023c040280f174006000040285a0b8421c98000100a65465074006000260100a0dc1d1098000100a03d941080060000403c1d64c2100180023c040281d0600060000a0749f0603b0018040280f0742801c4870000403c1d108b50018000100f1344c1080060000008c0f0744210540003c091341d108006
  | 6, 2, 3 => 0x40280f0747901d8000280f130420ec006000040281d660180018000100a03d970741f60008a09c22074420018000280f03016108006000040280f10c421058000280f074420ec0060008f0100a03c620018002e80a03c74108286000260100a03c4c1218000988f0100f074216000d60100a03c1d00180023c0413c0f10c006000042100a03c1d001800098e20100a03c1d6
  | 6, 2, 4 => 0x40281d2ac180018000100a03c74288006000ba0100a03c1400180a08c0f0301d0002870008f0100a03c5a1c98000100f074c10840060000a03c1d0ed9d00180003c1d0843b5840060000a03c09074550018000100a03ccf1080060000403d9c074420018000285003c43108006000040280f0740066d80002902130420ec0060000403d9a074210018000100a03c43664006
  | 6, 2, 5 => 0x110098040281d061800468040280f130006000040bc25108660018000100a278420600060100a0880c0740001dc000100a03c761300060015208c0f074420018004f0040280f130006000040281d30c180018000100a0dc1d000486000040bc25074120018000100a03c76074006000040280f67c420018000100a03c4c4ec0060000203c25074420018000100a03d9e074006
  | 6, 2, 6 => 0x40280f19800691800000040541d108055000040280f075a300180023c0a6880f0740060000a03c1d4803b0018000100a03da10740060000403c43109a00018000100a03c1d20c4160008f0100a0541d00180023c046280f074006000260100f0749f0858000100f108e6084006000040280f1980007d8000100a03c1d0a01f6000040280f1749f0018000080f07442084006
  | 6, 2, 7 => 0x40281d0b855001800098040286c0744260000403c131082100180009c0f0881d108006000040280f1689f1c98000100f07421584006000000100a0302e001400098040280f074c160000403d38198210018000100f06c43084006000260280f0743b5858000100a03c880001f6001a50280f074420018000281d0b8420ec0060102303c250301d001c000100f10918084006
  | 6, 2, 8 => 0xa0301d0603b001800098020280f074426000040280f4c8660018000000402831074005000046a00a03c1d1098000100a03c1d69c0060000403c1d108210b18000100f1091800005600004028310301d0018000102f03c71074006000ff08c0f10c42001800011a60280f07400600004028d13f0180018000280f0305a058006000000100a03cb80014040282303c1d000797
  | 6, 2, 9 => 0x8f0100a03ccf001800010b603c1d015a960000403c74108210018000100f07421000fe60007f0100a03c4c0018000100a03d083440060000403c1d180210018000100f04c420000560000403c1d084001e58000100f1c0431080560008f0280f1303b0018000100a0541d27c006000040280f2cc420018000100f06c43000056000260100a03c4239980023c0a03c1d0ec006
  | 6, 2, 10 => 0x4029ae074420018000105803c43108006000040282e130420018006b40402897074426000040280f074416b18000100a07442060036000260100a03c1d5858000100a03c1d63c006000260100a03c1b10d8000100a1b01d000486000040281d0b8420018000100a03c1d001ab6000041086606021001800098040280f6a81d6000c20100a03c1d0018000101d3f018084006
  | 6, 2, 11 => 0x1100980a03c1d0ed8000100f1b41d0840060000a03c9e1083b0018000100a03cf71980060000403c1d144210018000280f074c30ec006000ff08c0f074830018040280f0941d0001f7000020280f07400121800010b60280f0500060000409c0f474420018000100a08c0f0500060000a03c1d2ac3b001800098040280f10c836000260100a03c131098000100a0884c154006
  | 6, 2, 12 => 0x100f05021001400098040280f074796000000104f03c4300140001025074426c4006000260100f0301d08580023c040280f1300060000a03c4c27c3b0018000100a03c1d6c00060000402916108180018000100a6bc1d1080060013f02822074420018000281d058420600060000403c431080501d8003880a03cc8074006001100100f074210018000100a0301d060006
  | 6, 2, 13 => 0x40280f314660018000105803c1d20c0060000403c1d084004898000100a03c663f4006000040280f04c00121800098040280f1941d6000040280f33c9f0018002e80a03c42198286000260100a03c74109800098040280f074fe60000403c1d240210018000100a13c1d060006000040280f27855001800098040280f0746060008f0100a4084c0018000100a03c4c6c0006
  | 6, 2, 14 => 0x110098040280f075800098040280f0751360000403c43108006d18040282303c53130007000040941d1080000d8000100a03ca2198006000040280f030890018000102703c431080060000403c1d108211058000100a03cd820c006000040280f0742c1218000280f109030ec006000040280f55c430018000280f168161087260000a03db31083b0018000100a6c80f074006
  | 6, 2, 15 => 0x8f0100a0742e001800010971341d1080760000403c530742100180002843108180ec0060000a03c1d108630018000100a4084c27c006000040291d10818001800000260100a03c145000040280f3b85a0018000100a0540c074006000040280f128420018000100a03c1d000b96000040280f1d0001218000100a03c1d1085f600110098040280f131800098040280f6d4426
  | 6, 3, 0 => 0x40280f109030018000100f6e44208400600000008250744200140002897074420ec0760000a03c1d1083b00d8000100a2fc42060006000ff0100a03c140018040280f0947d108007000040280f075b807d800388040280f168006000041500a03c1400180023c040280f3840060000f108660843b0018006dc040280f074006000040280f075b60018000100f14c4c084006
  | 6, 3, 1 => 0xa03c0c1303b0018000100a03c437040060000a03c0c0743b0018000100a03c42700006000260285003c1d1098000100f4a81d084006001bf0100a1d81d0018000100a0941d108036000040280f0745500d8000100a074426f8006000040280f030990018000280f074426f40060000a03c1d6f03b0018000100a03c1d001bb60000409c0f074830018000100a03dba198006
  | 6, 3, 2 => 0x260280f108660ed8000280f22042000986000040280f109c50018000980403c4310821600004029c4074420018000100a03c0c33c0060000a03c1d0585500180070c0a03c1d1080060000403c0c6701d0018000100a0742e27c006000040280f1f0660018000100a10c42060006000040280f075c20018000281d20c180ec0060000a03c1d224420a18000000a03c0c058005
  | 6, 3, 3 => 0x260100a03c551998000100a03c4c108036000040280f0744272d8000100a25c1d1080760000403c1d109ca00180a0881d108000a0077000040280f075c90018000100a03c1d108036000040280f075c80018000101d0c842060006000b61400f074420158000100a03ca10ec0060000a1400f074420158000100a03c1d71c006000040280f7184200180008c220941d108006
  | 6, 3, 4 => 0x40280f174830018000100a03c1d7340060000a03c16130420018000100f10c21000486000040280f730420018000285803c1d1082860000a03c1d0584200180023c040280f128006000260100a03d2a0758000980403c431080560000403c1d1484200180023c040280f2780060000a03c4239c3b0018000285003c1d000486000040280f40d200018000100f1c41d084006
  | 6, 3, 5 => 0x144098040284c1098000102f0941d1540060000a03c431543b001800508260100a03c1d6000040280f73c42001800098040280f108666000263fc2303c1d1098000280f0743b0001f6000040284f03c4c001800098040280f074fc6000040280f075ce0018000980403c1d20c2160002f0941d1083b0018000100f1c41d000056000000100a03c450014000280f1983b000486
  | 6, 3, 6 => 0x40286c07442105800010840280f10c00600004028090744201d80023c04028430600060000a03c1d109d30a18000100a03c0c7480060000415043108180018000100a03cee1980060000f075380843b0018000100a03c5a3dc726000040280f075d10018000100a03c9e27c0060000403c43000051218000100a03c422647260100a0881d0000728dc00011d003c1d108006
  | 6, 3, 7 => 0x8f0100a03c1d00d8000100a03c1d109d66000040280f075d50018000100a7501d1080060008a02822074c30018000102f0944c108006000040280f3b8880018000281d0582e108006000040290e074180018000280f075320ec006000040280c0742e0018000102f0941d1080060000a344420603b001800388040280f1980060000402837108660018000100a0dc1d108286
  | 6, 3, 8 => 0x403c1d0c8550018000100a03c65168006000040293a03c1d0018000100a03c1d2604860001d108180843b0018000100a03c1d760006000e20100a03c880018000100a03c5a180006000262540a03c881098000114a0941d1080060000409c0f075d70018000100a03c1d2e0006000040280f1300007d800098040280f1992060008f0100a25c1d01d8000100a03c1d0001f6
  | 6, 3, 9 => 0x40280f2784200d8000100f10c00015a960000a03c1d3dc3b0018000988f0100a03c66600004028d110818001800254040280f074106000040280f075da001800558260100a03c1d60000a03c7d1083b0018000101d15418084006000040284327c180018000100a03c1408000623c040280f0740501dc0023c0a03c1d058006000040281d0b9d9001800010580dc1d108006
  | 6, 3, 10 => 0x40280f304660018000280f1983b5840060000403c32130420018000104c108210000760000403c4d0744201d800098040280f0305a6000040280f33c830018000100a25c1d27c0760100a0881d00007121c00388950280f220006000950280f220001218000100a03c1d27c036001dd0280f074420018000100f10c42770006000040280f050001c98000100a03c1d76c006
  | 6, 3, 11 => 0x260100a03c9f1998000100a03cde0740060000a03c1d2883b0018000080a03c421980060008f0102f0941d00180008c0f07442000416000000100a03c4a0014000104f03c1d10c0060000a03c1d3143b001804028370941d1080070000a03c1d0589f001800098040280f031786000040286c108660018000104c108180840060000a03c1d0ecfd0018000101d10818084006
  | 6, 3, 12 => 0x40280f074fd0018002e80a03c4c108286000040280f04c120018000100a03c665840060000a03c0c220000a18002e80a03c1d1082860000a7780f07442001800540040280f0740060000a1400f074510018000102f0280f050006000040280f1684207d8000100a03c4c3dc006000260100a03c1d5058000280f3501d108006000040280f074420418000105403c43154006
  | 6, 3, 13 => 0x13c0280f074000a18000100f33c427800060100a03d6c07442001c000100a3640f074006000040280f074a20018000102f0941d27c0060008f0100a344180018000100a03c421982c6000040280c10c180018000102f0949e108006000265f0040280f0758000100a03c1d77c006000260100a03c140758000100a03c140ec006000040280f474c30018000101d0c82e108006
  | 6, 3, 14 => 0x8f0101d060210018000100a03c1d78c0060000a03c1d1f03b0018000100a03c1d788006000040281d0b8f70018000100a03c65198006000040280f198003f9800010f20280f074006000040280f0500001d8000100a0743d108006000040280f7841d0018000100a03c0c074036000040280f198600018000100f33c55084006000042d81d108180158000100a03c66000796
  | 6, 3, 15 => 0x100a03c2203043001c00098040280f0306660000402815790420018000100f130550840060008f0100a03c1d0418000100a03c5a1c8486001100100a03c660018000100a3449f060006000040280f075ba0018000100a03c652200060008f0100a03c7d0018040280f0301d0140770000a03c0c074160018000980402815074426000040280f220600018000100a03c14060006
  | 6, 4, 0 => 0xf0241d108210018000980a03c1d1083b6000260100a03c0c2218000100a03ced074006000950100a03c140018000100a03de80740060000402815074001218000102f0941d108036000040749f060210018000100a03c1d79c006000040280f075e600180023cba0280f07428600004028ec074420018000100a03c5a108986000040280f0781d0018000100a03c1d794006
  | 6, 4, 1 => 0x47b00f074830018000280f074427adea60000402842398180018002e80a03c1d27c28600026468040280f0758000100a03de9074006000264f0040280f0758000100a03c4c4dc006000000280f2843b0014000280f3b81d0ec006000040280f4101d0018000102f0940c0740060100a03c25074001e5c000100a03c1d114006000040280f1f49f0018000100a53865074006
  | 6, 4, 2 => 0x403c8319821001800098040280f050006000e80100a03c1d0018000100a030d1060006000040280f094140018000100f10c420a0056000040280f075ef0018040280f1c41d000077000040280f074427b9800098040280f074426000040280f075ed0018000100a03c9e314006000040289710c4201d800010b603c1d154056000040280f20d030018003880a03c1d0ec006
  | 6, 4, 3 => 0xa03c0c3501d0018000280f074163dc006000040280f0301d0418007cc040280f0747960000a03c1d3043b0018000280f074427c8006000040280f109f1001800098040280f075206000040280f075b81e58000100a03c140f80060000403c4d074c10018000100a03c1d001f060002623c0a03c1d0ed8000100c07418084006000e20100a03c1d0018000100a03cfc198006
  | 6, 4, 4 => 0x260100a03c1d2ad8000280f04c420ec006001f40100a03c1d0018000100a03c4a074006000040280f20ce70018000988f0100a03c1d6000260280f0749f0ed8002e80a03c0c074286000040281d44c180018000100a03c1d00cc76000040280f16814001800011360284c108006000040280f074c500d800000040280f1681f5000040280f0305a07d800000040280f074105
  | 6, 4, 5 => 0x40280f7e01d001800388040280f124006000040280f7dc1d0018000100a03c9e0004860000a03c1d1083a0018000280f05842000726000040280f7d81d0018000102f0941d3140060000a03c741083b0018000280f0743b000fe60000a03c1d1803b0018000280f0743b000796000ba0100a03c1d1e5800098040280f278426000040280f074007d58000080a03c1d108006
  | 6, 4, 6 => 0x280f0743b001fa6000040280f074600018000100a03c1d000796000000280f0503b0014000100a03c1d7e4006000260280f0301d0ed8004400a03c1d0ec006
  | 7, 0, 0 => 0xba0100a03c7d108007000040296e03c1d108007000040280f0305a108007000047ec0a03c1d1080070002f0280f074420ec0070000a25c0f074420ec007000040280f3441d108007000000100a10866060006000000100a03c650740060008f0100a03c421980070000403ccf07442084007000000100a074fc060006000040280f0744327c007000040280f03065074007000000100a03c74108006000000100a03c1d000fe6
  | 7, 0, 1 => 0x40280f0500050000403c1d1304208400700000098040280f0301d600000440040280f074006000040294e03c4c10800700026011fd0280f074427000000100a03c6d074006000040280f07538108007000040bc0a0941d108007000040bc0a03c1d154007000040289703c1d154007001fc0100a03c1d1080070100a03c2207442000078000950100a07442060007000ba0100a03c1d20c0070100a08c0f0744c108008
  | 7, 0, 2 => 0xa25c0f0241d1080070000402a0003c1d108007000047fc0a03c1d108007000040280f08842198007000040bc0a03c1d108007000040289703c1d1080070000403c1d6e0420840070000a03c1d1083b000077000040280f07538084007000ff0100a03c0c0740070000a03c1d7f8420ec007000041500a03c0c0740070008a0100a07442060007000040280f074550ec007000042d80a03cbf10800700004029a203c1d108007
  | 7, 0, 3 => 0x260100a03c1d130427000040280f130420ec007000040280f07455060007000040280f074420ec007000000285003c1d108006000045280a03c1d108007000040282303c431080070000a03c1d108180ec007000040282507442000077000040280f07455000077000047fc0a03c4c108007000000100a03c1d108416000040bc0a03c4c108007000040289703c4c108007000040280f07470108007000040280f07442804007
  | 7, 0, 4 => 0x40280f07442000077000260100a03c1d6e0427000040280f075fe108007000000280f108660ec006000040281d10818084007000040280f074424b8007000040280f07442500007000260100a07442060007000000100f10c420840060008f0100a03c1d000727000000100a03c53130006000ba0280f07442000287002020100a03c1d108007000040280f07432108007000000100a03c53074006000040282507442060007
  | 7, 0, 5 => 0x40280f130420600070000402902074420600070000402a0403c1d108007000040280f0744c000487000000100a03d2a074006000000100f10c42000056000040280f07442060007000040282303c1d20c007000040280f2701d108007000950280f074420ec0070013f0100a03c1d1080070008f0100a5380f074007000000100a03c55198006000045480a03c1d108007000040280f13042000077000040281d1081880c007
  | 7, 0, 6 => 0x100a03c42198006000040285a074420600070008a0280f074420ec007000003fc2303c1d108006000040280f03042198007000000100a03c1d3f0006000ba0100f0744208400700000098040280f10c426000040280f0749f000727000000100f07483084006000ba0100a03c1d1f0007000048140a03c1d108007000040280f0241d108007000040280f1d042000287000950100a03c1d154007000040281d10818000057
  | 7, 0, 7 => 0x105803c1d108006000000100a03c430004860020223c040280f074007000040280f0541d108007000950100a03c4c1080070008f0100a03c1d0ec007000040280f03088108007000950100a03c1d108007000042100a03c1d108007000040280f07442001067000ff0100a03c431080070008a0100a03c1d1540070008f0100a07442060007000041500a03c431080070008f0102f0280f0740070008f0100a25c0f074007
  | 7, 0, 8 => 0x41500a03c1d20c007000000100a03c66480006000040280f1d81d108007000040bc0a03c1d27c007000040280f0941d1540070008a0100a03c1d108007000040289703c1d27c007000260280f074420ec0070000a08c0f074420002870008f0100a03c1d000077000040bc0a03c9e108007000262e8040280f074427000000100a03cd810800600000098040280f0748360100a03c22074420000580000a03c25074420ec007
  | 7, 0, 9 => 0xba0100a0dc1d1080070100a03c25074881080080000a4080f074420ec007000040282207442060007000040280f0749f0ec007002080100a03c1d108007000040295b03c1d108007000040280f07442398007000040280f33c42084007000040280f07455084007002070100a074420600070008f0100a03c1d060007000260100a03c1d154007002060100a03c1d108007000040282207442000077000002540a03c88108006
  | 7, 0, 10 => 0x40280f0744320c007000042d80f07442084007000048240a03c1d1080070000a03c5a074420ec007000780100a03c1d108007000260100a03c1d108007000040280f0749f0000770100a03c1d108000a0078000000102703c1d1080060000023c040280f198006000040280f0944c108007000040280f074550000570000408c0f0941d108007000040280f0941d108007000040280f074425f8007000ba0100a03c1d000487
  | 7, 0, 11 => 0x40290203c1d108007000040280f074424f4007000040281d10818830007000045a80a03c1d1080070000402a0b03c1d108007000040294e03d16108007000000281d108180ec006000040280f1681d1540070008f0280f074420ec0070000402a0a03c1d108007000040294e03c0c074007000040280f0749f0600070009523c040280f074007000000100a03c0c168006000040280f13042084007000260100a03c4c108007
  | 7, 0, 12 => 0x8a0100a0881d108007000040280f1681d10800700026010b60280f074427000040bc0a03c0c074007000260100a08c0f074427000040289703c0c074007000000100a03c1d5040060008f0100a03c760740070008a23c040280f074007000000100a03c9f198006000040280f10866000287000040281d10866060007000040280f13042000057000040280f1d01d108007000042d80f07442000057000040bc0a03c1d108037
  | 7, 0, 13 => 0x42d80a03c1d1080570008f0100a03c250740070000a03c22074420ec007000000100a03c14074006000000100a03c62108006000000980403c1d108216000040280f0301d0ec0070000a03c1d1083b6380070008f0100a03c4c108007000040280f074422a8007000000100a03c5d108006000000100a07442060006000040280c07442060007000950100a03c1d27c007000040281d22042060007000040280f1684c108007
  | 7, 0, 14 => 0x2070100a03c1d108007000040280f0301d060007000000100f07421000486000041500a03c1d4dc00700110098040280f074427000040280f074ab108007000040280f0301d000077000000100a03c5a1087260008a0100a03c1d27c0070002623c040280f074007000042d80a03c1d000487000040282303c1d0004870008a0100a03c1d30c007000260100a03d550744270020e0100a03c1d1080070000402a0d03c1d108007
  | 7, 0, 15 => 0x100a03c0c198006000263fc040280f074427000260100a03c1d27c0070000a03c1d108660ec00700026010540280f0744270000403c1d10c42084007000047f40a03c42198007000000280f074550ec0060000a03cb0074420ec007000040280f0941d27c007000040280f0881d108007000040294e03c43108007000040280f07416108007000000100a0541d1080060008f0100a4080f074007000040285a0742e108007
  | 7, 1, 0 => 0x280f130420ec006000040290203c1d27c007000000280f074420ec006000040280f1c043108007000000100a03c0c2200060000a03c0c074420ec00700000010840280f074006000040289703c431080070000403c1d10c4200005700000098040280f0744860000a03c1d220420ec007000950100a03c0c0740070000023c040281d060006000040280f07455198007000040280f074830007270008f0100a03c5a074007
  | 7, 1, 1 => 0x40281d108180002870000402a1003c1d10800700000468040280f0740060008a0280f0881d108007000000100a03c76074006000004f0040280f074006000040280f1681d27c0070000402a0f03c1d108007000000100a03c4c154006000000100a03ccf108006000040280f074420002c7000ff0100a03c1d000487000040280f2c01d108007000041500a03c1d000487000040280f07488154007000040280f07442830007
  | 7, 1, 2 => 0xff0100a1b01d1080070000023c0a03c1d0ec0060008a0100a03d1d108007000040bc0a03c1d314007000260100a03c0c074007000040280f10866748007000040281d10818848007000040280f0940c074007000000100a4084c108006000000100a03c4c1080060008f0100a03c22074007000040280f0304c108007000040280f6e042198007000040289703c1d20c007000000100a0749f060006000040280f07442844007
  | 7, 1, 3 => 0x8a0100a03c431080070008f0100a03c1d220007000047f40a074420600070000a03c5a07416108007000040280f0305a074007000045b80f07442084007002140100a03c1d10800700144098040280f074427000040280f074420001f70000403c1d10821000727000042d80a03c1d144007000000100a0742e1080060008f0100a03c1d19800700179098040280f074427000040280f0881d27c007002130100a03c1d108007
  | 7, 1, 4 => 0x425c0f07442084007000260100a03c1d108727000040280f0749f198007000040280f07455000287000040280f65c1d108007002060100a03c431080070000023c040280f1300060000023c040280f0740060000402a1503c1d108007000000280f0749f0ec006000000100a0301d0600060000a03c1d1083b0002870000403c1d4e0420840070008f0100a03c0c074007000ba0100a03c42198007000ba0100a03c1d108287
  | 7, 1, 5 => 0x40280f074001c8487000040280f0880c074007000000100a03c4c27c006000040280f1086640c007000040280f130420002870000403c1d108210ec007000040280f06c1d108007000040280f0744200028700000440260100a03c1d6000000100a03c9e108006000040280f0748827c0070008a0100a03c1d20c0070016b0100a03c1d108007000040280f8581d108007000000100a03c1d2ac006000040bc0f07442084007
  | 7, 1, 6 => 0xff0100a03c1d108417000260100a03c1d1083b7000042d80a03c42198007000000280f0301d0ec006000040280f074423f4007001fd0280f074420ec0070000a03c1d109eb0ec007000040280f07489108007000000100a03c4240c0062e8040280f0941d108008000260102f0280f074427000040280f07442000987000040280f0740001ca37000040290203c431080070000403c1d1092e084007000040280f07442680007
  | 7, 1, 7 => 0x8f0100a03c1d000287000040280f074427ac007000040280f0743b0004870000403c1d10821001067000040280f07442264007000040280f07442002187000040280f07442002177000040285803c1d108007000000100a25c1d108076000000100a03c1d108036000260100a03c1d108077000040299503c1d108007000040bc0a03c1d000487000040290203c1d20c007000040280f074a2108007000000100a10c42060006
  | 7, 1, 8 => 0x40280f07418000487000040280f0744274c007000040280f076191080070008a0100f07442084007000040280f0884310800700000098040280f1086660000a03c1d6e0420ec007000040280f0740001c487000000100a07483060006000000100a03c0c130006000040280f07442014077000000280f074161080060000a03c1d130420ec007000000100a03c0c074006000040280f1681d3dc007000260100a03c1d108187
  | 7, 1, 9 => 0x100a03c43154006000040280f07442338007000000100a03c1d0001f6000040280f0881d20c007000040280f0301d0001f70002f0080a03c1d108007000000102f0941d108006000000100a03c66000486000040280f07442001b47000040282703c1d108007000ff0100a03c42198007000040280f0749f00028700026254040280f0744270008f0100a03c1d3f4007000041500a03c42198007000000100a03c4239c006
  | 7, 1, 10 => 0x40280f108660021a7000040290e03c22074007000040282307442060007000040280f0743b584007000ba0280f074420ec007000000100a34442060006000260100a03c250744270000403c1d10821000057000044080f07442084007000040280f65c0c074007000040280f07442748007000040280f16842000727001f30100a03c1d108007000e2254040280f074007000950100a03c1d000487000040280f131b8108007
  | 7, 1, 11 => 0x42d80a0541d108007000260100a03c5a074427000ba0100a03c4c1080070000a03c1d1083b001ea70008f0100a03c1d6e0007000ba0100a03c1d108007000260100a03c1d000487000000100a03c7d108006000040280f3201d108007000040280f0941d0004870008f0100a03c1d130007000040280f0301d000287000260116a0280f074427000000101d10818084006000040080a03c1d108007000e20100a03c1d108007
  | 7, 1, 12 => 0x40280f5f41d108007000040280f0744286c0070000a03c1d22042000287000e223c040280f074007000040299503c0c074007000040280f07442874007000040280f07442001ea7000040280f1681d000487000000100a03c1d288006000000100a03c1d3f4006000260100a03c1d5e04270002623c040280f074427000002e80a03c1d108286000040280f074420021c70000a03c1d1083b86c007001f323c040280f074007
  | 7, 1, 13 => 0x40280f0301d6e0007000260100a03c1d108667000040280f108660ec007000ba0100a03c1d27c007000040280f1941d108007000040280f07442180007000040280f07442000797000000980a03c1d1083b6000040bc0a03c421980070008f0100a03c1d124007000040280f09413108007000040280f07442770007000950100a03c5a108007000040280f06c431080070008f2e8040280f074007000040280f8781d108007
  | 7, 1, 14 => 0xe20100a03c0c074007000040280f07488000487001450100a03c1d108007000040280f0744315400700110098040280f074007000040280f87c1d108007000040280f10866060007000040280f07466000487000040280f074a200028700000098040280f074426000260100a03c0c074427000040280f10866000077000040280f074420a0077000260100a03c1d220427001100100a03c1d108007000000280f0743b000486
  | 7, 1, 15 => 0x40280f074420021a7002210100a03c1d108007000040280f074420000370015f0280f074420ec007000000988f0100a03c1d6000040280f4a81d108007000950100a03c88108007000040294e07442060007000ba0100a03c0c074007000040280f074426c4007000950100a03c42198007000048800a03c1d108007000040280f030c80740070008f0100a03c1d000797000a60100a03c1d10800700000388040280f074006
  | 7, 2, 0 => 0xa08c0f0881d108007000000100a03c131080060000488c0a03c1d1080070000a03c1d1083b000727001790100a03c1d108007000040280f0744262c0070000402a2203c1d1080070000457c0a03c1d10800700000098040280f0749f6000260100a03c42198007000260100a03c1d108287000000080a03c1d1080060016b098040280f074427000040280f09442198007000040280f0941d048007000000280f0743b584006
  | 7, 2, 1 => 0x100a03c1d180006000000100a03c1d000796000040280f0301d180007000040280f16842198007000040280f074000a0487
  | 8, 0, 0 => 0x40281d1081800188f0100a03c1d1080070100a03c5a07442001c040290203c1d108007098040280f07442001c040280f0941d108007228040280f07442001c950100a03c1d108007000040280f108660018040280f074420600070100a03c1d1080001dc040280f074420ec0070102f0280f07442001c040289703c1d1080070100a5380f07442001c040280f07442000727
  | 8, 0, 1 => 0x260100a03c1d1098ba0100a03c1d1080070100a03c1d6e042001c040280f0744c108007000040280f0301d0018000100a03c1d27c0060100a03c1d108000a1c0023c040280f074006000040280f130420018000100a03c1d1080060100a03c0c07442001c040280f074881080070100a03c1d10866001c000100a03c1d1540060000a03c1d1083b0018040280f0881d108007
  | 8, 0, 2 => 0x100a03c1d000486
  | 9, 0, 0 => 0x100a03c1d108006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 34
  | 4 => 54
  | 5 => 64
  | 6 => 74
  | 7 => 84
  | 8 => 74
  | 9 => 64
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe03f8000000000cc0001e00ffc0000003fc0001fffe000ffff800000000001fffe000000000007bfffffe00000
  | 0, 1 => 0xe03ff81ffffc00001e000cc1fb3000003f07efd9f7df00e03f80007803ff01ff81fff0000781f83c078fc1e79e
  | 0, 2 => 0x3f601f7ffc00001e78000e03ff8007ff07efc1e79e0000000000780000018001900003f001e7bfc7efc00000
  | 0, 3 => 0xfc1fbf0000000000018001ff01e3c079e78007f001e01ecc1fb367d97c007e001e01e001fc007e07bfc7f001f800
  | 0, 4 => 0xe0007fe07c000001fffff00e00078007fc07efc1e79e0000007fe000000001e07e0ff003f801f80007e001e01e
  | 0, 5 => 0xfffffffffc0380fe0079efc1e3f079e7bff80fe00000001f807fe003ffff03ff861fc1fbf079e03fc000000000
  | 0, 6 => 0xe03ff81f83c07ef000000ff1f800000000066000001e00003c001e7803ff001e01e00003f781ffffc7ecc1e01e
  | 0, 7 => 0x3e040fffffff000001e78000e03f801e03fc00000078000ffff80007c03ffffe187f00003f001e78000001e07ff
  | 0, 8 => 0x3fe01ffffc78001e01e03e040f8618403ff01e07e0001e0007807b3066cd99659ffffc0000003c07ef01e79e
  | 0, 9 => 0x19807fe067c078c01e79e00ffc078007c0000f00079effffcc87e01bfc7efc1e79ef01830079e633066cc00000
  | 0, 10 => 0x19800000780000fe007fe000033601967c3fff1fff9fcc19bf665f7c03ff000001ecc19b3664067fc0001ff800
  | 0, 11 => 0xffc0000003307efc1e79ef01e00079e7bfc66fc0079e00e00078007ffffffe1e79e000000781f8003ff01ff800
  | 0, 12 => 0xffe03f87e07c3f870fe186100003f601f7c007e01ff81effffff80007f0078c01e61e00ffff87e07c0f810260820
  | 0, 13 => 0xe03f800003307ecc1e01ef01e3f679f7c038001e07fffffff3000003f000fc1e79e001f807fe07c0000fde07f9
  | 0, 14 => 0x1e000780000000cde07f9001f8067c07ffc78f01e79effffff801e7bc078f000000001f8067c07ffffffe1e01e
  | 0, 15 => 0xff00337fffe43c07f001f9ef01e3c079e033066cd99640001fc07fffffffff021f800ff19b3000003fc00fffffff
  | 1, 0 => 0xfc1fbf079e7bf07efc1e7de000033781fff3066cdffe590019806640640380cde07ff00e03ff81fe7fc66cc1e798
  | 1, 1 => 0xff19b37fffe7fc7efe1e79e00e0407860073000cc0000000003f781ffbff80fffffffffffff879e03c000001e780
  | 1, 2 => 0xfffffff81ffc007e001e01fff1e3c7ffff80000f1e07ffff19b3781fe4cf9903ff861ff000000007c0000ff807f9
  | 1, 3 => 0x33e64c99a6980078f01e79e000000601967c3fff01e79e001fb307807ff07ef01e79e000000786187fc78f000000
  | 1, 4 => 0xe040fffffc03fffffffffff00337fff800000cd8065f000033000003fc66cd99659f01fbf079e7c038103e1861
  | 1, 5 => 0x1fbf00007ffc0001e0000f01fbc079e78038001e07e0fc1fbf665967fffffe1f81ff01e3f7f9ffff07efc1e79f
  | 1, 6 => 0xffffff801fffffffffff81fff003f801ffc0000cd80640001fc007e078006601ff81f00ffc0780003c3fffe1e79f
  | 1, 7 => 0xf01e3c0780780078000001e001fc067e07c0000ffff800ff1fb3000003fffffffffe00019800000033066fc0079e
  | 1, 8 => 0x19b3000003ffff03ff8610019b3665967fc660000000cc0033665967fc7efdfffe0cc19b36019673066cc0001e
  | 1, 9 => 0xff1e3f879ffbfc7ffe1ffe0ff1fbf879ffbfc7ef01e79effe000000003fc00ffff81f00ffc0001f83f000019f7c0
  | 1, 10 => 0xff003f87ff83fc7e01fffffff1e3f000003fc00019f7c0fcffbfff9ffc007f019f819ff1ffc07fe780000000079e
  | 1, 11 => 0xff19b37ff967fc7efd9f7dfff00007ffffff066fc1e79eff1fff07fe7bc066c1fff990000007fe067c078f00079e
  | 1, 12 => 0xffffc3ffe18403800fe0061001fbf079e7800660180019fc1fbf001e7bfc7efdffffff01e3c079e603f8103e1860
  | 1, 13 => 0x19b37fffe7c07ef19f79ffc1fbf67df000380ffe000000003c001e7800660199019cc19bf061e7bfc7efdffffe
  | 1, 14 => 0xcc19b3061863c07efc1e79eff1fc07fe187fc7ffe1f800f01e3c7861873066cdffff9001fff87ff800000cde07e0
  | 1, 15 => 0xffffc07ffffccf99320000000e64c80001bfc7fcd9fe59cc19b37e79e7ff8001e001f00ffffffff83c3870e1e781
  | 2, 0 => 0xff1fbf7fffe7fc00fe00000f01ffc07fe7bfc66cd9f7d900e1c0786007c3f8fffe7ff00003fffffffc060f01e79e
  | 2, 1 => 0x1e0007807b3066cdf97f9ff003ff87f87fc78fe1e79e00003f0000033066cd9965f0000007ffffffc7ffd9ffdf
  | 2, 2 => 0xffe64cffff830060f01879eff1ff307e00003ff01ff81fcc1980665967c078f01e79eff1ff37fffe73066cdfffff
  | 2, 3 => 0xcc19b3665fe7fc7f001f800f0003c079e7b3066cdf9659cc19b3064003fc6601ffff9fff9bf800003ff87ffe1fe1
  | 2, 4 => 0xe64c99a69bf07efd807df0f01837861840380ffe07fe0019807e5fe7fc66fe0000000ffc07fe07c30060d81041
  | 2, 5 => 0xcc19b3781f83fffffe007e000f9807fe07ffc78f01e7fef01e3c079e7ff066cd9f7d9ff003f801f803f870fe1801
  | 2, 6 => 0xc019b06658640380fffffffffffc09fe0800000fe000000019807fe0030060cd986590019b3601967fc00fe00780
  | 2, 7 => 0xffe03fffff83fc00fffffe0ff0000001f83fc66cdfffe000e64019a01b3066cdf97ff00ffff801ffffc66ff997f9
  | 2, 8 => 0xe000780004038001e001fffe0007ffffc0380fffffff0ce1c3786107f07efdfffff00e00c98069803870e00001
  | 2, 9 => 0xff00007fff8333e6fff97ff000033781967cc79f01ef9effe6407fff9803ffffff81f00e64c800003fc66fe007e0
  | 2, 10 => 0x1e3367997ffc66cdfffff000000781ffc3f800fe1861ff0033601967ffff01ff81fcc00007fff800000cdfffff
  | 2, 11 => 0xffffffe07c03ff000001fff1fff87fffbc07ff01e79effffffffe000c39832661a6cc1fbf66597c006601ff81f
  | 2, 12 => 0x7807bc3fffe000000000007fe003ff8103fffe0ff00007ff90003ff01fe01f0019b30000640000cd99659
  | 2, 13 => 0xff19bf7fffffff80ffe07ff00003f801f80038001e0000ff00007ffffc000001fffe000ffff80007ffff8fe00000
  | 2, 14 => 0xe67f80001bfc66cdf97f9ff1e3f7ffffc00000d80041ff19b37fe0640f993260826000033601f673066cd9f7df
  | 2, 15 => 0xfc1fbf7fdffc000000007e0fffffff8007f3066cdffff9ff003fe01fe7fc66ff99659f01e3c7ffffc0000001e79e
  | 3, 0 => 0xf0fe3f879e7b3066fdf97ff33e64019a69bf066fd997d9ff1fffe7ffe403870fe1861f000007fff83c078fc00000
  | 3, 1 => 0xcc1ff367f9640078f00001e00ffc07e407c0078019e01fff000066590003ff01ff819ff1ffc079e7b3066cd99659
  | 3, 2 => 0xffffffe7df7ffc060dfffe1fcffbfffdffffc00fe007feff19b3665fe7fc7f001f81e00e64c99a69bfffffe00000
  | 3, 3 => 0xf01e3c07fe7bf000fd9f7dfcc19b300006403ff019f01ffc19b3000003fc7eff9f7ff00183366196730660199019
  | 3, 4 => 0xf01e3f601967f066cdfffd9ff00007fff8430060c0000033e64c81a01b300001f97e000198066407c03ff0199019
  | 3, 5 => 0xe03c781ffc0380ffe07ffff1fc07fffff30660000000ff00330000000000cde07ff001980000000000001fffff
  | 3, 6 => 0xff19bffffffc007e0199019001e00079e7bc3fff000000001e3c07807bc060cdfe7f9ff0000000000cf990266820
  | 3, 7 => 0xfff9bffffffffc7f001f80000ffff80007b0066cc18619cc19b30000033c66cdf9e79f0003c001e7bffffff99659
  | 3, 8 => 0xff1fc067e067fc78f01e79e00e1c3f861840380ffe07ffff00007fff8003810200000cc19b30600600380ffe07e1
  | 3, 9 => 0xff1e3c07fe7b307fcd9965933e64c99a01bfc00f00079eccffff800003fc7ffe007e00fe1c09860833c66cf99679
  | 3, 10 => 0x664067fffffe00000ffe67f801f980380ffe07ff00000000007c3c0001e186000e64000001803ff01ff87f
  | 3, 11 => 0xe040182003fc0001fe7e0ff00007fff803c000e00060ff19b36659640f8102669a6000033001863fc66cd9fe59
  | 3, 12 => 0x33e64c99a683fc7fcd99659ff1fbf6659640000f00001e00e64c80007c0000cd80659f0fe3c9f9efbc000f000780
  | 3, 13 => 0xe00018001bfffffe00000fc19b3079e00007801ff81effffff80007c03fffe00000000000780067c066019f799
  | 3, 14 => 0xf3fe7c879e78007efd9f7df03e040800000039933fffffffffffffffe403fffe0001f0fe1c3f8618003990000000
  | 3, 15 => 0xfffc7ffe7f33ffff9965fccfff37ff97fffffffffffff0fffffffffc0066cc0000033e64c81861bc3f9f21e79e
  | 4, 0 => 0xff1fc07fff83fc7801ffffe00ffc07ffffffffffff97fff01e00078003ffffcdfffff00000019a69bc3f8ffe07ff
  | 4, 1 => 0x7fe07c03ff01ffffff0e03fff9ffc007f001f800f0fe3c7f9e7ffffffffe7fff01e3c7ffe7bfc78f1fffe0
  | 4, 2 => 0x380cde065f00fe007f807fffffffffffffffe3ffffffffc00001f80033000c800683c00001fe7e0
  | 4, 3 => 0x3c781ff8000001e0000001fc00000000380000000000e03f80007c3f870e00000ccf9bfe6596733ffcc00000
  | 4, 4 => 0xccffffffffff33e6cdf965ffffffffffffbfffffffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x55eabfd015d557aaffea7ffaaffd5556057fe55abfffeaffffffd575d7fe55abfffea006a956a8a7fffffff55d75
  | 0, 1 => 0x55eabffa9ffffe55abfffeaec7fb7455157f1fefdbf7df55eabffa9ffeabff55ffa9fff956affffabd1fafdbe7df
  | 0, 2 => 0x55eabffa9ffffe55abfffea55eabffa9ffff1fefdbf7df004a142a8a7800a2458821955eabffa9fffffffff55d75
  | 0, 3 => 0xfc7fbf45555401aa55aa29ff05e3c2f9e7aa9ff55bfa9fec7fb76fdb7eabff55ffa9faa7fd56fea7ea8550015800
  | 0, 4 => 0xaaffd57fea7c000000aa28a00ea957a8a7ff1fefdbf7dfaa95407fea295600abea7ea55002a801582a1fe55bf29f
  | 0, 5 => 0xfffffffffffd57aaffea7fffc7fbf6fdf7fffffff55d75aaffd57fea7ea8550015800fc7fbf6fdf7ffe55ab55d60
  | 0, 6 => 0x55eabffa9fffe1fef515515ffffffd575d6abff55ffa9f55eabffa9ffeabff55ffa9f55eabffa9ffffffffffffff
  | 0, 7 => 0x38040baaaabf054a9bf7ca55eabffa9ffffe55abfffea006a9500005401aa5400015546abf6a9f7d57aaffea7ff
  | 0, 8 => 0x556abfea9fffff7dfbffffe038040902083fffffffffffa05e142f8a7b30e6cd99659ffffffd575d7e1fef5bf79f
  | 0, 9 => 0xaabdd17fea6fc178f0be79eaaffd57fea7d4128f0aa79eaa5744056013ffffffffffff01c382f9e6b30e6cd11451
  | 0, 10 => 0x887b956eca7d5528faaa7fe4428b3621967ebfff5fff9fdc7bbf6edf7eabff55ffa9fcc39b3665967fe55abfffea
  | 0, 11 => 0xffffffd575d7f1fefdbf7dff05e3c2f9e7bfffffffffffaaffd57fea7ffffffffffffff956affffaaabff55ffa9f
  | 0, 12 => 0xaa7fd50560543e870f41861546abf6a9f7eabff55ffa9f006a950000578178d0be69e006a950000540e010240820
  | 0, 13 => 0xffffffd575d7b1feddbf6dff47ebf6f9f7d57aaffea7ffffffffd575d7f1fefdbf7dfaaffd57fea7d57aaffea7ff
  | 0, 14 => 0xa05e142f8a7956a2efea7fbaaffd57fea7fff7dfbffffeffffffffffffc178f014514a87f956fca7ffffffffffff
  | 0, 15 => 0xffbdfbffffed692df0abf9ef05e3c2f9e7b30e6cd996590000002a8a2aa8550015800ffbdfbd575c55400aaaa7ea
  | 1, 0 => 0xfdffbfffdffff1fefdbf7df55eabffa9fffbaf7cdffedb88399166486557aaffea7ff55eabffa9ffffef7efffffb
  | 1, 1 => 0xffbdfbffffeff5feffbf7ff02804010200330e6cd1145155eabffa9ffffffffffffffffffffffffffc050a0be78a
  | 1, 2 => 0xfffffffffffe81fa54be29fffdf7efffff957aaffea7ffffbdfbffffec8e110244820ff956ad5758154a2ef88779
  | 1, 3 => 0x33c64c99a69bc178f0be79e4428b3621967ebfff5fff9fa07e952f8a7ff1fefdbf7df000000000003ff7dfb55d74
  | 1, 4 => 0x2a8a2801aa54aa29fffbdfbffffed11aaddaa6df4428b3401147fef7efddf79f07ebd2f9e7c00000000000
  | 1, 5 => 0x6a95000057fe55abfffeafafffd7ffe7d57aaffea7fffc7fbf675d76a9ff5415815f5febfff9ffff1fefdbf7df
  | 1, 6 => 0x556abf8015d7fffffffffff55002a80158110a2cd88659aa5f542fea7aabff55ffa9faaffd57fea7fc1faf4be79f
  | 1, 7 => 0xf05e3c2f9e7a817850be29eaa7fd56fea7eaa5501ffa8affffffd575d7fffffffffffaabdd155604771eefdbb7df
  | 1, 8 => 0xcc39b3445146ae550255820cc39b3665967fef7ef55d71cc39b3665967fffffffffffcc39b366596731eeddbb6df
  | 1, 9 => 0xf55e3eaf9ffbfc55aa15d60fd7fbfefdffffffffffffffffffffd575d55400aaaa7eaaaffd5556057f054a9bf7ca
  | 1, 10 => 0x55002a801583fffffffffffffffffd575d7fe55abfffeafdffbfffdffea8f7459da19fa5f7c2ffe794128f0aa79e
  | 1, 11 => 0xffbdfbffffeffffffffffff0000002a8a2bf1fefdbf7dffe7fff6fff7feaf7e5fff9baabdd17fea6fc178f0be79e
  | 1, 12 => 0xafb5c3d5618416820f40061fc7fbf6fdf7e20e64599219fc7fbf6fdf7fffffffffffff05e3c2f9e783e050b41860
  | 1, 13 => 0xffbdfbffffefe1fef5bf79ffc7fbf6fdf7d57aaffea7ff55ca3efa9ffaaaf745dda19dc7bbf6edf7ffffffffffff
  | 1, 14 => 0xcc39b3665967c1faf4be79faa1540056002a8550015800f05e3c051453fef7efffffbff156a85758156a2efea7fb
  | 1, 15 => 0xfffffffffffccf193244924004204000013b8f7cd9de59cc39b366596403aa55ea29f006a952a8a7fc0d2a4be78b
  | 2, 0 => 0xfffffffffffd5400aa00560fa5f7c2ffe7bfef7efffffb0aa1c1506007d7fafffe7ff0000002a8a2bc178f0be79e
  | 2, 1 => 0xaadf547fea7b76e6effb7fb55002a801583d578fabe7fe546abf40155730e6cd996590000002a8a2bf9fffdbffdf
  | 2, 2 => 0xffd76effffbb4168f0ba79eee3df3457146abff55ffa9fcc39b3665967eb7df1fff9effbdfbffffef30e6cdbb6db
  | 2, 3 => 0xcc39b3665966a8550015800f05e3c2f9e7b32e6cdfb6dbcc39b3445147fef7efffffbffffffd575d57e87af41d61
  | 2, 4 => 0x420408821bf1fefdbf7df0fa1c3d0618557aaffea7ffddb9bbfedfef74e6ef11571aaffd57fea7c30860d01041
  | 2, 5 => 0xddb9bbfedfefffffff55d75aaffd57fea7fd578fabe7fef05e3c2f9e7bf0f6edbf7db55002a8015803e870f41861
  | 2, 6 => 0xc839b1665867fffffffffffab954095608000000000000aabdd17fea6f10e2cd986594428b36219655400aa00560
  | 2, 7 => 0xfffffffffffffe55abfffea55002a801583fef7efffffb22c64419a21b30e6cdbb6db006a9500005774e6ef99779
  | 2, 8 => 0xa08150000557aaffea7fffffffffffffd57aaffea7ff0ea1c3506107f1fefdbf7df11c20c98869800820400001
  | 2, 9 => 0xff956affffab77eefffb7ff44a8b37a9b6fc979f0bef9effd76effffbbfffffffffff00420400001374e6ef11571
  | 2, 10 => 0xe47eb76f9b7ffef7efffffb0000002a8a283e870f41861ffbdfbf77de7fffffffffffff956affffa910a2cdaa6db
  | 2, 11 => 0xaaffd57fea7c01aa5400015ff5f7eaffffbc178f0be79efffffffffffcc71832661a6cc7bb766597620e645bb29b
  | 2, 12 => 0xa05e142f8a7bffffff55d75ff956affffabfe55abfffeaff956affffaaabff55ffa9f00289100004510a2cd88659
  | 2, 13 => 0xfffffffffffd57aaffea7ff55002a80158003aa55ea29fff956affffa8000000aa28a006a95000057ffffff55d75
  | 2, 14 => 0x4204000013fef7efffffbfffffffffffc10820d00041ffbdfbffffec0f0912408245428bb6a9f6f30e6cdbb6db
  | 2, 15 => 0xfdffbfffdffc00000000000ffffffffffff30e6cdbb6db5528bbe21de774e6ef99779f05e3c2f9e78000000aa28a
  | 3, 0 => 0xf5febfff9fff77eefffb7ff33c64c99a69b70e6ed99759ff3dfbe77de400820400001ff956affffabd1fafd14555
  | 3, 1 => 0xee3df367796401285000014aaffd57fea7e81fa55be29fff956af77da2abff55ffa9ffa5f7c2ffe7b76e6efd9779
  | 3, 2 => 0xfffffffffffffed7affffebfdffbfffdffd5528faaa7fedd39bbe65de6a97d50bfa9e33c64c99a69bffffff55d75
  | 3, 3 => 0xf05e3c2f9e7bf1fefdbf7dfcc39b3445146abff55ffa9ffc3dbb455547f5feffbf7ffc438b366196620e64599219
  | 3, 4 => 0xf47ebf671d77faf7edfffdbff956affffa830860d010412246440120137644abfb7ea887b956eca7eabff55dda1d
  | 3, 5 => 0x55eabffa9ffd57aaffea7ffaa15402fea2b30e6cd11451ffbdfbd575c510a2cdaa6db883991444044000000aa28a
  | 3, 6 => 0xdd39bbeedfeea1fe559d21da05e142f8a7bebfff555d15a05e142f8a7bd6f2effe7fb0000000000008e110244820
  | 3, 7 => 0xfffffffffffea8550015800006a9500005700e2c498619ddb9bbd455c73ee7cfd9e79504a3c2a9e7bffffffddf7d
  | 3, 8 => 0xaa3dd1676867c178f0be79e0fa1c3d06187fffffffffffff956affffa800000000000cc39b36659655682af40561
  | 3, 9 => 0xfa5f7c2ffe7b30e6cd9965933c64c99a69bff7dfbffffeffffffd575d55400aa005600b814090608334e6cf99679
  | 3, 10 => 0x883991664867ffffff55d7555422e80159157aaffea7ff0000000000003e050b41860004204000012abff55ffa9f
  | 3, 11 => 0x28040102003fe55abfffeaff956affffa814000a00060cc39b36659640e0102628a24428b3621967b8f7cd9de59
  | 3, 12 => 0x33c64c99a69bb8f7cd9de59fffffff77df54128f0aa79e00420400001156a2efc8779f1de3cbf9ef94000a000500
  | 3, 13 => 0xc20418821bffffff55d75fc3dbb6fdf6eab7d51ffa9effffffd575d401aa540001500a8917a8a6fe0f6e5bf79b
  | 3, 14 => 0xf3de7cbfbefbf1fefdbf7df038040902080010810aa28efffffffffffc01aa54000150fa1c3d061848b191044804
  | 3, 15 => 0xfafffd7ffe7f31eedd9965deefff77ffb7fffffffffffffffffffffffc00a2440001133c64c99a69bc178f0be79e
  | 4, 0 => 0xff956affffabff7dfbffffefffffffffffffffffffffffa01400050003fffffffffff00000008820bd7fafffe7ff
  | 4, 1 => 0x2a8a2aabff55ffa9ff5febfff9ffea8550015800f0febd7f9e7fffffffffffffadf7c7ffe7bff7dfbffffe
  | 4, 2 => 0x55802ad0158113aaddea6dfa0fe957f8a7fffffffffffffffffffffffea8550015800110008800483d650abfe7ea
  | 4, 3 => 0x55ca3efa9ff8020001ea28a00000000000003aa5540015006a950000543e870f41861ddfbbff65df7bbffdd55c55
  | 4, 4 => 0xffffffffffff33eeddfb6dffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 46 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 46 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 548 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 548 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 548 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 548 then wireAt i else 0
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
  | 5 => 4
  | 6 => 287
  | 7 => 178
  | 8 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xdc0b398080dbbeb8409c718b08fd1dd9
  | 6, 0 => 0x2a91b45b297bd6b4291c484a289f2e8328041d54278e7cef277de4fe272458ed26f2a1b626edf4882522201a24989eb5212be21e205897a020203355201c171f1fb8ee091f21ef9a1ec496541ea163201dac79111cd1b23f1cb96e931bf6e47d1ba8cc191ab4746418a6fbb817e5056c1788ab8a1751932d15e82b8514dd8ee2148b7999145d3e5b1453a0941368e6a612d75a82125e6866115a4a80112c8f591032806d0fe71e290efd0e790d95d6680c2bf1980ba175330a30f97c0a171a0f098005bf08fd1dd908c95f30087858d1083a831907739f5c07095dab06d6224f06af378406381e050599f577055be6bc05250bde03f5c7cd00990bd900036e50
  | 6, 1 => 0x4dfa09174cc57cfd4b4ae3804b0f7bc04ae1302c48fa656b48c6e59e48496737481a6ab54819b5bd45f20a7e458f70284404dc4b43c44d2d439962c1431e3bb8431cf3b942a9adc1425eb7694111b05d403457703fa36d793fa0323a3f5839ec3e8c711f3e622d363db772c03cf7e42b3c202b243af902df3af24f133a124cf039e4fd5539cdd026399b77f33905828c38fd825538abe25e3895e29037e409df371c40793716539d36c721f2362a0dbf362761d6354893bd339fc7b532bbf15f31c799aa30b932583041e845301706bc300602c32fc6e3622f2d86492dd847892db484a52d33d1f82c3c2ef52bcd0f552bb0dd5b2b860c102b0c78412adad744
  | 6, 2 => 0x7a1e2e1f79b43589799a1490796ac8de77f514ce74ea75e273d957cf73afca8a739f5dad7373bd03734cf02e722834796f97aa356f5f33a06e656b996e1c9d176d9d2e456c0bc6936b9a22526b8fccd76b537dc56ac9a014697eb2c26970d22166dabf45664049f565670bb2654ae14264e2f22364e08fe4647d0e3a63a68497633f1bc46331371362b20a18620bcf5861c9809d60d528e8607113975ebc9a965d8d42165d4e36415c5772a55c3c4ba95b9286915b5582855b3626665a7214df5a6d5b6b5a504900595bf14b58568aba56f1591456aae16c55eb6aa55548aee3554704ae53f92c9852f4c2e4521cd300517146764f3e79534f3a74824f22d490
  | 6, 3 => 0xc93ac147c22de7fabcb1650dbc55518fbb29c7d0ba9cdd76ba12d2b8b75a4d25b55f7cfeb4287022b37edee2b3061d1ab1f9aa30b0f78795af323b86ae60252fae50137bae4bcb92a98cc057a86ad086a42acc9ca42679bda3e62ca6a36c82a6a1488d2aa0d45d679e5110449e0c77539c72aa449c3c45df99f730c1998fa11098edd79497986bb496a45882965d454795073f6094b218dc9417dd2194031d39936c464f931a93be9302295d92263c098f5429168eb779878e33d09b8bb20f228b827acd8b814d1c8b0973fd885d0f0784c7890083f3ee3e83d3314b833400de80de744d7ff556377ea131737dacd9be7d0f120e7bbb9a387ac742837a4e55d6
  | 6, 4 => 0xfc8db625fb2b5d0dfa99f3e6fa465148fa15da57f9bb6520f832fa7df5e09760f3ef82caf21d5fb3f16d60a1ef188b4ceeaafaf7edf9ddc2ea5dfd7ce9dcbec8e61b7a71e544a740e34abd51df0605d7de0fa0c1da12bee7d9ff7ed1d6e96ff8d4cce91cd4ccd2b4d0e9a0e3cc6704b5cb5cf5f3cb1180a7ca93b5f9
  | 7, 0 => 0x4cccdad34c8d83924b992bdd49fe200c486f17d848162d0445634a5d44af196a427b9ebf418bafcc41600f223f93e2033e3845023ab14e073a12782f397c1ef63576ec293482947433352a4932c7f46631c799aa317a3987314f4f272e0ebae82ca8ecb52ba53df42a91b45b287b75b5283c9b1f27c82ae42748436a26730b352630013825f99cd32335010222ba1db9227ca27620fec7bd1ec8bef21ec496541eac91451d70e6021d0f26af1c7df5d01bd630c31a00f7961940d2541937359f19181ea5188433c316cfa2cf16590c3d14da073c0f6b1cae0ea25c1e0c79c2e70ae4364a0858044206d6224f06381e0505e26ce30410101902d86edd01e41728
  | 7, 1 => 0xa2b93b3ba0ad7f65a097e203a0979bd29ee7c57e9d8aec769d79396c9c90aff19a5356d4991eaa6698fdd2c6962fb24494f7694f90b299f98fe17c3b8f7fbbff8ec1bec28dcd670d8db77acb8c3875ca87ff24d784574ada83d3314b83944a5282e0e511816b31017e6092157dacd9be7d25e6bd7cea3efe7966d56678344e507779127676aee36975fb56c772e6ee5470bb16b36f34df496edd27e56e9734406c3d62636b99920d6b8fccd767035e4965a2069863e3779e6237e4036158986e60d528e86055de8d60128e285f6186d85e6360a25bdbba5e5ae762a959cd1438595bf14b5899568b5769c972557abcb1551a4ce752439cf94db619184d18717a
  | 7, 2 => 0xffbd837ff8c72963f832fa7df821172af3e5eef2ee22d52decc0d984ecb0e873eac77145e8e0e979e47d4bd0e1f8dbbee136a523e049d22adf0605d7de436b17d4ccd2b4ce6c705ecd225206cc6704b5cb1180a7c6278140c61f4c9cc5a945c4c46e4ae3c43353a3c3f8c224c1dbd4e9c19369e0c12f2195bfbc8cbbbf90d5a9bf1e7a2ebea78875bd6f92d9bbfa8f1fbbe62fe1bad38a33ba12d2b8b8a857b9b7d64162b37edee2b1d349e6ade6afabacf257f6ac4e87a0a98cc057a874a1b3a5f907d3a3443e13
  | 8, 0 => 0xce6c705eacf257f68dcd670d4b992bdd2748436a
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x121000a100021000e1008010006100000014010000000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x10
  | 6, 0 => 0x52423001022323024020023000102200
  | 6, 1 => 0x282501412225201007024522622224
  | 6, 2 => 0x26222724522302010500028720223126
  | 6, 3 => 0x785270022200460827025222064002
  | 6, 4 => 0x6222043200732022101222822022025
  | 6, 5 => 0x54520222058622042010500002303202
  | 6, 6 => 0x20808462322002261072120060102220
  | 6, 7 => 0x25260205620122220202020048678802
  | 6, 8 => 0x2080820885602526262062205020805
  | 7, 0 => 0x800200225020272004200063000822
  | 7, 1 => 0x21000008205607002222020232001003
  | 7, 2 => 0x200430620222030202022200020006
  | 7, 3 => 0x50000822000202001062000520202020
  | 7, 4 => 0x20205880200020054022021020000
  | 7, 5 => 0x60202200020020000
  | 8, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_122 roots_122 7 s ws hint
  | 1 => checkCutEntry dom_121 roots_121 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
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
private theorem z4_48 : ∀ i, 48 ≤ i → i < 60 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 12 48 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 60 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 z4_48))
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
private theorem z5_384 : ∀ i, 384 ≤ i → i < 400 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_400 : ∀ i, 400 ≤ i → i < 416 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_416 : ∀ i, 416 ≤ i → i < 427 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 416 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 427 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split (range_split z5_144 z5_160) (range_split z5_176 z5_192)))) (range_split (range_split (range_split z5_208 (range_split z5_224 z5_240)) (range_split (range_split z5_256 z5_272) (range_split z5_288 z5_304))) (range_split (range_split z5_320 (range_split z5_336 z5_352)) (range_split (range_split z5_368 z5_384) (range_split z5_400 z5_416)))))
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
private theorem z6_352 : ∀ i, 352 ≤ i → i < 368 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_368 : ∀ i, 368 ≤ i → i < 384 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_384 : ∀ i, 384 ≤ i → i < 400 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_400 : ∀ i, 400 ≤ i → i < 416 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_416 : ∀ i, 416 ≤ i → i < 432 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_432 : ∀ i, 432 ≤ i → i < 448 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_448 : ∀ i, 448 ≤ i → i < 464 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_464 : ∀ i, 464 ≤ i → i < 480 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_480 : ∀ i, 480 ≤ i → i < 496 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_496 : ∀ i, 496 ≤ i → i < 512 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_512 : ∀ i, 512 ≤ i → i < 528 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_528 : ∀ i, 528 ≤ i → i < 544 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_544 : ∀ i, 544 ≤ i → i < 560 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_560 : ∀ i, 560 ≤ i → i < 576 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_576 : ∀ i, 576 ≤ i → i < 592 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_592 : ∀ i, 592 ≤ i → i < 608 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_608 : ∀ i, 608 ≤ i → i < 624 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_624 : ∀ i, 624 ≤ i → i < 640 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_640 : ∀ i, 640 ≤ i → i < 656 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_656 : ∀ i, 656 ≤ i → i < 672 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_672 : ∀ i, 672 ≤ i → i < 688 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_688 : ∀ i, 688 ≤ i → i < 704 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_704 : ∀ i, 704 ≤ i → i < 720 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_720 : ∀ i, 720 ≤ i → i < 736 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_736 : ∀ i, 736 ≤ i → i < 752 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_752 : ∀ i, 752 ≤ i → i < 768 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_768 : ∀ i, 768 ≤ i → i < 784 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_784 : ∀ i, 784 ≤ i → i < 800 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_800 : ∀ i, 800 ≤ i → i < 816 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_816 : ∀ i, 816 ≤ i → i < 832 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_832 : ∀ i, 832 ≤ i → i < 848 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_848 : ∀ i, 848 ≤ i → i < 864 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_864 : ∀ i, 864 ≤ i → i < 880 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_880 : ∀ i, 880 ≤ i → i < 896 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_896 : ∀ i, 896 ≤ i → i < 912 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_912 : ∀ i, 912 ≤ i → i < 928 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_928 : ∀ i, 928 ≤ i → i < 944 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_944 : ∀ i, 944 ≤ i → i < 960 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_960 : ∀ i, 960 ≤ i → i < 976 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_976 : ∀ i, 976 ≤ i → i < 992 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_992 : ∀ i, 992 ≤ i → i < 1008 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1120 : ∀ i, 1120 ≤ i → i < 1127 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 1120 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1127 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 (range_split z6_240 z6_256))))) (range_split (range_split (range_split (range_split z6_272 z6_288) (range_split z6_304 z6_320)) (range_split (range_split z6_336 z6_352) (range_split z6_368 (range_split z6_384 z6_400)))) (range_split (range_split (range_split z6_416 z6_432) (range_split z6_448 z6_464)) (range_split (range_split z6_480 z6_496) (range_split z6_512 (range_split z6_528 z6_544)))))) (range_split (range_split (range_split (range_split (range_split z6_560 z6_576) (range_split z6_592 z6_608)) (range_split (range_split z6_624 z6_640) (range_split z6_656 (range_split z6_672 z6_688)))) (range_split (range_split (range_split z6_704 z6_720) (range_split z6_736 z6_752)) (range_split (range_split z6_768 z6_784) (range_split z6_800 (range_split z6_816 z6_832))))) (range_split (range_split (range_split (range_split z6_848 z6_864) (range_split z6_880 z6_896)) (range_split (range_split z6_912 z6_928) (range_split z6_944 (range_split z6_960 z6_976)))) (range_split (range_split (range_split z6_992 z6_1008) (range_split z6_1024 z6_1040)) (range_split (range_split z6_1056 z6_1072) (range_split z6_1088 (range_split z6_1104 z6_1120)))))))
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
private theorem z7_528 : ∀ i, 528 ≤ i → i < 533 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 528 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 533 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 (range_split z7_240 z7_256))))) (range_split (range_split (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320)) (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384))) (range_split (range_split (range_split z7_400 z7_416) (range_split z7_432 z7_448)) (range_split (range_split z7_464 z7_480) (range_split z7_496 (range_split z7_512 z7_528))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 33 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 32 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 33 → Z 8 i = true := (range_split z8_0 (range_split z8_16 z8_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 9) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) : Bool :=
  scr dom_123 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_123 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_123 roots_123 goal_123 10 := by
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

theorem low_123 : Lower dom_123 roots_123 goal_123 10 := S_123.noCircuit

theorem low_127 : Lower dom_127 roots_127 goal_127 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 48, 52)] (by decide +kernel) (by decide +kernel) low_123

def target (x : Fin 7 → Bool) : Bool := (340282346717139185692507787347430998016 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 6]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [4, 3]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [12, 1]⟩, ⟨.and, [10, 13]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [16, 11]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_112806__k11_aux

theorem PEqualNP.Outside.V_meta_112806__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282346717139185692507787347430998016 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282346717139185692507787347430998016 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_112806__k11_aux.upper, PEqualNP.Outside.V_meta_112806__k11_aux.lower⟩
