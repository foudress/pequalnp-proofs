import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_99689__k11_aux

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

def dom_79 : Nat := 0xffff000000000000ffff
def goal_79 : Nat := 0xff88ff88ff88ff88c000c000c000c000ff88ff88ff88ff88c000c000c000c000
def roots_79 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xffa8ff88ffa8ff88e0a0c000e0a0c000ffa8ff88ffa8ff88e0a0c000e0a0c000
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xffffffffff88ff88c000c000c000c000ffffffffff88ff88c000c000c000c000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xffffffffa8a88888ffff0000a0a00000ffffffffa8a88888ffff0000a0a00000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffffffa8ff88ffffc000e0a0c000ffffffffffa8ff88ffffc000e0a0c000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_79
def pairsG : List (Nat × Nat) := [(3, 67), (6, 14), (7, 15), (7, 71), (8, 72), (9, 73), (10, 14), (10, 74), (11, 15), (11, 75), (12, 14), (12, 76), (13, 15), (13, 77), (64, 72), (65, 67), (65, 73), (66, 67), (66, 74), (68, 76), (69, 71), (69, 77), (70, 71), (70, 78)]
def r1sG : List Nat := [3, 6, 7, 7, 8, 9, 10, 10, 11, 11, 12, 12, 13, 13, 64, 65, 65, 66, 66, 68, 69, 69, 70, 70]
def r2sG : List Nat := [67, 14, 15, 71, 72, 73, 14, 74, 15, 75, 14, 76, 15, 77, 72, 67, 73, 67, 74, 76, 71, 77, 71, 78]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [75913668791880, 14324877969422, 75896586127427]
def xsM : List Nat := roots_79.map (· &&& dom_79)
def goalM : Nat := goal_79 &&& dom_79
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x8d990af8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000000000ff00f0f0000000000000f0f0cccc000000000000ccccaaaa000000000000aaaaffff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 80 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3ff0f83c0ec603cf31b32dffc000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xad7ff6f83d4ed697cf73b32dffeab9
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_79 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_79 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_79 == dom_79) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_79 goalM u ys) : RunD dom_79 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_79 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_79 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_79 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_79 roots_79 goal_79 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_79 goal_79 := by
    have h0 : isConstB dom_79 goal_79 = false := by decide +kernel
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

end S_79

theorem low_79 : Lower dom_79 roots_79 goal_79 6 := S_79.noCircuit

namespace S_95
def pairsG : List (Nat × Nat) := [(3, 67), (5, 21), (6, 14), (7, 15), (7, 23), (7, 71), (8, 72), (9, 73), (10, 14), (10, 74), (11, 15), (11, 75), (12, 14), (12, 76), (13, 15), (13, 29), (13, 77), (17, 21), (19, 23), (19, 83), (20, 21), (22, 23), (22, 30), (24, 88), (25, 29), (25, 89), (26, 30), (26, 90), (27, 31), (27, 91), (28, 29), (28, 30), (28, 92), (64, 72), (65, 67), (65, 73), (66, 67), (66, 74), (68, 76), (69, 71), (69, 77), (69, 85), (70, 71), (70, 78), (80, 88), (81, 83), (81, 85), (81, 89), (82, 83), (82, 90), (84, 85), (84, 92), (86, 87), (86, 94)]
def r1sG : List Nat := [3, 5, 6, 7, 7, 7, 8, 9, 10, 10, 11, 11, 12, 12, 13, 13, 13, 17, 19, 19, 20, 22, 22, 24, 25, 25, 26, 26, 27, 27, 28, 28, 28, 64, 65, 65, 66, 66, 68, 69, 69, 69, 70, 70, 80, 81, 81, 81, 82, 82, 84, 84, 86, 86]
def r2sG : List Nat := [67, 21, 14, 15, 23, 71, 72, 73, 14, 74, 15, 75, 14, 76, 15, 29, 77, 21, 23, 83, 21, 23, 30, 88, 29, 89, 30, 90, 31, 91, 29, 30, 92, 72, 67, 73, 67, 74, 76, 71, 77, 85, 71, 78, 88, 83, 85, 89, 83, 90, 85, 92, 87, 94]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [75922258726472, 94675324454926, 94674435262531, 14410978628878]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 6 => 3
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xfe90c564755dd7702045feb6
  | 7, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000f0f0f0f000ff00ff0000000000ff00ffffff000000000000ffff0000ff00ff0000000000ff00ff00cccccccc00000000ccccccccaaaaaaaa00000000aaaaaaaa0f0f0f0f000000000f0f0f0fffffffff0000000000000000
  | 0, 1 => 0x333333330000000033333333
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x547280657326065432106
  | 7, 0, 0 => 0x5473206
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 96 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf03f0701c7c0fbffffe007e003fffc007fff8000000001ff81ffc0cc30c0f1b03cf40e38c330fccbb0fc0f8fe383f07ffffe00000000
  | 0, 1 => 0xcf3cfc393f0c2
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf13f0755dfd4f956694003e0033ffc807fffa004aa996bffc1ffccccb2d2f1b17cf55e79c733fccbb0ec0f8aa202b07fffff2a892ae1
  | 0, 1 => 0xcd34b4393a0c2
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xdc0183aab6d73b3028ca70c6
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_79 roots_79 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_95 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_79 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_95 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_95 == dom_95) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_95 goalM u ys) : RunD dom_95 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_95 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 3 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 0 = true)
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
  scr dom_95 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_95 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_95 roots_95 goal_95 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_95 goal_95 := by
    have h0 : isConstB dom_95 goal_95 = false := by decide +kernel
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

end S_95

theorem low_95 : Lower dom_95 roots_95 goal_95 8 := S_95.noCircuit

theorem low_111 : Lower dom_111 roots_111 goal_111 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffff000000000000ffff00000000, 64, 96)] (by decide +kernel) (by decide +kernel) low_79

namespace S_119
def pairsG : List (Nat × Nat) := [(3, 67), (5, 21), (7, 23), (7, 71), (16, 48), (17, 21), (17, 49), (18, 50), (19, 23), (19, 51), (19, 83), (20, 21), (20, 52), (22, 23), (22, 54), (32, 48), (32, 96), (33, 49), (33, 97), (34, 50), (34, 98), (35, 51), (35, 99), (36, 52), (36, 100), (37, 53), (37, 101), (38, 54), (38, 102), (39, 55), (39, 103), (64, 96), (65, 67), (65, 97), (66, 67), (66, 98), (68, 100), (69, 71), (69, 85), (69, 101), (70, 71), (70, 102), (80, 112), (81, 83), (81, 85), (81, 113), (82, 83), (82, 114), (84, 85), (84, 116), (86, 87), (86, 118)]
def r1sG : List Nat := [3, 5, 7, 7, 16, 17, 17, 18, 19, 19, 19, 20, 20, 22, 22, 32, 32, 33, 33, 34, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 64, 65, 65, 66, 66, 68, 69, 69, 69, 70, 70, 80, 81, 81, 81, 82, 82, 84, 84, 86, 86]
def r2sG : List Nat := [67, 21, 23, 71, 48, 21, 49, 50, 23, 51, 83, 21, 52, 23, 54, 48, 96, 49, 97, 50, 98, 51, 99, 52, 100, 53, 101, 54, 102, 55, 103, 96, 67, 97, 67, 98, 100, 71, 85, 101, 71, 102, 112, 83, 85, 113, 83, 114, 85, 116, 87, 118]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [94726662742064, 94725826883680, 21059383681072]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff0000000000ff00ff00000000ff000000ff000000ff000000ff0000f000f000f000f000f000f000f000f0cc00cc00cc00cc00cc00cc00cc00ccaa00aa00aa00aa00aa00aa00aa00aaff00ff00ff00ff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0x7fff8000ffc0000007ff0f03f07f80780ecc30c7878678d038e36666076ffffff80000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xaa69affffd2d0ffc402aaafff6f13f07f80792eccb2d7878678d579e766662f6ffffffd5550409
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_119 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_119 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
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

namespace S_127
def pairsG : List (Nat × Nat) := [(3, 67), (5, 21), (6, 14), (7, 15), (7, 23), (7, 71), (8, 72), (9, 73), (10, 14), (10, 74), (11, 15), (11, 75), (12, 14), (12, 76), (13, 15), (13, 29), (13, 77), (16, 48), (17, 21), (17, 49), (18, 50), (19, 23), (19, 51), (19, 83), (20, 21), (20, 52), (22, 23), (22, 30), (22, 54), (24, 56), (24, 88), (25, 29), (25, 57), (25, 89), (26, 30), (26, 58), (26, 90), (27, 31), (27, 59), (27, 91), (28, 29), (28, 30), (28, 60), (28, 92), (32, 48), (32, 96), (33, 49), (33, 97), (34, 50), (34, 98), (35, 51), (35, 99), (36, 52), (36, 100), (37, 53), (37, 101), (38, 46), (38, 54), (38, 102), (39, 47), (39, 55), (39, 103), (40, 56), (40, 104), (41, 57), (41, 105), (42, 46), (42, 58), (42, 106), (43, 47), (43, 59), (43, 107), (44, 46), (44, 60), (44, 108), (45, 47), (45, 61), (45, 109), (64, 72), (64, 96), (65, 67), (65, 73), (65, 97), (66, 67), (66, 74), (66, 98), (68, 76), (68, 100), (69, 71), (69, 77), (69, 85), (69, 101), (70, 71), (70, 78), (70, 102), (80, 88), (80, 112), (81, 83), (81, 85), (81, 89), (81, 113), (82, 83), (82, 90), (82, 114), (84, 85), (84, 92), (84, 116), (86, 87), (86, 94), (86, 118)]
def r1sG : List Nat := [3, 5, 6, 7, 7, 7, 8, 9, 10, 10, 11, 11, 12, 12, 13, 13, 13, 16, 17, 17, 18, 19, 19, 19, 20, 20, 22, 22, 22, 24, 24, 25, 25, 25, 26, 26, 26, 27, 27, 27, 28, 28, 28, 28, 32, 32, 33, 33, 34, 34, 35, 35, 36, 36, 37, 37, 38, 38, 38, 39, 39, 39, 40, 40, 41, 41, 42, 42, 42, 43, 43, 43, 44, 44, 44, 45, 45, 45, 64, 64, 65, 65, 65, 66, 66, 66, 68, 68, 69, 69, 69, 69, 70, 70, 70, 80, 80, 81, 81, 81, 81, 82, 82, 82, 84, 84, 84, 86, 86, 86]
def r2sG : List Nat := [67, 21, 14, 15, 23, 71, 72, 73, 14, 74, 15, 75, 14, 76, 15, 29, 77, 48, 21, 49, 50, 23, 51, 83, 21, 52, 23, 30, 54, 56, 88, 29, 57, 89, 30, 58, 90, 31, 59, 91, 29, 30, 60, 92, 48, 96, 49, 97, 50, 98, 51, 99, 52, 100, 53, 101, 46, 54, 102, 47, 55, 103, 56, 104, 57, 105, 46, 58, 106, 47, 59, 107, 46, 60, 108, 47, 61, 109, 72, 96, 67, 73, 97, 67, 74, 98, 76, 100, 71, 77, 85, 101, 71, 78, 102, 88, 112, 83, 85, 89, 113, 83, 90, 114, 85, 92, 116, 87, 94, 118]
def mpG : Nat := 0x3fffffffffffffffffffffffffff
def pool6G : List Nat := [89245583159392, 76236140645959, 42997639950357, 94751928770632, 41877094359344, 42998277949454, 94674435262531, 76034561951811, 30899358078222, 42998081590576, 49646689011726, 49595350717710, 75914204307528, 94725961101408, 89220514668592, 94726867071072, 41894274995504, 31156348018760]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 6 => 70
  | 7 => 666
  | 8 => 773
  | 9 => 51
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xe704dad0e6c9c847e620afc7db3f6172d68bc355d2993c44d12d4ba0cf10f9f6c55d643bc1c423fcc067cfb8c001035dbe74452dbae5f043b96108cfb8118d79b4bcb726b36cc8c7b2b15729b1c02771b082b590b0629df8af97c921adf4fb339e26720a960b632f907e80cf8cf978fa8b72df238b24c0c484ef160b836f92b47b5d23ba799ea4ed789afcba7809c70e701d12366d31f092663dc214657ce8a0608a24d75fca5f8a5c6dce415c00def5591270ca513bb3da43ac03d63c54ddc43b7618c03701c37130d6b87e2c0753bf29a65c5c28f2400228de678726a1f793216e12bf1fb545471f71afbb1b6ee9ee100579870ba877a50a2d139003eb20ac
  | 6, 1 => 0xfed3f6a6feaaaf92fc7e1afefb9606b0f43e5c13e7df2e94
  | 7, 0 => 0x193f3be6193520121923326719011df918cbaa3a17c4581e17bbf6e51677a176166030cc158ea45c1581e15913db80c413a9910b135c295e132f3bae127d755212373fbc113ef71310d0e74110c173ec107ee145101329a20f3ad1d20f1eed950eda3acc0e6fa2b50e150fb00dbf61cd0d69f8b30c51f0e90c110c300ac3c2f00a9cbbfd0a6e173a0a35e04f098bc15f0975d7d209380fd408ff05a50891d3ec07fb2ad107cf8fa407c4f17b072f7f9a06e6a5af06702c4b060a6a3f05adbcb60508f76c04c274a204bc78390488472a046c56c70402e1160402218f03b4ae7b02d6b5970285c8da0279389401db1826014f167100e3454100ddacaa006590fa
  | 7, 1 => 0x2f9746aa2f3605002f2ce4cc2ea2529b2e31ebd12e17c79a2df7d7e62dc2dfc42db8c1c32d81fb0b2d3c4e342d0125432cc663a72c0bc31d2bc41b672bb7946e2b6264c42b2ee6b12b03ffa72a97ccdf29c92c4f29689b07293a71f928e7344628ab0abf2891e9e2282aaa3b27fd4f11278b7ca5274327e326d21f01267a268c265d76572650a4c826256a52254d36b02525f79c24e08d7224b2ba8123f4142323daaaca23a126b0229214d422776461226f8be6218e6eda20d44a152014f6c61f951b0b1f5186ed1ec5cdd51e99ebb21e4bb9171daf3f791d74b63d1d1043301cf51ab41cbc460c1caf01861c2ddfdb1c1b4f211b72578c1aa044c119a37236
  | 7, 2 => 0x46dbfe3246401453462596d5449cab7f447203dd446036eb436df6ca428bfec1424d1e51422a4e42421dfd194211d02241c9edef4193f4d4415f7a8a4128b85840d7e2fa40c821be406732c93f8ec7693f6c34e13f4904683ec585cf3e5784fc3e4b1ee13e466f023e06d4c33df1af803db5a0413d45f12b3d2edc593c7aba583c5a87423c1464d73b8dcaae3b8d52153b6da7023b4aeb913a6769953a12801f375409f436b1bf2b3675ac153601a23235d2ac593517220735001e8d34b1ebf2347febe2341521d8335a973e3315346132f7a626328181fc32607e9c321b92e731e4291430ea050630e893b330c187483096061d307d7e7c304603d92fa77c28
  | 7, 3 => 0x639ff5ea62d1bbfe62ccf2c46247a4e861c4ca0961b8fef361395c1d60fd27c85fe8db155fb2d2c55f57bf115ef28c9d5e5e75555e0501665da43b845d6411ef5c8581a55c09abb45c00def55bf685265bc1c96e5b5bdba75aa9b1995a5319465a3f1ea55a25d205584ff6c557efe95c57973c49577cac4656d087e556ab2ee354e2d8f7548979ee53da855c53b74a9a5357a39c533f520a5192065251057281508cb812505c8c794f9b58fd4f9ad1f84f794c924f475a144f3dc68f4f27baa24deb255e4cafc42b4c0247bc4b0072974add0e754ac5b9a74abd17144a9105ab4a77870c4982a83a493c112548eba98648d1af4748a6f85548471d1646ec3db9
  | 7, 4 => 0x7f16c98d7ea358697e1cc0b37e09bf007e0913087ddf8e827d6d98b07d6c15fc7cff4c067ca54b707c5a822b7c23b9497b6994847b4e07a07b3cfa317b09463f79f31e1879decae47907e9167897571878273e62770b5dba7708dc6a76689af475ae762f7570c6d274679e54742bb30773fad5ba7332ee947318b35072d6cc9f725cb801722e46e571f0a6017168e670712801b7708c04e0705a60a2705255ab6fea429c6f6cd7e26e93a4626e7d88a06e35b3076bdbbe3f6b828e3b6b40a50a6b12ba756af397156a31dc946998238368cee2c268afb55267d9a4b6679e922065a3f96a64e7d4c564e4a61b64b2fce3647e4f74640b0b216403b65763e67dd5
  | 7, 5 => 0x911aad1d9113a2ba90996e779045dc388ff1716e8f9a66c78f9568fc8f4736618f08cbd58eac1c1c8e756af48e4a8ecf8e0bc07a8df3f5888deb1aab8da15e9c8d6196138c6025ef8c31d0388b7973b78ab5742a8a6c67b389e1cbbf89da4aa789a81592898c180c8956a05b887f83d58850a225883da61f8822531b881d97e087ef607b87e6404787c77d85875cc5a7875bae1686a4b7d6868e90528639a29f85c57529852758b684b54a5f8496e31e846045eb845e76be83fff40483d55b4e83b5fb248395fa12834e727a8327345182bdd06b82af60f1828287ca8269d18282649a2082483f678215a08081f99a168159c9f080980f6f803e2e717f570ff0
  | 7, 6 => 0xab8ae82caa1d5a1ca9c19100a89574a1a85aec82a80442f3a7d3d57ba792c213a6c8dad4a5b70c88a5577d20a5131d6fa5037e37a49346cba48c7509a46037bda454e127a3e7e7a7a3b43106a2d4b0bba1f05e96a1d88848a1af4b50a15a08cda13bc272a12ecd69a117e473a11191f4a0d8e4b1a0d0ad3ba0c6f4779f9ed0dc9f3a78fd9ef5815a9e5a14da9e0341399dede79d9d693aad9d1992669d09b6859ce38a169c9822559c54ffba9c542b6c9a8f70539a5a1d339a4e8b9a99e8769b993a630598d1428798b6c509984822e497acbdb1979656a297047a5c97033c9d96e4dc7b965daa8995100f30946084ed9402932593646bf092cbdb9a9258c136
  | 7, 7 => 0xc18604b2c16ce0f6c120a13bc11c134cc107ff9fc07bc497c047c27ec03691f8bfee87bcbf9a88d3bf6b2baebf40bc43bda6d551bd67066dbd2f0dafbcb4949dbc9c0c5fbbd88bbfbae5d9d9bace1b3bba7e2584b94fde4eb9279b05b90213d8b89a4bd5b8118d79b7abe818b7a1f54db77241e9b73af671b736e016b72f2cf1b6a0808bb5f12616b5e996d6b5c738d6b5c72fceb5663557b55bb435b4dfba77b357b0b5b2df2d80b2ab907ab20a6775b1c24a7fb17be717b12b8a76b07fffe4b03607c1afe2b6a0afa095e0af7c2f46af78afc3ae999dc1ae46bcf3ae3a189dadf88a58adc0bf04ad3a037dacbd1471ac9d4b7eac82173dac52b293ac013418
  | 7, 8 => 0xda208f12d9ec8cf9d9c529f5d9b38a9fd9521e35d8c02ba6d860e58bd7e235f8d79fc674d74b9fccd71006a7d654ba97d633f60ad600bbaed5723b89d53a5323d4faffb6d4a27a0dd46da0e1d40d082cd3c5372bd3462c4fd2f4a8c9d28a48fcd2218c4dd1817556d17678aed0f91e54d02833bad008803ecfd87c68cf1008b0cf007eb0ceb9b6ddce9ae0cdcddc2cc9cd97494dcd88a925cd886acdcd679067cd3d5fe9ccfc7b30ccf20270cccb1e18cc9c318dcbaf31f0cb37e1d1cb214f4fca8794b4c9f7080bc9505111c945605bc8b49109c7acca24c68757acc639282cc56630fac4ffd09cc45af3f8c43be9b6c3013315c2dfd697c1ef4465c1ae50e5
  | 7, 9 => 0xf4cad83af4a87c20f477ebd1f3e928d1f383f695f3704b79f35e7998f2eaf353f287ca2ff264f621f22a077af0efa983f0c94cbff0af8180efc8a02fee5c41c7edb1d2a7ec2c76f0ec1a55b1ebc656c8eba35667eb9028f0eb1bcae4ea86bbdde9d2a346e8a85c02e7e61875e7df2e94e73c13c8e651a75de6249c66e618b202e5d3c32de5abbc3ae580e850e4cb9d88e3fe676ce3e75bade35afae6e329c42fe243d4c0e1693461e16874dae13cfe9de123dac1e11b01c6e0f8803fe0c3e70de05786c3e01c9ac7dfda46e1debad3e1dda7b50cdd6ea5dadd1950dedd17d239dc9f5b07dc3e8f5edc3351e5dc185a64dbef145fdb2d59dedac56bb6da89dfb6
  | 7, 10 => 0xffd52eb8ffa51c9eff797c13ff0e5f39fe172c6afcef2995fcd60895fcb7da38fc6db308fc3f4841fbb3eaeffb9fd784fb763187faa06856fa63eaaef9deadd5f9335969f905cab7f8d8aad7f8aa079bf88ae061f7aedcd5f78595cbf72cb833f6be1b59f66e5f27
  | 8, 0 => 0x13172ba7127e0843120d0f3e1203cd3d12034bf411f56dd811f2fca411aa665d11a74fbc1134d98b10cf47f7100673930fd78a7a0fccaf800fc3b1df0f3fa5900f3ad1d20f0eb80d0ebf39420dd52f760dcb36fc0dac57240d82bce40d7d6c860d3268a60c773f860c5d09e50c51f0e90c0d30c80bfe0a830a7b81a90a79ceff0a6e173a0a39349c0a1fa6d609de22d109d68ccf091c800908f35af20833f08107db97c807c4f17b078c2302074f616d072f7f9a069910f8068a022605dedabf053879fc04d9263804c063540449746d03b7b6530335e21d030b9f2e02c61e3b02aad2c5029f3d03011ae94c00e34df100ddf2a300cfb35b0067243900274461
  | 8, 1 => 0x29bd37e2298a64c92946da27292cd5a028e43b1e28d33cda281f543527b71d742770017726516308263c19f42629e4ba2617efd525eb3ab625cf8ed2258b0893254a64ef25050bbd24ebbc0224582c842337f35b22a83ace22643afd224ab55921fceae320d53b2f20d44a15209f67771f598dcd1ec5cdd51e4a28f41dedaf2f1d6cc1251d29cf891cf51ab41cca14431cb620801c92f1f71c4f9d401c4397801c429a3b1bfa5e071bcad3701b7a5e6c1b5837d81b23c1681afe2ed51a8a871e1a69146e1a0a904719adf71319056fde18d249fc17beeb921795e897166637bb15ecdf7b15c9f8f41526407d14e4c63813e03d4013b9b29913753dcd13741cbf
  | 8, 2 => 0x3bef7fd43b20111c3ad1ad2e3ac240543ab903833a93fdb63a5d6d8d38e1339038b59803386f3fd6379bce5137839df3375cae673758d8c13674907336703f8936650291360eea82360b263135d682b235758c3a353ad8eb351f28e734fd8f9434a6bbf3348ca9593415ef49340a2dc333fa8a6f33c660013380ffa732f7a6263271372f326090e2321af59831cd2cc231a90883316461b03158e5f73152d1b930ef0df92efa42272eeb9d9e2ee480802ecb0af82e8161812e5ad0f42e4d59812de250752dc2dfc42dbc729b2d9c2f0a2d85324f2d194d4a2d137bb42d0125432c07c3d52b7606152b61d0852b1fd4852adb030f2a92cbe42a4383fa29d9da5e
  | 8, 3 => 0x4fb656414f47666b4f3dc68f4f23b3f54ef8d9b44ee79c974ea4dd984d8b8bdc4d2c78994d0926484ca88dbe4c976bcf4c197ce34beff0934b8bd0864b68370a4a3e12424999d4f84982a83a48812873485d335648262bfc47aa86504732c7a14729fcca4719203d467d24f346710d20466ebc01465f8381462e36a1460f7327455186bb454ab35b44fac76444bce07c44a1f9124464ac9d43ce3f714328eb014210a9cf416b83fa4129e34b4127055141063c8740fbaa5140c7e70740bb7374404f1c0b404bf1993fa2db913f6bf1183f2081f13ef803273edf9d383ea9d6383e95daab3e8e344a3e70b6583d5b38783d4653de3cecc7523c5a87423c47a3c8
  | 8, 4 => 0x670c27f966d67f9366a00faf668492776673a3f365c297b665a3f96a658d4dec6589e6d0650d0185649c97a1640b0b2163edca6b639ff5ea632cf8986256236e6252acaa623d59bb61ea5a3f61c4ca0961ba2ea661aab76f611f4c9560e2837260de9ed75fe8db155fdbcaf95faa0f485f0070025ed814615ec4e5225e76f40d5e46c38d5e10b92b5df314645d220a4f5cf92bd15c4f4d0e5c09abb45b642e405b104e755abc8ed05a659f515a3189ca58afec95586cdc5d57071c3856f6dacc56d70d6f56bc14ea55ca6f1f555817c9547a381d5464510053064a7252f4ce4052c743405288adbf528778155193eedc5169f3c25148bef550a5f51e4fd86023
  | 8, 5 => 0x7b560a617b4f81ea7b34b1e67b0689127b0410d47a915ed17a72d5957a4a86af79fe75a079eed83c79eac4a4796de2c7789c2ad6781bbe8877a9b5ef7718055977039448769239d87656ba3b7610422375ae762f75a33844757c98e9757993917546e97a748f851c744b2fc67433b9e77432ac4a73f5bfea73f2d57473d6544573c806ee739aba4d72f0848b723112c2716e180b7168e67070c409cc709007b3702538916ffad12e6fe72bac6efb5b9c6def1a866ddf9bf86ddf391b6db13d6a6ccba2d86c6fb5386c3fb0cc6c2af9786bdfc9916bc50eb06aad1ab56aa6156169dfb63469a020e9699823836992b6f7698745fb686b79bd67fd978d67c38335
  | 8, 6 => 0x8c564a1f8c2c63ac8bf9ac1f8bd5dd3d8b44b64e8af104c38abc432d8a5c00318a59084f8a31c07589b41fc0891d8b73890870db887fc3178836d176878f7c00878bfb77873abcfc86ca8c49869920c38679d8ee863e8dca85e9baae8552cf1785096e7584a4eb0984833e2e847d64f584554d6184515c6283f51b858379858d8315e72a82bdd06b82912c538269d18281825f16815e91d781544ac580f8674380bf2f2980761e008059a2527fd0a08c7f3218677f07cb617ee8f9c37eb1fcf27e66cd0b7e439ce07e29b6107e29734e7df89e587ddf8e827dbe67387d7af2fe7cd1c3137c6652a27c5b23ec7c5139427be224367be06ce07bc5fc4b7b699484
  | 8, 7 => 0xa11191f4a0cdf1f5a01ea3699fe86e8d9fdffdca9f7083209f665d639ea809f79e7fde839e6b37349e3da5289ddc40279d99e6009d88b8ae9d5b548d9d4346a79cc887c49cc2dcc39c8471599c702a6a9c2db8489b53d3019b2729919a24df759a1ae87b99f3538199e605dd99a889eb999d40fd9980045f98a02c33988a940b9856c76d980b978697a08bf0973ed5bb971b78fa96d0746a96bfd52d93ef512a936e5d7d92e93b1e92e0a5cc92b76c1d925f47ca92271bc392251e769222e770916cbbed913ca0a890f3b9b090bdf75290bb5efa9089b001904481bd9016997d8f7e85b78ed83cbc8e158a828dbb17a38d8d8c8c8d6196138d3fc2168cf9d90f
  | 8, 8 => 0xbaf6b536ba7e2584ba6412eaba5dd02cba193071b94a71c2b917cd8fb8a6039ab87c35b6b7f3667ab777c4cfb7304f88b6e81122b6b87180b63c66bbb5f3d32ab4bc9425b398956eb2f317fab2eae545b2de2e72b1c03c6db1b9b89cb12b8a76afe6373aafb0ccd5ae5f719fae13f666adeac070ad3efc7bad2b887fac905a35ac857047ac0707d9ac040c56ac03c689aba938e9ab623f55aaf8f363aaab0016aa2928b5a9dcb0daa920f00ca8836763a87d0737a854886da850758ba8249728a7d6ccb2a787170ba7325707a6c36e48a6b6a45ca69ea38aa641cd3da5979a20a5131d6fa4219285a390573ea2dc573ea2856c09a22ad984a1893cd7a1227608
  | 8, 9 => 0xd4029aa7d3e96be5d3803890d3360f72d3261dd9d303e22ad2ef6187d2ef3c3dd2cc32a8d292fa8ed0cad57ccf7e006acf539ec1cf2a06eacdf784aecd75390ecd3d5fe9cd087d4bccaea0ebcbf8a2e1cbc2a3a1cbba9cc1cb9ed109caea6e3dcacc134fcaada87dcaa8a944c93813c2c88e04d1c7b2b977c6961c3bc5d12534c5abd254c4fea445c4c3a943c401c7bcc3cac511c3c94e1ec35c2706c31a71ffc2838668c23db30dc2054b3fc1c961a3c1a17268c188a4c0c1162fb5c05ae385c01f313fbffa6377bf203be4bf043721beaa9bedbe46a967be3cff8dbe33af47be137c31bdadf2e6bd803bb0bd29a123bceb6dddbcb2b5c1bc61b383bbe65413
  | 8, 10 => 0xe815afe5e7b46f4be7a23e5ee7919837e7484ecae682d354e646e807e6351d4ae5b9d19ce5b3348ae548998ee5439b84e4ee52bee48b24f7e3e7eb29e3db6be9e2b31bb3e2699555e1daa23be18cd7c5e1693461e145aa89e11b01c6e0ad28e6e052c65fe04b7191dffc3c88dff6d8e6dfdf8bdfdfdbee33df995cf2df7e4a35df752a01df333469deea97d0ded08536ddcd7784dd836026dd2676c2dcdb46dbdcae7700db9cc1d4db22e5a3db1f1e4fda3e4308da3bba91da117184d9d7a6ccd980a4dad92f797bd8bf007fd8a058a1d85ec19bd76b586dd7575791d744e4e4d7202886d6d9413cd6324223d5a17579d58cc4afd54d50f2d4faffb6d4950c5c
  | 8, 11 => 0xfdae81a5fcfd74c7fc566e63fc53be82fc481500fbd7cab9fbb7c077fbb07c3ffba678c4fb8c9ad2fb7f6cb6fb443382fad91c3efa8ae9a3fa3b72c5f9cf5244f886cad6f7e6fda7f7705476f6b1a46cf60d202bf5fca222f5d284e5f52ca743f50052a3f4d26aa8f4a87c20f43ab31cf4062968f3b5d1abf3481209f2d80fa1f2d2750bf284aa95f2721ab8f1551f9cf11ca230f110d2ecf0fd7c3cf0ca0198f0c94cbff08bbb4af023cf4befd70c9eefa22a00ef8f5aa1ef602a22ef463ff4ee9ef714ee936416ee5c5056ee4e9137ee43f5cfed4cb68ced407379ec02065ceb9a0147eb6e52dfea6b2033ea52f08fe9c11186e98519f3e955a311e945017f
  | 8, 12 => 0xff1600c5fea82cddfe1aa226fe02d276fdcbb131
  | 9, 0 => 0xfbb07c3ff4ea3e47f1b3c92fdec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2be137c31b777c4cfb398956eb2f317faac905a35aa83b7faaa179779a31aba40a11191f49222e770904481bd867a875885e9baae7be7163e6aa615616992b6f763e0daa35c4f4d0e586cdc5d4d8b8bdc4328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf12402a92cbe4227957f715d5932113753dcd12859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a80000ffff0000ffff0000ffff0000ffffffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0cc33cc33cc33cc33cc33cc33cc33cc33aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffff0000000000000000
  | 0, 1 => 0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0cccccccc88888888cccccccc88888888a8a8a8a8a8a8a8a8a0a0a0a0a0a0a0a0c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a000ff00ff00ff00ff00ff00ff00ff00ffff00ff00ff00ff00ff00ff00ff00ff00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
  | 0, 2 => 0xffffffff00000000ffffffffe0e0c0c0e0e0c0c0e0e0c0c0e0e0c0c0888888888888888888888888888888880000000000000000ffffffffffffffffffffffffa8a8a8a8ffffffffa8a8a8a8ffff0000f0f00000ffff0000f0f00000ff00ff00ff00ff00f000f000f000f000cccccccccccccccccccccccccccccccc
  | 0, 3 => 0xffff0000aaaa0000ffff0000aaaa0000cccccccccc88cc88cccccccccc88cc885f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5fffff0000ffff00000000ffff0000ffffaa55aa55aa55aa55aa55aa55aa55aa55a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a077777777777777777777777777777777
  | 0, 4 => 0xccccccccccccccccc0c0c0c0c0c0c0c0ffffccccaaaa8888ffff0000aaaa000037373737373737373737373737373737ffffccccffffccccffff0000ffff0000fcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ffffffffffffffffccccccccccccccccc888c888c888c888c888c888c888c888f00ff00ff00ff00ff00ff00ff00ff00f
  | 0, 5 => 0xffffffffff00ff000000000000000000ff00ff00ff00ff00cc00cc00cc00cc00ffffffffcccccccc0000000000000000e0a0e0a0e0a0e0a0e0a0e0a0e0a0e0a0cc88cc88cc88cc88cc88cc88cc88cc88cccc3333cccc3333cccc3333cccc3333a8a88888a8a88888a8a88888a8a888883f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f
  | 0, 6 => 0xcccccccccccccccc33333333333333331f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1fc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3ffffffffff00ff00ffffffff000000003c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3cf0f00f0ff0f00f0ff0f00f0ff0f00f0faaaaaaaaaaaaaaaa5555555555555555cccccccccccccccccc00cc00cc00cc00
  | 0, 7 => 0xaaaaaaaaa8a8a8a8aaaaaaaaa8a8a8a8c8c8c8c8c8c8c8c8c0c0c0c0c0c0c0c03333333333333333cccccccccccccccc9999999999999999999999999999999966666666666666666666666666666666ff00ff00ff00ff0000ff00ff00ff00ff0f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f05a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a
  | 0, 8 => 0xfcfcfcfca8a8a8a8fcfcfcfca8a8a8a8ccccccccc8c8c8c8ccccccccc8c8c8c8ff0000ffff0000ffff0000ffff0000ff5555555555555555aaaaaaaaaaaaaaaaf0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0ffffffffffaaffaa000000000000000057575757575757575757575757575757f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f
  | 0, 9 => 0xfffffffffffffffff0f0f0f0f0f0f0f033333333333333333333333333333333f0f0f0f0f0f0f0f00000000000000000aaaaaaaaaaaa8888aaaaaaaaaaaa8888eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaaaaa5555aaaa5555aaaa5555aaaa5555cc00cc00cc00cc00cc00cc00cc00cc00ffffffffffccffcc0000000000000000
  | 0, 10 => 0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffccffccffccffcc0000000000000000ffff0000ffff5555ffff0000ffff5555ffffffffffffffffff00ff00ff00ff000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fff00ff00ff00ff000000000000000000cccccccccccccccccccccc00cccccc00ffffffffaaaaaaaaffffffffaaaaaaaa
  | 0, 11 => 0xffffffff00000000ffffffff0000fffffff0fff0fff0fff0fff0fff0fff0fff0f000f000f000f000f000f000f000f000dddddddddddddddddddddddddddddddd44444444444444444444444444444444ccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8333333333333333333ff33ff33ff33ffaaaaaaaaaaaaaaaaaaaa8888aaaa8888
  | 0, 12 => 0xf0f0f0f0f0f0f000f0f0f0f0f0f0f000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffffffffffffffffffff0000ffff0000aaaaaaaaaaaaaaaaaaaa0000aaaa0000ffff0000ffff00000000000000000000ffffffffffaaffaaffffffffffaaffaaffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000000000000000
  | 0, 13 => 0xffaaffaaffaaffaa0000000000000000f0f0f000f0f0f000f0f0f000f0f0f000ffffffff0000ff00ffffffff0000ff000f0f0f0f0f0f0f0fffffffffffffffff00000000555555550000000055555555ffffffffaaaaaaaaffffffffaaaa000055555555555555555555555555555555eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa
  | 0, 14 => 0xffffffff00000000ffff000000000000bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb22222222222222222222222222222222ffffffffffffffffffffffff00000000f0f0fffff0f0fffff0f0f0f0f0f0f0f0fffffffff0f0f0f00000000000000000aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0eeeeeeeeeeaaeeaaeeeeeeeeeeaaeeaa
  | 0, 15 => 0xffffaaaaffffaaaaffffaaaaffffaaaaaaaa0000aaaa0000aaaa0000aaaa0000ffffff00ffffff00ffffff00ffffff00ff000000ff000000ff000000ff000000ffffffccffffffccffff0000ffff0000ffffff00ffffff00ffff0000ffff0000ffffffffffffffffa0a0a0a0a0a0a0a0aaaaffaaaaaaffaaaaaaffaaaaaaffaa
  | 1, 0 => 0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0ffffffff55555555ffffffff55555555ffccffccffccffccffccffccffccffccfcfcfcfcfcfcfcfc0000000000000000f8f8f8f8f8f8f8f8f0f0f0f0f0f0f0f0cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ca0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f0
  | 1, 1 => 0x5050505050505050505050505050505fffffffffff0fff0f0f0f0f0f0f0f0f0ffffffffffffffffc0c0c0c0c0c0c0c0cccccccccccccccc0000000000000000aaaa8888aaaa8888aaaa8888aaaa8888f0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0fffffffff0f0f0f0fffffffff0f0f0f0ffccffccffccffcccccccccccccccccc
  | 1, 2 => 0xff33ff33ff33ff3333333333333333330f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5fffffffffccccccccffffffffccccccccffffffffeeaaeeaaffffffffeeaaeeaa55554444555544445555444455554444f0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0dd55dd55dd55dd55dd55dd55dd55dd55
  | 1, 3 => 0x11111111111111111111111111111111ffffffffffffffffaaaa0000aaaa0000ccccccccccccccccccc0ccc0ccc0ccc0ffff5555ffff5555ffff5555ffff555555550000555500005555000055550000aaaaaaaaaaaaaaaaffffffffffffffff0000000000000000aaaaaaaaaaaaaaaaf0f00000f0f00000f0f0f0f0f0f0f0f0
  | 1, 4 => 0xccccccccccccccccccccccccc0c0c0c0000000000000000000ff00ff00ff00fff0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0fff0fff0fff0fff0f0f0f0f0f0f0f0f033333333333333333030303030303030ffaaffaaffaaffaaffaaffaaffaaffaaaa00aa00aa00aa00aa00aa00aa00aa00ffffffffff00ff00ffffffffff00ff00
  | 1, 5 => 0x5500550055005555555555555555551155115511551155115511551155115500003333000033330000ffff0000ffff00005555000055550000555500005555f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f330303030303030303030303030303030f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0fafafafafafafafafafafafafafafafa
  | 1, 6 => 0xffffffffaaaaaaaaf0f0f0f0a0a0a0a0ccccccccccccccccc8c8c8c8c8c8c8c8f0f0c000f0f0c000f0f0c000f0f0c0000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0cecececececececececececececececec03030303030303030303030303030303f0f00000f0f00000ffff0000ffff0000ffffccccffffcccc0000000000000000
  | 1, 7 => 0xf0f00000f0f00000f0f00000f0f00000ffff0000ffff0f0fffff0000ffff0f0fffffffffffffffff555555555555555555555555555555550000000000000000ffffaaaaffffaaaaffff0000ffff0000f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f100000000ffffffff00000000ffff0000ffffffffaaaaaaaaffffffffa0a0a0a0
  | 1, 8 => 0xff00ff00aa00aa00ff00ff00aa00aa0000003333000033330000333300003333ffffffffc0c0c0c0ffffffffc0c0c0c0fcfcccccfcfcccccfcfcccccfcfccccc00000000000000005555555555555555ffffccccffffccccffffccccffffcccccccc0000cccc0000cccc0000cccc0000aaaaaa88aaaaaa88aaaaaa88aaaaaa88
  | 1, 9 => 0xff33ff33ff33ff33ff33ff33ff33ff3333003300330033003300330033003300000f000f000f000f0f0f0f0f0f0f0f0fffff0f0fffff0f0fffff0000ffff000055557777555577775555777755557777ffff8888ffff8888ffff8888ffff88883333333333333333ffffffffffffffffcccccccccccccccccc88cc88cc88cc88
  | 1, 10 => 0xaaaaaaaaaaaaaaaaaaaaa0a0aaaaa0a0fffff000fffff000fffff000fffff0003030303030303030f0f0f0f0f0f0f0f055555555555555555f5f5f5f5f5f5f5fffff5555ffff5555ffff0000ffff0000ff55ff55ff55ff555555555555555555cdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcd00000000000000003333333333333333
  | 1, 11 => 0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0af0f0f0f0f0f0f0f0f0f0f000f0f0f000ff55ff55ff55ff55ff55ff55ff55ff5555005500550055005500550055005500f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0ffffffffffaaffaaaaaaaaaaaaaaaaaaffff3333ffff3333ffff3333ffff333333330000333300003333000033330000
  | 1, 12 => 0xffffffffffccffccffffffffffccffcc00000f0f00000f0f00000f0f00000f0f8888888888888888cccccccccccccccc0f0f0f000f0f0f000f0f0f000f0f0f00aaaaaaaaaaaaaaaaaaaaffffaaaafffff0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0ffaaffaaffaaffaaaaaaaaaaaaaaaaaaccccccccccccccccccffccffccffccff
  | 1, 13 => 0xff00ff00ff00ff00ff33ff33ff33ff33ffffffffffffccccffff0000ffff0000ffff8888ffff8888ffff0000ffff000033333333333333333300330033003300ffffffffffaaffaaffffffffaaaaaaaa0000ffff0000f0f00000ffff0000f0f0ffffff00ffffff0000000000000000000f0f0fff0f0f0fff0f0f0fff0f0f0fff
  | 1, 14 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0accccc8c8ccccc8c8ccccc8c8ccccc8c8ffffffffaaaa8888ffffffffaaaa8888ffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff00000000ffff0000aaaa0000ffff0000aaaa03030303030303030f0f0f0f0f0f0f0fcccccccccccccccccccccccccc00cc00
  | 1, 15 => 0xaaaaaaaaaaaaaaaaaaaaaa00aaaaaa00ddddddddddddddddcccccccccccccccccfcccfcccfcccfcccfcccfcccfcccfccf0f0f0fff0f0f0fff0f0f0fff0f0f0ff33223322332233223322332233223322aaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa800330033003300333333333333333333afafafafafafafafafafafafafafafaf
  | 2, 0 => 0x55555555555555555555ffff5555ffffffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0ffffffffccccccccffffffff00000000eeeecccceeeecccceeeecccceeeeccccff0fff0fff0fff0f0f0f0f0f0f0f0f0faaaaaaaaaaaaaaaaaaaaaaaaaaaa0000
  | 2, 1 => 0xaaaaa8a8aaaaa8a8aaaaa8a8aaaaa8a8fafafafafafafafaf0f0f0f0f0f0f0f0ff88ff88ff88ff88ff88ff88ff88ff88fff0ff00fff0ff00fff0ff00fff0ff00ffffffffaaaaaaaa0000000000000000fffcfffcfffcfffcf0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5f0f0f0f0f0f0f0f0ffffffff88888888ffffffff00000000
  | 2, 2 => 0xffffccccaaaa8888ffffccccaaaa8888cfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0f32323232323232323232323232323232cccccc88cccccc88cccccc88cccccc883377337733773377337733773377337700330033003300330033003300330033aaaaaaaaaaaaaaaaaaa0aaa0aaa0aaa0aaaa8888aaaa8888aaaa0000aaaa0000
  | 2, 3 => 0xafaaafaaafaaafaaafaaafaaafaaafaa000000ff000000ff000000ff000000ffffffffffffffffffffffffffaaaaaaaaff88ff88ff88ff88ff00ff00ff00ff00ccccccccccccccccc000c000c000c000ffffffffffffffffcc00cc00cc00cc00ffff0f0fffff0f0fffff0f0fffff0f0f0f0f00000f0f00000f0f00000f0f0000
  | 2, 4 => 0xff000000ff0000ffff0000ffffffffffffffccffcccccccccccccccccccccccccccccccccccfcfcfcfcfcfcfcfffccffccffccffccff00ff00ff00ff00fffffffffcfcfcfcfffffffffcfcfcfc0000000000ff00ff00000000ffffffff55555555555555555050505050505050fffffffffcfcfcfcf0f0f0f0f0f0f0f0
  | 2, 5 => 0xf0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0ccccccccccccccccccccc0c0ccccc0c0ffffffff80808080ffffffff80808080aaaaaaaaaaaaaaaaaaaaaaaaa0a0a0a0fffffffffafafafafffffffffafafafacccccccccccccccccccc0000cccc0000ff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00
  | 2, 6 => 0xf000f000f000f000f000f000f000f00ff00ff00ff00ff00ff0fff0fff0fff0fffffffffaaaaaaaaffff0000aaaa0000cc88cc88cc88cc88cc00cc00cc00cc00fffff0f0fffff0f0fffff0f0fffff0f00e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e000f000f000f000f000f000f000f000fffffffffeeeeeeeeffffffffeeeeeeee
  | 2, 7 => 0x33333333333333333f3f3f3f3f3f3f3fccddccddccddccddccddccddccddccddffffffffffffff00ffff0000ffff0000f0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f550505050505050505050505050505050ffffc0c0ffffc0c0ffffc0c0ffffc0c0ff0fff0fff0fff0fff0fff0fff0fff0f
  | 2, 8 => 0xf0f3f3f0f0f3f3f0f0f3f3f0f0f3f3fccccccccccccccccffffffffffffffff0000000000000000cccccccccccccccc5555555555555555ffffffffffffffff5454545454545454545454545454545400000000000000000f0f0f0f0f0f0f0faaaa0000aaaa0000ffff0000ffff000000ff00ff00ff00ff00cc00cc00cc00cc
  | 2, 9 => 0xf0a0f000f0a0f000f0a0f000f0a0f00000550055005500550055005500550055fffffffff000f000fffffffff000f000fff0fff0fff0fff0000000000000000000000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafaffffffffffff0fff0fffffffffff0fff0abababababababababababababababab
  | 2, 10 => 0xf0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5ffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0000000000000000ffffffffffffffff333333333333333333333333333333330000000000000000fffffffffffffffffffff0f0fffff0f0faaafaaafaaafaaafaaafaaafaaafaaaf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8
  | 2, 11 => 0xaaaaaaaaaaaaaaaaa0a00000a0a00000f0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f300ff00ff00ff00ff00f000f000f000f0aaaaaaaaaaaaaaaaa8a8a8a8a8a8a8a8ffffc0c0ffffc0c0ffff0000ffff0000aaaabbbbaaaabbbbaaaabbbbaaaabbbbf0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a055555555555555555555000055550000
  | 2, 12 => 0xf0f0f0f0f0f0f0f0f000f000f000f000eecceecceecceecceecceecceecceeccf0f0f0f0f0f0f0f0f0f00000f0f00000aaaaaaaaaaaaaaaa8888888888888888ccccc0c0ccccc0c0ccccc0c0ccccc0c0ffaaaaaaffaaaaaaffaaaaaaffaaaaaa00aa00aa00aa00aa00aa00aa00aa00aaffffaa00ffffaa00ffffaa00ffffaa00
  | 2, 13 => 0xccccccccc0c0c0c0ccccccccc0c0c0c0000000000f0f0f0f000000000f0f0f0fffffffccffffffccffffffccffffffcc0000aaaa0000aaaa0000aaaa0000aaaa88888888888888880000000000000000fffcfffcfffcfffcfffcfffcfffcfffccccccccccc00cc00cccccccccc00cc00fcccfcccfcccfcccfcccfcccfcccfccc
  | 2, 14 => 0xffffffffffffffffffffaaaaffffaaaaffffffffffffffffeeeeeeeeeeeeeeeeaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0ffffccccffffccccccccccccccccccccaaaaaaaa88888888aaaaaaaa88888888ffffffffffff0000ffffffffffff0000ffffffff0f0f0f0fffffffff0f0f0f0ff0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0
  | 2, 15 => 0xa0a0a0a0a0a0a0a00000000000000000fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0aaaaaa00aaaaaa00aaaaaa00aaaaaa00eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaffffffff00000000ffffffffffffffffffccccccffccccccffccccccffccccccffffffaaffffffaaffffffaaffffffaa00000000333333330000000033333333
  | 3, 0 => 0xfff0fff0fff0fff0ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f00000000000ff00ff00ff00ff0000000000000000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ffeeffeeffeeffeeffeeffeeffeeffeef0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0aaaaaaaaaaaaaaaaaa00aa00aa00aa00
  | 3, 1 => 0xffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffffffffaa00aa00ffffffffaa00aa00eeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaafff0f0f0fff0f0f0fff0f0f0fff0f0f0fffffffffffffffffafafafafafafafaf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0ffffaaaaffffaaaa0000000000000000000000000000000000000000ffffffff
  | 3, 2 => 0xffffffffffffccccffffffffffffccccffffff00ffffff00ff00ff00ff00ff00ffffffffffffaaaaffffffffffffaaaaffffffffffffffffff000000ff000000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff000000f0f00000f0f00000f0f00000f0f0fefefefefefefefefefefefefefefefe
  | 3, 3 => 0xcccc8888cccc8888cccc8888cccc8888ffffffffffffffffcccc0000cccc0000ffffffffaaaaaaaaffffffff00000000eeeeeeeeeeeeeeee0000000000000000fffffcfcfffffcfcfffffcfcfffffcfc0000ff000000ff000000ff000000ff00f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0
  | 3, 4 => 0xaaaaaaaaaaaaaaaaaaaaaaaa000000000000cccc0000cccc0000cccc0000ccccffffffff88888888ffffffff88888888fffffffffffffffffcfcfcfcfcfcfcfcfffffffffffffffff0f00000f0f00000fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0cccccc00cccccc00cccccc00cccccc00ffffffffffffffffffaaffaaffaaffaa
  | 3, 5 => 0xff00ff0000000000ff00fffffffafafffffafafffffafafffffafaffffffffcc00cc00ffffffffcc00cc0000cc00cc00cc00cc00cc00cc00cc00ccffffffffffffffffffffccccffffcccc00f000f000f000f000f000f000f000f0fafaf0f0fafaf0f0fafaf0f0fafaf0f0aa88aa88aa88aa88aa88aa88aa88aa88
  | 3, 6 => 0xffaaffaaffaaffaaff00ff00ff00ff00fcfcfcfcfcfcfcfcccccccccccccccccffffffff33333333ffffffff333333330000ffff0000ffff0000000000000000ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff0080808080808080808080808080808080fafafafafafafafa0000000000000000
  | 3, 7 => 0xff000000ff000000ff000000ff0000ffffffffffffffffaa00aa00aa00aa00ffffffffffffffff8888888888888888ffffa0a0ffffa0a0ffffa0a0ffffa0a0fafafafafafafafaaaaaaaaaaaaaaaaafffffff0fffffff0fffffff0fffffff0ffccff00ffccff00ffccff00ffccff00f0f0f0f0f000f000f0f0f0f0f000f000
  | 3, 8 => 0xfaf0faf0faf0faf0faf0faf0faf0faf0cccccccccccccccc8888888888888888fffffffffffffffffff0fff0fff0fff0cccccccccccccccccccccccc00000000ffffffffffffffffffffffffffff0000ffffeeeeffffeeeeffffeeeeffffeeeeaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0ffffcc00ffffcc00ffffcc00ffffcc00
  | 3, 9 => 0xeeeeeeeeeeeeeeeeccccccccccccccccfffafffafffafffafffafffafffafffaffffffffa0a0a0a0ffffffffa0a0a0a0fffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0fffff0f00000000000000000fffffffffffffffff000f000f000f000ffaaff00ffaaff00ffaaff00ffaaff00c0c0c0c0c0c0c0c00000000000000000
  | 3, 10 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffffffffffffffffffffffccccccccfffff0f0fffff0f0ffff0000ffff0000ffffffffffffffffffffff00ffffff00fffffffff0f0f0f0ffffffff00000000fffffffffffff0f0fffffffffffff0f0aaaaaaaaaa00aa00aaaaaaaaaa00aa00fafaaaaafafaaaaafafaaaaafafaaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x28101e150500180a0901840021c60281006100d80180a0404840340060281012190600180a040483c300060202410070b80180a04048582a0060a01408090602d8260502024100060284822100080180a040483c1c0060281012080680180a040602c140060282410070300180a040180802006
  | 6, 0, 1 => 0x2810120f1580180a04048b05600602824062a0080180a0404820520060281012071400180a120489c0200602824180b0300180a260480c2000602810120b1280180a240488c440160281012210580180a04048200e0060281040100080182805020241e1560287c12030f00180a04048303a006
  | 6, 0, 2 => 0x20241e150b80180a04048e4200160281012101c00180a040480c023760281012270680180a04048546c0060281010070500180a04048d4020061a01006300080180a09078540c0060281012011980180a091904002006028101203080c580a04018c0022f602024180b0b80180a04018b8022d6
  | 6, 0, 3 => 0x291406100080180a040480c2044602810122c0a80180a040490c1c0060287c12030810980a0404820820060281012100090180a04048207e0060a01408090401d80a04048f8160060281012031e80580a040480c780060281012031d80180a1f0480c56006028100610008e980a040483016006
  | 6, 0, 4 => 0x282406102500180a0401924024860281012270380180a040491c100060281012192300180a040483c2a006
  | 7, 0, 0 => 0x14080901804b200700014084f08004144d700014080901840b00070001408092b89c020070001408090188802567001400a040480c18007001400a550480c20007001400a040480c6000700014085408004a65270001408090194402007001400a04018405c007000100611080042e007000140809078402a007000140809278049c4d700014080901840980070001408092584016007
  | 7, 0, 1 => 0x1a80a040480c20007000500a040480c206970001412012714c0c007000140809019a02a0070001408093384002007000101203330542e00700014ca0901840c863700014a803080040c5270001408090402c2a007001880a1f0480c2000700014080901840c260700014080300938140070017c0809018400200700014085e2e8049c00700014080901970b60070001408090196802007
  | 7, 0, 2 => 0x141257040040c00700014080939840020070001408092784002727000140809138041600700014120308018d60070005068040480c2001700014080901840e2007000140809019c02000700014080901840c26f7000500a04049b820017000142001298280c007001b41203080040c007001b00a040493c2001700014080908004a600700014480908004a60070001408090814cd6007
  | 7, 0, 3 => 0x500a0404a002001700014fe09081f8a60070001424092e8400200700014fa7c08004a600700014f609018400200700014120f080040c007000500a7a0480c2001700014080901840f26070001012103494c2e007000141203081e00c007000140803170042a00700010ee0901840c8007000140809019d8ea007000140809040040e007001d0080901840022f7000500a1f0480c20017
  | 7, 0, 4 => 0x141223080040c007001400a1f0184014007000140809438400200700014080901830d2007000140809018c0d2007002180a040480c9c0070001408092380c20007000140803080b8d2007000500a040480c024e700014088524804a600700014ca0901840d26370001408092784002847000240610348182e007001400a1f0480c9c00700014080941840020070001408094100502007
  | 7, 0, 5 => 0x2480a0404a44200170001408090801ca600700014080901a40200070001408090802d1e007000140809470400200700014080901a34028c700014080901a2c9c0070001408094504002007000500a0908004a6067000140809019a09c007002240a040884002007000150a03248040c00700014080944004a6007002180a040184014007000500a0401840020a7000500a042f17420017
  | 7, 0, 6 => 0x2680a040480c2099700014080913804a60070001408094c04002007000140809018052e007001400a040193814007000140809218400200700014080318004005270001012012714c2e007000140809080052c0070001408030822c14007000141203440040c007002540a04018b80200700010ee0901840d200700010a803080042e527002500a040480c200070001408090184126007
  | 7, 0, 7 => 0x140803170049c00700014ca09018049c6370001408a201a849c007000240601270182e007002800a04018c0020070001408090189ce2007000140809018553e00700014080901888028c7000140809018413c60700014480901888028c700014080901a7402007000140809018ac02007000102001298282e0070001412030801c0c00700014240901840d20070001538090184136007
  | 7, 0, 8 => 0x141203081f9580070001408095580554007000140809548400200700014ca03080041463700014080954040160070000c2001050182e00700014080901a9c02007000140809080046c007000140809018401a007000141203138040c007000101257040042e007000140803080054c5270001412a5080040c007000901203080042e007001400a0404a90200070001408090180546007
  | 7, 0, 9 => 0x140809019982a0070001408090400564007000141203081900c007000500ab10480c2001700014ca090184002b0700014080911888028c7000140809018415e00700010ee09018049c007000510c050202406107000140809018415c00700010120f080042e007000141203080055a00700014080908190a600700050a0050f8240610700014080306004140070001408031800414007
  | 7, 0, 10 => 0x143e09018402a0070001408095d04002007000101203080057200700050a00502024064e7000140809118401a007002e00a040480c2000700014080901adc20007000500a040480c208b7000142409018049c007000101223080042e00700014080901ad80200700010ee0308004140070001408095a84002007000500a040480cd0107000140809080056800700014080901acc2a007
  | 7, 0, 11 => 0x101203440042e00700015840952b040200700014ca09528400200700014080901841800070281012bf0823402008000140803349381400700050a0050200c200a700050080908004a6177000157c0901840020070001424030800414007000140809018417abc70001408093303c2a00700015760901840fc0070004c0a040480c20007001400a0404a1c20007000110a03248042e007
  | 7, 0, 12 => 0x1880a046380c20007000141203608058c007001400a040490c2000700314a0040480c2000700014080952040d2007000500a040480c180170001012030801c2e0070001408096202002007000500a040480c60017000140809081a4a6007000500a04018405c0170001408090184186607000500a045100c20a170001408090184002427000501203080040c1770001408032480400567
  | 7, 0, 13 => 0xd01203080040c00700014080901841960070001408030889c020070005008770480c200170001408bf088400200700014126e080040c007000143e0908004a600700015940901840fc007003240a040480c44017001400a040480c448c7000101203138042e007001400a040480c5600700014080901b20020070001012a5080042e007000141203081a40c007000d0080908004a6007
  | 7, 0, 14 => 0x14080927840e24d700014080900938a6007000000a04048200e00600014080943840d200700014080901805a08c700014080308184146070001408cf018059c007000140809080059a007000101203081902e007000500a040480cd24e70001408090183016007000500a120480c20017001400a040184420007000140809019849c60700014f40908004a600700015980908004a6007
  | 7, 0, 15 => 0x1448090184002007000140803081c41400700014080901841ae00702810120304004002d8000141203009380c00700015ac095f840020070001408096a8400200700014080901841a80070001408100094c1400700015a609018400200700014124f080040c4d7000140809019c49c00700014080901841a4007000500a0401840d20a700014080901b4402007000140809520049c007
  | 7, 1, 0 => 0x14080901b800200700014080901888d28c7000140809018acd2007000140809078400200700014ca09370400200700014080908005be00700014080916040020070001408096f04002007000140610008280c00700015840901b04d200700014bc5d080040c0070001408dd01841b80070001408096d840020070001408092b8200200700014080901841b400700015b20901805b0007
  | 7, 1, 1 => 0x140887080041400700014080308840d200700010126e080042e00700014080911840020070001448091184002007000500a04018049c0a700014080908005c8007002240a040489c02007000140809019981c007000140809060041600700014080901841c6007000140809438049c0074a814080901a3402008000140809710400200700014080901b849c007001400a040480c20427
  | 7, 1, 2 => 0x14080901805d8007003ac0a040480c2000700014120308005d4007000500a040480c207170001408092b8045000700014ca090184002e97000500a0404a9020017002180a0404840a6007000500a040484002537000140809080200e007000143e09018401c007001400a1f04840a600700014080908005d00070039c0a0401924020070001412bf08005cc00700014080901b9402007
  | 7, 1, 3 => 0x14080901bc002007001400a0404938a60070001408ef01840020070001408092b8200e00700010124f080042e4d7000140809018400e00700014080901998300070001408090822ca6007001400a042a00c2052700015dc09018400200700014080934040a6007002180a09018400c007000500a0901840020670001584036080414007001e81203080042e00700015da090184002007
  | 7, 1, 4 => 0x14080901bd80200700010bc5d080042e007003d40a040480c200070001412030822c0c0070001408090189c020070001408095402c9c007001400a040814c140070001408095284002007003d00af30480c2001700014084f08840024d7000141203340400c00700014120308005e400700014080311004148c7000140803158041400700014080908005e200700014085401840022f7
  | 7, 1, 5 => 0x14ca0908004a66370001408a208284a60070001408097e804a60070001408097e04002007000242001298182e007001400a040495c100070001408a80802c14007001400a240480c200070001408090188402007000500a040480c20e17000140803088049c00700014080901805f600700014080901841f4007001400a09019380c00700014080901805f2007000140809083e1ee007
  | 7, 1, 6 => 0x14080901840c80070014206040480c20007001400a040483c2000700014080901c082a00700014080908006020070001408090184200007000140809018044a00700014080906004a600700014080901841fe00700014080918004a600700014080901bf802007000140809278400e00700014081017004a6007001400a03080280c007000500a0404a1c200170001408090183c2a007
  | 7, 1, 7 => 0x143e0901840010b7000500ac20480d8201700014080985040020070001408091189c0200700014080333054140070001408098484002007000141203060040c007000141203180040c0070042008090184002007000140809018420e007001400a0404b88200070001409062e84002007000140610170040c00700014080982840020070001408098204002007000154403082840c007
  | 7, 1, 8 => 0x14080934938a600700015840901b051600700014ca09018411600700050a0050202420537000140809018421e00700014085401840d252700014240908004a60070001408098704016007001400a044280c92007000500a040480c5601700014090d0192402007000500a0404a6020017001400a040488c2000700014090c2e8400200700010ee0908004a6007000d008540184002007
  | 7, 1, 9 => 0x140809078042a007000141203349380c007000500a04018442001700050a0050480c20067000140803248062400700014080901842220070001408103494c14007000140809019a05600700015a60901840d2007001400a040480d100070001408095982002007000500a0404aa0200b700014080901842200070001408a2438414200700014480901842200070001408090184052007
  | 7, 1, 10 => 0x1632090800630007000140809018ac16007000162e040480c20007000140610348280c007000140809080062c0070001012030822c2e00700014080317004008c7000143e0901840006070001408092b820d2007000140809018062a0070001408095f89c0200700014080901840d200700014080901c500200700014480901840d2007000101203340402e0070001408090180626007
  | 7, 1, 11 => 0x14091c0184002007000140854018049c527000140803110b8028c70001408a2018ad420070001408090b040020070001408090192c2a00700014080901c6c02007000143e0901840d600700014080907840d2007000500a040480ccc157001400a040480c4e0070001408093704002007001400a0404a9420007001400a0901841e4007000140809540642000700014080901c68028c7
  | 7, 1, 12 => 0x14080908184a660700014080940040020070001408012714c140070001408090184242007000140809900400200700014080911840d2007000101203060042e0070001598090184002007000101203180042e00700014fa7c01840d20070001408090847ca6007000100610170042e00700014f803080063c007004740a040480c210b7000114403082842e0070001408090191802007
  | 7, 1, 13 => 0x14080901c9402007000141203081840c60700014080308028d6007000140809018780200700014092401924020070048c0a040482002007000140601270280c007000140809018acfc007000144809018049c007000500a0404840d2537000101203080064400700014080901938d600700014fa7c370400200700014088501924d200700014080927840024d70001408095403016007
  | 7, 1, 14 => 0x218080901840d60070001412a4080040c00700015840901ca802007004a40a049400c200170001412100094c0c007000140809078049c007000141203080064e0070001408a20483c20007000500a0901840d2067000000a040483016006000140809081c4a6007000140857040041400700014080901c9802007000140809540403a007000144803080041400700014080901a20d2007
  | 7, 1, 15 => 0x100610348282e0070001408099784002007000140809118049c00700014080901cb802007004b40809018400200700014fe09019f89c00700014fa7c018049c00700014080901842580070001408090189cd200700014080952840d2007000141273080040c007004ac0a040486420007000101203349382e007000141203081c40c00700014080f0800414007003ac68040480c20007
  | 7, 2, 0 => 0x2540a0404a9402007000141203083840c0070014068040480c20007000500a0408004a60a700014080901cd002007001400a04049b82000700014080901bf8d20070001666095f840d2007000500a04048049c537000140823080041400700014fe03081f81400700014080908384a60070001408110800416007000140809080066400700014085d0800662007004c00a040480c1c007
  | 7, 2, 1 => 0x500a0308004140670001408099d84274007001400a040480c8c0070001672095f840020070001408090181c9c007000140938080066e0070001408090184002487000500a040495c10017000500a040480c20017000500a240480c20017000141287080040c00700014080984840d20070001409360184002007000500a040480c206b70001409350480c20007000500a09018049c067
  | 7, 2, 2 => 0x1408090184116007000101203081842e60700014080901cf802007000100601270282e007001400a040493c204d7000167a090184002007000500a040483c2001700014080901888022d7000140809528049c00700014080908030160070001408030801c14007001400a7a0480c2000700015840960804a60070001408092789c024d700014080901998560070001408099e04002007
  | 7, 2, 3 => 0x500a7f0480c207e7000500a7d3e00c2001700014080908006844d7000500b410480c20017001400a042f174200070001666095f8049c007001400a040480c3c007000140809340b020007000140854018c00252700050080901840d21770001408030800680007000140803138041400700014080911004a68c70001408a5080041400700014080915804a6007000140809018067e007
  | 7, 2, 4 => 0x14080308840e2007005180a040480e8a01700014aa0901840d6007005100a040480c20617000500a044280c9201700014081108004a6007000140809019909c007001400a090814c0c0070001666bf08004140070001408090184286007000500a040480dca017000101203081c42e007000141203110040c8c7000141203158040c007000500a040488c200170001012a4080042e007
  | 7, 2, 5 => 0x14120308006966370001408090184294007005240a042e8400200700014080933054a60070001408090184290007000d0080901840d2007000500a040480d10017000140611080040c00700014080937040d2007000140809018300200700014aa090184002007000140809080068e0070001412a80802c0c007000140809018c0020070001408030819014007001410c040480c20007
  | 7, 2, 6 => 0x500803080041417700534a0040480c20007000500a040480c4e017000500a0404a9420017000101287080042e00700014f40901840d2007000140809018f802007000141203330540c007000500809018049c177000101203083842e007000140809438ac02007000000a040483c2a006000500a040480c20077000143e0901840d2007000142409080200200700014080927840034c7
  | 7, 2, 7 => 0x140809370049c007000140803081a414007000140809018408200700014085e2e840d2007000140809528411600700016a4095f84002007000140809a884016007000140809a804016007000140809a784002007000500b3304afc20017002800a043704002007000140809018407e007000140809019a49c007000140803082869c007000140809118200200700014080927840d24d7
  | 7, 2, 8 => 0x140809ac8400200700014080901842b0007000140809ab84002007000101203110042e8c7000140809a802002007000101203158042e007000142409278400200700014080908006ad557000143e09018049c00700014086e0800414007000143ea20480c200070001412103494c0c00700014080901840c30b700014080901806a9537000500a040480c20647000d00809018049c007
  | 7, 2, 9 => 0x1012a80802c2e00700014080901842be007000140809af0400200700014080308006ba00700014f409018049c00700014080901842b800700016b6090184002007000143e03080041400700014080901842b4007000140809018200e007
  | 8, 0, 0 => 0x2810120308006c80080281012030858c020080281012a808004a600802810125701820020080281012030c8400200802810120308004010b802812c4090184002008028101203080058c008028101203008549c0084a814080901840d2008020240610248042e00802810120308006c2008028101210009a4a600802d80080901840020082801584040480c200080281006100094c14008
  | 8, 0, 1 => 0x500a040480c20697028101203081a49c008020240610008282e00802810136801840020080281012030784002008280140809018401c008029fc080901840d2008028119e09018049c008028101203b38400200800014080901840c2607028101203b304002008028101203081d8020080001408030093814007028240610009a40c0080281006100085414008028101203b284002008
  | 8, 0, 2 => 0x14080901840e20070282406100081ad800802810124f018400200802810120308004016b8028101203330049c0080001408095204002007028101203083e002008028114409019982000802810120381040020080a014080901840027e802812d409018400200800014080908004a6007028101203085a4020080202406100085c008c8028255003080040c0080299408090184002008
  | 8, 0, 3 => 0x2811440908004a600802810a80901840d2008000141203080040c0070281012100094c004d802db40809018400200802810120300d509c00802810bc09018400200802810066608004140080281012230184002008a3014080901840020080281012030800696008022141203080042e0089801408090184002008028101203080045000802810120308184d20080281012030851402008
  | 8, 0, 4 => 0x998101203080042e0080281012bf080200200802810120308004d60084a8140803080041400802a881203080040c00802824061000818004d8028101203085bc02008028101203080043a0080a0140809018400253802810120308004005684a8140809018049c00802810120308006dc0080a1d00a040480c20018028101203080058600802810120308004006080a01408090184182018
  | 8, 0, 5 => 0x2810a80308004005280281012030800662008000500a040480c024e7028101203081a400bc8028101351018400200802810bc0927840020080a014080901840021584481408092e840020080281013500184002008028101203081a40063800014080901841c2007029fc0809018049c0080281270090184002008028101203b80400200802b08080901840d200802810120308004006f8
  | 8, 0, 6 => 0x20240610009a42e00802810a809018049c00802810120308006e6008b9014080908004a600802b640809018049c00802810120352840020085001408540184002008028101203308049c00802811440901840c20084901408090184002008000500a0401840020a70281006100093814008029fc0803080041400800014080943840020072801408090184010008b8814080908004a6008
  | 8, 0, 7 => 0x28101203258400200802810120308006ea00802ccc12035f84002008020255003080042e00802810a8030800414008028101203ba04002008029fc120308004fc00800015840901b04020070a01408090199820018280140809018642000802b5808090184002008028100610308041400802810120308234020084a81584040480c0200828014080901840010b80281144094384002008
  | 8, 0, 8 => 0xbd8140809018400200800014080901888028c702810133b01840d200802810124f0189c0200802b080809018049c00802810124f5f8400200828014ca040480c20008000140809018ac0200702812f409018400200802de4080901840020087a0500a040480c2001802810120308006f000802ddc08090184002008029f408090184002008028101203bb040020080281012030802c2a008
  | 8, 0, 9 => 0x981400a040480c200080281006100082800638028101203081a40c00802810120308005ee008028101203be0400200802b08080308004140082801408092780c20008028101203040042a00881814080901840020080281012031104002008001400a0404840a600744814080901840d20080a2540a040480c20018028101203009380063802810125708004a6008028101203081a4b6008
  | 8, 0, 10 => 0xa014080901840024e828014080901840006080a014080901a442001802810137e018400200802810120308006fa008028101203080040e0080a014fe040480c200180001408030884002007001400a09018400c00728014085e0480c2000802824ae03080040c0084d0500a040480c2001802994080901840c8008028114409018ac020080a01408f30480c200180001408095404016007
  | 8, 0, 11 => 0xa014080901840c20184481666040484002008028101203081f82a00802813040901840020080281012030800400b080281012100082ca6008028101203086040200802810120308020d20080a014080908004a6008280140809018414200802810120308005cc008022881203080042e0080281012030800700008028101203080068400802810120308004017f80202406100085c004d8
  | 8, 0, 12 => 0x282406100082c0c00802810120300939b0008b9014ca090184002008028130e09018400200802810120308004008c8028101203080053200802890120308004008c80a01408540480c20018028101203c30400200802810120308004018580a0141203080040c008028101203c204002008028101203084a8020080281012030860c02008000140809019982a00728014080901840d6008
  | 8, 0, 13 => 0x2810120337040020084481408030800414008028101203080071400802810120308004c8008028101203009380c00802810120308004018984a81408090182002008028110a0901840020087381408090184002008448140809018049c008028101203080071000802b081203083040200802810120308004ea00802810128208004a6008028101203080057a008a481408090184002008
  | 8, 0, 14 => 0x28131e0901840020080281012032e04002008000140809081a4a6007028100610008280c00894814080901840020080a0140809018400263802994080901840d200802810120311040028c80a01584040480c200180281012100094d020080289008090184002008028101203080ac02008c7014080901840020080281012030863402008028131809018400200802810138b0184002008
  | 8, 0, 15 => 0x2810127c01840d20080281006100400414008000141203081a40c00702810bc0901840d2008c90140809018400200802b0808090184116008028101203080051e00802ccc0809018400200828014fa040480c200080281012bf2e8400200802810122308004008c80282406100081b22008028101390018400200802810124f01840d2008028101210009f8a6008028101203040049c008
  | 8, 1, 0 => 0x280140809018409200802810120308004002f8028101203330402a00802810139401840020080281006100082ac2008280140809018400052802810120308284d20083a014080908004a600802024ae03080042e00802810121060804a600802810a809018c002008280140809018882000802810124f01840024d82801408090197420008028101203081a400608c981408090184002008
  | 8, 1, 1 => 0xa01408090184002068029940803080041400802810120308005640080a0101203080042e00802810120308005a00080281012a8018400200800014080900938a600702810121000854a60080a2240a040480c200180282406100094c0c0080001408540184002527029940809018049c0083a0141203080040c00802810120308004d20080281012033b0049c00802810bc032e84002008
  | 8, 1, 2 => 0x14080901840d600702810127c018049c0086481408090184002008000141203009380c00728014080901840008c802810bc09018049c008028240610008540c00802810120308006d8008cb814080901840020080001408100094c1400728014080901840140080281012035f840d20080202406100082c2e008028132c090184002008ca8140809018400200802810124f018049c008
  | 8, 1, 3 => 0x28100610008280060802994120308004fc008028101203080063c00802810126608004a600802810120308007300082801408850480c20008000140610008280c00702810120300a849c00802810bc0308004140080a01408090184010018028101203110042a0080001408092b82002007028121a09018400200800014480901840020070281012030093800608028109e030800414008
  | 8, 1, 4 => 0x2810120308006240080281012c40184002008028240666080040c00802810120311040d20080281012032e840d2008029f40809370400200802e6c080901840020080281144090184002008028101203248042a0080282406100081b34008000140809078400200702810120308004004d80281012100094c0155802c64080908004a6008028101203cc84002008029f4080901840d2008
  | 8, 1, 5 => 0x281012100094e300084a8141203080040c00802810120308678020080281012035f8049c00802810120308124d2008000140809118400200700014fe0901840fc00700014fa7c01840020072801666040480c2000802811ba090184002008ce81408090184002008028101203081a400528000101203081a42e0074a814080908004a60081a0140809018400200802810120308004019c8
  | 8, 1, 6 => 0x958140809018400200802810120308684020080281012030800400e980281006bf0800414008000500a0404840025370281340090184002008b88140809018400200802810121000938a6008028101203080040153802a70080901840020080001408850192402007029fc080908004a600802810124f08004004d80281012030867c0200850014080901840d20080a014ca040480c20018
  | 8, 1, 7 => 0x281013a201840020080a014085e0480c20018028240610009380c00828014080901840d200802810121030804a6008a30500a040480c20018028101203081a414008029f40809018049c00800014080901a2002007029fc1203080040c00831014080901840020080202406100094c2e0080a0140809018428a0180a01408092780c2001850014fa0401840020084a81408090188802008
  | 8, 1, 8 => 0x281012032e8049c0080281013a40184002008029f408030800414008028101203d184002008028101203082f4d2008000140809018400e00702810a80908004a600802810125708020020080a0140809018400260844814240901840020084a81408090192402008028101203081a4008c80a01408093e00c20018028101203080069c0085001408032e84002008000500a090184002067
  | 8, 1, 9 => 0x280143e0901840020080001408090189c02007028100622080041400800014080952840020070281012030093800528ca9400a040480c2000850014080308124020080282406100081b4c008028240610308040c008000101203009382e007028110a0901840d2008020240610008542e0080a01408090184002a18d2814080901840020082801408095400c20008028101203110049c008
  | 8, 1, 10 => 0x2810120308007580080281012100094c006380281012032e040d200802eac08090184002008500140809018049c00802b08080908004a600802810125701840020084301408090184002008028101203080075400802812480901840020080281013a901840020080281012030800750008000100610008282e007028101203080074e008028101203248049c008029501203080040c008
  | 8, 1, 11 => 0x28101203080051600828014080901840004d802b081203080040c0080a014080901afc200180281012033404002008020240666080042e00802ccc080901840d20080281012030802c006085001408030800414008490500a040480c20018028101210040041600802eb8080901840020080001666095f840020070a01408099400c20018d6814080901840020088e81408090184002008
  | 8, 1, 12 => 0x2801408030800414008029e80809018400200832810ee09018400200802810120300938ea008a68140809018400200802810125727840020080a01408090184002008028101203080075e008028101203080055800802810120300938008c83a014ca040480c20018028110a030812402008280140809018049c00800014080901840c80072801408a20480c200080281012030093814008
  | 8, 1, 13 => 0xa014080901888200180a014080901974200182801408096380c20008bd8500a040480c20018d9014080901840020080281144030800542008028110a0308004140080a014fa040480c2001802810120344040020080281012030800762008028110a09018049c00802810061000828008c802ce4080901840020080281012030800401b0802810061000828018580281012030800416008
  | 8, 1, 14 => 0x2aec0809018400200802810124f0800416008311400a040480c200080282406100081801b480281012030809c02008028101203081f8006080a0140809018400252844814080908004a600800050080901840021770281366090184002008020240610009382e0080281012030800674008959400a040480c200080281012a801840d20083f8101203080042e0080281012034104002008
  | 8, 1, 15 => 0x14080901840d200702813720901840020080a2800a040480c20018028101257018400e008448141203080040c008020240610308042e008028101203dc04002008028101203080050200802810120308004014c80281012030800722008028136e090184002008028101203db040020080a01408090184092018da814080901840020080281012100094c0c00802ccc0809018049c008
  | 8, 2, 0 => 0x2811440901840d200802810121000d58a60080a1400a040480c20018028101203081a4004d8000d0080901840020070a014080901840020a8028101203086ec020080281012030846802008000140809370400200702810121004004a60080281012ab018400200802ee8080901840020080299412030800400638021501203080042e00802b08ca09018400200802ccc08030800414008
  | 8, 2, 1 => 0xa01408850480c200180281012a8018049c00802b2808090184002008028100610009a414008028101203080054c008028101203080077a008028100622080b802008610101203080042e0088e9400a040480c20008028240610040040c008000143e0901840020072801408092b80c200080a014080901840028c80a0140809018400299802ef008090184002008028101203009a49c008
  | 8, 2, 2 => 0x2801408090184016008000140809018049c007028101203080042a00802994080908004a60080a1400a040480c2000802a70080901840d2008948500a040480c2001800014080927840024d70281150030800414008028101203080053e00800014f409018400200702810120308005540080281012a40184002008028101203080077c00802811ba0901840d200802810120308004a6008
  | 8, 2, 3 => 0x2810127c08004a60080001412100094c0c00702810bc0908004a6008028114409018049c00802810124f01840e200802810120300938004d8b9014080901840d2008029941203080040c008028119e09018400200802d4808090184002008000140803080041400702810124f08004a60080a01666040480c2001800014085e2e84002007501d0080901840020080281012107c004a6008
  | 8, 2, 4 => 0x29781203080040c00802c640809018400200802810120308184026080281012034384002008028101203080078200802810121000a84a600802811440308004140080281012035984002008028101203330400200802f000809018400200802810120304004008c802810061000828004d8028249e03080040c00802810125d08004160080281006100082b7e0080281012100094c00608
  | 8, 2, 5 => 0xa01408095400c200180281012030093801538e18140809018400200802824061000a840c008028101266078400200802812700908004a600802f080809018400200802810125701840d200843014080901840d200802810120308006a80087a014080901840020080a014080901840026980282406100081800608028110a090182002008028101203080040155802810130e0184002008
  | 8, 2, 6 => 0x500a040480c20017028101203080049c0080281012034884002008028101203080078c008029fc08090184002008001400a1f0480c20007b90140809018049c0080281012bf08004a600802810120308184006084d01408090184002008028138a0901840020080281012030800400728020240610040042e008028101203087100200802810120308004e20083601408090184002008
  | 8, 2, 7 => 0xa01408a20480c20018000140809019a02000702b64080901840020080281012a801840160080281012030838402008029f4080908004a6008028101203081a5b80080a014080901840024d8028101203080074c00802810120308184020080281013c70184002008b9014080308004140080281012030802cd200828014080901840a6008002180a040480c200070a014080901840d2008
  | 8, 2, 8 => 0x2810ae0308004140080001012100094c2e007029f41203080040c0080281006100082b540080281012030800401c8802810122208004a6008328101203080042e008918140809018400200802810125d08004a6008028101203081a674008001400a040480c9c007028101257018049c008280140809018402a00802810a809018400200800014080901841160070281012030800400848
  | 8, 2, 9 => 0x1408a2018414200750014080908004a6008000240610008182e007021781203080042e00802b0808090184002008028101203e504002008028240622080040c00802824065d080040c00802810121024804a6008020249e03080042e0080281006100082b5800802813920901840020080281012100094dee0080281012100094c00528001400a0401840140070281012a80183002008
  | 8, 2, 10 => 0x2024061000a842e008028240610248040c0080281012030082c9c0080281144090184016008000140809018300200702810120308004f2008000140809018c00200728014080901998200080202406100085c00608028101203081f8d20080a0140809018049c0080282406100081800528000140803080b802007028109e0308840020080281012030800400bc800014ca090184002637
  | 8, 2, 11 => 0xe6814080901840020083a014080901840d20080281013cc01840020080281012100094c008c802810120308304d2008028101203080380200828014080908004a60080299412035f840020080281006100082c140080281012100094c140080281012030800401cb80a5c80a040480c20018500141203080040c0080281012100094e6e00802810120308004002d80a01408030800414008
  | 8, 2, 12 => 0x281218090184002008000142409018400200728014fe040480c20008029f4ca0901840020080281012030800401b4802824061000818008c8da8140809018049c008280141203080040c008028110a0908004a6008028240610008280c008a2014080901840020080281012a80800416008028101203081a4a6008028120c090184002008028139c0901840020084481408090802002008
  | 8, 2, 13 => 0x28101203009f89c00802811440901840fc008028101203081a53600802a141203080040c00802810120308004b600802810120308007a20080281013d0018400200802810120311004008c8000140809019a49c00702810133b018400200802810120308054d200800050a0050202406107280140809018409c0086281408090184002008028101203e7840020080a01408092b80c20018
  | 8, 2, 14 => 0x28101203080053c0082801408540480c200083e8101203080042e008028100610009f81400802810120324804008c802ccc080908004a600802f500809018400200828014080901840c2008028101203009399c008028110a090188802008000140803081a414007e9814080901840020080281012030800430008028101203330042a0080281012ab018049c008e901408090184002008
  | 8, 2, 15 => 0x281006106080414008eb0140809018400200802b0808095284002008448140809278400200802810120300938a6008020240622080042e00802ccc1203080040c008028101203080200200802f540809018400200802024065d080042e0080a014080901840020b802810120333040d20080281012030803002008028101203080c0020083a0140809018049c008028101203608049c008
  | 8, 3, 0 => 0x2810120308006ac0080202406100085c005283a014080308004140080281012030875c020080281012030093954008
  | 9, 0, 0 => 0x500140809018400200802810120308124020080281012030800400528000101203080042e00702810120311040020080281012032e84002008029f4080901840020080281012035f840020080281012030800542008028101203080040060802810127c0184002008000141203080040c00702810bc09018400200802810124f018400200800014080908004a60070299408090184002008
  | 9, 0, 1 => 0x14080901840d200702810120308004160080a01408090184002008001400a040480c200070281012570184002008b901408090184002008028114409018400200802810120308004004d800014080901840020070281012a8018400200802810120308004d200802ccc08090184002008028110a09018400200802810120308004008c828014080901840020080281012030800414008
  | 9, 0, 2 => 0x28101203080040063802b080809018400200802810a80901840020080281012030818402008000500a040480c20017028101203080049c008029fc080901840020084a8140809018400200802810120333040020080001408030800414007000140809018049c007028101203080042a00802810120308004a60083a01408090184002008028101203083040200802810120308004fc008
  | 9, 0, 3 => 0x281012030802002008028101203080040c0084481408090184002008
  | 10, 0, 0 => 0x1408090184002007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 58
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
  | 0, 0 => 0x3c00e380e3300380038730ec0007ffffffffffff0000001ffff00000000ffffffffc00000000003fff8000000000000ffffffe0000fc01ff00fc00ffc03c007c07c0f871f8fc7c0fc00f0f0fc030e0f0200783c1ce38ce333038e03b732effffffffc0000000000000000000
  | 0, 1 => 0xe001fc00e000ff000000700700f8000000000fc3f0f00e000e00c3900003c00e000e3000000000700eb800700000e03f0c00e01ce00c3d00003c00e000e3000000000700ebfffffffc0003ffff0001ffe003f00000000ffff00003fff8007ff03800700000003f0000001c00003c
  | 0, 2 => 0xffffffff000000003fffffffffff800700000003f0000001c00003c000000000380e0300380038030e400000003fffffffffffffffffff00003c00ffffffffc380038730eff000000000000000f001f00000000000000fc0000003c000007c0038e0703800fc3f0f00fc1cf00f3d
  | 0, 3 => 0x78000000000000038e03b00000000000000fc3f0f00fc00e00f39ffffc3ff1fff1cfffffffff8ff17fff80003ffffffff0000001ffffff87c3e3e38c1cccc38e7c4f32100e18f38f81cf8c3301c6013c37a00003c00fc00ffc00000000700ebfffffffff1fc7f3ff1fff1ff3c6
  | 0, 4 => 0xe381c0e00000fc000000700000f001e00000000000000e380ec00001ffe3ffffc7f03cffc7f8c7fcf0bffff038000000000ffffffe0000ff81ffe0fc00ffc03c007c07c0fbfffffffc0fc3f0f00fc1cf00f3d000000000380e0300380038030e40ff803fff00000fff0000fff001
  | 0, 5 => 0xfc000000fc00000f00e381c0e0000000000000000000000000f00380038c000000001c03a0000000003f0e03003f003803ce78e00fc7ff03c0f0f0fc1cf1f0c2000000000380e0300380038030e47ff8fffffffc0ffffffe3ffffc3
  | 0, 6 => 0xe381c0e0fc0f03c3fc0f8c3fc3087ff80ffc7ffc03fffffe3fe3fc1e07fc01f000ffc03c00ff03803f000000003ffffffff000000000001f803fe0fff003fc3ff00fc7fc0ff00003fc0ffc00fff001f000fc100783c1c1c731cccfc71fc48cd138e0703800fc000000fc00000f00
  | 0, 7 => 0x3c00e38ce3330380038730ef800700000003f0000001c00003c1c7e3f1f03f0fc3c03f073c03cf470180c0c7e0f83c3fe063e23c79e3f9fcfce07c1f0f007e70770e18000000000003ffff0001ffe003f03fe00fffc00ffc03c007c07c0fbf1e70c707e3073ccfe39fec3c85
  | 0, 8 => 0x3c00fff0fffc0380038730ef800700000fc3f0f00e01ce00c3d0001ffff0000ffffffff800000fffe1f0f8f8e338ccc0e380edccbbe001fc00fc00ffc00000700700f801e0f0700000000000000000000ffffc3ff1c7f1ccffc7ffc78cf13f007fc000ffc00ff0ffe0fe0fc1
  | 0, 9 => 0xfffffffffc00ffc03c007c07c0f871f8fc7ff03c0f0ff03e30ff0c2fc01ff000000000000000000000001e000038e338ccc0e380ec0c39e079fc1ce38cff33038e73b732fc01e70f8c71cc73330e380ec33440000000003f0000003f000003c038e0703800000000000000000000
  | 0, 10 => 0xff81ffe0fff0fffc3ff07fc7fcff8e0703800000000000000000000ffffc3e3000000003ffffff8cd13fffffffffffc0000fffe001ffc003fe00ff03ff003fc3ff83f83f04000000000000000000000000000e381c0e003f0000003f073c03c0001e0f073ffffffff0e380edccbb
  | 0, 11 => 0xffffffffc0000007fffff007fc03ffffff00fffff01fffe00000000fc0000003c000007c003fe1f0f8c7fcff3f3ffc7ff23f7de381c0e000701c0c007070400c13800700000fc3f0c00fc1ce00f3d1c7e3f1ffc0ffffffc0fffffc3fc01e0f0700e0380c00e380ec0c39
  | 0, 12 => 0xfc000000fc00ffc03c007c07c0038fe7f3f38ff3fcfc0ff9cfdcfbfffffffff000000003ffffff8000001e0f070000000000e380ec0000fffe00000000000000000000000001e0f073fffffffffffe0edfffbffffffffe38ce333038e03b732ec01e0f0700000000000000000000
  | 0, 13 => 0x783c1c00000000000000000003f0000003f0000000f001f01f00000000000ffffffffc0000007ff000ff803fffffffffffffffffffffff87c3e3000000003c71fc48cd1001e0f073ffffffff0e380ec0000ff87c3e31c731cccfc71fc48cd1001e0f0738ff38ccc0ff80edcfbb
  | 0, 14 => 0x71f8fc7ffe3f8fcffe3e3effcfb00783c1ce00c0303000e0037020bffffffffffffffff00000000000fc01fffffc00ffc03c007c07c0fbf007fc00000000000000000000000783c1ce000e3000000000700e801e0f0738ff3fcfc0ff80edcfbb
  | 0, 15 => 0xfffe3c1ce38ce3333fffffff32ec01e00000000000000e380ec0000fffe0000ffff00003fffffffff000000000000000000fffe0000000ffffc0e0000000003ffffff80003fff8000000000000ffffffe0000ffffffffe000e3000000000700e801e0f073ffff8ccc0e380edfffb
  | 1, 0 => 0x3c00fc00e3003c000007c0ebfe1f0f8ffffffffff1c7f123344e381c0e0fffffc3c3ffff3c7fff7fe07ff800000000000000000000fc01ff00fc00ffc03c007c07c0fb8fff03fc0ffff0ff0fffcfe0ffd038000e003f0003c03f003c03c040000f003f003ff00f001f01f03e
  | 1, 1 => 0x38600e30073000cc07180480d03f007fc03f003ff00f001f01f03effffffff0000fc000000700000f38e0703800000000000000000000007800000380e030038e03b030e7f0070003f003ff00f001f00003cfc01ff00fffffffffc007c07c0fb8e0703800fc3f0f00fc1cf00f3d
  | 1, 2 => 0x1c7e3f1ffc0f03c3fc0f8c3fc30bffff0ffc0ffc73ff0fffffe0fc5e381c0e0ffffffffc3f073c03cf401e0f073ffffffff0ff80edcfbbff87c0e000701c0c3c71fc480c13f007fc03fffffffffffffffffff00000000fc00ffc03c007c07c0fbfe1f0f8c7fcc7333ffc7f123f44
  | 1, 3 => 0x1c0603031c0300c0fc018c08c103fffffffc000000000e380ec0000e381c0e003f0fc0003f070003cf3ffff0f8c71cc7333ffffffe3344ff860000000000003c71fc48000001e0f073fffffffffffffffffff00000000e38ce333038e03b732eff0000003f003ff00f001f01f03e
  | 1, 4 => 0xe381c0e003f0fc3c0000700000f0000000000003ffff0001ffe003ffc01c0000000fc003c007c0000f3f007fc03f003ff00f001f01f03e1c7e3f1ffc0003c03c000c07c00801e0f073ffff8cccfffe0edfffb00000000e38c0000038e0007320000000003fffffffffffe001ffc0
  | 1, 5 => 0xff87c3e31c731cccfc71fc48cd13fe1f0f8c700c7333f007f12304400003f1fffffffffc0000007fffc00070f8c71cc733300000003344fc7fff1ffc0fffc3fc0ffc3fc3f87000fc03f0000f00f000301f002fc003c00fc00e3003c007c07c0ebf1e7fc73fe33ffccfe39fedfcbf
  | 1, 6 => 0x783c1cfc00ffc00000000700eb8e0703800e03f0c00e01ce00c3dfc000000000000003c007c0000000ff803800fc000f00ffe0fe0f01e381fce0e3f0ff3c03f073c73cfc01f8007c003c000f003e00e00c0fc000000000000003ffffff80003ffff03800000000000000000000
  | 1, 7 => 0xfc000000000000003c007c000003fff803fc00000000ffffffe0fc1ffffffff1c731cccfc71fc48cd13fe1f0f8c0000000000000000000fffe3c1c000000003ffffff80003f01ffc0ff00fff03f007f03f07effffffff000000003ffffff8000001e0f073ffffffff0000001c03a
  | 1, 8 => 0xffff0000038e000732000000fc7ff03c0f0f0000001f0c2e001c000ffffffffc000700000f3fe0703800fc3f0f0ffc1ff00f3d000000001c731cccfc71fc48cd13ffff03800fc3f0f0ffffffe0f3de38000000000000003f073c0000001e000038e3380c00e380edccb9
  | 1, 9 => 0x1c7e3f1fffff03c3ffff8c3fff0800000003f03c0000f03e001f0c003fe00ff03ff003fc3ff83f83f07fff803fc00000000ffffffe0000ff87fffffc7f1fcffc71fc4fcf1bfff800000e0380c0ffffffe0c391c7e3f1fffffffffffffffffffff8e0703800fc380c00fc00e00f39
  | 1, 10 => 0x783c1ce000e300038e03b700ebfff80003f0000000ffffffff0001c003f00fc00ffc03c007c07c0fbfe1f0f8c7ffc73ffffffffe3fc5ffffc3e3000000003ffffff80003fe1f0f8c71cc7333f1c7f123344e387c0e303f3fc3cc3f1f3c83df400000003f03c0f0ff03e30ff0c2
  | 1, 11 => 0x78001c03ff003303ff83b03f07f007fc03f0000000f001f01f000ff87c3e3ffff1cccfffffc4fff100000000071cc0000f1c60003340e001fc00fc00ff003c007007c0f801e0f0738e338ccc0e380edccbbfffe3f1ffc0f03c3ffffffffc30871f8000000000000f03e30e0000
  | 1, 12 => 0xe381c0e0fffffffffffff3c7fff4000003fc0ffc00ff00000000fc10000000003f0fc3c03f073c03cf40ff800000ffc00000ffe0fe0fc000783c1cffffffffc38e03b7fffc0000f003f003ff00f000001f03a00783c1ce38ce333038e03b732ef8e0703800fc3ffff0fc1ffe0f3f
  | 1, 13 => 0xffff03c3ffff8c3fff0bffff038000000000ffffffe0000fffe0000000000003ffffff8000071f8fc7ff03c0000f03e001f0c000783c1cffffffffc38e03b732ec0007fc03ffffffff0000001f03efffe0000000000000000000000000ffffffc0fffffff0ffe0fe0fff
  | 1, 14 => 0x78001c038c0033038e03b032078e0700000e03f0c00fc1cf00c3d00780000ffffffffc38e03b030e7fff80003fffffffffffffffffff00000000000000003ffffff800000000f073ffffffff0000001ccbb007e001f03ff003fc3ff83f83f078e0703800fc3f0f00fc00000f00
  | 1, 15 => 0x783c1ce38c0000038e03b73203fe1f0f8c0fc3f0f00fc1cf00f3de381c0e003fffc3c03fff3c03ff7f007fffff003fffff001f01f03f00783c1cfc0f03033c0f8037c3080000f0038e338cc00e380e1ccbb1c7e3f1ffc0f03c3fc0f8c3fc3080ff8f3ff8fff8cff0ffe0ffcffb
  | 2, 0 => 0xff87c3e3fffffffffc71fc4ffffc0000f003ffff8c00fffe001fffafc01fc00e000ff003c007c0700fbf0070003f003f000f001f01f03ce381c0e0ffffffffc000000000038fe703800fc3f0f00ff9cfc0f3d03fe00ff03ff003fc3ff83f83f0401e0f0738e338ccc0e380ec0000
  | 2, 1 => 0x783c00e380e330038e03b730eff1e7fc73f003ff00f001f01f03e00000000ffffe0303fff8387ffe7f0000003fffc0000fffff01ffc000783c1c00000000000000000003fe07ff83f003ff00f001f01f03eff87ffe3fc00ffc03c007c07c0f800000003ffffffff00000000000
  | 2, 2 => 0x78000003f0fc3c038e03b030e78fff03fc0ffc00ff0ffe0fe0fc11c783f1cfc0c03c33c0e0c37c20b8e0000000fc380c00fc1cf00f39fffffffffc0f1fcffc0ffc7fc31871f8fc7c00000f0f000030e000200783c1ce38ce300038e000732e801e00000000000000e380ec0000
  | 2, 3 => 0x783c1ce3ffe33303ff83b73fec0007fffc0003ffff0000000003fffffffffffffffffc38e03b732ec00000003fffc0000fffe001ffc0e381c0e000000000000000000003fffffffc0fc000000fc00000f00fffe00ff03ff003ffffffff83f040ff80000000000000ffe0fe0000
  | 2, 4 => 0x1ffffffffffffc0000007ffff8e0703800fc3f0f00fc1cf00f3de381c0e003fffc3fc3fff3f83ff78e070383fffc0000fffe001ffc0ff81ffe0fffffffffff07fc7fcfffffffffc00000000fffffffffffff87c3e31c001cc03c007c00c013fe07ff83f003ff00f001f01f03e
  | 2, 5 => 0xfc01ff00e000ff000000700700fb8e0703800003f0000fc1cf0003c00000000ffffffffc000000000e001e0f0738e338ccc0000001c03afc79ff1cffffffffff8e7fb7f2ff8e070380000000000fc1cf0000000000000fffffffffffffffffffc00000003fffc0000fffe001ffc0
  | 2, 6 => 0x3ff000003ff80003f0000000003fffc00fffffe0ffffc100783c1c00000000038e03b00000000000000fc000000fc00000f00ffffff00fc00ffc03fffffffc0f80fe003f00ff000fc0ff80fc0f8103fe00ff0000003fc00003f800078fe7f3f3ffffffff0ff9cfdcfbf
  | 2, 7 => 0x1c7e3f1fffff03ffffff8fffff0ffe1f0f8c0fc3f3f30fc1ff20f3dfffe0000000000003ffffff80003f007fc000003f000f001f00003cff87ffe3fc73ffccfc71fc4fcdfbf0070c0070007300f001f003004ffffc0000000fc003ffffff800f00ff803fffffc00fffffe0ffffc1
  | 2, 8 => 0x3fe3fffffff03ffc3ff83ffff0f8e070383fffffffffffffffffff0000000003f0fc3c03f073c03cf7fe1f0f8ffffffffffffffffffffff81c3e01c701ccc3c707c40cc10000000000ffc00ff0ffe0fe0fc100780000000000003ffffff80003fffffffc0003f0f00001cf0003d
  | 2, 9 => 0xfc0000003c000007c003fe1f0f8c000073330001f12000400000000fffffffffc000007c003f007fc00000000000000000000000000000ffffffffc0000007fffc01e0f0738fff8cff0ffe0ffcffbfc01ff00fffffffffffffc07fff801f8f07f8e3f8ccf0e3e0efccfb
  | 2, 10 => 0xff87ffe3fc00ffccfc007c4fc0fbfffffffc0ffc00ff0ffe0fe0fc103fe00ff00000000000000000003fffffffff03c0f0ff03e30ff0c21c7e3f1f00000000000000000003fffffffff003ff00ffffffff03e00783c1cff8ce3333f8e03b7f2eff007fc03fe03ffc0fe01fe1fc3f
  | 2, 11 => 0x783c1c00000000000000000003f007fc7ff03fff0ff001f01f0feffffffff0000ffc000007c0000f801e0f0738e038cc00e000e1cc3bffffc000000000003ffffff8000001e0fc7ffe3f8fcf0e380edfcfbfc01ff00fc00e3003c000007c0ebfe1f0f8c00000000f1c7f120000
  | 2, 12 => 0xfc01ff00fc0000003c000007c0038e0703838ff3f0f00ff9cf1cfbdfc01ff00000000003c007c00000001e0f0700e0380c00e000e00c39e381c0000000fc0003f073c000f001e0f0738e338cccfffe0edccbb00783c1c0000e333000003b000effff800038e300000fffffffcc80
  | 2, 13 => 0xe001c00003f0fc3c0000700000f00ff803fc000000000ffe0fe0fc1ffffc0e0fffffc3c3ffffffffff40000f0738e338ccc0000001ccbb0000000000000000000000000003fe07ff83fffffff0ffffff1ffff0000000003f0fc3c03f000003c038e070383ffc3f0f0ffc1cf1ff3d
  | 2, 14 => 0xffffffffe38ce3333fffffff32efffffffff8ff3fcfc0ff9cfdcfbf00003c00e38ce300038e000732ebffff03800fc3f0f00fc1cf00f3d00000000e38ce3330380038030e7fff80003ffffffffffffffe000003fe00ffffffffffc3ff83f83f0780070003f003ff000001c00003c
  | 2, 15 => 0x3c0000000000000000000003fe07fc03f003ff00ffc1ff1f03e00780000e38c0000038e03b732038fe0f0738e338ccc0ff9cfdccbb00000000ffffffffffffffffffff8e0703800fc3f0f0ffffcf00f3dfffe3c1cffffe3333fffffffffec71f8fc7c00000000f03e30ff0c2
  | 3, 0 => 0xfc01ff00ffff00003fff8007ff03f007fc03f003ff0000000000000ffffffff0000000000000000000380070003f003f000f001c01f03ce001c00003f0fc0003f070003cf38fe7f3f3fffffcfcffffcfdfffffc01ff000000fc000000700000f001e0f0738e3000000e38001cc80
  | 3, 1 => 0xe001c000fffffc003ffff007fff000000003ffffffff0e38001cc80e3f9fcfce38ce333038e03b732eff007fc03f003ff00fffff01f03effffffffff8cfff33f8e7fb7f2fff007fc0380038c000000001c03afffe3c1c000000000000000000000000000000000000fffffffffff
  | 3, 2 => 0xffffc0e0fffffffffffffff83cf7fff80003fffc0000fffe001ffc0fffe3c1cffffffffffffffff32effffffffc00000000fffe0000000fffffffffffffffffc007c07c0fbfffffffffffffffffffe001ffc00001ff00fc00ffc000000007c0fbffe7fff3fff3fffcfff9ffdffbf
  | 3, 3 => 0xe38000000380e03003f073c030e7fffffffc000000000fc1cf0000000783c1cffffffffc000000000038fe7f3f00000000000000000000ffffffe0fff0fffc3ffffffffcfc00000003fffc00000000001ffc0fc003c00e000e3003c007c0700e80000f0038e338ccc0000001c03a
  | 3, 4 => 0x783c1ce38ce333000000000000000703800fc3f0f000000000f3d00000000ffffffffc380038030e7ffffffffffc3fff0ffc1ff1ff3fffffffff000000003c007c000003f007fc03ffc3ff00ffc1f01ff3ee380000003f0000003f073c03c03ffffffffffff8cccfffe0edfffb
  | 3, 5 => 0xffffffff0000000000007ff800fffffffc73fe33ffccffffffffcbf00000000ffffffffc3f000003c038e0703800003f0f00001cf0003dffffffff03f0fc3c3ffffff83cf7f007fc000003ff000001f00003efc79ff00fc00ffc03f8e7fb7c0f8000000038e3380c00e380e1ccb9
  | 3, 6 => 0x783c1cffff00003fff8007ff03fe07ff800fc3f0f00fc1cf00f3d1c7e3f1ffffffffffc0f8c3fc3080007fffc0000000000000000000fffffffffffffc3c3ffff3c7fff7fff80003fffffffffffffffffc0000000000000e0000000000000e3f1e7fc700000000000000000000
  | 3, 7 => 0xfffe00000000000000007ff80003ffffffff8e3000000e38001cc80ffffffff0380e0300380038030e7fff8f00380038c00fffffffc03afc79ff1ce38ce333038e03b732effffffc03ffffff00ffffffffffee3800000ffff00003ffff3c7ff0000000003f003ff00f000001f000
  | 3, 8 => 0xfc01ff00ff8cffc03f8e7c07f2fb8e0703800e0380c00e000e00c39ffffffffffffffc03ffffc07fffb8e0703800fc3f0f000000000000fffffffffffffffffffffff80003fffff3f38ff3fcfcfffffffcfbf00783c00e000e300038e03b700ebfff800000fc00000ffffffe0f00
  | 3, 9 => 0xe3f9fcfc03f0fc3c03f073c03cf7f1e7fc73ffffffccfffffedffff00003c00ffffffffc000000700ebfffffc03f003ff00f001f01f03effffff0000000000000000000003fffffffff0000000f000001f00000780000ffff00003fff83b7ff03800700000000000000000000000
  | 3, 10 => 0xfffe3c1ce38ce333038e03b732efffffffffffffffff0fc1cf00f3dffffff00000000003ffffff80003fffffffffffc0000fffffffffc0fc01ff00ffffffffc00000000003fffffc03ffffffffffffffff03e00000000e38ce333038e00073203f1e0f0738e338cccfe39fedccbb
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x24987c24e380e3300782179730ec0007bffedb6adaaa00000017fed92452292ffffffffd124c9680003fff8400124952555ffffffe8012fc11ff00fc90ffc03c927c97d4f95552c9489fc09f0f2fc0b0e5f0e24f87c3ce38ce333078e17b732effffffffe492a4aaa89240812ae1
  | 0, 1 => 0xe411fc00e490ff000c92749754fa8a2512909fc3f0f00e814f04c3924987c24e280e3200682169730ef822710909e43f0c02e41ce05d3d24107c00e080e3000482149710eadb75dad800036fff00017fe003349228949ffff24003fffa007ff33800710009243f0002241c20553c
  | 0, 2 => 0x6dbadd6d000000002edb3697ffff904750019243f4003249d24d53e208844242380e0300380138130e400000001b6d5b55576dbf7ed51eb6dd7eb6ffffffffd7a6dfff30eff950400124952555f6dbf7e801249228949feda24003edb2007ff338e2713909fc3f0f02fc1cf05f3d
  | 0, 3 => 0xb6fc10004925495557aedffa004b8e2713909fc3f0f02fc1cf05f3ddbef83ff1f7f1cfffb7deb68ef17fff84000924090008924080550c92250a8ae38c38ccc78e484f32209c59f30f838f8c33138e537c67ab4117e00fc90ffc014825c9710eb7ddeef6f71fc7f3ff1ffb1fb3c6
  | 0, 4 => 0xe389c4e426d0fc280ad072817cf6dbf552912d9765f55ebb7fe88331f763bdbd86f03cff46f8c7e8b0bffff53912d9765f5ffffffe8a33ff99ffe4fed0ffe83ed27e97fcfffffffffedfebfafaafe5cf17ffd6088c4242790e4300b90338174f52b3226dbf24090fff2488dbf50d
  | 0, 5 => 0xdb67abdb924a92aaa2490004ab01248a2526dfe89000afe48017fccf3cde6f6924a92aa8240020028859043f00392439c003248d25d53e6188c46427f0e4300bf033817cf78e20ac6e44a92a5a2fc1cf120d0249854246380e1300782179330ec7ff8efff6dbc0fffddbe3dfaac3
  | 0, 6 => 0xe389c4e44a45916956468e3a288c6fb80ffc6dbc03ffcdb62da2ac1e067c41b249ffc03c89df0a957f36d9eaf6fffffffffcdb725b2ac01f983be4db6003fc37620f56a80ff04043fd292925aaf249f248ad324f87c3c8e398e665a38ea4c66978e2713909fc2d0a02fc08805f2d
  | 0, 7 => 0x24d87c34e38ce333078617b730ef822710909a43f0802a41ca05d3d1c763b1bb5ba6e96a9b971c5d770e2391c9cee0f83c3ce066e26c79c771b8d8c47c1f0f0c7e64764e19248a252649292555892577f2ad203ee00ff6eda6d6a9edb7e937f7f63a60cf07c7073ccec71ac83985
  | 0, 8 => 0xb6997ea4fff0fffc17a25fd730ef8a2712909fc3f0f02ec1cf05d3d492366b6492592aabfffa00200876c1e0f0dc719c666971c56ce65af411fe00fc90ffc01c927c9754fbfffffffe492a4aaa89240812ae1db6783db1c7f1ccff87de868cf13f047fc0244964a55849205b2020
  | 0, 9 => 0xfffffffffedaffeabedb7e97fffc71d8ec6f603c0f0fd03e30fa0c2fc11ff009000928020000004808093e1d0d38e338ccc1e385eccc3be4f9fc3ce79cff330f9e77b776fc93e64f0d555956661e385ecb3564100804027f024000bf020017c33efbfbffe492a4aaa89240812ae1
  | 0, 10 => 0xff99ffe4fff0fffc3ff27fd7fcffaeaf37b6492a40a089240812ae1fffe9141492549557ffffffacd5bfffffffffffedaaafffe881ffed03ee00ff036f003fc36d83682b05248a25264928000089240012ac0e389c4e427f0fc3c0bf073c17cf6dbf5fafbffffffff5ebb7ffccbb
  | 0, 11 => 0x92452292ffffffffd124c9695433f4cffd27ffffff00fffff25fffe48008900fc9024003c922007d433ee3f1f9cffcff3f3efc7ef27f7dc30180c004701c0c087060404c13862711909fc3f0c02fc1ce05f3d1c763b1bd80f4bd7f40fddfe834893e1f0f38e338ccc1e385edccbb
  | 0, 12 => 0xfc11bb00fc90ffc03c927c97d47b9fe7f3f39ff3fcfc3ff9dfddfbfffffffffdb6fdbfffffffffeabcc93e1f0f30c330ccc1e385ed88b3fffe100000000000224902000003ffffffffffffffffffffffffffffffffffff3cef3bba7cf17b7bbec93e1f0f208220888082008108a1
  | 0, 13 => 0x6dfafd7d924a822222490204ab87f0426403f241b500f249f25f51e9245abdbffffffffd124c96dff300fb803fdbffdb5ff7fffffedfdf490281410000000028512000cd12dbf5fafbffffffff5ebb7ff88b3db0783c31c731cccf871e848cd1197e3f1f39ff39ccc3ff8deddfbf
  | 0, 14 => 0x92452292db6fdbffd124c9680000f3f9fcffee3f8fcfde3e7efecfb04703818c00c0303040e0436020bffffffffffffffffcdb72db2ae1fc11fffffedaffeabc927c97fffff957fe4a492a4aaa8000001202024f87c3ce288e322068a169732ef9fe7f3f39ff3fcfc3ff9dfddfbf
  | 0, 15 => 0xfffe7c3cebadeb777fffffff32ec93e04001041104441e385ec8012fffe9949ffff6d557fffffffff792488000124940000fffe8008000ffffddeddb6fd97d7ffffffeabcffffa65276dbd2555fffffffaad2fffffffff2caf3aaa6cb1697bbec93e3f5f7df7b9ccc1e385edffff
  | 1, 0 => 0x6c10fd00fc90e7003c923497d4fb6d1e8f4fffffffffe5d7a5a3344ebabcdedfffffc3c3ffff3c7fff7fe67ff9249024aa089000812a21fc99ff24fe90ffe03e927e97f4ff8fbf13fc9ffff0ff2ff7cfa5ffd038800e40360003c0360034028049041f003b243bd007249f25d53e
  | 1, 1 => 0x30600c30063000cc06180480903fddfff6ffb6bffaafb6df25fffeffffffffb6dafeaaaad97285fff78e271390090240a009000800a2124f854246384e131078e17b330eff047d803f243ff00f249f24d53efe55ff92fffffffffdb6fdffd4fbaeaf37b6dfebf0f0afe5cf17ffd
  | 1, 2 => 0x5d76bb5bda4f03c3f64f8c3eab0a4fbc0bfc0dbc63ff0db72da0ac1f3cde6f6ffffffffdbf4fbe97cf7dff7fbfbffffffff7ffbfffdfbfdb0780c00c711c4c7871e8484c13f047fc03f6d7ff55f6dbf7ff53e000000006c906d401c927c93547b6c1e0f0cffccf333efc7a127f4c
  | 1, 3 => 0x18060303180300c0f00188088103ffffffff4d3b4eee9f3c5edaaf3e389c4e427f0fc280bf072817cf7fffe4f0d75dd7777ffffffeb356db060000082108447871e848000093e1f0f3bef7bddd7efbfffddbf0000000061846111058615b3106bf0404001b241b500f249f24d51e
  | 1, 4 => 0xe389c4e427f0fc3c0bf073c17cf40000000000012555000177e0012fc11d4006c90fd403c927c9354fbf4cffd27fb6bff00fb6df25fffe1c763b1bd80a03c2b40b0c168309b7ebf5f7ffff9cccfffededffff00200808e38c2000078e000732236d9eaf6fffffffffffffa5bffcc
  | 1, 5 => 0x920502820c311cccd830e8484412681c0e0c600c6333c007212204000002b1bb49a268280000005d73000060f0c5148522200000003344fc77ff1bfc9fffc3fc9ffcbfd7f87040ec0360000f00d008305a002fc10fd00fc90ef403c927c97d4fbf3e7fcf3fe73ffccfe79fedfdbf
  | 1, 6 => 0xb6fd7ebefedaffea968a5e9732ef8e2713909f43f0e02f41ce05f3dfc1090006c906d403c927c9354780fb803900d9400f50db60da0a01e799fce4e7f0ff3c0ff277d77cfc0198006c003c000f003600a00c0fc101000492549557db6fdfa004bffff5390090240a089240800a21
  | 1, 7 => 0xfc101000480049403c927c92004bfff841b524952555ffffffe8ad3ffffffff9e7b9eeefa79ea4cef976c1e0f0c4108422281040002240fffe7c3ccb2dcb777ffffffe22cff05ffc0ff24fff03f24ff27f57e6dbadd6d000000002edb3696abcedbf5fafbffffffff5ebb7ffccbb
  | 1, 8 => 0x200808ffff240017ae800732200000ac6e40280a0a000000120c0f245e692ffffffffd9b4f9e954f3fe675391bfc3f5f0ffc9ff4df3f000000000c310c445830e8484413ffff5391bfd7f5f5ffffffedf3fe3880000012048140bf073c0004093e170b38e3384c41e385edccbb
  | 1, 9 => 0x5d76bb5bffff27c3ffffac3fff3820882427603c0000d03e001a0c002cc00b60125003fc12483680007fff843fd2dbd25ffffffffe8ad3db07abdb9c7b1ecef871e84ccf13fff95091ae97a5d5ffffffecc3b1c763b1bfdbf6fd7fdbffdffd77b8e2713909fc3d0e02fc0ce05f3d
  | 1, 10 => 0x24f87c3ce38ce333078e17b732effffa6403f6d5b555ffffffff51e1c103b00fc906fc03c927c97d47b6c1e0f0c75dc7377e5d7a5a3344ffff93c3596759ddfffffffa894b6c9e2f2e79ec7333e9e7a133bc4e38fc4e727f3fc3ccbf1f3c97df40000000120140505501a30e8002
  | 1, 11 => 0x1ea007d036f0033036d83202b07f047fc03f243ff00f249f25f53edb278bcbffff3cccffffe84fff31240a050471cc1000e1c68003344ec11fd00fc90ff003c927497d4fbffffffffcf3bceee9f3c5edeefbfffe3b1bd92f4bd7fffffffe834871d8400120140505d03e30e8002
  | 1, 12 => 0xfbefeffffffffffffffffbeffff4000003fc092800aa00000000ac12088442427b0ec340bb073c174f40fb801240dbc00550db60da0ac024f87c3ce79ce733078e17b776fff047fc03f243ff00f249f25f53e6dfafd7df3cee33327cf17b7bbef8e2713909fc3f5f52fc1ffe5f3f
  | 1, 13 => 0x49228949ffff25417fffac3fff3bffffdbdb6dbf6fffffffffe8a33fffe54244b25c9757ffffffa20cc71d8ec6f603c0a0ad03e001a0c0fffffffffffffffff7efdfffbbec0007be4adb6adaaa0000001752cfffe9949924a000022490204ab000fbd9bfc0dbe4aff0db60da0ae1
  | 1, 14 => 0xe8003c030c0033030c032022078e2710909ec3f0d02fc1cf05d3db6fd76b6ffffffffd7aedffb30effff84001b6d5b555ffffffed51e00000000492549555db6fdfa00480005bafadb6adaaa00000014ca90066001b012f0017c12d816803038e2713909fc3f0f02fc18d05f2d
  | 1, 15 => 0x24f87c3ce38ce333078e17b732efee3f1f9cdfcbf2f2afc5cf07f7de3abc4ed27fffc3c0bfdf3c17ff7f047fedbf243ffaaf249f25f53f0c723919d80f0303340f8436830892e1f0b38e338cc01e385e5ccbb14543212480503c3d4068c3a00089ff9f3ff8fbf8cff1fbe5ffcefb
  | 2, 0 => 0xdb0783c33cf33cccf871e849dd31b4cbf527ffff9c00fffed25fffefc11fc00ec90ff403c927c9754fbf0477403f243f500f249f25f53ef3cde6f6ffffffffd364cb6828879fe753919fd3f4f43ff9dfcdf3f4bee89ff936f003fe36d836cab0493e1f0f38e338ccc1e385ed88b3
  | 2, 1 => 0x24f87c24e384e331078e17b730eff3e7fcf3fa63ff88fa69fa5fdbf69aacd6dffffe4303fffb387fff7f4ca6527fffdb500fffff25ffdeb6fd7ebe924a92aa820802042287feefffb7fb6bffa0fb6dfa5ffffff17ffc3fcd2ffc8bcd37c97ddfacb359adbffffffff4c932da0821
  | 2, 2 => 0xb6fd54a46ff5fd7d57aedffb30ef8fbf13fc0dbe40ff0db60da0ae11c703b18d80c03c3340e0c36820b8e2311909fc3b0d02fc1cf05f3d9e773b9bd80f1bcff40fcc7e83085150c84800000f0f000030e000224f87c3ce38ce322078e169732ec93e150910c1304c41e385ec8833
  | 2, 3 => 0x25fa7c7de3efe33307ef97b73bec00059ad800024aaa00000000021fffffffffffffffff7efdfffbbeda6ab35b7fffe9080fffe881ffede389c4e426d0b4280ad022017cb7fffffffedfeadaaaafe48817fedfffe10ff4b6f497ffffffffa2b4c0fb80000049400550db60da0000
  | 2, 4 => 0x166b62490b6aa8000000154b7efbfbffedfebfafaafe5cf17ffde389c4e427f5fc3d4bf4f3e97cf7aeaf37b7fffed0a0fffe881ffedffddfff6fffffffffff6fffffcfc92615090000000003248da4d53fdb0783c31c521cc8b8516800cd13ff77ffdbfb6bffaafb49fa5ff3f
  | 2, 5 => 0xfc11ff00f490ff802c927497d4fb8e2713909fc3f0f02fc1cf05f3db2456692ffffffffd1a4d9e910e093e1f0f38e338ccc1e385edccbbfefdffbeffffffffffbefffff6ff8e2713900d8360f02fc1cf00a3149228949ffff6d557ffffdffff7800000001b6d4900076da800d50c
  | 2, 6 => 0x1220049036f0000036d80002b01248a2527fffc9055fffe85bffccb6fd7ebedb6fdbffd7aedffe22cd862311909fc290802fc08805f2dffffff00fdb5ffd57fffffffd4f80fa003f00db000fc0db00d80a8102cc00b60000003fc00003680007dff7fbfbffffffff7ffbfffdfbf
  | 2, 7 => 0x1c763b1bd92f03d7f52f8d7e830bce371b989fc3f3f32fc1ef25f3dffffbbdbdb6fdbfffffffffeab4bf047fc03f243ff00f249f25f53eff17ffc3fcf3ffccfcf3fcdfddfb60060c0070407300e041a003104ffffd4006db5fd557ffffffb54f92fba27fffffc90fffffe8dbffcd
  | 2, 8 => 0x3ee2bff936f02bfc36d836cab078e271391bfd7f5f57fdbffedf3f0000000025b06c1409b071c154736c1e0f0df7ddf777f7dff7ef75edb0183c01c701ccc38706840cc100000000004940055049205a000024f81000492549555fbefffa004adb75dad800036afa00014f00031
  | 2, 9 => 0x6c109900fc9065003c923497d47a48140a080000633300012120000da45ab92fffffffffdb6e96fd433f4cffd26492a4a0089240012ae0000000002490240000000001543093e1f0f38eb78cdd1eba5ffccbbff77ffdbfffffffffffffdfffff893f9f0ff8e3f8ccf1e3e5efccfb
  | 2, 10 => 0xfe15ff82fc90ffccfc927cdfd4fbfffffffe4dbe4aff8db60db2ae103ee00ff024a002a824902002b07ffffffff693e4fafd93e38faae31c763b1b900a0282a00900048303fffffffffffffffffffffffffff6cf8fd3cff9ce7333f9e37b7f6fff267fc93fe43ffc0fe49fe5fd3f
  | 2, 11 => 0x24f87c3cc208c322068a169622cff047fc6ff26bff0af249f25f5feb6dd76b60000dbea80005e9000cc93e1f0f38e238cc81e285e5ccbbffffd4004925d9557ffffffa00c893e1fcffce3b8ece1e385edecfbfc11ff00fc90f7803c923497d4fb6c1e0f0c618c6333e1c7a122240
  | 2, 12 => 0xfc11ff00fc90b6803c922007d4b38ea733b39ff3f0f03ff9cf1dfbdfc11ff00d800dbc03c927c9680c893e1f0f28e2388c80e204e14cb9e389c40025b0fc140bf073c154f1b7e9f0f3aeb78cccfffededccbb24d874340000c333000017b000cffff86023aeb5a555fffffffcc9a
  | 2, 13 => 0xe201c48027f0fc3c09b071c154f006a801b40000000009240800ac1ffffddedfffffd7d7ffffffffffc0001b0f28a22888800000014ca92088442402008020020002002087feefffb7fffffff0ffffff5ffffc30180c027f0fc3c0bf061417c33ae273793ffc3f0f0ffc9cf1ff3d
  | 2, 14 => 0xfffffffffbeffbffffffffffbbefffffffffdffbfefebffddfdffff24307c08e38ce300078e149732ebffff53909fc3f0f0afe5cf05f3d20c86434e38ce333038413a130e7fffcca4bffffffffffffffe801293ef22ffffffffffd36dcb682b07c0079803f243ff006241e20553c
  | 2, 15 => 0x24107c0080008200000000040083fe67fc03f6c3ff50ffc9ff5f53e24f81808e38c6111078e17b7326b9fe1f0f38eb3acdc3ff9dfdccbb92452292ffffffffddb6fdfb547baeaf1391bfd7f0f0ffffcf0df3dfffefd7dffffef777ffffffffffc30c8642400000000902c105a0c2
  | 3, 0 => 0xfd33ff49ffffb6803fffa007ffb3f047fc03f243ff00c0012012020b6dd76b6000092aa800002000087a0073403f243f000f249c21f53ce101c44027f0fc000bf070817cf3bfeff7f7fffffcfcffffdfdfffffc11ff00b490fe8028907085d4f093e1f0f38e3288881e38081cca9
  | 3, 1 => 0xe923cd49fffffc003ffff087fff24994aa6bffffffff5ebb25bcc88e7f9fcfce3ccf33b07ce17b73aeff4cffc03f6d7ff00fffff25f53effffffffffdefffbbfdf7fb7fffff047fc03c203ce009208525e43afffe7c3c8208822222490204228400000000000000003248d24d51e
  | 3, 2 => 0xfffff6f6fffffffffffffffb7cfffffa6527fffc9000fffe881ffccffff7ebeffffffffffffffff32efffffffff6dbe4aaafffe881aae1ffffffffffffffffffffffffffffffffffffffffffffffffadbffed0001ef00b490b68000000005d4b3ffe7fff3fff3fffcfff9ffdffbf
  | 3, 3 => 0xe388442423a0e8340bf073c130e7fffffffe4dab6afaafe5cf12af1b6fd7ebeffffffffd32ccb6c22879fe7f3f2092248a809200810aa1ffffffe4fff5fffd7ffffffffcfc00022526db68900000000017fccfc107c00e880eb403c927c9710e89141f0438e338ccc161856dc43a
  | 3, 4 => 0x24f87c3ce38ce333030c03242284000713909b42d0a000000005f2db2cd66b6ffffffffd3a4dbe930e7ffffffffffebfffaffedff5ffffffffffffda4adbeabedb7e96abcff447fd03ffc3ff00ffc9f25ff3ee388804027f06c140bf073c17c73ffffffffffffdeeefffededffff
  | 3, 5 => 0x24985424000000000000169000cffffffcf3fef7ffddffffffffdbfd345a2d2ffffffffdbf4e9697c328a251290000360f000014f00031fffffffffffffffffffffffffffed045d80000036f0000017240032fcf9ff00fd94ffd13f9e7fb7d4f882a130b38e3380c01e384e1ccb9
  | 3, 6 => 0x6dfafd7dffffa6223fffa207ffb7fe67ff92dfc3faf0afc1cf17f3d9e773b9bfffffffff52fcd7e83080007bffe492a4aaa00000012ae1fffffffffffffebebffff3c7fff7fffeef6ffffffffffffffffffde200044002080e0000080108110e3f3e7fcf248224a88882008128a1
  | 3, 7 => 0xb6dc10000000495540005ff8004bffffffffcf3acaaa9f3c081eee9ffffffffb3caf2baa3c91385bbe7fff9f003a697ad55fffffffc43afcf9ff3cf38cf3b3278e17b7b2effffffd27ffffff55ffffffffffeebaa8949ffff6c143ffff3c7ff736006ac03f243ff00f249a01f50c
  | 3, 8 => 0xfc31ff08ff9cffc03f9e7c97f6fb8e2713908f03c0e00f004e04e39ffffffffffffffeabffffe97ffff8e2713909fc3f0f00d810d00a21fffffffffffffffffffffffeabcffffff3f3bff7fdfdfffffffdfbf24f87c00e184e311078e17b710ebfffa4101bfd5b555ffffffedf1e
  | 3, 9 => 0xe7f9fcfca7f8fe3e0bf873c57ef7f7effdf7ffffffccfffffedffffb6557e92ffffffffd5a6ddff10ebfffffc03f243ff00fb6dfa5f53effffff0090009280224902048083fffffffffb6adaaafb6c881ffed6dfa9949ffff65113fffb7b7ff7b800710000002400000000000020
  | 3, 10 => 0xfffe7c3ce38ce33327cf17b732efffffffffffffffffeff7efb7ffdffffff00d925dbd57ffffffe80cbffffffffffffffffffffffffffffe55ff92fffffffff124c96c8083fffffe4bffffffffffffffff53e00602818e38ce333078e01273223f3e1f0f3ae33adccfe79fedccbb
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 110 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 110 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 472 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 472 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 472 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 472 then wireAt i else 0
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
  | 7 => 227
  | 8 => 305
  | 9 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 7, 0 => 0x41551bd7406ff8b64062af313ea6761b3da1925e3d6d9045399419c3395d73d237ffac0334fd8f9434a6bbf333a2557d30be63352f30353c2eeb9d9e2d5eedfb2ba14e5f2aff62512ad8a0572aafe87f2a9d141729e3487528a985ec27b71d742780561126bde4b62604191423981680231151c222ee6797214186472086e9f0200418631f83d1e61ebb6f221c463f541bf5e1041bcad3701b8667f219f69888185335d2165ad6cc1519bf4e146ac20b13b0aa69137d159a124f981e120d0f3e1164664f112d10cb105fae6e0ef32bf10dac57240cf472090703f3cf04311bd203afe77802f837d30217f6ea01f65bcb01c0a2e70184448501701e9d01520e14
  | 7, 1 => 0x8ef38f198c5bedf68aa9e614890870db880948ff8698f625867a875885325e86848f9194847892e484554d6183b3d10980b0623380761e00800a23d07f7740317f22958b7ebd748f79fe75a079f6d08479a807f875fe789e75b65fd3744b2fc671e3825270c409cc709007b370833a4e705705596f61bd9c6e295eb96df680d76def1a866cf2899a6af45aa56a5d6d8d6810395f65f834e66522b22b63e0daa36309a56b629bae85614341505d8678ed5d81b6995ca815a85a659f5159b50b9859a76ea155e5f96d538940e052d7e4e852b0354c4e04f6154d3e1ed84cc975b84a50ca2949d14abc485aadf0483e998a46b775e845c7f05643c3903842d14849
  | 7, 2 => 0xd969bdaed92f797bd72631afd6324223d46a395dd3e96be5d39c51fed230cccfd07a79c9ce143b7dcdf784aecd955fcccbba9cc1ca3cff01c952a32ec861f688c6ac3bd8c616139fc490a242c47709d4c2cd0c77c1609695bd816734bcb49530bbc864ccbb70eca8b7ae08a2b78e6097b777c4cfb745e89db6b87180b678c9cab5a4d64fb4c678f3b398956eb30c7f63b2de4f3dae5f719fac5bd2c7aba21d90aafa63baa890d603a6eefa16a6b6a45ca637c91aa5b7b460a53e5d47a4e4364da4dddfcfa30fcab5a20951b7a1bba7cc9dbfc3e49d46d0fb9d3b690a9ad50d409a552cae9a1ae87b989825539886f9ef97b27a7e9329b468913362cd90faa972
  | 7, 3 => 0xfeff169ffd9c6aa0fc792c06fbc92630fa4d8e88f9b12052f87c35dcf5fd26dcf55246cef494a606f48dc47df2801299f148d0feefd70c9eee9f484bee573222eca9b022ebba8284ea7e72b0ea5ac554ea2a57a9e53031e4e485ba91e453c108e3d9d697e02ea024dfdf8bdfdf7e4a35df752a01deea97d0dec90c15dc71d6f2db234179dae8fa02da117184
  | 8, 0 => 0x36c21e2336b8da2f351f4ba53517af4534f24128343d60ba31e4c1ee31caa44b3157935130f8a76830be63352eaf12402c54b4db2b6edaf12a709c152a23fcd82a134ad929c14690299e18fb28c93b4a27dc96a02603f20d2406283b23c8f7f1227957f7211ed87820e76f151f54e0291f233dd11f1de2f31c21cf931aea0a4d1a80a4a919d9378519cec221194af0fa191da051179e92531783eafc168f19c1165c071915d59321144d75e413d5d67112afea6012859ef01133706110fb98ac0ebc67fb0e0815b50b0609310ab35a530a944c7d0a7c280e09b19a3509362f25090539cd0542e9eb039fa6b502364b0c01dbcf080163536b00e490f20028e6e6
  | 8, 1 => 0x69f7689d6990f250696c7d4d6905f1de68cac957687be4eb6633c4bb661c891c65a9e554657e3cb1653f837664fe0ced63e0daa362e4a824619d587e615fcb7161437d3a5dfdfb1f5cd9d4965ccd19515ab1743c595bcad858d9d4175843cc145709eed656cab36255eec6f454faa4b653af9a6d53a138d5536d36bc53580fea52d9dbb35259d3f651e8ca485146eedb4d654bd94d1f0d0a4b7de220493fdda948c49ed047e83f48479eb2bf475dbbe84747e7a845189047451304ac43007ac44273a13c426ce24241bedf3841a5e61041579f7d3ff68f7c3f3c68383dd5d1c13d421e443c82caf53c72e43a3c1a0eb13b7a38d33958a0f3394fb8b4378e462f
  | 8, 2 => 0x9e2ebeaa9d7dd3be9d74f3089af4a6149ac5a49b9a6fb1559953801d971576b395f6170295cf9faa95beaa3695a5e4029575775e93ed392e924c0e448e6174548d7050208cf5db518ca08ee28bfe1f158b313f378a80765f87d44ae6867a875885618e77848e73398335bccb8245fc6c81a96b4a805cdfa17f4e6f717c5cd0ed7c493b477bf5a68f7be7163e7ba151157b9511f57b71e4607a7d51517a73dcc578bbf1df7761408c775fe21d76f5200b76ce8273758352767506df3b74a06e04731551ac712eded371246430709f29e06ffb47d66ff842d26fe334a96fdeeb236ecbe70b6e9f6f316dc9ac696d7021b16ce1db266be59fe46ba28d866b6945db
  | 8, 3 => 0xd12c9509d0a58c92cf2bfc21cee4c0d7ceb0de56cdfdc547cd1d64afccb1442ecb56f0a8cb4cccc0cad798a1ca247a61c8056c20c78ef939c74fc98cc749d4ecc5b466f5c56e85b2c397ce49c2f82f95c28895cfc25b793ec24a4dcbc1c7c6d9c0b1d38bbf932072be9151c1bca76cc7bc493651bbec2fc5bb73ec4ebac7e909b91526ddb8d96746b8c5c946b6c6f64cb54ee1f2b5416367b3a73663b36f1e86b359fd8cb1835a13b0ba412eaec60e88ae97cbcaadb40031aba72f48ab8343f3aa8f5ebaaa83b7faaa179779a9167427a7b45779a7451c10a6132c8fa54897d8a445f1fca3bc95ada31aba40a1f93924a0580e3aa02f27be9eb37de09e80c2f3
  | 8, 4 => 0xff4ee851ff42f187fc959272faea3f8cfa15893bf98822def9305a69f8213c27f7e6f7f4f65a6128f589f083f4ea3e47f4d53b27f3f7ad9df1b3c92ff1585dc2f0cb414af09436ceefced22eef56e089ec49cb77eb937f53ea5ac554e9b49d18e9b0e5b2e98d012ee90c618ae8083267e591dc4ae4f1973be39c45fae1b418c1e02ff8c6dfdc66f4df632782def13f23dec9a6b6de2301cddd4e61d9db9620ccdb1011a3d9ce1a0cd8a178c2d70629ebd64c5e49d5785759d56e1b5dd2e7ae7fd170931f
  | 9, 0 => 0xf98822def7e6f7f4c2f82f957b9511f5475dbbe819d937850542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 7, 0 => 0x210100090800000081420000002000018000040000600002000000084000000412100000012404000000000002000010000000000000002000000000080000600002000010484000000000000
  | 7, 1 => 0x18000042c200000020000180000c000001210000000800008242000a100000000084001420000000000010000080000600002070800384002420000001000010184000c20000001000008284002420000002
  | 7, 2 => 0x108005840000006000010000080000c00000000000000180000800004000010000100000800004021000000080000c0000200000000010000040000000000000018000000000200001000018000000000400002
  | 7, 3 => 0x40000600001000000000080000012100070800484001c2000000203080018400000000a100000008284000000406100000010404000000000002000008000040000400002000008000080420000000
  | 7, 4 => 0x10000000c20000000010800000080000600003010800000081c200000020000000000800000000020000001840000002000000000100000400004021000b08005840020200000030000080000c000020a100
  | 7, 5 => 0x50800284002c200061000000080000800002000014808003840004200000020808000000014200021000708000000c0000400000030800384000c20016100000002404000420000002000010000080000400001
  | 7, 6 => 0x50800000080000090100000010000080000616100000008000082c200000020000000000c000041010000000000004000040e100000010584000c200000020000080000824200000020b0800000080c2000e100
  | 7, 7 => 0x80000216100
  | 8, 0 => 0x2000020000080000c000060e1000000000000800000000000308000000800000000000000080000024200000000000080000400000000000000000000000000000000000080000c0000402100
  | 8, 1 => 0x840000006021000000000000800002000020000100000000000000020b08000000800000000030000184840000002000010000005840014200000020000080000c0000100100000010000000000000000
  | 8, 2 => 0x10000000000200001000000384001c20006100000000000080c20000000000018000040000600002010800000040000200000000008000000000200000000010000080000000002000008000080000000002
  | 8, 3 => 0x1840000004000000000080000000000000020000100000800004000010000005840000000000020b080000008000000e100000010000001c20000001010800000040000206100000008000040000200000
  | 8, 4 => 0x100000000000000010000000000400000000020000000000000004000030000100000800004000020000000000424200061000000000000c000060000000000058400000000e10000001000004000020a100
  | 8, 5 => 0xe100000018000080000006100000010000000000400003000010000000000000000000000000040000000001000000000040000400000000010084002c20000002000010000000000000002
  | 8, 6 => 0x10000080420000000000008000040000012100000010000002c2000000000001828400000060000200000000000000020000109080000000242000000200001000004000020a1000508000000a1020000000
  | 8, 7 => 0x8000041c20000000000000000000000000003000008184000000400001090800284000000000001000018000000000000000000000000041420000003000008000080000000000000000000080000400002
  | 8, 8 => 0x82840000006000000000100000000004000010000100000800000000000b08000000800004000020000000000c0000400001000000000000000400003000008000080000000000000010000000000200001
  | 8, 9 => 0x10000100000c0000200002000000000080000000000000010484000000200003010800000000000000001
  | 9, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_95 roots_95 8 s ws hint
  | 1 => checkCutEntry dom_111 roots_111 7 s ws hint
  | 2 => checkCutEntry dom_119 roots_119 7 s ws hint
  | 3 => checkCutEntry dom_79 roots_79 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 21 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_79 _ hc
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 70 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 70 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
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
private theorem z7_656 : ∀ i, 656 ≤ i → i < 666 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 10 656 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 666 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 (range_split z7_256 z7_272)) (range_split z7_288 (range_split z7_304 z7_320))))) (range_split (range_split (range_split (range_split z7_336 z7_352) (range_split z7_368 (range_split z7_384 z7_400))) (range_split (range_split z7_416 z7_432) (range_split z7_448 (range_split z7_464 z7_480)))) (range_split (range_split (range_split z7_496 z7_512) (range_split z7_528 (range_split z7_544 z7_560))) (range_split (range_split z7_576 (range_split z7_592 z7_608)) (range_split z7_624 (range_split z7_640 z7_656))))))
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
private theorem z8_768 : ∀ i, 768 ≤ i → i < 773 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 5 768 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 773 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split z8_144 (range_split z8_160 z8_176)))) (range_split (range_split (range_split z8_192 (range_split z8_208 z8_224)) (range_split z8_240 (range_split z8_256 z8_272))) (range_split (range_split z8_288 (range_split z8_304 z8_320)) (range_split z8_336 (range_split z8_352 z8_368))))) (range_split (range_split (range_split (range_split z8_384 (range_split z8_400 z8_416)) (range_split z8_432 (range_split z8_448 z8_464))) (range_split (range_split z8_480 (range_split z8_496 z8_512)) (range_split z8_528 (range_split z8_544 z8_560)))) (range_split (range_split (range_split z8_576 (range_split z8_592 z8_608)) (range_split z8_624 (range_split z8_640 z8_656))) (range_split (range_split z8_672 (range_split z8_688 z8_704)) (range_split (range_split z8_720 z8_736) (range_split z8_752 z8_768))))))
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
private theorem z9_48 : ∀ i, 48 ≤ i → i < 51 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 3 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 51 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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

def target (x : Fin 7 → Bool) : Bool := (340282366920833284721905519557156585472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [6, 4]⟩, ⟨.and, [5, 7]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [3, 10]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [0, 15]⟩, ⟨.or, [12, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_99689__k11_aux

theorem PEqualNP.Outside.V_meta_99689__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920833284721905519557156585472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920833284721905519557156585472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_99689__k11_aux.upper, PEqualNP.Outside.V_meta_99689__k11_aux.lower⟩
