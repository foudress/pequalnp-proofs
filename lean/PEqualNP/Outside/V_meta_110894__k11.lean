import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_110894__k11_aux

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

def dom_117 : Nat := 0x330033003300330033003300330033
def goal_117 : Nat := 0xfffff0f000000000a0a0000000000000fffff0f000000000a0a0000000000000
def roots_117 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_118 : Nat := 0x550055005500550055005500550055
def goal_118 : Nat := 0xfffff0f000000000c0c0000000000000fffff0f000000000c0c0000000000000
def roots_118 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xfffff0f000000000e0e0000000000000fffff0f000000000e0e0000000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffff0f0aa000000a0a0000000000000fffff0f0aa000000a0a0000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffcf0cc00cc00c0c0000000000000fffffcf0cc00cc00c0c0000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffcf0ee00cc00e0e0000000000000fffffcf0ee00cc00e0e0000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_117
def pairsG : List (Nat × Nat) := [(21, 53), (36, 100), (37, 53), (37, 101), (48, 112), (49, 53), (49, 113), (52, 53), (52, 116), (68, 100), (69, 101), (80, 112), (81, 113), (84, 116), (85, 117), (96, 100), (96, 112), (97, 101), (97, 113)]
def r1sG : List Nat := [21, 36, 37, 37, 48, 49, 49, 52, 52, 68, 69, 80, 81, 84, 85, 96, 96, 97, 97]
def r2sG : List Nat := [53, 100, 53, 101, 112, 53, 113, 53, 116, 100, 101, 112, 113, 116, 117, 100, 112, 101, 113]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [106812367269988, 106863705547888]
def xsM : List Nat := roots_117.map (· &&& dom_117)
def goalM : Nat := goal_117 &&& dom_117
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xb71c3dee
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x330033000000000033003300000000cc000000cc000000cc000000cc00030003000300030003000300030003088008800880088008800880088008b30033003300330000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 118 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x781fe0f3e219e3f2a36ffe00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7ffffaf3eab9ebf2a76fff5a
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_117 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_117 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_117 == dom_117) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_117 goalM u ys) : RunD dom_117 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_117 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_117 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_117 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_117 roots_117 goal_117 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_117 goal_117 := by
    have h0 : isConstB dom_117 goal_117 = false := by decide +kernel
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

end S_117

theorem low_117 : Lower dom_117 roots_117 goal_117 6 := S_117.noCircuit

def isoMv_118 : List (Nat × Nat) := [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_118 : Lower dom_118 roots_118 goal_118 6 :=
  lower_iso isoMv_118 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117

theorem low_119 : Lower dom_119 roots_119 goal_119 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa00aa00aa00aa00aa00aa00aa, 52, 53)] (by decide +kernel) (by decide +kernel) low_118

namespace S_125
def pairsG : List (Nat × Nat) := [(21, 53), (25, 89), (29, 61), (29, 93), (36, 100), (37, 53), (37, 101), (44, 108), (45, 61), (45, 109), (48, 112), (49, 53), (49, 113), (52, 53), (52, 116), (56, 120), (57, 61), (57, 121), (60, 61), (60, 124), (68, 100), (69, 101), (73, 89), (76, 108), (77, 93), (77, 109), (80, 112), (81, 89), (81, 113), (84, 116), (85, 93), (85, 117), (88, 89), (88, 120), (92, 93), (92, 124), (96, 100), (96, 112), (97, 101), (97, 113), (104, 108), (104, 120), (105, 109), (105, 121)]
def r1sG : List Nat := [21, 25, 29, 29, 36, 37, 37, 44, 45, 45, 48, 49, 49, 52, 52, 56, 57, 57, 60, 60, 68, 69, 73, 76, 77, 77, 80, 81, 81, 84, 85, 85, 88, 88, 92, 92, 96, 96, 97, 97, 104, 104, 105, 105]
def r2sG : List Nat := [53, 89, 61, 93, 100, 53, 101, 108, 61, 109, 112, 53, 113, 53, 116, 120, 61, 121, 61, 124, 100, 101, 89, 108, 93, 109, 112, 89, 113, 116, 93, 117, 89, 120, 93, 124, 100, 112, 101, 113, 108, 120, 109, 121]
def mpG : Nat := 0xfffffffffff
def pool6G : List Nat := [115642954248292, 66096801080373, 84787707864153, 62867205284917, 93703793882480, 101280633942105, 115707177428080, 106812502006116, 115643424010340, 92582807418212, 93717735760949, 62866869740597, 62798485808181, 106846861226084]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 4 => 7
  | 5 => 72
  | 6 => 157
  | 7 => 43
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd2fca99eb05c01dc9b8415506e3107954bd7be281815df1d0dd4489c
  | 5, 0 => 0xdb7a325ed983fc0ed74b73fbd6be6fced154b9d2d141cceecbb0c287c505044ec024fd49bb882510b9a6d5e6b8f40f45aa8e8345aa292d35a2a8803ea03b05289e94b0519a749bf59102606e875e66e3820451228120eaec80cb3b6b7f6067397eb36fd6783f765471af86e76cbef2d46bcc52466771f45e651a159563baa7de6173f28e6080ab88582a77f257394eda55d4e1c04eefa83c44c4fa5c42bd9aa9423fa9764196ce1b4192b2133cf36b423cec1aa93cbbdd2d3a22857336a1ea932fea20032f197a442bd22ce42a9757642a2d16652729fe43235fedc520b814241dec4f18179c625a1789b94a0bc63bec08d1804a04fb49ad02edb0aa00aa9efe
  | 5, 1 => 0xfd01c7b0f2c96240ea650e2ae373b45be1deaaece078a7a4dfc93e01dbc154d1
  | 6, 0 => 0x6c6a69af663b838f61830021610c021a5f5ba7d05cc76fa45b719aa559897e245912801d5707d90153ae056347766bc4456ebd2244bcb20b4401519543ed0d0b42e62028413fcb513ed383c43cc3300e3beb15943b42634e39cc1e2f37035b0b368c5d04358d6de4354660e234ce49b2345f24ad34311f75328aca9e2fea20032d1d25552c3845a72c07dfb32b58ffb52acebefe28894ab4258868f32516073023803b59220b8239215e8ad62034d4b71d8ee6f61a3d0cf51818d50e176dbcaf1669a59a13568186130b420c12a98a230e70239d0b3484ef09dd871f06a8ad420656eec805e6eda104b6b3e704958a0f042f7117032bc6880304eb0c00cc62f9
  | 6, 1 => 0xd141cceece189fc0ca6af7dbc3db086ec3c59946bff9652cbe4f127fbdfba902bdc46414bd84aafbbc9d7c2ebbf9d0d5ba477d5ab71e4c67b5cae217b598b56bb416dc2bb2eef805b1f1b266b1657212ae672ed2ab927ca7ab7c9b4aa5bd370ba455e3d3a0e1cb02a07a06349ff5a5989ec75fea9e5061e39d952cbd9cc79a979b8a75cc99627a2098d8add397bd63a196a7afdc959baac095737601954d414494ba4b7f8cfd71ca8be36ea685f13fbb8346cee983418e9482745901820111d481ab0936807db6a68006ddeb7fe7a4397f70a6327e417bfd7df7bdbe7d9a8d127a4506347831bc0d742122b773bf584e731587a772e24e7b7151dd386fd08d8f
  | 6, 2 => 0xff3036b2feb938abfeaf2b45fba80218fb3ba15ffb08c3ddfa0dd59ef476c5d5f2c96240efff03b6ef949e5eed4595f7eca01d7cebea0084e9a5ec47e4c72270e269e89ce04a872ddce80c11dccda073dc29082cdbd7da04dad98c86d8bc3bfed7ca5fdad61221bdd502419ad45c46fad2953b03
  | 7, 0 => 0xfe062aa8f476c5d5f36265a2f2c48082f0d71c25f0619e8fd61221bdd2953b03d19c27b9ce189fc0cdd223a0c3e03a50bdf27411bcf88b7eab927ca7a916c3b2a3933c6a9b78a8688bf79fb68b6345508b1f343287b8ef6b82fe92577f48a6dc73bf584e7225d74b68cbee9b66f7d17c62c57de85d899d495588ceb150560ced4f5118b44eda1aad4962669d3979f2f7328aca9e2b929a811a9e14f313fcf838135681860fb02c820437be2d
  | 8, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc8800880000000000000000033330000333300003333000033330000888888888800880088888888000000033333333000000000000000000000000cccc000000000000cccc00000000000303030303030303030303030303030308888888888888888888888888888888b3333333330000000000000000000000
  | 0, 1 => 0xcc00cc00cc00cc00cc00cc00cc00cc033333030000000003030303000000000888800008888000088880000888800033330000330000003333000000000000cccc000088000000cccc0000880000030303030000000003030303000000000cccccccccccccccc00000000000000022222222000000002222222200000000
  | 0, 2 => 0xcccccccccccc000000000000000000033330000330000003333000033000000c0c0c0c0c000c000c0c0c0c0c000c0000003333000033330000333300003333cccccccccc00cc0000000000000000033333333220022003333333322002200cccccccc00000000cccccccc000000033333030333330303030303030303030
  | 0, 3 => 0xcccc0000cccc0000000000000000000000000003333333300000000333333338800880088008800888888888888888b3003300330033000000000000000000888888888800880088888888880088000000000000000003333333333333333cccc0000cccc0000c0c00000c0c000030303030303030300000000000000000
  | 0, 4 => 0x444444444444444444444444444444462000000220000002200000022000000cccccccc00000000cccc0000000000033333030000000003333303000000000c0c00000c0c00000c0c00000c0c000033333030333330300000000000000000888800008800000088880000880000022222222220000002222222222000000
  | 0, 5 => 0xcc000000cc000000cc000000cc0000003030303030303030303030303030303cccc0000cccc000088880000888800022002200220022002200220022002200cccccccc88888888000000000000000222222222222222222222222000000000000cccc00cccccc0000cccc00cccccf3333333330000003333333333000000
  | 0, 6 => 0xcc00cccccccccccccccccd1111111113311331111111111331133cccc00008888000088880000888800033333333000000002222222200000000888888888888888800000000000000030303030303030302020202020202020888088808800880088808880880088030303030303030303030000030300000
  | 0, 7 => 0xcccccccccccccccc888888888888888a2223333222233332222333322223333c0c0c0c0c0c00000c0c0c0c0c0c000033333333303030303333333330303030cccccccccc00cc00cccccccccc00cc022222200220022002222220022002200cccccccccc00cc00cccccccc000000033330000333300003333000000000000
  | 0, 8 => 0xcccccccccccccccccccccccc000000033303330330033003330333033003300ccccccccccccccccc0c0c0c0c0c0c0c222222222222222222220000222200000c0c0c0ccccccccc0c0c0c0ccccccccf3003300330033003333333333333333888880808888808088888080888880830303030202020203030303020202020
  | 0, 9 => 0xcccccc00cc00cc00cccccc00cc00cc000220022002200220022002200220022cccccccc8888888888888888888888880330033003300330033003300330033808080808080808080808080808080800000000330033000000000033003300ccccc0c0ccccc0c0ccccc0c0ccccc0c00330033003300330000000000000000
  | 0, 10 => 0xcc00cccccc00cccccc00cccccc00cccf0303030333333333030303033333333cccccccc88888888cccccccc8888888b03030303030303030303030000000004444cccc4444cccc4444cccc4444cccf33333330000000030303030000000000000000000cc00cc0000000000cc00cf3333333333300003333333333330000
  | 0, 11 => 0xc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8ca222222222222222202020202020202000cc000000cc000000cc000000cc00033333333330033003300330033003300cccc000088880000cccc0000888800033223322330033003322332233003300cccc8888cccc8888cccc8888cccc888b3113311331133113311331133113311
  | 0, 12 => 0xcccccc00cccccc00cccccc00cccccc033303330333033303330333033303330444400004444000044440000444400022222222222200002222222222220000cccccccccccccccccccc0000cccc00022222200222222002222220022222200888088808880888088808880888088803030303000000000303030300000000
  | 0, 13 => 0xcc88cc88cc88cc88cc88cc88cc88cc8b3333333333333333300330033003300
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x1e3868940c28087418080844162808940c0840740c08284406080804
  | 5, 0, 0 => 0x44b02022540061e3808950c3c50d121180110c0808050018501087140031e28689500443021a4d40110c28d8950044302021d401a225810150044799026140031e0809750044b15022540110404a1350048302102540111e406895
  | 5, 0, 1 => 0x443024e4d40112c08689522086a6127d80251e0809f500447821a8940110c08e89500907821a2540111e8c0a25004430a024d40110c0828950044302364d40110c09089500443024025488f143449f600581013c25401a221811d5
  | 5, 0, 2 => 0x44b024e2540110cb190950044302622540111ec009f5000d78a022540110c6d7095223c10d087d80112c2808950044b02362548821ab049f6004412d582540061e0842b50018782541140120c28089500441015225402806080895
  | 5, 0, 3 => 0x1811b3c2540390c08084500e078202114037221810150018134582540110c08d8950044315024d401118080895063c101087d80110c09b09500447826a25401a221811b5001878268cd40110c54d89500443015c4d40112c080935
  | 5, 0, 4 => 0x181013c4d40110c0809350044b0242254011046ca0950044302742540110c2988950044b015c25401116080895
  | 6, 0, 0 => 0x441012824e300221878a02258042344430202c008861e08d89600181013c24e3002218782822580110c3e00112c0088f0434a096004430f04fd9b0022187827c2580110c3de8112c01e061e280896004430202249b0076443021a258039221810112c008b81e080896
  | 6, 0, 1 => 0x443027eb04b002218101132180470c3c10108c021110c080896004434604044b002218782025d80111e2809412c008861f140986001878202d04b00764430a0225803b221811b12c008861e0a2096001878a02784b00344430f049d80111e09f1412c008861e061896
  | 6, 0, 2 => 0xec88604049b0076443024e2580110c3c10156c0030f049cf096004430f05344b0022180ae982580110c0842c12c00d110cbc1016006888604056300221812c962580060404f4a12c00886043449c6004648f46044b002218782024d80110c3c12712c000112c080895
  | 6, 0, 3 => 0x4430203444b00a00c782022580115e0809412c0088202b0a09600443021a984b0022187900225801a22187815cc0032f0404f096001810158784b00233c302022580110c2808938c008c91e0868960c3c10a02242380223c127282580110c080ce12c008861e286896
  | 6, 0, 4 => 0x4430fac044b0050443020225803b225810112c008865e08689600443021ab04b00aa18782102580061e0571e12c008861f500896004434614044b002218782a62580061e0a90112c008861e0570960068886040663002218127127180112c3c10112c003251e080896
  | 6, 0, 5 => 0x4478232044b110c3c10d1211c8861e280893ee00886040421c60046c8f04344b000c080cc3c258011ae0809412c008861e095096004418f04344b00221ac02022580061f5809e12c0088f02b8a096001818f14044b00221ab820225803b22180ae12c008861e293896
  | 6, 0, 6 => 0x443015c24e3002218101ba2580110c3c10144c00886b80808960044302026c4b00344430f0405803b2218a8112c008db1e080896004430f1ab84b004818782022580110d6810112c008861ec00896004432f14044b00221850158258011040661412c008861e540896
  | 6, 0, 7 => 0x886046c4a800c3c1013c25888f04046893ee0088f04056896004430f05884b002218782c22580110c3c0e012c008865e093896006888f0404a300221812c4e2580110c5810112c00886043660960069d910c080b0022187df9625801a0c3c1013cc008861e0af096
  | 6, 0, 8 => 0x688860404e311063c101127dc03b220809412c008861e9d7096003c10128784b110c3c101087dc03b0c0809e12c00d110c3c10d6004430f05904b002218501982583031e0808908e008e31e0809f6004478202504b0024443020225888604056093ee01d910c080896
  | 6, 0, 9 => 0x8865e057096004430158b84b000c3c10d3c2580110d6012712c0030f1404484600688861e280b002218127982580110c3c10d12c000110c080935004430f05944b00220d782022580111e086893ec008861e059096
  | 7, 0, 0 => 0x221b30f04044b910c3c1012825c8861e0850112f1c8861e080897aa4430f04044b802219782022580110c080ac12c4430f040449f7221878202259b8022187824e2588861e0918112e4430fbe080897764430f04044b80221878a022588861e080a712e00886040449c6
  | 7, 0, 1 => 0x4430f04044b110c3c1015c25cd110c3c10112e00d110c3c101622187c504044b9192187820225c8861e0808930e4430f04044097004430203304b110c3c1013c25c8861e080cb12f408861e08089722187827e044b8022187815c259e110c3c10112e4430f04044847
  | 7, 0, 2 => 0x110da47820225c0110c3c10d12c443681e080897236430f04044b910c0c7820225c8e30c3c10112e0088f0404a09600ec88604044b110c3c1011a25c0061e0809e12c473861e080897
  | 8, 0, 0 => 0x8861e080896
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 46
  | 6 => 53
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
  | 0, 0 => 0xff00340000000ffc0ffc0fcc003431b60ff000000000000000ffc0000ce3bc63fdcc0db631b6ffff00000000
  | 0, 1 => 0xf0f03cf838e000000c63f0000d803180f00f000ffc00000000ffc0e000000c63f0ffffff00000cc000031b60
  | 0, 2 => 0xffffc00000000f000ffc0e00c038c63fcff003f003f0fff03c00000ff0034ffffeff0000ffff000fffbc63fd
  | 0, 3 => 0xffc00000000ffff0000fc0003431b6ff0f03c00000cc003431b6e000000fffff00ffc0c600d00ce3b00000
  | 0, 4 => 0x33f249ce4900000003000eff0000ffc00000000ffff000ce00c600d00fffb000000000003180ecc000031b6e
  | 0, 5 => 0xf000f800eff31c439c0200ffc03180fc000343030eff0db600000cc0db631b60ff0fff003f1fff000ffffe
  | 0, 6 => 0xfc3fffff33ffcbce491000d803180fff000031b60cc0db60000000ce3b0036dc000343036e00ce3bc600d
  | 0, 7 => 0xffffff31b6fff0dbf31bff00ce00c63fdffce3bffffdfff03cffffec0003431b0efff03cffff000ffc0ffc00
  | 0, 8 => 0xffffffffff0f0f03cfe3feffffffc63fdcc0db63180fffffff39c0ff0f03cfffff000db231b6f000c32c63fd
  | 0, 9 => 0xf0f03cfff8e0c0d8201861ff0db631b6f0f0fc307c71000c320036d00f03c0000e00fffbfffff0f0fc300000
  | 0, 10 => 0xfff03ff83fe00ffffc63ffff0db6fffff00ce3bc63f0fff27fce7f0ff0000c63f0000fc300001ffffc0fffff
  | 0, 11 => 0xcccfbff7bffcc0db60036d000fc007c01fff03cf838e000d80ffc0ffcf03cf9beeccfff6fff6ff3f27dfe79e
  | 0, 12 => 0xf0fffcfff8ff0fe3ffe3ff00f240ce400cc0d8031b6fffffffffc0fc00db431b0fc00c363036fff000039c00
  | 0, 13 => 0xfcfdbef9beffffffff838e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffffad6daaaffd4ffd2fcc5db673b6fffab6bad6d0aaab40ffd2555ce3bd6bfdcc5db673b6fffffffad6da
  | 0, 1 => 0xf0f4bcf838effab6bffff5885d947392faaffd4ffd2faaffd4ffd2f558a2bd6bf5ffffffad6dacc092273b65
  | 0, 2 => 0xffffffad6daaaffd4ffd2f55ce3bd6bfd55002b002d0ffffffad6dafffffffffffffab6bffff5fffffffffff
  | 0, 3 => 0xaaffd4ad40a0054940000ac054b472b2ff0f4bca828acc5db673b6f00000052925aaffd4ffd2f55ce3b842d8
  | 0, 4 => 0x33a2498c4908054947010effab6bffff5ffab6bffff500ce10d692dffffffad6da885d947392fcc5db673b6f
  | 0, 5 => 0xa0f494f810eaa31c429402aaffd4ffd2fc054b47030effffffad6dacc5db673b6f55002b002d0fffffffffff
  | 0, 6 => 0x5292533a2498c490aaffd4ffd2fffab6bffff5cc5db62124a55ce3bd6bfdc45cb672b6f55ce3bd6bfd
  | 0, 7 => 0xfffffffffffdd5dbf73bff55ce3bd6bfdffef7bffffdfffffffffffc85db473b2ffffffffffffaaffd4ffd2f
  | 0, 8 => 0xffffffffffff5febffebfffffffffffffcc5db673b6faa75d42940af0f4bcfabafcc5db673b6f55ce3bd6bfd
  | 0, 9 => 0xfafffcfffaf0c090203861fffffffffff0f0b4307c71444c3252b6d0054940000afffffffffff0f0b4305450
  | 0, 10 => 0xf5f4bff83de55debfd6bfffffffffffff55ce3bd6bfd77a26b8c6d0ffab6bffff500000000000fffffffffff
  | 0, 11 => 0xdddfbff7bffcc5db673b6f0a0b4007c21fffffffd7deaaffd4ffd2ffcfdbefbbefeefff6fff6ff3f6fdfc79e
  | 0, 12 => 0xfafffcfffaff5febffebff22a2408c400cc5db673b6ffffffffffffc85db473b2fc45cb672b6faa214029400
  | 0, 13 => 0xfcfdbefbbeffffffffd7de
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 44 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 44 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 106 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 106 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 106 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 106 then wireAt i else 0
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
  | 6 => 27
  | 7 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xfcea361deba84ba9e6ec9396cc8fa5d9c3e03a50bc077e59acd961b8abdaa921ab6436288b63455081c11138718daef0704d92e66b6a8dd45cb5f61d4f5118b44eda1aad4cb773214c99fa3e3fe498da397ce6d234ca3c1f3178ef1d2ec51c4b2b0dfb722253daa80437be2d
  | 7, 0 => 0xcccb028590b8d5e99041d7e2459f7b623012a4f719fc30e9
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | 7, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_117 roots_117 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 7 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 0 = true)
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
private theorem z5_64 : ∀ i, 64 ≤ i → i < 72 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 64 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 72 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64)))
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
private theorem z6_144 : ∀ i, 144 ≤ i → i < 157 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 144 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 157 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 43 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 11 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 43 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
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
def pairsG : List (Nat × Nat) := [(10, 74), (14, 78), (22, 54), (26, 90), (30, 62), (30, 94), (36, 100), (38, 54), (38, 102), (42, 106), (44, 108), (46, 62), (46, 110), (48, 112), (50, 54), (50, 114), (52, 54), (52, 116), (56, 120), (58, 62), (58, 122), (60, 62), (60, 124), (66, 74), (68, 100), (70, 78), (70, 102), (72, 74), (76, 78), (76, 108), (80, 112), (82, 90), (82, 114), (84, 116), (86, 94), (86, 118), (88, 90), (88, 120), (92, 94), (92, 124), (96, 100), (96, 112), (98, 102), (98, 106), (98, 114), (104, 106), (104, 108), (104, 120)]
def r1sG : List Nat := [10, 14, 22, 26, 30, 30, 36, 38, 38, 42, 44, 46, 46, 48, 50, 50, 52, 52, 56, 58, 58, 60, 60, 66, 68, 70, 70, 72, 76, 76, 80, 82, 82, 84, 86, 86, 88, 88, 92, 92, 96, 96, 98, 98, 98, 104, 104, 104]
def r2sG : List Nat := [74, 78, 54, 90, 62, 94, 100, 54, 102, 106, 108, 62, 110, 112, 54, 114, 54, 116, 120, 62, 122, 62, 124, 74, 100, 78, 102, 74, 78, 108, 112, 90, 114, 116, 94, 118, 90, 120, 94, 124, 100, 112, 102, 106, 114, 106, 108, 120]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [108002022941808, 101284928974922, 66221557172790, 101413274667620, 66101096761910, 107950684663908, 63970894439478, 101284929498186, 94807617320560, 66170018351670, 94756075358820, 94816205425252]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 4 => 1
  | 5 => 21
  | 6 => 74
  | 7 => 31
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x61b839aa
  | 5, 0 => 0xf7fb9207ec2139ecd8fedc75d63f6105aae6d0ada7e5b5ce88f19b4381ac2d1d75dee93661ad64ee520d74a14fb186a14ba9ea91490b978744d93fbb3fab157137b9cc6b313ebbaa2d8d0f4713aed1f10d1f321c
  | 6, 0 => 0xa5fb77a3a419e321a37427fb9de31a899c7740ca9c47d345990ca5d2944b43918f3913ab8e2ce43a8876d89f8870eb768329b9df80732af078a8109f7829dace77c76deb74da41bc74ad7cdb718be26f6d8128256bee58686b69b9de672c3e1666144685650d8c8e6354be8f5ef32e045e9aa0925de930955a0c8e9359c88df758781d434900c2cb447971ea4235f0ab408d2734365b98902f2285752f0393302d8d0f472cc3c1982c0bc92f26aee9de24ddc689233de51b219c71a820b6c2f51c041e2e194f897815f839c6139df4ce136f458b135a9b85122e551110878fbf0bd32a630b9027590afba9f40882b9170794ed700726689d017b4d0d0114de3f
  | 6, 1 => 0xfaa842a3f7f4fd23e0379701d37497c9cfcc128cc9dcc0d1c00f77b2b9965a73affe837babe7c392
  | 7, 0 => 0xfb022fcedf4eefe4d37497c9ce630649ce5d6c26caad8994c9dcc0d1c4b9451aafb03a389f0900429ea5623e9629d1cc8a8e20287d93125077c76deb635d6ed160b05f565f4485974900c2cb45cf79b544996c48408d2734407e18383b20f4e13960d27e34e3af232faee1db2ebb9d35183a16db17d70c3014e06d24
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaa00000000aaaaaaaa0000000155540001555400015554000155540002828282828282828282828282828282844004400440044004444444444444444aaaa000000000000aaaa00000000000141414140000000014141414000000002220222022002200222022202200220055555555555555550000000000000000
  | 0, 1 => 0xa0a0a0a0a0a00000a0a0a0a0a0a0000014141415555555541414141555555556aaaaaaa80000000000000000000000055005500550055000000000000000000aa00aa00aa00aa00aa00aa00aa00aa011111111111111111111111111111111002a802a802a802a802a802a802a802a80000000000000005555555555555555
  | 0, 2 => 0xaaaa0000aaaa0000888800008888000110011001100110011001100110011002aaaa828000000002aaa80000000000044444444000000004444444400000000aaaaaaaa88888888000000000000000155554140000000015555414000000002828000028280000282800002828000044444444444444444444444400000000
  | 0, 3 => 0xa0a0a0a0aaaaaaaaa0a0a0a0aaaaaaab55554141555541415554000155540002a88aa88aa88aa88aa88aa88aa88aa88d55555555555555555555555000000002222222222222222222222222222222355555554000000011111111000000002222222222222222000000000000000055555500550055005555550055005500
  | 0, 4 => 0xaaaaaaaaaaaaaaaaaaaa0000aaaa0001555400015554000000000000000000022222222222222222222000022220000000055550000555500005555000055550000aaaa000000000000aaaa0000000155540001555400014140000141400002aaa80002aaa80002aaa80000000000055555555555555554444444444444444
  | 0, 5 => 0xaa00aa00aa00aa00aaaaaaaaaaaaaaab5555111155551111555511115555111222200002222000022220000222200000505050505050505050505050505050500000000aaaaaaaa00000000aaaaaaab11011101110111011101110111011102aaaaaaa800000002aaa80000000000055505550550055005550555055005500
  | 0, 6 => 0x8080808080808080808080808080808155555555414141415555555541414142aaaa8282aaaa8282aaaa8282aaaa82855555555444444445555555544444444aaaa000088880000aaaa00008888000111111111100110011111111110011000022002200220022002200220022002255550000505000005555000050500000
  | 0, 7 => 0xa0a0a0a0a0a0a0a0000000000000000155555401555554015555540155555402a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a55445544554455445544554455445544aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a15555555554015400000000000000000002a802a802a802a800000000000000055550000550000005555000055000000
  | 0, 8 => 0x2aaaaaaaaaaaaaaaaa802a802a802a8055555555550055005555555555005500
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6080804
  | 5, 0, 0 => 0x300c10a00a1c302020143852e58029516145005100c58214a0c10a0031430b0a509a92164450050e1828100a185852035418b1e28028316287005061450d18a0c58214014182142402880e182845
  | 5, 0, 1 => 0x30428b005062c11b00a1c30508014305345802861614d195
  | 6, 0, 0 => 0xe185854a018906161450060e18585144d8385149000c6101c305145983861608d8060e2c28a4601838b0a8850060e84585140183860a80b0060e0c28a2c018386167c5006101c30b0a6d839e161450060e18e8514018e06161450d6
  | 6, 0, 1 => 0xe1828a1a3184070c2c28a60e2c28a2e018305145958060e0c5851401830b0a6d5806101c3051425838b04292006000c5821401430b14b158060e18585540183830a2848060ca458514018407161452460e19402140183a716145266
  | 6, 0, 2 => 0xc2c28a56019a061614a006101c18b0a2983b316145006101c305143183860a50b0060c2cf8a56018386161590060e1828a620183830a2800c6062c28214018386162870060ec058514018305142558065e1c305140183ae16156806
  | 6, 0, 3 => 0xee05851401838b14b12006062c28a560183860a58d8060e182966e01830514ac00c60c2c28a34018386145960060e60305140197880e1828a6062c28a00358386166d60066c1858214018383160850060e18585200183b516445006
  | 6, 0, 4 => 0xe1858514e983860a6c00c60e18585406583861614d8060e1828a00e58386162960060e18e85360183860a6c48060e1852c12018406161452b6
  | 7, 0, 0 => 0xef830b0a2803870c2c28a3601c386161453700e004070c2c28a60ed430b0a2803870c2de851401c007062c28a00c1c30b0a292007681c30b0a2803800e1828a00318e070c2c28a00e1c30b0a2801970e18585145003870cf05851401c38616ec28a00e0038616145006
  | 7, 0, 1 => 0xe1828a120180070c1451600c003861614d8060e18585222803870c2c2a01401c386161452b00e0038616296006101c30b0a2803870c2c28a0035c386822c28a00f00386161450076c1c30b0a2803870c2c2821401c38616145007ee0030b0a295806
  | 8, 0, 0 => 0x38616145006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 53
  | 8 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff00007fffc000ffc07fe03c00ce37631df600000018dbbf0000007fe000000000631dc0000000181bbbffffff800000
  | 0, 1 => 0xce00631df4ffffff9ce23fff0000000000e0f038000000e0f0387c1e3b1c0d8698dbbf1f0fc783e1c40000007fffff
  | 0, 2 => 0xffc018c03c000000181a3b0000007fe0001c000018db80ff0d868000000000007ffdc000ce006300341c0d8698db80
  | 0, 3 => 0xffffe31dff00fff77fe03ce3f2797f3e7bffffffffffc0e3f279672440ff000018db801c0d86800000e0f0387ffe3b
  | 0, 4 => 0xffffffffe03c00ffc00000001c0d8698c03cff003f801fc3ff0000001fc000ffc063003400ffc07fe000ffffff98dbbf
  | 0, 5 => 0xe0f0387fffff1cffc6fffbbf000d8018c03cff31c89ce20900ffff80003f000c06181bbfff00007fe000e0f0387f1ffb
  | 0, 6 => 0xc060019b6ffce377ffff600fff77ffdfeff0d86ffffff000d807fe03c1c000018dbbb1c0d8680c18400ce007fe034
  | 0, 7 => 0xce37000000e0fff87ffe3f1ccfb7fbdffffcfdbefcdfbfffffffe31df6fff0380000001f0fc780000000f0007fe038
  | 0, 8 => 0xfffffffc1e3bfff0387ffffb
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffab657fffd492ffc07fe8bc45ce376b5df628549ab95abf92ab407fe894458a256b5dd42c5c9eb95bbfffffffd6b76b
  | 0, 1 => 0x45ce256b5df4ba75da94a22bffab6556b740e8f4bad4162be8f4bafc1e3b3c5d9eb9dbbf170b4503e1c4000000294894
  | 0, 2 => 0x92ffc07fe8bc28549ab81a3bd7ab657ffdd43c090439db94ffffffd6b76bd7ab657ffdd400ce006b48b43c5d9eb9dbbf
  | 0, 3 => 0x45debfeb5dffd7fff77ffdfeebf6fbfe3e7bffffffffffffc3a261462440ffab657fffd43c5d9e90932bfafffafffebf
  | 0, 4 => 0xffffffffffff92ffc056a0283c5d9eb9dbbf6d003f8017436d002500174092ffc07fe8bc92ffc07fe8bcffffffffffff
  | 0, 5 => 0xe8f4bafd5ebfbeffdefffbbf105d8039c8bcba31c894a20900549a80002b2c5c9eb95bbfffab657fffd4edfebfff5fff
  | 0, 6 => 0x44c162959b6ffef777ffff6d7fff77ffdfeffffffffffff92ffc07fe8bc3c5d9eb9dbbf14090401c18492ef407fe8b4
  | 0, 7 => 0x45ce37421562fafffafffebf7ddfbffbdffffcfdbefddfbfffffffffffffffffffd6b76b170b4502a14092ffc07fe8bc
  | 0, 8 => 0xfffffffebf7bffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 66 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 66 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 66 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 66 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 16
  | 7 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xfb022fcedf4eefe4ae5a0ed7ac59e2bf950589cf70e476ec6d2ecc82556cd20e47d0e34d3960d27e321fc6b11fd30ae51f376cbd17bcb80914e06d24062ce8ea
  | 7, 0 => 0xa95904f96b3ea2112cdfff6127880699112cbf77
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | 7, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_118 roots_118 6 s ws hint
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
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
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
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 21 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 21 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 74 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 74 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 31 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 31 → Z 7 i = true := (range_split z7_0 z7_16)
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
def pairsG : List (Nat × Nat) := [(10, 74), (11, 75), (14, 78), (15, 79), (21, 53), (22, 54), (23, 55), (25, 89), (26, 90), (27, 91), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (36, 100), (37, 53), (37, 101), (38, 54), (38, 102), (39, 55), (39, 103), (42, 106), (43, 107), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 112), (49, 53), (49, 113), (50, 54), (50, 114), (51, 55), (51, 115), (52, 53), (52, 54), (52, 116), (56, 120), (57, 61), (57, 121), (58, 62), (58, 122), (59, 63), (59, 123), (60, 61), (60, 62), (60, 124), (66, 74), (67, 75), (68, 100), (69, 101), (70, 78), (70, 102), (71, 79), (71, 103), (72, 74), (73, 75), (73, 89), (76, 78), (76, 108), (77, 79), (77, 93), (77, 109), (80, 112), (81, 89), (81, 113), (82, 90), (82, 114), (83, 91), (83, 115), (84, 116), (85, 93), (85, 117), (86, 94), (86, 118), (87, 95), (87, 119), (88, 89), (88, 90), (88, 120), (92, 93), (92, 94), (92, 124), (96, 100), (96, 112), (97, 101), (97, 113), (98, 102), (98, 106), (98, 114), (99, 103), (99, 107), (99, 115), (104, 106), (104, 108), (104, 120), (105, 107), (105, 109), (105, 121)]
def r1sG : List Nat := [10, 11, 14, 15, 21, 22, 23, 25, 26, 27, 29, 29, 30, 30, 31, 31, 36, 37, 37, 38, 38, 39, 39, 42, 43, 44, 45, 45, 46, 46, 47, 47, 48, 49, 49, 50, 50, 51, 51, 52, 52, 52, 56, 57, 57, 58, 58, 59, 59, 60, 60, 60, 66, 67, 68, 69, 70, 70, 71, 71, 72, 73, 73, 76, 76, 77, 77, 77, 80, 81, 81, 82, 82, 83, 83, 84, 85, 85, 86, 86, 87, 87, 88, 88, 88, 92, 92, 92, 96, 96, 97, 97, 98, 98, 98, 99, 99, 99, 104, 104, 104, 105, 105, 105]
def r2sG : List Nat := [74, 75, 78, 79, 53, 54, 55, 89, 90, 91, 61, 93, 62, 94, 63, 95, 100, 53, 101, 54, 102, 55, 103, 106, 107, 108, 61, 109, 62, 110, 63, 111, 112, 53, 113, 54, 114, 55, 115, 53, 54, 116, 120, 61, 121, 62, 122, 63, 123, 61, 62, 124, 74, 75, 100, 101, 78, 102, 79, 103, 74, 75, 89, 78, 108, 79, 93, 109, 112, 89, 113, 90, 114, 91, 115, 116, 93, 117, 94, 118, 95, 119, 89, 90, 120, 93, 94, 124, 100, 112, 101, 113, 102, 106, 114, 103, 107, 115, 106, 108, 120, 107, 109, 121]
def mpG : Nat := 0xffffffffffffffffffffffffff
def pool6G : List Nat := [66225868917310, 66105391018037, 85037725796953, 84865269525578, 109020014014564, 66173858826814, 101289223873629, 65074717877557, 66174330096190, 109054507960932, 84865269002314, 65074516485173, 78267715237220, 101284929498186]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 1
  | 6 => 66
  | 7 => 568
  | 8 => 428
  | 9 => 32
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x6a36b3df
  | 6, 0 => 0xfaedc849f5d78a13ef46765fecb53e80e704dad0e508611de0a272b6df4548b4da5391a2d26ab654d12d4ba0ce2a9bc5cad738e4ca66455bc9339db9bee3bc1cb96108cfb917ea7ab36cc8c7ae192758aa30f3cba5ddccec971519a9945681458cf978fa8cdb9e198c1d8a39890e09fe85008526836b2d9e82c45cdc7b8a624f7009635a69497803612cef5d5cb8b5ac594311d4591270ca5383dce952dc721551c871dc4a219f00496d7196480c62f04751f5ac473abff2386e5ce6371b7b033701c3712fc1bb452d80f1d32b628c23203a66631bb1c0421a94582417f6bf5a123f87e111cc76e70dfdc9e40a336b66077eb0bd0453b61d0239c64c01c6b552
  | 6, 1 => 0xffecf2bdfca3a56f
  | 7, 0 => 0x200418631f545e271ec9a6f71e6bce7c1df8bd821d524b421cf6aac91c8e841f1c71e4881bf5e1041baa94c31b7219a31b07691e199cc2f1198ad6421931313f190ee44f19011df9183573b71815c0da17c43b90175e0d3116db87d5167ef4e815e1007b158ea45c156c1f63155cd01c14e9bf2214415da413cca60e1354b8f510c2f5050e150fb00d976a560d69f8b30cd142340c52c6710c49e7480c1030e40b37ca880ad5a8130975d7d208b6721c0891d3ec088c262707b3f6a50752c6750706b2c407053bda06e6a5af06e25d3606ce89bb05d151da05b0d54a0562d82e04d04f7504c274a203d1490502d6b597029d95b701db182600bd33700078e0bf
  | 7, 1 => 0x406732c93df1af803dbcd7213d6d90453d53f6a53c26095c3af7f12a3acbca7e3a73dc373a292a32395d73d2390150a338620156381e1c9037235dc336e0461736c2c61035650c63352a871633a2557d33153461328181fc327dfa05327a358730e2f8b830c187482ffe65202f4f3ae72efc0c8a2ed47f692d993d4d2d5eedfb2d0bae422ce16d0d2cc663a72bef5f272bbf38c12b895bc02ae9074229e34875293cc1c1279dba68276fbca3276bec4e2757fe68274327e3270a080326a541f4267858ab265d765725dd4c87252c576123daaaca233bb589231f235d231151c222bcc22e224da54c22290fc92220601b214ee9ae20c57e8d2095c4822014f6c6
  | 7, 2 => 0x5ee1b02f5cdb3aea5cbea7345c5f392f5bd01a9c5b72c7095b2f385c5a9e3d925a9d9cf059b96e77589b481556ef2262567d76b855e5f96d556ef3b35455a11553fe502253b74a9a532dee84531613a652bede43510595cf4fd24aa64f2622f74ec155aa4e5062214e04f6154d8676594d4045134d3e1ed84d1dba7f4c9e83194c83a5fa4c30b8a94bd466e34bbd02394b526d134b4d97c54a20d52f49fd1e3349dd75b7496638ed48a0f85a48471d16483e998a4763d51247629c2a4747644a45beea8545553f88454df6fc452fd3f844c5664a441b4f5a43b758b84365acc642e5da05428bfec14264aa9e41e127b141bfbb26419026f0413e9ec740fef943
  | 7, 3 => 0x7ebd748f7e36f1407e0913087dd0fff87d2177ed7d0d2faf7b7453dc7ad5bed0799459167918179b786f60a9786ac26e783c078d77919002770022c674371f617431651f73fcdb2e73a42ebe73803e2a7318b350713c407e70ce1c1070bf0e7c709d65f47063380a705096566f2dd7206ed9ebf36e93a4626e6c0d696e026f156de910696dd475796cf2899a6cba44456cb60a406bcf0e766bcc5de36bc734426b9178b06b7f01cc6b4c735a6b34f9f16b03f0276a60e7ed6a5d6d8d6931d8966884795d679e922067938b906747949566f00f7065f834e665a071736566451d64e4a61b6412c20e62f138d4621c3cdc6134f11b60927ba86054e3ea5f57bf11
  | 7, 4 => 0x9b69b2ca9b33c62d9afabf3e9a74c3bf9a552cae9a3f7dfe99a96ef699a7df6a9886f9ef9725890996ec295d96bb7341969971e39596f3559575994b93eac5e893b4f316937bc7e4931b15cd92cbdb9a92a4fcfb929ff4d2928f37499248a43491d10b0190faa9728f8345458f7062738e51afca8e1d882c8dc0145e8dbefc988d4f442b8d2739828d1a424e8c3351a28c1c911a8973e9a488bb8eed884a06e787ef607b875bae16872d8302865fd6458645f25586388b14861c2e0f85c8c0fd85a16367851b1d0784a2c00d848f9194847892e483af9dc383ae56788395fa128266625e82649a2082489a6582483f678191f8fd80a4b7f0803f58177edf79a7
  | 7, 5 => 0xbb45d26abb0557aabace1b3bb94cd0e8b9375b9fb8c3dad5b710088cb6a0808bb5e91c9cb532e75fb4098ec8b3dd09e5b3ce7facb2789a5bb140e70eb0c05a58b02433eaaff6235baf4ca8e9ae8aeb53adbfe1a6ad5428b2ac9d4b7eac65e7a8ac5bd2c7ac564c50ac2c6002aa9420a4a9f833afa92d13a9a8e27163a86a9815a84df81ca71f529ca7012062a6a2b598a586cc79a5112a3ca47ea962a454e127a3f43a8ba385af78a2202828a20951b7a1bba7cca0d1c293a02b5c09a00816c69ffe549f9f9db1289f2dd7079e7e74ea9e5a14da9e57715f9e176ecb9ddcb58b9da4174a9d6af76a9d46d0fb9cda10aa9cbc98229cb6e0b29c8253ef9b767365
  | 7, 6 => 0xd5d00441d49c8ae2d460756dd43ee6d4d39c51fed27663d3d275bea4d19027c3d127e10ed0daff20d017ef76cfa4cb5dcf407144cf007eb0cefcf6b9cec1974ace6fb730cd88a925cd7581b5cd2dcdf1ccfe52ceccb0237dcc9c318dcc2a122ccc057ca9cb24dcb8ca8bab1ec952a32ec945605bc8c84686c83e3575c813aa97c793c55ac715877cc6fee9dac661a852c5bbbe75c577fa23c55a2346c537b917c53154c8c4e97dd7c4552337c44eeb48c38904b7c37dd010c30144a4c292d9e1c1ef4465c1dcdf04c1609695c1322c55c0ec9831c0c99b53bf3f0888bebb03bdbea80c7dbe7db39cbdcde662bcf52ed7bc21c0afbc1c4b61bbfcbba2bbe8538d
  | 7, 7 => 0xe83bfeede7bf7392e74bdd42e676e192e668c321e639df8de619fd63e603d098e5d3c32de5abbc3ae53791cce5170c23e512fc49e4d0d922e485ba91e473c037e3e10bace3d20e2be33ccc98e329c42fe2e37376e29433f2e23a58aee22ffddde1e899f6e1c74f9de13de105e08e32fbdfc005fcdf92c7fddf358e02df0f2d53dedfcd84de6f68a2de50faa1de0e8af2ddb33bb8dd8dea65dd7df5f7dd6ea5dadd596074dd455094dc9f5b07dc14a0fedbd46349dbbbd8b2db8b2296da1b93c2d9ec8cf9d9c529f5d9baf25ad969bdaed9540efed8e97408d8d56b4ed7f3cddbd7a0674dd72631afd719afd9d6f36b0fd6711ffdd63069a2d600ba5dd5fe0f03
  | 7, 8 => 0xffecf2bdffe836c7ff4ba005ff27f417ff0e5f39fdc0814afdac0e7dfd9c6aa0fc792c06fc67ec09fc5978d2fc0252cefa76bac0fa6d2ca9fa6b5027fa3c768dfa157eacfa009b7ef9573119f94afaa9f926833ff905cab7f8cce7b9f85763bff7bb82e7f7ae3510f7a652a3f5e99d22f5c805f0f59009adf523895df48dc47df47e2e88f2f19ae5f264f621f2536c16f2366f09f1ee5b8bf19ff405efeb3a30efe919f3eecbb1d5ee0badebedb1d2a7ed4a3ecaed3a476aec1a5c24eb50b2f4eb477ce2eaf91bcfeab89a10ea9f905bea5ac554e98604ebe888135ce8555ecd
  | 8, 0 => 0x30e2f8b82f407caf2de250752d8fa4172d5eedfb2d5db3a82c54b4db2bef5f272b61d0852a23fcd82a134ad9299e18fb2946da2728e43b1e26e916e9263c19f42603f20d24bbdf5924582c8422081eaf211ed87820d53b2f20d44a151f1de2f31dedaf2f1d6cc1251d29cf891b5837d81a69146e19cec221191da051188bc8eb183573b717beeb92179e9253168f19c1165c071915ecdf7b155cd01c14e4c638145fd9fd143b447a13e03d4013d5d67113b0aa691203cd3d10cf47f7107bd7e20e0815b50c995b070c3965cf0b179fc80b0609310a1fa6d609c00ece09362f25090539cd07db97c80706b2c40636a78e05dedabf039fa6b501203cb500274461
  | 8, 1 => 0x56bc14ea55c416e9555817c9554b87375531749d5471611c536d36bc52f4ce4052993f325259d3f651fdb13b51b693ab5169f3c24fd860234ef8d9b44db846f84c976bcf4b7de2204a80849f48c49ed0488161e448812873485d335648262bfc4763d5124747e7a8462e36a14553225e455186bb454ab35b451c491b431145a441bedf3841579f7d4129e34b40bb7374400668273f6bf1183f3c68383f0e12cf3ea9d6383e95daab3e8e344a3e70b6583d09ae7a3b7a38d33b6409d33b256fed3a292a3239d33962394fb8b4392c4c5d38b598033828b640379bce513758d8c136703f89362d840b360b263134fd8f9434f241283380ffa7326090e230f8a768
  | 8, 2 => 0x75ae762f757c98e975091c447432ac4a742170b173fcdb2e73d6544573c806ee72b23c1771ed8a39712eded371246430709007b36ffb47d66fe334a96e9f6f316ddf391b6dd143dd6dc9ac696d7021b16c7230226be59fe46ba28d866b6945db6a98c82a69a020e9698745fb68cac957686b79bd66a00faf669636966633c4bb65b7cff065a3f96a65a071736589e6d0648b31c76256236e61f8a7b8619d587e61437d3a5ffebdc45fe8db155f09e6af5ee1b02f5ed814615e46c38d5e10b92b5d220a4f5d17af7e5cd9d4965ccd19515c5f392f5b104e755b03cc9f5abc8ed05a659f515a2c7f715a126cd7599a7f1258afec95582b812f56f6dacc56dea975
  | 8, 3 => 0x9c5450049b2729919af4a6149ac5a49b9a74c3bf9a24df759a1ae87b99563c299953801d980b9786973ed5bb971b78fa95ef1abf95aafc0f93ef512a93b4f31692251e76913ca0a890f3b9b090ca03d590bb5efa9016997d8fd5b8278f7d2c1b8ebfc4d98e51afca8cf5db518ca08ee28c7642ed8bd5dd3d8b313f378a80765f8a59084f8a31c075890870db887fc31787eccaff873abcfc873a781285096e7584554d618379858d8335bccb833507758080963d7f4e6f717ee18e567edf79a77e29b6107e29734e7dbe67387be224367b71e4607b6994847b4f81ea7a00961c796de2c778ddd36878684b4e781bbe8877a9b5ef7761408c7656ba3b76104223
  | 8, 4 => 0xc0b1d38bc01f313fbffa6377bf258e37be9151c1bd29a123bceb6dddbca76cc7bc61b383bc493651baf6b536ba84f501ba7e2584ba6412eab8c3dad5b8a6039ab873dd03b7f3667ab7304f88b6e81122b6b87180b6ad522db5fea94eb3a73663b36f1e86b3294770b2eae545b270e6dfb1c7f7b8b1b9b89cb1b2272ab1835a13b12b8a76b0ba412eaf22ab5cadeac070adb40031acd12ef0aba938e9aba72f48ab8d39dcaa8f5ebaa9167427a7c9a9c0a787170ba7451c10a69ea38aa6132c8fa2dc573ea2856c09a22ad984a1227608a0580e3aa01ea3699fdffdca9f665d639ef185e49e7fde839e6b37349e57715f9d7dd3be9d74f3089d5b548d9c702a6a
  | 8, 5 => 0xe3db6be9dff6d8e6dfdbee33df7e4a35df632782df4c7c1bdf333469deea97d0ded08536dd836026dcdb46dbdb9cc1d4da67937eda3bba91d95c10dbd92f797bd8bf007fd8a058a1d863f1f0d833a1aad7575791d7202886d64c5e49d4f48d21d4289873d382f9b6d303e22ad2ef3c3dd2e7ae7fd220727dd2093797d170931fd134612bd0a58c92d0a04b2ccfa4cb5dcf7e006ace2f4783cdfdc547ccaea0ebcb56f0a8caea6e3dcaa8a944ca247a61c9a9074bc95ae30ec93813c2c8056c20c78ef939c74fc98cc749d4ecc5d12534c577fa23c4c3a943c4068671c3c94e1ec397ce49c292d9e1c25b793ec24ca125c24a4dcbc2054b3fc1c7c6d9c1162fb5
  | 8, 6 => 0xff87ae4aff27f417ff1600c5fea82cddfe1aa226fbb7c077fbb254fcfba678c4fb8c9ad2faea3f8cfab63cc8f9ebca26f8213c27f7705476f60a30a3f5fca222f5d284e5f589f083f4afca68f43ab31cf2d80fa1f2a3282df2301733f0cb414aefced22eef56e089ef3ec2cfeef680fbee9ef714ee43f5cfedc22ff3eb6e52dfea5ac554e7ab06f8e7a23e5ee6c9add1e6b6c017e60659a2e5b3348ae548998ee5439b84e4fa4eb6e4ee52bee48b24f7
  | 9, 0 => 0xf7e6f7f4f4ea3e47f1b3c92fdec9a6b6d54d50f2cd3d5fe9c2f82f95b777c4cfac905a35ac004ad6aa83b7faa71f529c904481bd7be7163e6992b6f74d8b8bdc475dbbe83d421e4436c21e2331caa44b30be63352eaf12402a92cbe4227957f719d9378512859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00ff00ff00ff00ff0000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffff000000000000000000000000ffff0000ffff0000ffff0000ffff0000fffff0f000000000f0f0f0f000000000ccccccccccccccccccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafffffff0ff00ff000000000000000000
  | 0, 1 => 0xf0f0f0f000000000f0f0f0f000000000ffffffff00000000ffff000000000000ffffffff00000000ffffffff00000000ff00ff00ff00ff00ff000000ff000000f0f0f0f0f0f0f0f0f0f00000f0f00000ffff0000ffff00000000000000000000ff00ff00ff00ff000000000000000000ffff0000ffff0000ffff000000000000
  | 0, 2 => 0xfffff0f0ffff0000fffff0f0ffff0000ff00ff0000ff00ffff00ff0000ff00ffffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0f0f0f0f000000000ffffffff00000000f0f0f0f000000000ff00ff00ff00ff00f000f000f000f000f0f0f0f0f0f0f0f00000000000000000ffffffff00000000ff00ff0000000000
  | 0, 3 => 0xffff0000ffff00000000ffff0000ffffffff000000000000ffff000000000000fffff0f0ffff0000f0f0f0f000000000ff00ff0000000000ff00ff0000000000ffffffffff00ff000000000000000000fffff0f000000000fffff0f000000000ff00ff00ff00ff00ff00ff00ff00ff00ffff0000ffff0000f0f00000f0f00000
  | 0, 4 => 0xff00ff00ff00ff00ff00ff00ff00fffff0fff000000000fff0fff000000000ffffffffffff00000000000000000000f0f0f0f00f0f0f0ff0f0f0f00f0f0f0f00000f0fffffffff0f0f0f0fffffffff00ff00ff00ff00ffffffffffffffffff0f0f0f0ff0f0f0f00f0f0f0ff0f0f0f0fffffff0ff00ff00fff0fff0ff00ff00
  | 0, 5 => 0xf0f0f0f0f000f000f0f0f0f0f000f000ffffffffffffffffffff0000ffff00000000ffffffff00000000ffffffff00000000000000000000ffffffffffffffff00000000fffffffffffffffffffffffffffff0f0ffff0000000000000000000000000000ffffffffffffffff00000000f00ff00ff00ff00ff00ff00ff00ff00f
  | 0, 6 => 0xffffff0000000000ffffff0000000000f0f00000f0f00000f0f00000f0f00000fffff0f0fffff0f00000000000000000fff0fff0ff00ff00f0f0f0f000000000ffffcccceeeecccceeeecccceeeeccccf0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffff0f0f0f0fffffffff0f0f0f0fffffffff
  | 0, 7 => 0xf0f0f0f0f0f0f0f00f0f0f0f0f0f0f0fffffffffaaaaaaaaaaaaaaaaaaaaaaaafffffffff0f0f0f00000000000000000ff00ff00ff00ff00f000f00000000000ff00ff00ff00ff0000ff00ff00ff00fff0f0f0f0f000f000f0f0f0f0000000000f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f00000ffff0000ffff0000ffff0000ffff
  | 0, 8 => 0xffff0000ff000000ffff0000000000000000ffff0000ffffffff0000ffff0000fff0fff0ff00ff000000000000000000ffffff00ff00ff00ffff000000000000ff0000ffff0000ffff0000ffff0000ff0f0ff0f00f0ff0f00f0ff0f00f0ff0f0ffff0000ff000000ffff0000ff000000ffffffff0000000000000000ffffffff
  | 0, 9 => 0xaaaaffffaaaaffffaaaaffffaaaaffff0f0f0f0f0f0fffff0f0f0f0f0f0ffffffffffffffffffffff0f0f0f0f0f0f0f0ffffffffffffffffff00ff00ff00ff000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000ffffffff00000000ffffffffffffffffffffffffffffffff00000000fffff0f0ffff0000ffff0000ffff0000
  | 0, 10 => 0xff000000ff000000ff000000ff000000f0f0f0f0f0f0f000f0f0f0f0f0f0f000ffffff00ff00ff00ffffff00ff00ff00f0f0f0f0fffffffff0f0f0f0ffffffffffffffff00000000ffffffff0000fffffff0ff00ff00ff00fff0ff00ff00ff000000f0f00000f0f0f0f0f0f0f0f0f0f0ff00ff00ff00ff00ffffffffffffffff
  | 0, 11 => 0xfffff0f0fffff0f0f0f0f0f0f0f0f0f0ffffffff00000000ffffffffffffffff0f0f0f0f0f0f0f0ffffffffffffffffffffffffff000f000fffffffff000f000ffffffffff00ff00ff00ff00ff00ff000f0f0f0f000000000f0f0f0f00000000fff0fff0ff00ff00fff0fff0ff00ff00ccccccccccccccccccccccccffffffff
  | 0, 12 => 0xffffff00ffffff00ffffff00ffffff00ffffffffffffffffffff000000000000f0f0f0f0f0f00000f0f0f0f0f0f00000fffffffff0f00000fffffffff0f00000f0fff0ff00ff00fff0fff0ff00ff00ff0f0f0f0f0f0f0f0f0f0f0f0f00000000aaaaffaaaaaaffaaaaaaffaaaaaaffaa00000000ffffffff0000000000000000
  | 0, 13 => 0xffff0f0fffff0f0f0f0f0f0f0f0f0f0f0000ffff00ffffff0000ffff00ffffffff00ff00ff00ff000000ff000000ff0000ff00ff00ff00ff0000000000000000ffff0000ffff00ffffff0000ffff00fffffffffff0f0f0f0fffffffff0f0f0f0aaffaaffaaffaaffaaaaaaaaaaaaaaaaf0f0f0f0f0f0f0f0f0f0f0f0f0f00000
  | 0, 14 => 0xf0f0f0f0f0f0f0f0ffffffff0000ffffffffffff0000fffff0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f0fffffffffffffffff0f00000f0f00000fff0fff0fff0fff0fff0fff0fff0fff0f000f000f000f000f000f000f000f000ffffffff00000000ffffff0000000000
  | 0, 15 => 0xffffffff0000ffffffffffff000000000000000000ff00ff00ff00ff0f0f0f0f0f0f0f0f0f0f00000f0f0000ffff0000ffff0000fff00000fff000000000ffff0000ff000000ffff0000ff00ffff0000000000000000000000000000ffffffffff00ff00ffffffffff00ff00f0f0f0f0f0f0f0f0ffffffffffffffff
  | 1, 0 => 0xf0f0f0f0f0f00000f0f0f0f0f0f0000fafafafaaaaaaaaaaaaaaaaaaaaaaaaaccccccccccccccccccccffffccccfffffffff0f000000000ffff000000000000fffffffffffffffff0f0f0f000000000ff00ff00ff00ff00fff0fff0fff0fff0fffff0f0fffff0f0ffff0000ffff00000f000f00ff00ff000f000f00ff00ff00
  | 1, 1 => 0xffff000000000000ffff00000000ccccccccccffccffccccccccccffccffffff0000fff00000ffff0000fff00000ffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff00000000000000000000ffffffff00000000f0f0f0f0f0000000f0f0f0f0f000000000000000ffffffff00000000ffff0000
  | 1, 2 => 0xffff0000ffff0000ffff0000f0f00000ffff0000f0f00000ffff0000f0f00000ffff0000aaaa0000aaaa0000aaaa0000fffffff000000000fffffff000000000f0f0f0f00000f0f0f0f0f0f00000f0f0ccffccffccffccffcccccccccccccccc00000000555555555555555555555555000000ff00ff00ff000000ff00ff00ff
  | 1, 3 => 0xf0f0f0f0f0f00000f0f00000f0f00000ffff0000ffff0000f0f0000000000000fffff0f0fffff0f0fffff0f0fffff0f0aaaaafafaaaaafafaaaaafafaaaaafafff00ff00ff00ff00ffffff00ffffff00ffffffffffffffff00000000fffffffff0f0f0f000000000f0f00000000000000000000000ff00ffffffffffffffffff
  | 1, 4 => 0xf000f00000000000f000f00000000000ff00ff00ff00ff000f000f000f000f00ffff0000ffff0000ffff0000ff000000ff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00f0f0f0f0f0f0f0f0f0f0f000f0f0f000afafafafaaaaaaaaafafafafaaaaaaaafffff0f0f0f0f0f0fffff0f0f0f0f0f0
  | 1, 5 => 0xf0f00000f0f00000f0f00000f0faaaaaaffaaaaaaffaaaaaaffaaaaaafffffffffff0f0f0f0ffffffff00000000aaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccfffcfcfcfcccccccccccccccccccccccccfffff0f0f0f0f0f0f0f0f0f0f0f0f0f0000000000000000000000000ffffffff
  | 1, 6 => 0xffff0000ffff0000f0f0f0f0f0f0f0f0f0f0f0f0f000f000ff00ff00ff00ff00ffffffffff00ff00f0f0f0f0f0fff0fff0f0f0f0f0fff0ffffffffffffffffff0000000000ff00ffffffffffffff0000ffffffffffff0000f0f0f0f000000000f0f0f0f0f0f0f0f0f0f0f0f0fffffffff0f0f0f0f0f0f0f0
  | 1, 7 => 0xf0f0f0f0f000f000f0f0f0f0f000f00f0f0f0f0fffff0f0f0f0f0f0fffff0f0ffff0000ffff0000ffff0f0fffff0f0faaafaaafaaafaaafaaafaaafaaafaaafffffffffffff0000ffff0000ffff000000000000ffffffff0f0f0f0ffffffffffffffff0ff00ff00fffffff0ff00ff00ffff0000ffff0000ffffffffffffffff
  | 1, 8 => 0xf0f00000f0f0f0f0f0f0f0f0f0ffff0fff0ff00ff00ff00ff00ff00ff00f0f0000000000000f0f00000000000000000ffff0000ffff0000ffffffffffff0f0f0f0f0f0f0f0f0f0f0f0ffffffffff0f0f0f0f0f0fffff0f0f0f0f0f0ffffffff0000ffff0000ffff0000ffffffff000000000f0f0f0f000000000f0f0f0f
  | 1, 9 => 0xffffffff00000000fffff0f000000000000f000f00ff00ff000f000f00ff00ff00000000ffffffff00000000f0f0f0f0ff00ff00ff00ff0000000000ff00ff00aaaaffffaaaaffffaaaaaaaaaaaaaaaa0f0f0f0f0f0f0f0f0f0fffff0f0ffffffffffffffff0fff00000000000000000ffffffffff00ff00ffffffff00000000
  | 1, 10 => 0xff000000ff000000ff000000ff0000ffff0000ffff0000f0f00000f0f0aaaaffffaaaaaaaaaaaaffffaaaaaaaaf0f0f0f0fff0fff0f0f0f0f0fff0fff0ffff0f0fffff0f0fffff0f0fffff0f0f0f0f00000f0f00000f0f00000f0f0000aaaafafaaaaafafaaaaafafaaaaafafa0f0fffff0f0fffff0f0fffff0f0fffff
  | 1, 11 => 0xff00ff00ff00ff00ff00ff00fffffffff0f0f0f0f0f00000f0f0f0f000000000f0f0f0f000000000000000000000000000000f0fffffffff00000f0fffffffff0000000000000000ff00ff00ff00ff00ff00ff00ff00ff00ff00ffffff00fffffffffff0fffffff00000000000000000cccccccccccccccccfcfcfcfcfcfcfcf
  | 1, 12 => 0xff00ff00ff00ff00ff0fff0fff0fff0fffffffff0f0f0f0fffffffff0f0f0f0fffffffff00000000fff0fff000000000aaaaaaaaaaaaffffaaaaaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffff00ff00ff000000000000000000000f000f000f000f000f000f000f000ffffffffff0f0f0f0f0f0f0f0f0f0f0f0
  | 1, 13 => 0xffffffffffffff0000000000000000000000ffff0000ffffffffffffffffffff00ff00ff00ff00ff00ff000000ff0000ffffffff00000000ffffffff0f0f0f0fff0fff0fff0fff0fff0fff0fff0fff0f0f000f000f000f000f000f000f000f00f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffff00000f0fffffffff00000f0f
  | 1, 14 => 0xf0f0f0f000000000f0f0f0f0ffffffffffff0000ffffffff00000000f0f0f0f0f0f0f0f0f0f0000000000000aaaaaaaaaaaaaaaaaaaaaaaafffffffff0f0f0f0f0f0f0f0f0f0fffff0f0ffff00000000000000000f0f0f0f0f0f0f0fffffffff00000000f0f0000000000000ffffffffff000000ffffffffff000000
  | 1, 15 => 0xffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff000000000000ffffffffffff0000ffffffffffff0000ffff0000ffff0f0fffff0f0fffff00000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafaf0000000000ff00ff0000000000ff00ff0f0f0f0f0fff0fff0f0f0f0f0fff0fff
  | 2, 0 => 0xffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0000000000000000ff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000ff00ff00ffffccccccccccccccccccccccccccccffffff00ff00ff00ff00ff00ff00ff00cccfcccfcccfcccfcccfcccfcccfcccf0000000000000000ffffffffff00ff00
  | 2, 1 => 0xff00ff0000000000ff00ff00000000f0f0f0f0f0f0f0f0f000f000f000f00000ff00ff00ff00ff00f000f000f000f0ffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000000000000000000000000000ffff000000000000ffff00000000fffff0f000000000fffff0f0aaaaaaaaaaffaaffaaaaaaaaaaffaaff
  | 2, 2 => 0xfff0f0f0fff0f0f0fff0f0f0fff0f0f0f0f0f000f0f0f000f0f0f000f0f0f000ffff0000ffff0000ff000000ff000000fffffffffff0fff0fffffffffff0fff0fff0fff0fff0fff0ff00ff00ff00ff00ffffff00ffff0000ffffff00ffff0000fff0fff0f0f0f0f0fff0fff0f0f0f0f0fffff000fffff000fffff000fffff000
  | 2, 3 => 0xf000f000f000f000f000f000f000f0ffffff00ffffff00000000000000000000ff000000ff000000ff000000ff0000ffffff00ffffff00ff00ff00ff00ff00ffffffffffffffffff000000ff000000ffffffffffffffffff00ff0000000000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00
  | 2, 4 => 0xffffffffffffffffffffffffffff0000fffffffffffffffffffff0f0fffff0f0fff0fff0fff0fff0f0f0f0f0f0f0f0f0fffffff0fffffff0fffffff0fffffff0fff0fff0fff0fff00000000000000000ffffffffffffff00ffffffffffffff00ffffff00ffffff00ffff0000ffff0000fff00000fff00000fff00000fff00000
  | 2, 5 => 0xffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0f0f00000f0f000000000000000000000fff0ff00fff0ff00fff0ff00fff0ff00fffffffffffffffff000f000f000f000fffffffffffffffffff0fff0fff0fff0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x40180802005
  | 6, 0, 0 => 0x343206010043ec000d0100c02008018001e0c87404010ab000081c07808021b6000683218010042ac170203c040102825c00040383c040102b000081603008021560001028020081412c000201c2802008158000409848040108b00008100780802096000380c020082812c00068301602008298000803008020504b00010070300802056
  | 6, 0, 1 => 0x640c02008b42ac00160103203010058002b0203c040104b034080f0100454097000a408190300802c0006810500200855800040180802270ab000082603008021b6000780c020089412c00020644802008558000d0c008020908b0000803010042a0960001032020088c2ac00110101e0200815800040c80802210ab00008200180802156
  | 6, 0, 2 => 0x3408060100476c00020e80401028258000d02064720200b00032030100470156000dc08060100436c00068d804011a82580004030d0040102b0001a040c81866156000343232010042ac00188640c02008558000401004600504b0001c0c03008020a60001026020082422c00020705e020086d8000d05808020a04b0005c1901808020a6
  | 6, 0, 3 => 0x640618010042ac00069183206010058000407808020522b00008440300802056000348606010042ac0006864040121055800410e01804010db0000819030080240600010680f010040ac00068602402008458000d0206404011fb0001a040300802006000101e021f01412c000203c04011e8258000f01004700504b000080f1e00802056
  | 6, 0, 4 => 0x40c80c04010ab0008e06010040a096
  | 7, 0, 0 => 0x1032540100494157000103202008c02a0570014c0819030080215700034085203008021570003408192880802157001401a040780802157000b01a040c818044f7000340819010049c157000348219010049615700034084d010044e117000b008190304c0401700034084c0100496097000340401258e02a097000100c12010049415700124101903008020570003490190300802157
  | 7, 0, 1 => 0x12408190a008020570003404012589c70157000680806010042a097001741a040c93404017001700819078080215700034085b0300802097000103202008c0b4157000103c590780802157000340819031600215700078325707808021570003408192b008021570006808190780802157000349806010047009700154081e0780802157000b01a040c850040170003432180100496157
  | 7, 0, 2 => 0x680806010044e15700034ce570100496157000340819010046015700034cc1903008020a7000340865010042a097000640c02278e0941570019008190780802157000340863078080215700034081901004c4157000343206011847015700010320f010042a607000b01a040300802097000b01a04038180401700010325f010049415700034320b01004701570017858040c83c04017
  | 7, 0, 3 => 0x1c00819030080215700034081901004de15700034320601004dc157001240806010040a0970012408070300802057000340c02008e0da157000340806011a42a6c700034d6190300802157000ac92040c81804017001a8320f0100470157000340806011a44e157000881a04078080215700000080f010040a0960005c3c19030080215700124081907808020570003408193400802157
  | 7, 0, 4 => 0x1e4081c1780802157001e01a040c9dc0401700034aa410300802157001d8320f0100470157000b01a190100496387000340865010044e15700034325f1b0080215700034327501004e8157000345c1907808020a700034b20f0100470157000641e02008e094157000b01a0403008026c7000100401259282a097000343236010042a3570003408193980802117000b01a04391c404017
  | 7, 0, 5 => 0x343202009687015700034081926808023570001004012589c9415700140580d0201804017000640c18010049415700034081901004fa15700034f8190300802157001240806010044e0570010432060100494157000345c0601004140970003408721780802157020780c0f010042a09800034320601004f615700010980601004940970001804011c1282a09700010320f010042a7a7
  | 7, 0, 6 => 0x3410190100496157000340802008c10015700010320601004fe157001e4081c0100496157000345c06010044e0a7000180401138e09415700010320b0100494157000101c06010042a097000340859030080215700034080601004fc097000340c18090080215700034080c058080215700034081917808021b7000b034040c81804017000101c19078080215700034aa040300802157
  | 7, 0, 7 => 0x1032060100510157000101c06010044e157000340819010050e1570019cae060100494157000340819078090c15700034081901004961b70003408190321402157001a80859078080215700011081903008021570003408192a00802157001e438060100470157000b01a040c994040170001032830780802057000b01a0441018040170003502191b00802157000103c06010040a097
  | 7, 0, 8 => 0x10320f010f82a057002303206010051615700010320f010042a3d70003408191d008021570003408190113c96157000641e02008e02a0570003490190780802157000dc081907808021570001032130100496157000b0081901004964a700034325f0c0080215700034320601004701b7000351404030080209700088580d0201804017000340819448080215700010b20f0100494157
  | 7, 0, 9 => 0x3432140100470157002500819030080215700034081949808021570001032020096894157000340806490044e157000340819030092215700034085207808021570003408060100520157001d83206010051e1570003408190323802157000640c130100470157000b0320601004704a7000351a1903008021570003408192f808021570003408020092c0a09700034082f010042a097
  | 7, 0, 10 => 0x3408070100496157000b0080e0c8180401700034320639808020a7000100c0200a689409700034082f010044e157000101c194c80802157002601a040c8180401700010a802009282a097000340806010f80a097000340806010047a097000352e190300802157000112c190780802157000340819030092a157001e46e040300802157000340c02008e00a097000340806490042a6c7
  | 7, 0, 11 => 0x3432060c008021570005c3c1907808021570003408194f808021570003482190300802157000340806010f82a097000340859388080215700020320601004941570003432064f0080215700010a8020089c94157000340e060100470157000b01a040780802097000340819078087c157000103254078080215700274323601004941570003408190300938157000b01a9b0201804017
  | 7, 0, 12 => 0xb01a040c8bc040170003408195100802157000103c193280802157000340806010f84e157000340c02008e02a6c7000b81c1903008020a70003408190580802157000340819012849615700034e4710100470157000b01a04078080227700010b20f010042a05700280081907808021570003408020092c2a6c700010320601004941b7000340802008c02a09700034324d0100470117
  | 7, 0, 13 => 0x68081901004961570003408195480802157000103206010055005700034085953808021570003408020092d4c157000100c02009280a097000340802008c04e1570003408194180802117000100c130900802157000354a1903008021570003408061a008021570001032140100494157001401a040100496157000340806010046a09700035480601005461570001032060113c94157
  | 7, 0, 14 => 0x340819588080215700010320f010049415700068320601004701570001032b00100494157000343236010055e157000340819030095c15700034080c0780802157001401a06010047015700034aa040780802157000b008192a008024a7002b40819078080215700140580d0203c0401700010cc1903008020570003408190300958157000340819032ac02157000340819032a802157
  | 7, 0, 15 => 0x124081901004960570003408195b0080215700010324d01004941170003432650100470157000203206010042a057000b01a040c818043e7002d41a040300802157000103203010042a0a70003408195a00802157002c83c06010042a0970003408190e80802157000100e06010049415700034080f09008021570003408190300802b37001d808190780802157002c83c190780802157
  | 7, 1, 0 => 0x100c02009282a6c700010321007808021570003572040300802157002c83c06010044e1570012432060100470057001e4821c030080215700010325f018080215700010e4710100494157000383206010042a0a7002e01ab70c81804017000340854010042a09700034084d0900802117000b01a040c80802307000881a040100496157000340806010042a45700034081901004b4157
  | 7, 1, 1 => 0x34083a010042a097000103214010042a057000340819010057e15700034821903008021b70001032be0100494157000357a190300802157000348e1903008021570003408190300978157000345c1901004960a7000640401258e094157000103c0f010042a097000881a060100470157002ec3c1903008021570003408060100534097001240819030087c0570001032060100574157
  | 7, 1, 2 => 0x34081903008021b7000343206010058815700034080f1e00802157000101c190100496157000103c0f010044e157000340c02278e02a09700034081901005861570003408196100802157000358219030080215700010320f010058015700034085f010042a097001400806010049415700034101903008021570003408100300802097000340854010044e15700034320f0113c70157
  | 7, 1, 3 => 0x340819010059415700010320f01004b415700034085f010044e1570001032060980802157000b1641e0c81804017000b01a042c818040170003408190300802c9700320081903008020570003832060100470157000340819010058e157000b01a040601804017000b01a5502018040170b810320f010042a0580003408c60300802157000640c130c00802157000342e196280802157
  | 7, 1, 4 => 0x340806010059c1570003482190780802157000103206010059a1570003408070300802057000b01a0403048040170003408190a00802157000340c022789c7015700034320f4f0080215700034084c0780802097000341e02008e02a09700034ce410300802157000100c020092998157002c83c193280802157000340806010044a09700010326501004941570003432060132c70157
  | 7, 1, 5 => 0x353a190c008021570003408190780802157000340c18010042a09700034081958008021570001032d401004941570008808060100494157000348206010042a09700035a61901005a41570003432060134470157000b01a040c9500401700034320f0c00802157000353a1901005a01570033c0819030080215700010320f010040a0970001032060180802157000342e191b00802157
  | 7, 1, 6 => 0x103c190100460157000348206010044e15700034081c03008021b7000340834078080215700034080b010042a09700034322f010047015700034ae0601005ae1570001032060100534607000b8320601004940a700034320601005ac15700034324d0c0080211700034320601354701570017808190780802157000345c0c03008020a7000341e020089c70157000b0081e0c83c04017
  | 7, 1, 7 => 0x100c0f010040a097001e4081c03008021b7001401a046d818040170003408da030080215700034080b010044e157000340806010042a6c70003408190300802d970003408190336002157001a8080f010042a09700064a802008e094157000101c0c0300802157000b01a19030089e38700034ce570780802157000340c18010044e15700034081907aa802157000b01a040c97c04017
  | 7, 1, 8 => 0x34087101005c2157000343206010f870157001a8080f010044e1570001032e0078080215700034084403008021570003408df03008021570003408195f008021570003408196f00802157000b01a1907808023870003408194180802dd7000b01a0401004960970003408190300942157000340819010f896157000101e02009282a09700034087203008021b700010320601005b8157
  | 7, 1, 9 => 0x101e020089c941570003408190180802157000340802009682a097000343202008c070157000b01a410c81804017000680819030080215700011ca19030080215700034081903009c815700034081903009c6157000340806010042ae27000343218010042a11700034080f0100500157000b01a06010047009700034080f010042a457000345c192f808020a7001401a040300802157
  | 7, 1, 10 => 0x1e4081c07808021570003408eb01005d4157001401a0403008020970003408197480802157003a008190300802157000783206010042a2570003408e70300802157000340859178080215700010322f0100494157000881a0403008020570003408194c8080215700398081901004b4157000b01a0401004962770003410190a00802157000b01a19030600401700034081903008d2157
  | 7, 1, 11 => 0x34aa04010049615700034ce0403008021b700140580d02008024b70003408190300802ef7003b81a2e0c81804017000340802009684e15700034080601005da1570003410190780802157000353a36010042a097000348e06010042a09700068081926808021570003408193280802157003b008190300802157000b01a06010044e387000b01a040c82c040170003408820300802157
  | 7, 1, 12 => 0xb01a672b8180401700034081901005e41170001032067880802157002c83c190100496157000340859010049615706a74080f010042a0980003408c6078080215700034081901284b415706810320f010042a2a8000b0d4040c83c0401700078320f010042a0a700034081907808021b7000341006010042a097003c03c19030080215700034080c01004961570003410070300802157
  | 7, 1, 13 => 0x1a8081901004601570003408197a8080215700034081903009e8157000101e02008540a0970001032130780802157000b01a040cac404017000b01a042c83c040170003408120100496157000b0081907808024a70003408197980802157000353a36010044e157000ac081907808021570003408060100436097000341806010047015700034aa06010047015700140580d0300802387
  | 7, 1, 14 => 0x274081909808021570006808191b0080215700034080f010059c157000340c12010047015700034081901005f0157000100c13010042a097000b00806010049409700034080f010040a097000341006010044e157003200806010040a097000345c1905808020a7000103206010f89415700010325401005ee157000340819078089e157003d83c19030080215700034b2060100470157
  | 7, 1, 15 => 0xb01a040c808025a700010324d0980802117000340806010044e1b7000340814010042a097002c8320601005fa157002e43404030080215700034320601005f81570003408070a0080215700034320601005f60a700034081903009f41570003408590100460157000ac1a040300802097000103202008c094157000b16a0d020180401700010380601005f21570003408060113c2a097
  | 7, 2, 0 => 0x685c080f010042a0980003408070780802157000100c13010044e157000b00806010044e4a7000340819030099615700078320f0100470157000101c190580802157004001a040c8180401700034320601005fe157000353604030080215700034080601005fc1570027434191b00802157000101c190300802157000101e020089c2a05700010320f01005161570003432540100470157
  | 7, 2, 1 => 0x3408190324802157000b01a080c818040170003482191780802157001e40826030080215700034081903009a215700034325f01004701570001032064180802057000b0f2040e0180401700010320f01005fa1570003432022792c70157000b01a9d0c8d8040170003408190340c021570003409020300802157000340814010044e15700034081903404021570003408060113c4e157
  | 7, 2, 2 => 0x17914040c8180401700034081903009aa157000783206010061415700034080f010042a6c7002c8aa1e0300802157000101806010049415700010320601006121570015408060100494157000340819030090c15700034329301004701570003408190300a1015700034084d010041211700034aa570300802157000340819010060f06700140580403008024a7000120a060100608157
  | 7, 2, 3 => 0x8190180802156000103213010042a117000b0081907808020570003408191780802157000340806010061a15700010b206010049415700034320b010042a0a700034320601006190b7
  | 8, 0, 0 => 0x35010320607808021580681032830780802158068b808190580802158068103c06010042a098068640c02008e11e158020640c020089c94158068649a060c00802158068103206010061e158068103210030080215806810320687008021580001032540100494157068103c19078080215806810320605808021583c810320601004941580681032060100534158068100c020092c4e158
  | 8, 0, 1 => 0x3408190100460157068640c02008e02a118068103206010042a258068103c06010044e158068103206628080215816034081903008024b8000b01a040300802097068103206010058015806810b2060780802158020640c0f0100494158161241a040c81804018590103c190300802158000340819030087c1570681032020092c2a11806810320601005f6158000b01a040c83c04017
  | 8, 0, 2 => 0x1603514040c81804018068103206010040a098590340819010049615806810320f010042a0a878034081903008021583c03408190300802158000b01a04030080227706810320601004b41587303408190100496158068109806010042a09806810320601005c215806811d61903008021584e8103206010049415806864ea06010047015806810320601006181580681098190780802158
  | 8, 0, 3 => 0x34085903008021573c834821903008021582f0340819030080215800034080c030080215700034aa0403008021570681032060113c7015816034081e0c8180401800140580d02018040175c0b01a040c818040187b03408190300802158590343206010047015806a903206010047015806a7432061b00802158068109806010044e158068100c02008541409806c4008190300802158
  | 8, 0, 4 => 0x3408192a00802157350340806010042a098020640c0200929161580681222190300802158160340819010049615806810320f0100470158068103206010055e15806810320601005e4158020640c02009282a118020640c0f010042a058160340819031dc04018000340806090080215735034081907808021581603408b70c81804018068100c020089c2a0a8002c83c190300802157
  | 8, 0, 5 => 0x681032060c00802158068103315030080215806810320601005501588a03408190300802158068100c02009282a09806812261903008021580681082190300802158000103c19078080215716034084c0c818040180681032060a00802158068103206010042a6c81603432060100470158068100c02008e02a09806810320601005a015806c480819030080215806810320f0100494158
  | 8, 0, 6 => 0x68640c02008e0e8158068100c020089c941580003432060113c70157590103206010049415806810321c0780802158068100c020089c70158280340819030080215816034081903008020a80003408192f808021570681032060100614158068122e190300802158020649a0609808021580681032068b00802158350340806010044e1580681032e0030080215806810cc190300802158
  | 8, 0, 7 => 0x68103206010042a1b8068103257078080215806810331b030080215800034320f010047015706810e41907808021580003408020092c2a0970699c085703008021582483408190100496158068b80806010042a0983c834081c030080215806810324d078080215806810331a030080215806810324d03008021188c834081903008021588c03408190300802158068b808190780802158
  | 8, 0, 8 => 0x160103206010049415806810320f010042a058068103206010051e158068100c020089e1e1580003482190300802157161a81a040c81804018068783206010042a0a8068640c020092c7015800034084c0300802097000340c02008e02a09706810e406010042a09806810320f6280802158248343206010047015806a740819268080215806810e4063880802158068109a06010042a098
  | 8, 0, 9 => 0x6810320f1b00802158000340c020089c70157000340819058080215706810e406010044e1580685c08190300802158068109a06010044e158068100c02008540a098068103206098080215816034081903008024a815834081903008021580003408020092c4e1573c834087203008021580003432060c0080215706812381903008021581603408190300802388068b80806010044e158
  | 8, 0, 10 => 0x64034081903008021580699c08190780802158001a808190780802157068100c020089c2a058068103206010051615806a7408191b008021580681032750300802158068103c190100496158068100c36010042a098068640c02008e1461580681032020092c2b068068103206010063a15806b4c0819010049615806810320601005ae1583c834081903008021b8020640c02009282a608
  | 8, 0, 11 => 0xb01a040c808024b7730340819030080215806810320f010042a09806810324d010042a118000340859078080215700010320f0100494157160345c040c818040180681032020092da41580699c0806010042a09806810320f38808021580681010190300802158068783206010047015800034ce570300802157068104c19030080215806810320632808021581603408190e01804018
  | 8, 0, 12 => 0x699c0806010044e158068103206398080215806810981901004961581603408192b818040180681148190300802158000b01a1903008023871603408720c818040183c83408190780802158020640c020092c94158000100c02009282a09706810320601005fa15816034081926818040183c834ce0403008021582481032060100494158068103206010042b1e8068100c36010044e158
  | 8, 0, 13 => 0x3c8340806010044e1583c0b01a040c81804018000353a191b008021571603408196d81804018068103236010042a1180681032020092c2a0a806810b6190300802158068103206010063e158000100c020089c941570693032060100470158160340819030080205806810320f538080215806810320f010044e15802414320601004941583c8340806010042a09800034081901004b4157
  | 8, 0, 14 => 0x68100c020089c2a6c806c8408190300802158170101c19030080215806a74081907808021582e0340819030080215806810320601005f21580207832060100494158068100c0f010042a09806878325703008021580003410190300802157068640c02008e02a0a8068680819030080215806954081e0300802158160340819030d804018001e4081c03008021570681240190300802158
  | 8, 0, 15 => 0x340819030089e1571603408190300802098068100c0f010044e158320340819030080215800010320609808021573503408190100496158000b0081903008024a7068103206010042a608248103206010042a058160340819031c4040182f0b01a040c81804018910340819030080215800010320f010042a05706a740806010042a09816034ce040c8180401800034081903008021b7
  | 8, 1, 0 => 0x6c9008190300802158068b83206010042a0a8021303206010049415806a740806010044e1580681032020092c94158161e41a040c8180401835034320601004701580681032061780802158000340806010040a097068103206010042b23806810320601004e81580003408190a00802157020640c0200929ee15824834081903008020580681032020092c70158068640c02008e02b0b8
  | 8, 1, 1 => 0x34081926808021171603408190303c040184e86808190300802158068103325030080215806810321c010049615806810320f010042a11806810320601004fc158020640c02009282a0a80003408070300802157068103206010042a7a83b034320601004701580685c0819078080215806810320200c1c9615802064a80601004941581603408190300802278068640c02008e094158
  | 8, 1, 2 => 0x68103206010046015806c980819030080215806810324d0100496158160353a040c81804018000340872388080215706810b2190300802158640340806010042a098460103206010049415806864380601004701580695408190300802158068b808190100496158068120a190300802158020783206010042a058280b01a040c81804018068100c020085412118068101c190300802158
  | 8, 1, 3 => 0x6864ae060100470158069c83206010047015806b4c0819030080215859034081907808021583501032060100494158068100c020089c2a118068649a06010047015806a2808190300802158068100c020089e3a158068103206010042add80681032570100496158068640c36010042a0a80003432020092c7015706810e4190100496158000340806010042a6c7068b832060100470158
  | 8, 1, 4 => 0x681032020092cb4158068dc08190300802158068640c0200c30701582e8340819030080215800068081903008021579383408190300802158590340806010042a09806811d6190100496158020640c020092a08158001401a040300802157068b8081903008020a806810325f010042a0a80681032020092c2a0585c03408190300802158020640c02008e094158068103206010042b068
  | 8, 1, 5 => 0x6aec08190300802158068640c36010047015806810320601005ee1580003408193280802157590340806010044e1580681032540100494158020640c0200a68941580681032063b8080215806810320601005a415806810323601004961580681250190300802158068116e190300802158068103206010f82a0580681032064180802158068103206010042a3d8068640c02008e02a058
  | 8, 1, 6 => 0x699c32060100470158068100c020089e3e158160340806010042a098000881a0403008021571701032060100494158068103271010049615800124081903008020572483410190300802158068b8080c030080215816034081907808021580699c081901004961581603408190300802118770340819030080215802064380601004941583c83408191780802158068112c190300802158
  | 8, 1, 7 => 0x160340806010044e158068640c02008e02a098068109a060900802158000345c1903008020a702064ae06010049415802078320607808021583c83408190100496158000640c02008e094157021c8320601004941580681032069480802158068640c710100470158020649a06010049415806810325403008021580681032020092c2a09806c840806010042a0980001032020092c94157
  | 8, 1, 8 => 0x681254190300802158068103206010042b0b82483408190780802158068640c020089c70158000101c190300802157590340819328080215806810325f030080215806a3008190300802158020640c02009282a05806a80081903008021580681032020092c4e158068103206010042a358162c81a040c818040182483408190a008021583c834320601004701580681032020092dd4158
  | 8, 1, 9 => 0x590343c1903008021583381032060100494158068124a06010042a09806a740819010049615806cb408190300802158068640c0f0100470158068100c020092c2a09856834081903008021589603408190300802158248340806010042a0982483408070300802158068103206010042b2b806810320f0100496158020640c36010049415800034080f010042a097280b01a040300802158
  | 8, 1, 10 => 0x6810320f010042add80003408191780802157068103206010060e158020640c02009282a098248340806010044e15806a743206010047015806810320f010046015806a0408190300802158020640c7101004941583b0340819030080215800034080f010044e15706810b2190780802158
  | 9, 0, 0 => 0x681032060780802158068103206010044e1583c83408190300802158068103206010042a098000103206010049415706810320638808021580699c081903008021580681032061b00802158068103206010042a0580681032570300802158000343206010047015706810e419030080215806810324d03008021580003408190100496157068b80819030080215806810321c0300802158
  | 9, 0, 1 => 0x68103206010049415806810320601004701583503408190300802158068103206010042a0a80681098190300802158000b01a040c81804017068103c190300802158000340806010044e1570681032060100496158000340806010042a0972483408190300802158000340819078080215716034081903008021585903408190300802158068103206010042a11806a7408190300802158
  | 10, 0, 0 => 0x3408190300802157
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xfc00fc000ff00ffc00ff8000000000e3f80f8fce0380fe7ffc7cffff00000000000000000000000000fffff0000fffff0000fff00000000000000e0380fe7f000003f003c7800f31e078f1f8f36fe38c03366e6ca19866cd66cedafc00fc000ff000000000000000
  | 0, 1 => 0xe0380fe7f0000ffff000000000fffff00000000ffff000000000fffffffff0000fc00fc000ff00ffc000000ff800000e3f80f8fce03800000fc700000fffff00000000000000000fc00fc000ff0000000000000000000fffff0000fffff00000000
  | 0, 2 => 0xfffff0000ffffffe7ffff0fc0003fff00ffffc00ff800070fffffffffffff00000000000000000e3f80f8fce0380fe7f0000ffff000000000e0380fe7f0000fc00fc000ff00e0000fe00fc0c0000e3f80f8fc0000000000000ffff000000000ffc00ff800000
  | 0, 3 => 0xfffff000000000ffff000f0000000000000fffff000000000000fffff0000e0380fe7f0000fc00000000000ffc00ff800000fffffc000ff0000000000000000000000000000ffffffe7f0000fc00fc000ff00ffc00ff80ff8f0000fffff0000e03800000fc70
  | 0, 4 => 0x3ff03fff00ff003ff007f0070fc00000000000fff80ffff0000fffffffff0000000000000000000001c07f0703e0380fe7f0383fffffffffffff1fc7f0180ffff03ff03fff00fffffffffffffffffffe3f80f8fc1fc7f0180fc7cfc00fc000ff00fff80ffffff8f
  | 0, 5 => 0xe0000f800e0380fe7ffc0cffffffffffffffffff0000fff0fffffffff000000000fffffff00000000000000fffffffffffff0000ffffffffffffffffffffff0000fffff000000000000000000000ffffffffffffffffff000003ffe007ff803e007ffe00fc0c
  | 0, 6 => 0xfc00000000000fffffff8000000000e3f800000e03800000fc700000ffffff8fc0000000000000fc00fc000ff00e0380fe7f000003f003f7e00f31f87ef1f8ffffffffe3f800703e03800180fc73000000000fffffffff0000000ffffffffffffff1fc7f0180ffff
  | 0, 7 => 0xe3f80f8fc1fc7f01800383ffff03366e6ca19866cd66cedaffffe3f80f8fc0000000000000fc00fc000ff00e0000fe000000fc00fc000ff00003ff007f00700000e0000f800e0380fe7f0000ffff1c07f0703e0380fe7ffc7cffff00000ffff00000ffff000f
  | 0, 8 => 0xfc0000000fffff00000000ffff00000fffffffff0000fff0fc00fc000ff000000000000000fc00fc000ff00fffff0000000003fffc00000ffffc00007fff8000001c07ff8fc1fc7ffe7f038c0000fc0000000fffff0000ff80ffff000000000000000000ffff
  | 0, 9 => 0xffff03366ffff19866ffffcedfffff1c07fffff1fc7f0180038ffffffffffffffe0380fe7ffc7cfffffffffffffffc00ff80ff8fffff1c07f07031fc7f018003830000fffffffff000000000ffffffffffffffffffffffffff00000000fffff0000fffff0000fff0
  | 0, 10 => 0xfc0000000ffc000000ff800000e3f80f800e0380fe7ffc7cfc00fc000ff00fffffff80ff8f0000fffffffffe0380fe7fffffffff000000000fffffffff000ffc00fc000ff00fff80ff80ff8f000000000f8fce0380fe7ffc7cfc00fc000ff00fffffffffffff
  | 0, 11 => 0xffffff8fce0380fe7ffc7cffff000000000fffffffffffffffff1c07f0703fffffffffffffffffe0000f800ffffffffffc0cfffffc000ff00ffc00ff80ff8fffff0000000001fc7f01800000fc00fc000ff00fff80ffffff8f03f003c7800f31e078f1f8ffff
  | 0, 12 => 0xfc00fffffff00fffffff80ffffffffffffffffffffff000000000000e3f800000e0380fe7ffc70ffffe3f800000ffffffffffc7003ff03fff00ffe03fffe7f0070ffff1c07f07031fc7f01800000ff8c03366ffca19866ffe6cedf0000fffffffff0000000000000
  | 0, 13 => 0xfffffffff07031fc7f01800383ffff03fffffff00000ffff007ffc00fc000ff0000000ff80000f03ff03fff00ff00000000000000000fffff00fffffff0000fff0ffffe3f80f8fcffffffffffc7ce3ff03fffe6ff19866cd66ceda0000e3f80f8fce0380fe7ffc70
  | 0, 14 => 0xe0380fe7ffc7cffff00000fffffffffffff000fffffe3f80ffffe0380fffffc7f000000000f8fc00000fe7f000cfffffffffffffe03800000fc70fc00fff80fffcfff80ffffffff0000e0000f800e0000fe00fc0cffff000000000fffffff800000
  | 0, 15 => 0xfffffffff00000ffffffff0000000000000003ff007f0070ffff1c07f07031fc7f000003800000fffff0000fff800000fff0ffff00000ff0000000ffff000f00000000000000000000000000fffffc000ff00fffffffffff8f0000e3f80f8fcfffffffffffff
  | 1, 0 => 0xffff1c07f00001fc7f01800380e38c03366e6ca19866cd66ceda03f003c7800f31e078fffff36f0000000000000fffff00000000fffffffffffffe0380fe7f0000fc00fc000ff00fff80ffffffff0000ffffff8fcfffff0000fff0fc00fc000ff001fc000180ff8f
  | 1, 1 => 0xffff00000000000000ffff000003f003fff00ff1e078f1f8f37f0000fff800000fffff0000fff00000ffffffffffffff0000ffff0000fffff0000000000000fff00000000000000fffffffff00000000e00000000e0380fe7ffc000000fffffffff000000000fff0
  | 1, 2 => 0xfffff0000fffff0000fc700000e3f800000fffff0000fc700000033660000198660000ced0fc00000000000fffffffff0000000000000f8fce0380fe7f000c03ff03fff00ff1e078f1f8f36f0000fcc991935e67993299312503ff03fff00ff00000007f0070
  | 1, 3 => 0xe3f800000e03800000fc700000fffff0000e0380000000000000ffffff8fcffffffe7ffffcffff03366e7cb19866cde6cedbfc00fc000ff00fffffff80fffffffffffffffff000000000ffff0000000000000e038000000000000003fff00fffffffffffffff
  | 1, 4 => 0xe0000fe000000fc00fc000ff001fc00018003830000fffff0000fffff0000ff80fffffc000ffffffc00ffffff8ffc0000000ff0000000ff80000f0000e3f80f8fce0380fe00fc7cffff03366e6ca1fc7fcde6ceda0000e3f80f8fcffffffe7ffc7c
  | 1, 5 => 0xffff0000007030000001800003e3ff03366e6ff19866cd7fcedaffffe3f80f8fcfffffffff0000e38c03366e6ca19866ffffcedf03ff03c7800ff1e078f1fff36f03f003c7800f31e078f1f8f36f0000e3f80f8fce0380fe7ffc7c0000000000000000000000ffff
  | 1, 6 => 0xfffff0000fff00000e3f80f8fce0380fe7ffc0cfc00fc000ff00fffffffffff8f0000e3ffff8ffe0380fe7ffc7cfffffffffffff0000000000070fffffffff0000ffffffffffff00000000000000e0380fe7ffc7c0000fffffffffe0380fe7ffc7c
  | 1, 7 => 0xffff1c00007001fc7f018003830000ffffff8fce0380fe7ffffc0000fffff0000fffff0180fff3e3ff0337fe6cb1987fcd66cedafffffffff0000fffff0000fff00000fffffffff1fc7f0180fffffc00fc000ff00fffffffffff8f0000fffff0000fffffffffffff
  | 1, 8 => 0xffff0000007031fc7f01800383fc00fc000ff00ffc00ff80ff8f0000000000000e038000000000ffff00000ffff00000ffffffffffff1c07f07031fc7f0180ffff0000e3f80ffffe0380fe7ffc7f0000fffff0000fffff0000ffff00001c07f07030000000000383
  | 1, 9 => 0xffff000000000ffffffe7f000003ff03fff00ff0007f000000700000fffffffff000000000fc7cfc00fc000ff00000000000ff8fffff03366ffff19866cd66cedaffff1c07f07031fc7fffff038ffffffff80fffc0000000000000fffffc000ff00fffffffff0000
  | 1, 10 => 0x3ff0000000ff00000007f0000ffff00000ffff00000fe7f000cffff03366e6ca19866ffffceda0000fff80fffce0380fe7ffffffffffffff0703fffff0180fff300001c07f00001fc7f00000380e38c03366fefe19866ff7fcedeffff1c07fffff1fc7fffff038f
  | 1, 11 => 0xfc00fc000ff00ffc00ff80ffff0000e3f800000e0380fe7f000000000000000000000000000000fffffffffffff000000180ffff0000000000000ffc00ff80ff8ffc00fc000ff00ffc00ffffff8ffc00ffffffffc000000000000003f003c7800f31fc7ff1f8f3ef
  | 1, 12 => 0xfc00fc000ff00ffc7fff80ff8fffff1c07f0703fffffffff0383ffff000000000fff80ffff0000e38c03366ffff19866cd66cedfe38c03366e6ca19866cd66cedafc00fc000ff00000000000000003ff0007f00030007f00000000ffffe3f80f8fce0380fe7ffc7c
  | 1, 13 => 0xfffffffffff000000000000000ffff00000fffffffffffffffff03ff03fff00ff003ff00000070ffff000000000fffffffff0383fffffc07fff03ffc7fff80ff8ffc001c00007001fc00018003830000e3f80f8fce0380fe7fffffffff000000703fffffffff0003
  | 1, 14 => 0xe3f80f8fc000000000fc7cfffffffff0000fffffffff00000000e3f80f8fce038000000000e38c03366e6ca19866cd66ffff0000e3f80f8fce0380fffffc7f00000000000001fc7f01800383ffff000000000e038000000000fffffc0000000fffffffffff80
  | 1, 15 => 0xffff00000ffff00000ffff000003ff03fff00ff003ff007f0000fffffffffffff00000ffffffffffff00000ffff1fc7fffff038f000000000000000000ffff000fe38c03366e6ca1fc7fcde6cfdb000003fff00ff0000000000070ffff1ffff07ff1fc7f018003f3
  | 2, 0 => 0xfffffffffffff1fc7f01800383ffff1c07f07030000000000000fc00fffffffffffc00ff80ffff0000fc000ff00000000000ff8f03f003c7800f31e078f1f8f36ffc00fc000ff00ffc00ff80ff8f03ff03c7f00f31e07ff1f8f36f0000000000000fffffffffff8f
  | 2, 1 => 0x3ff000000000003ff007f00000000e3f80f8fce0000fe00fc0c03ff03fff00ff00380007f0070fffffffffffff00000ffff000fffff00000ffff0000000000000000000000ffff000000000000f0000ffffff8fc000000000fffce38c03fffe6ff19866cd66cefa
  | 2, 2 => 0xfff80f8fcfff80fe7ffffc0000e3f80f800e0380fe00fc7c0000fffff0000ffc000000ff80fffffff80fffcffffffffffffffc00fff80fffcffc00ff80ff8ffc00fffff0000fffffff80fff0fc00e3f80f8fcfff80fffffc7c0000ffffff800ffffffe00fffc
  | 2, 3 => 0x3f8000fc00380007f0070fc00fffffff000000000000000000003fff0000003ff00000070fc00fffffff00ffc00ff80ff8ffffffffffffffffc000000ff80fffffffffffffffc00ff800000fffffffffffffffffffffffc7cffffffffffffffffffffffff8f
  | 2, 4 => 0xfffffffffffffffffffffffff0fffffffffffffffffffe7ffffcfc00fff80fffce0380fe7ffc7cfc00ffffffffcffffffffffffffc00fff80fffc0000000000000fffffffffff00ffffffffffffffc00fffffff00fffff0000fff00000fff800000fff800000fff0
  | 2, 5 => 0xffffffffffffffffffff80ffffffffffffff8fcffffffffffffc0000e3f8000000000000000000fc00fff80ff00fff80ff80fffffffffffffffffe0000fe00fc0cffffffffffffffff80ffffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfd20fd52aff53ffc00ff80ff8f4895e3f80f8fceabaafe7ffc7cffff92ad590ac95655abd50000924afffff4400fffff542afff0dadf92ad590acffffffe7f547027f04bc782bf35e178f1f8f36fe38c27366e6ca398e6cd66cedafffffffffffff95655abd5ab8f
  | 0, 1 => 0x489582a8090aceabaafe7f5470ffff92ad590acfffffffff5470ffff92ad590acfffffffff5470fd20fd52aff53ffc00ff80ff8f4895e3f80f8fceabaafe7ffc7c924afffff4400956550000ab80fd20fd52aff5395400ab80ab8f924afffff4400fffff542afff0
  | 0, 2 => 0xdadffffffd4acffffffe7ffff0fd20900009000ffc00ff805400fffffffffffff95655abd5ab8f4895e3f80f8fceabaafe7ffc7cffff92ad590acfffffffff5470fd20fd52aff53ffc00ff80ff8f4895e3f80f8fc80200aa55a80cffff92ad590acffe55ffd55400
  | 0, 3 => 0x924afffff4400956550000ab80924a92ad50000fffff542a5470dadffffffd4acffffffe7ffff0fd20900009000ffc00ff805400fffffffffffff95655abd5ab8fdadf92ad590acffffffe7f5470fd20fd52aff53ffc00ff80ff8f924afffff4400fffff542afff0
  | 0, 4 => 0x2df02ad500ac003ff007f0070fdb592a8090acfffaaffff5470fffffffffd4ac95655abd5ab8048958eaaa97afeabaafe7f57f325206d52a6f53000000180ab8f02df02ad500ac6abff547f5470b76a715556850154550180a80cffffffffffffffffffffffffff
  | 0, 5 => 0x4895e3f80f8fceabaafe7ffc7cffffffffffffffffffffffffff6db56d52ad4ac00000abd5ab8000000000000006a9aa542a547000006d52a6f536a9aa542affffdadffffffd4ac95655aa55ab8000006d52a6f536a9aa542affff4a4ae1555f850ea855fe00fc0c
  | 0, 6 => 0xff6a92ad59000fffffffaa54700000e3f804000eabaa542afc70dadfffffffcfc95655aa55ab8cfdb5fffaafffffffaaffffffffb7fafffff6ff3ffffff5faffff2520e3f804303eabaa55aafc73924a92ad52b53fffff542a547fb76a7d57f6f53154550180ab8f
  | 0, 7 => 0x4895e3f80f8fc80200aa55a80cffffb7bf7f6eebdef7eff7cedafffff3fd5f8fc95655abd5a80cfd20fd52aff53ffc00ff80ff8ffd20fd52aff53955aaabaaabff4895e3f80f8fceabaafe7ffc7cb76a1c07f07037fdff55aa57f36db500000bbff00000abd5000f
  | 0, 8 => 0x924afffff4400fffff542afff06db500000bbff6a9aaffff547ffdb5fffaaffff95600abd5ab8fff6afffffff53fffffffaaffff9095fd52a44acffc005455ff80dadf1c07fbcfc15455aa55038c924afffff4400fffff542afff0ffff92ad590ac95655abd50000
  | 0, 9 => 0xefbd27366ffff398e6eff7cedfb76a1c07f2f53154550180038ffffffffffffffffffffffffffffffffffffffffffe55ffd5ff8fb76a1c07f0703154550180038300006d52a6f53000000000ab8fffffffffffffffffffffffffffdadffffffd4acffffffe7ffff0
  | 0, 10 => 0x9000fd52a4400ffc005400ff804895e3f80f8fceabaafe7ffc7cff6afffffff53fffffffaaffff4895effaaffffeabaafe7fffffffff92ad590acfffffffff5470fd20fffaaff53fffaaffaaffff489500000b8fc6a9aafe7f547cfd20fd52aff53ffdaaffaaffff
  | 0, 11 => 0xdadfffffffcfcffffffe7ffffcffff92ad590acfffffffff5470b76a1c07f07037fdff55aa57f3fffff3fd5f8fcffffffffffc7cfffffffffffffffe55ffd5ff8fb76a1005500001545501800000fdb5fffaafffffffaaffffffff27f04bc782bf35e178f1f8f36f
  | 0, 12 => 0xff6afffffff53fffffffaaffffffffffffffffffffffffffffff4895e3f80d0aceabaafe7ffc70fffff3fd5d0acffffffffffc704adf82ad590aceabfffe7f5470b76a1c07f07031545501800383efac27366ffdb398e6efe6cedf00006d52a6f53000000000ab8f
  | 0, 13 => 0xb76afffff4703956550180ab836db500000bbff00000abd5000ffd20fd52aff5395400ab80ab8f02df02ad500ac0025500550000924afffff4400fffff542afff0fffff3fd5f8fcffffffffffc7ce3df27bf7e6ee39af7cd77ceda4895e3f80f8fceabaafe7ffc7c
  | 0, 14 => 0x6a9aa542a5470ffff92ad5bbfffffffffff547f6db5e3f80fbffeabaafffffc7f489500000b8fc00000aa55000cfffffffffffffffffffffffffffdb5fffaafffffffaaffffffff4800e1500f850ea800fe00fc0cffff92ad590acfffffffff5470
  | 0, 15 => 0x6d52a6f53000000000ab8f0000000000000001aa002a0070b76a1c07f07031545501800383924afffff4400fffff542afff06db500000bbff00000abd5000f924a92ad500009565500000000ffffffffffffffffffffffffff4895e3f80f8fceabaafe7ffc7c
  | 1, 0 => 0xb76a1c07f04001545501800380eb9da7be6f6eeb9ae6ef77ceda27f04bc782bf35e178f1f8f36fdadf92ad590acffffffe7f5470fffffffffffffffffffffffffffd20fd52aff53ffdaaffaaffffdadfffffffcfcffffffe7ffffcb5207d52a6f53154000180ab8f
  | 1, 1 => 0x6db50000090ac00000abd5000027f04bc782bf35e178f1f8f36f924afffff4400fffff542afff0924afffff6f53fffff542affff00006d52a4400000000000ab8000000000000006a9aa542a54704895e3f80d0aceabaafe7ffc7000006d52a6f53000000000ab8f
  | 1, 2 => 0x924afffff4400fffff542afff0924af3fd54000fffff542afc70924ab7bf74400bdef74422ced0ffff92ad590acfffffffff5470489582a80b8fceabaafe7f547c27ff4befd2bff5e37df1fdf36f0000484080911421081008312500950000000ac0000000550000
  | 1, 3 => 0x4895e3f80d0aceabaafe7ffc70924afffff4400fffff542afff0dadfffffffcfcffffffe7ffffce7ac27366e7cb398e6cde6cedbfd20fd52aff53ffdaaffaafffffffffffffffff95655abd5ab8f489582a8090aceabaafe7f547000000000000006a9aa542a5470
  | 1, 4 => 0x4800800009000ea800fe005400fd20fd52aff5395400ab80ab8f924afffff4400fffff542afff0fdb5fd52affffffc00ffd5ff8f6d2000000bb5300000ab80000f4895e3f80f8fceabaafe7ffc7cf7ee37377e6ca3dcf7cde6cedadadff3fd5f8fcffffffe7ffc7c
  | 1, 5 => 0x25200000003030000001800003e39d27366e6ee398e6cd77cedafffff3fd5f8fcffffffffffc7ce38c27366e6ca398e6cd66ceda27f54bc782bff5e178f1fdf36f6ff5cbef8bbffde378fbfdf36fdadff3fd5f8fcffffffe7ffc7c00000000000000000000000000
  | 1, 6 => 0x6a9aa542a54704895e3f80f8fceabaafe7ffc7cfd20fd52aff53ffdaaffaaffff4895e3f80f8fceabaafe7ffc7cfffffffffffff95655abd5ab8ffffffffffd4acffffffffffff0489582a8090aceabaafe7f54704895effaaffffeabaafe7fffff
  | 1, 7 => 0xb76a1c07f070315455018003834895effaafcfceabaafe7ffffc924afffff4400fffff542afff0e3ce27377e6ca398f7cd66cedafffffffffd4acffffffffffff000006d52a6f53000000000ab8fffffffffffffffffffffffffff924afffff4400fffff542afff0
  | 1, 8 => 0x25200000003030000001800003fdb5fffaaffffffe00ffd5ff8f000082a800000eabaa542a54706db500000bbff00000abd5000fb76a1c07f070315455018003834895e3f80fbffeabaafe7ffc7f924afffff4400fffff542afff000000c02a07030000000000383
  | 1, 9 => 0xffff92ad590acfffffffff5470024a000550000000550000000000006d52a6f53000000000ab8ffd20fd52aff5395400ab80ab8fefbd27366ffff398e6eff7cedfb76a1c07f07031545501800383fffffffffffff95655abd5ab8fffffffffffffffffffffffffff
  | 1, 10 => 0x950000000ac00000005500006db500000bbff00000abd5000fefbd27366f6ee398e6eff7ceda4895effaaffffeabaafe7fffffb76afffff4703fffff55aafff3924a1c07f04001545500000380eb9d27366fefe398e6ef77cedeffff1c07fbfff15455abd5038f
  | 1, 11 => 0xfd20fd52aff53ffc00ff80ff8f4895e3f80d0aceabaafe7ffc70489582a8090ac80200aa55000025206d52a6f53000000180ab8f00000000000006a80054005400fd20fd52aff53ffc00ff80ff8ffffffffffffff95655abd5ab8f27f04bc782bf35e178f1f8f36f
  | 1, 12 => 0xfd20fd52aff53ffc00ff80ff8fffff9eaff97affffffffff57f3ffff92ad590acfffffffff5470e38c27366efdb398e6cd66cedff3ceb7bf7e6cabdef7cd66cedaff6afffffff5395655ab80ab8f024a0005500000005500000000fffff3fd5f8fcffffffffffc7c
  | 1, 13 => 0xfffffffffffff95655abd5ab8f6db500000bbff6a9aaffff547f02df02ad500ac003ff007f0070ffff92ad590acfffffffff5470ff6afd57fff53ffc55ff80ff8fb5201c02a070315400018003834895e3f80f8fceabaafe7ffc7cffff92ad593affffffffff5473
  | 1, 14 => 0x615006850000000000a80cfffffffffd4acffffffffffff04895e3f80f8fceabaafe7ffc7ce38c27366e6ca398e6cd66ceda4895e3f80f8fceabaafe7ffc7c00000000000000000000000000ffff92ad590acfffffffff5470fffffffffd4acffffffffffff0
  | 1, 15 => 0x6db500000bbff00000abd5000f02df02ad500ac003ff007f00706db56d52affff00000abd5ab8f6db500000bbff00000abd5000f00000000000000000000000000e38c27366e6ca398e6cd66ceda00000000000000000000000000b76a1c07f07031545501800383
  | 2, 0 => 0xfffffffffffff95655abd5ab8fb76a1c07f07031545501800383fd20fd52aff53ffc00ff80ff8f00006d52a6f53000000000ab8fb7fadbefd2bf3df77df1f8f36fff6afffffff53ffe55ff80ff8f27fa4bc7d2bf35e17df1f8f36f00000000000006a9aa542a5470
  | 2, 1 => 0x2df02ad500ac003ff007f00704895e3f80f8fceaa00fe55fc0c02df02ad500ac003ff007f0070fffffffffffff95655abd5ab8f6db500000bbff00000abd5000f0000000002b53000000000000f00006d52a6c50000000000ab8ce38c27366e6ca398e6cd66ceda
  | 2, 2 => 0xd895fffaafcfcfffaafe7ffffc4800e3f80f850eabaafe2afc7c924afffff4400ffe555400ff80fffffffffffffffffffffffffffdb5fffaaffffffe00ffd5ff8fff6afffffd400fffffffaafff0fdb5f3f80f8fcfffaafffffc7cda4affffffc50ffffffe2afffc
  | 2, 3 => 0x9502a8000ac003aa007f0070ff6afffffff5395655ab80ab8f024a02ad50000003ff002a0070ff6afffffff53ffe55ff80ff8ffffffffffffffffe55ffd5ff8ffffffffffffffffe55ffd5ff8fffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 2, 4 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffdb5fffaafffffffaafffffffffffffffffffffffffffffffffffdb5fffaaffff95600abd5ab8fffffffffffffffffffffffffffff6afffffff53fffffffaaffff9000fffaa4400fffaa542afff0
  | 2, 5 => 0xffffffffffffffffffffffffffffffffffffcfcffffffffffffc0000e3f804000802000000a800fd20fffaaff53fffaaffaafffffffffffffffffffe55ffd5ff8fffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 104 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 104 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 302 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 302 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 302 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 302 then wireAt i else 0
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
  | 6 => 33
  | 7 => 546
  | 8 => 506
  | 9 => 29
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xfa9a7e07f54fc9c3f287dc84df754262dbe1ac42cfd65712cd869e73c9cecd79bddec043b111970fad8d8c52a4635603a2e5fe52a2c449e2997f94b388d3745687cb87f1807dfb8a7f54d1e86abf23e95e4f72a25838206f55259a154fa4ad884d6bfe403d1daa0e37a6632635c9f9e12c2ee92d202af72b0c94f1bb072c10f9047c4d10
  | 7, 0 => 0x1b93884a1aa030a619f6988819edad7f1885cd5417c643f8179f56e016f8c7d616d43253166030cc163044fe15e7beba156458fb152fb4ee1515822c14aa1d1d14a27132146ac20b13db80c4137d159a13675ed8130fd46b12f79db5124a94ac12344f22120d0f3e1145afce10e7060f10a1038e106aac06103489f20df44c7f0cd582ae0c51f0e90c33e2950b4e86960a91bd830a5779500a3ba75e0a35e04f08ff05a5087b95a0087b508f0877c898076ca8b506be0edb0693111506702c4b0593684104f27c6e0469870f039d8bc8034829b802c0323a02a8b1740285c8da01db3ac101d9bbc601c0a2e701b907540173efe300fe0bba00e3454100bc689c
  | 7, 1 => 0x3a12801f3926d0fb390a1faa38c671e437e6f41937740d6436e9b4de368c4a3b3652973f35dbc0e435d2ac5934fd8f9434d71e52336bcf1032607e9c3233e70f3177a918312906ef30ea050630be633530166e862f3605002ea2529b2e08965c2dc2b55f2d8fa4172d3c4e342c76e7bc2c6f7a202c46766c2bdfc8002b2ee6b129ffda8d28fb3b4428e7344627eb5c75278b7ca527480c6d272ca48626d01b18268b58172636069326041914259602d1245e3bae244f0573243de989236221852271615e225358f321f97daf21b6d0cc20ae5540208cfc25205b4efb1f6543ba1f5c86281e50b53c1e40eba91dcdaff31d69b1791caf01861c1b4f211bb52a8d
  | 7, 2 => 0x5c6f06355bf9ce315b9b31fa5ae63bb05a6a83db5a3f1ea5598fc8a558a89c8e57836091575a42055756bf3657105f8756c95de356be6d8f56b3e7e055662b08549f4edd5476faa35402e19b53f4d42853da855c52b0354c528d876d527949cb50ffbcde4fdc9dd44f9b58fd4f6ec1b74f29e0d14edfaee24e6491014dd2f6ac4dac8f334d568f574c19d8044af7ca634aa100e54a8dc97d4a80849f4a716f154a6df79347a7ff084634331745d8022045cebaee44376a1543c39038425cbab841c8dd09412ec88440f22e6a40a270093f61959f3f0ca2f23ef67d9a3e9706b43e87bd2c3e87621b3d4c1ae43cf23fa03c58ab683b8dcaae3abcb91e3a136117
  | 7, 3 => 0x7ba719f27b87862a7b3c6fc47b2246947b205a2c7b0af8cf7923b56e78975718776d562d7759e183771d58037713c9a17671f94a765476527567283f746f70fc742170b1727c228272395a88722e46e5717cb6c070abd6ca7093c980708c04e06f2616a76e295eb96e13b0096cd6c8606bf5dc346b9c4fa86afe209f6ac05b686a8fa54c6a73980169fb154c69d17f0b6989a0f66920167868e671046889e073684f514867ed2e826770f194675cdf696714e3fa67019dd066c92d0466bb576e656a310665148ae763e0daa36368653462d1bbfe62ccf2c4629bae85610e0eaf6105ed17603392ad601236de5e2af37d5e0501665d81b6995d557ca95c8581a5
  | 7, 4 => 0x9d66ebda9d3b65509d1992669ce7d7389c5450049c1267809b6ac3639b0e5f319a3a2cdd9a383f6a99eba47299d39a8b998ff080985a6d16979656a2975d36c2971b8fdd927c3e88921619f491a2186d9110daea8f9cdb348f212ce38eec82708ee547f88ec5cd9a8de4625f8d4c72af8d32f1478d321c798cd964bb8bcb13fc8ac96ee18a6c67b389e0e4fd89a81592882df26787ad3a828706894b86a72d5f8698f62585fcbcd3859960f1857a9b8084b54a5f84948c63844de2468422344c829bc4ac8294d1fc8255a15a81d4f8b681c1eef58110734f80b868b780b06233809ab3837f16c98d7dbea5f77d475ee27d16a8c67cf4007c7c3eca207c06d0a0
  | 7, 5 => 0xbb0ccadcba4e8a93b9b416a7b951b987b8d73c9cb8c18decb89a4bd5b8342741b7abe818b78e6097b777c4cfb60e8ab9b608be74b5a4d64fb57b861fb56e394bb56d9259b55bb435b5582c3eb53d832fb3cdf45bb3532f07b2df2d80b1522802b12d927fb0b93c27b01905f3afc067caafa095e0ae996afaadc0bf04adb20ffaac16f3faac124d99ac004ad6ab8d39dcab380db9aafffa6caafa63baaa5056b2aa393c06aa1d5a1ca9e43a3ca9de09e9a93de178a8b2df49a84c7657a6f165d1a6d67604a541c22ea5034202a4291be7a3120dc9a2d4b0bba2d128c4a1ff4b3ca0c97d86a0a7deefa060c9f4a01408eb9f73db939ee8402f9d8d93ed9d693aad
  | 7, 6 => 0xd4fca1f7d42cda16d40d082cd3cffe8dd3ba4fddd3407cefd31fd210d202a09cd1b12bfdd1a91410d16ba524d1561b06d0e5aa67d0a00e0cd066fb3cd0364520d008803ecffc8818cf426a46cec6b64cce973472ce708fc6cd3d5fe9cc478247cbedf5bbcbc0b069cb82671bcb6c6a60cb214f4fcadd409ecab5d486c8958e33c861f688c6eca803c6db6c58c67ed741c639b204c639282cc5fc4864c5c6048cc56630fac506b13dc444f3fac3d92b7cc3b495f9c3aba13ac3a682a9c35bdff7c24e5a2fc207bf66c18604b2c1816788c158b9cac11c134cc0b3447cc047c27ec03691f8bf9eb5febf7ad17dbd816734bd67066dbcdc24c8bc1030f8bb907fec
  | 7, 7 => 0xeea940afee9f484bee5c41c7ee587d50ee0f2c2aed853575ed828e9eed7f06a7ec1a55b1ec0c0acfebbf6fd7eba62559eb5b6847eb1ba777eab87239ea3b2c37ea2c7e8ae9d2a346e8bdf12de8b96856e835be74e7e1bd1ee7c77049e776c717e6c04563e5eb0704e5a6d58ae43dce63e40f78fae36cade1e2443485e2269ec9e20b14a5e1e569f4e0f8803fe05786c3de471fb8de096a95dd2a1c6bdd008157dc4ff650dc3ecb7bdc2f9540dc223d35dc1e7956dc185a64db8b9fa6db8828b0db57c61adb126aabdae8fa02da706628d8c02ba6d8b3a6c1d833a1aad7d4e6b9d7bc4b67d7a57b10d74b9fccd739dc77d6cee20ad654ba97d61d80a7d5810646
  | 7, 8 => 0xffc39132ffa51c9eff369054fde618fefdb3b671fd8d0b63fd3cf676fd03d696fcd3c5d1fc0005e5fbdb7062fb48ea22fb44f4a7fb3647f0f9fde3c6f8b10098f86e9ce7f84907b6f822de5cf7aedcd5f766e720f748b841f6be1b59f66241cdf6371d7cf5f49226f5ef30d3f5a8419df3e928d1f1814993f0b3f493f05a6807f0231878efd9d97d
  | 8, 0 => 0x1c4f9d401bfa5e071b458e0c1aea0a4d1ab26ac1194af0fa19056fde18d249fc182316f11795e89715d172871527ed7e13e213d41398ef5013741cbf13172ba712afea60127e084312034bf411aa665d1134d98b1133706110fb98ac1046f544100673930f3fa5900f3ad1d20f0eb80d0f011b9a0d8df5e50d82bce40c96cc030c773f860c6a0e1c0c5d09e50c0d30c80bfe0a830ab35a530a7b81a90a6e173a09de22d108acfdab089092cb07b290a5074f5184072f7f9a069910f8068a02260632ec6405c70dc804d9263804c0635403c5ab72030b9f2e02364b0c0207384501dbcf080151f42a012c9525011ae94c00e490f200e34df100ddf2a30028e6e6
  | 8, 1 => 0x3cecc7523cc69ad73c82caf53c1a0eb13bef7fd43a93fdb639b58883378e462f37839df3375cae67367490733665029135758c3a351f28e73517af45346eef693415ef49340a2dc333fa8a6f33dee00a331bd8e232624d2e321af59831cd2cc2316461b0315793512efde7d02ee480802ecb0af82e8161812e5ad0f42d9c2f0a2c07c3d52b7606152b6edaf12adb030f2a709c1529cf964b29c14690298a64c9292cd5a028d33cda27fbd727277001772629e4ba25ece7b7254a64ef25050bbd2406283b23d66c0123d4433c23c8f7f1237cdf75210bef7d209f67772073dbac20413c611f6c42e51f598dcd1f54e0291f233dd11ebe6d631cf51ab41cb62080
  | 8, 2 => 0x5c99a7b05c09abb45b94ae005b642e405ab1743c5aa50f235a4f1bf45a3189ca5a079d6d59140b1a58d9d4175843cc145709eed656b3b5c655802c59551bf51d54faa4b6547a381d53af9a6d52d9dbb352c743405288adbf51e8ca485146eedb4fb656414f67b15a4f47666b4f3dc68f4f23b3f54ed7a1fb4d654bd94d625a1e4d5b0f1f4d1f0d0a4beff0934b8bd0864ad6c4c949f6a9c14982a83a48729a8747aa8650479eb2bf4729fcca4719203d460f732744cc331244bce07c44a1f912446b0d1e43cfec7243007ac44273a13c4210a9cf41a79311416b83fa40fbaa51404f1c0b3ff68f7c3f565a033ef803273eeef4383d79f0be3d4653de3d421e44
  | 8, 3 => 0x789c2ad67824a817777bd8b3775fe21d7719b25a7703944876f5200b76ce8273769239d875a3384475835276757993917433b9e773f2d574739aba4d738e4b247238ba20723112c2722f1a607014b70e6ff842d26fdeeb236efb5b9c6def1a866ddf9bf86ce1db266c6fb5386c3fb0cc6c21c35c6bdfc9916aad1ab56990f250696c7d4d687be4eb67f995c067c38335670c27f966a83bea668492776673a3f3661c891c65cf86ba657e3cb1650d018564fe0ced63e0daa362e4a824623d59bb61c4ca0961aab76f611f4c9560e2837260de9ed75faa0f485f42f66a5f0070025ec4e5225e76f40d5dfdfb1f5df503545d9313835d2be6265d2251fb5d17cb92
  | 8, 4 => 0x971576b396bfd52d969dce7695f6170295a5e4029575775e948b20549430861d936e5d7d92b76c1d92586433924c0e44916cbbed904481bd8d6196138d217f1f8cf9d90f8bf9ac1f8b485b348b1feaf78af104c38abc432d891d8b7387d44ae6878f7c00878bfb77873ff224869920c38679d8ee866762fa863e8dca85f541f485618e77848e733984515c6282bdd06b82912c53825ef9ea8245fc6c81a0fddb81825f1681544ac5811449ba80f8674380bf2f2980761e007fd0a08c7fc58d287f3218677e66cd0b7e439ce07e1a41d17cd1c3137cc8d37b7c5cd0ed7b34b1e67b0410d47a915ed17a73dcc57a72d5957a4a86af79eed83c79eac4a479925e63
  | 8, 5 => 0xbac7e909ba193071b9a9397fb94a71c2b917cd8fb91526ddb8d96746b89cf869b68da774b5f3d32ab55cf615b4e46663b4ca53c9b359fd8cb31d631cb2c58594b2716118b1969067afe6373aaf29480eaec60e88ae42d19aade48d5aad512624ac905a35ac857047ac03c689ab8343f3aaab0016aa57ed2ba9dcb0daa87d0737a854886da81a4110a7b45779a7325707a6c36e48a641cd3da61d6b52a46ebd41a4219285a3bc95ada2816e63a1f93924a1b7ccb9a08c4c909f8dc5079f7083209ea809f79ddc40279d99e6009d4346a79c2db8489bab54569abe4f199a64342499f3538199eba47299e605dd99d191d898a02c33988a940b9856c76d97c1956c
  | 8, 6 => 0xdf3041e7dd4e61d9dd2676c2dcae7700db8dcdb0db22e5a3da4257a3da3e4308d9ce1a0cd9997548d980a4dad8a178c2d85ec19bd76b586dd744e4e4d5785759d56e1b5dd56a2110d5615f69d4a1fb70d4029aa7d395ba5ad3261dd9d2cc32a8d18f0176d1866965d12c9509cf3c511ccf2bfc21cee4c0d7ce88a557ce092ae1cd75390ecd6a2309ccf611f9cb9ed109cb0bf4d2caada87dca6f605dc92832a7c88e04d1c7b2b977c6961c3bc665ab70c5abd254c57e8c6bc550af1cc520b378c401c7bcc3b48228c28895cfc1c961a3c1a17268bf932072bed389eebeaa9bedbea0b357be46a967be3cff8dbda2c2a9bcb08eaabbec2fc5bbe65413bb73ec4e
  | 8, 7 => 0xff4ee851ff42f187fe02d276fdae81a5fcfd74c7fc481500fbd7cab9fbb805a1fb7f6cb6fb12882dfa8ae9a3fa3b72c5f7e6f7f4f6d70d67f6ba45b7f6b1a46cf65a6128f6318ff3f4ea3e47f4e5aef1f4d53b27f4a87c20f29d48ebf23707acf1714c2bf1551f9cf110d2ecf0fd7c3cf0fa02bdf062e301ef463ff4ed560f72ed4cb68cec49cb77ec02065ceb9a0147eb3a2a73ea35130de9c11186e98d012ee955a311e9310227e90c618ae7b46f4be7919837e6593239e646e807e5b9d19ce4f1973be45009ede2b31bb3e2699555e1b418c1e052c65fe02ff8c6e0197569dffc3c88dfdc66f4
  | 9, 0 => 0xfbb07c3ff98822deebbf6fd7ddcd7784d292fa8ecd087d4bcbc2a3a1c56e85b2be137c31b398956eb2f317faaa179779a31aba40a11191f49222e77085e9baae7b9511f56aa6156163e0daa35c4f4d0e586cdc5d4328eb013f2081f13dd5d1c1343d60ba2efa422715d5932113753dcd06b831c8
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0xe4b1884980f3105410c02386c8a86009443114300c619284980e5085424c06382c9a8601042511430186132821807250c410c02386298860104251143008e0b26a180c101a430c0238629886011c164d4300861b282180470d5350c06084a2286030c6110d300821288a1804301a410c02382c9a8603040590c3008e0b26a18043104028c02088621a60104430943002a1b02a980c3184434c0192ca2126038c45115301
  | 6, 1 => 0x1c4354d4301
  | 7, 0 => 0x308869000000a0188000009014400003240e20100218869000010d048800006c0aa4000003806201001aa6a10000194028804000701440200610d5201003088a9000011801880000092124000021484201001920310080000000000000000000000000000010002c071000000a018804008c18a400000000000100230071000000a45480400000000040036055201000328a10080000000000002a8a84020004894200
  | 7, 1 => 0x3288490000006214800000000000400421092010002c0310080000000004000b22a402002650420100024821008001201880000c622a4000000000002000344a10000118314804004a22a4000026504200003108a90000000000008008c1aa40000451152000019264100801084248000000000000006241620100000000000000e048800002c9a840000314c42000020a821008010c018800008222a4000026504201
  | 7, 2 => 0x1920910080189058800000900c4020006894201002306a9000005904880000090144020025114200001920310000184454800008a22a40200610d5201000b24a10000119250804008c9284000000000000003288490080118154800000b0244000046006201002288a9008000a454800000710a4000062416201003088690080189058800000b01c40200451042000003486100000d535080000070244000004894201
  | 7, 3 => 0x2306a90080000000000002a8a84000045104201002080510000000000008000000000000651092010002c8a90000109410804006a80c40000000000020021809100001884548000000000002006310920000312861000018c45480400070aa40200058122000000000000800d535080400070244020042109201000000000000000000008000000000200314c42000012882100000c903880000629884020001855201
  | 7, 4 => 0x2c821000011831480000c4a184020032412200001b282100800c5410800000001c200006241620000208051008009941080000052124020036406200002302a9000005904880000000000040003806200001288a10080184454804004ca08402006500a200002288a90000012214800004a2084020021484200000000000080195410800008c0aa402000581220100308849000000e35480000849284020000000000
  | 7, 5 => 0x1c8a9008001642480400ca014402003140a200000b2091000001235480000429084020036412200003088690000055250800000000000200620d5200002188a10000059048804000322a4020006904200002188a10080000000008002a8a84020000000000001302a90080000000008004a02c4000041055200000b20910000000000008002a824402003149420000000000008018442480400c422a4020063115200
  | 7, 6 => 0x312861000000000000400c621240000324c8201003288490000189058800008c18a400000000000000230629008001a410804000000000200354d4200001aa8210080000000008000901c4000041085201003120b1008009405880400000000000006514201000aa051000000000000000000000040004806200002108490000016410804000d12840000451152000002c0510000000000008000700c4020015454200
  | 7, 7 => 0x3120b1008000000000800000000000003915200000248a9008001a250804008a22a4020015416200001aa0510080059048800004a2084000002885201003188290000085210804000322a4000000000002001328210000184434804008c1aa40000260552000000000000000163148000042a12402000580a20100000000010010c434800004ca084000000000000001aa4a10080085250804000000000400620d5200
  | 7, 8 => 0x1926410000000000000002c824402000000000000000000000018905880000c221240000164942010000000001000c9320804004a21a4000000000002001302a9008005935080000862084000000000000000000000080104028800006a9a840200424942000001c09100800000000080086a08400004310d201001328210080000000004006c0aa40200620d520100312861008010941080000862084000004806201
  | 7, 9 => 0x94058800000500c40000000000020000007080000d815480000862084000042406201000000000000019038804000001c2000004915200003188490000016410800004a9284000003894200000b26a1008000e410800004a20840200250062000021a051000000000000400c21aa4000000000000000b2091000010c41080400c22124020002909200001aa0b10080118354804000b10a4020036412200
  | 7, 10 => 0x3188490080000038400000d12840000000000020021882100000190388040082a0840000460d520100192849008009525080400071284020016412201003088690000016028800000000000200631092010002c86900000c9250804000720840200250062010002c849000000e02880000c21aa40000611092010001c84900800d91508000064a084020006904200001aa6a1008000000000000820144020000000000
  | 7, 11 => 0x348210080085250800008621a4000046055201002188690000099410800000b01c40000250162010000c2a90000000000008000b0144000004894200003120b10080000000008006281c40000620d520000208429000000e02880400c21aa402006250c200003120b10000016410804000b00c40000265042000002482100000c9028804008612840000314062000001403100800d815480400649904000065504201
  | 7, 12 => 0x210849000010c410800006c82440000058c9201001924a100000c531080000820aa40200028852000002c031008008521080000000000040026504201000248210080016028804000000000400364942000000000001000590488000009014400000000000000192821000000000000400c482c40200324c8201000000000000000000000000921240200415042010001c2a90000098154800008c00c400004300a200
  | 7, 13 => 0x30884900000c50488000009014402004310d201001328210080000000008008a20840000038d520100192051000000e214804004ca08400000590c2000032884900000d541080000c41aa402006250c201000aa2a10080000000008002c9a84000062416201002300310080189430800000b02440000354062010000c429008000000000000c622a40000365042000002c0710080055250804004ca084020004894201
  | 7, 14 => 0x1c4a1000010c410804006a814400002605520000328849008018c4548040007208400001641220100128031000000000000000000000020025114200000000000000055048800000b10a4000061115200000000000100000000000008421240200000000020018a621008018c45480400000000040026055201001b24a10080118154800000b024400000000000200000000010005502880400862084020035494200
  | 7, 15 => 0x1288a10080000000008002a8a84000000000002003088a90080188354804000701440000610d5200000aa0b100800190388040000000000000390d20000000000000018c424804000000000200164d4201002302a9008001604880400c422a400006111520100000000000000e424800000500c40000058c9200001b02a9000010d018800008a2084020063109200002188210000194424804004a9284000042406200
  | 7, 16 => 0x3188490080000000000000000000200058062000012a4a1008000e250804000c81c402002650420000024821000000000000000c422a4020000000000000000000000000038400006499040000634162000001c821008000e01880000c622a4000025006201001aa0b10000094454804006c0aa400006500a200003108a9008010541080000429084000041115201000246a9008001221480400000000040000000002
  | 7, 17 => 0xc482c4000000000000
  | 8, 0 => 0xb08000000150404000010a2020000000001000000908080000048400000001c200000001610000000420808000041040400000000020000094101000000000000000028404000001c200000000a100000004a08000000410404000000000200000061000000086880000003204000000000002000001210100000070800000041040000002082000000012101000000000000000000000000000c200000010c100
  | 8, 1 => 0xb0800000035040000001282000000000000000004a080000000000080000014202000000e100000000b0800000000000400002082000000094101000004a08000000454400000002c20200000061000000086080800002544000000192202000000a100000000b08080000000004000000000400001041010000009080800000000040000000000000000e100000008208000000250404000000c2000000109100
  | 8, 2 => 0x6408080000324400000000000400000d5100000000908000000430404000001c2000000000000000000908000000350404000000000400000161000000005080000002504040000024200000009510100000030800000000000400001922020000000002000000000080000410404000001420200001141010000042880000000484000000014200000010c100000000000100000434404000002c2020000084100
  | 8, 3 => 0x8000041040400000000040000000002000000b0800000001840000000000000000000001000000908000000000000000000000000000161010000000000000000584000000024200000000610000000070808000005840000001aa2000000094100000000b08080000454400000001c200000000000000000050808000000000800002082000000105100000000b08080000350404000000c2020000055101
  | 8, 4 => 0x8a8808000002840400000aa2000000006100000008608000000410404000000c2000000012100000006a88000000048404000002c2020000006101000002a880000003244000000000000000000e10100000820800000025040400000000040000108100000008488080000250404000020a2020000006101000000708000000000008000001420000000000000000082080800000000000000000002000000a100
  | 8, 5 => 0x860800000001840400001282000000006100000000000100000000008000001420200000d51010000086080800004104000000000004000000e101000008a08000000410400000021a2000000016100000008408080000028400000001c200000000a101000000908080000018404000001c202000000e1000000064080000000184040000014202000000e10000000428800000025040400000000040000000002
  | 8, 6 => 0x508000000000000000021820000000c9100000000508000000350400000000c200000000000000000000010000043040400000000040000016101000000000000000000000000002c20200000c8101000000708080000214404000001c20000000000000000086880800003104000000208202000001210000000868800000015440400000000040000094100000000000000000254400000000000200000c8101
  | 8, 7 => 0xb0808000025440400002082020000000002000004a080800004144000000024202000000000200000000008000025440000000000000000006101000000308000000424400000001c202000000000200000820808000031040400000000000000016101000000908000000000000000012820000000121000000003080800000000080000188202000000e100000008408000000210400000018a2020000114101
  | 8, 8 => 0x10000041040000000000000000000001000000508080000410404000000000400000d4101000004a080800004244040000208200000000e10100000070800000004840400000242000000012100000000b0800000021040400000aa2020000000000000000b080000000384000000128202000000e1010000003080000000584040000000004000000a10000000648808000003840000002122000000105100
  | 8, 9 => 0x820808000002840400000aa2000000000002000000000080000028400000020a2020000006100000004a0808000002840400001aa20000000121010000005080000000584000000000000000010810000000050808000003840400001282020000000002000000908000000314400000018a200000000a101000008a88000000000004000012820200000d5101000008488080000410404000000c2020000094100
  | 8, 10 => 0xb08000000420404000001c2020000016100000002a080000001504000000000004000009410000000030808000003840400002082020000006101000008a0800000025040000002082000000012100000000000080000150404000002c20200000c5101000000000080000410400000002420200000c8100000004a8808000003840000000242020000085100000000908000000018404000002c202000000e101
  | 8, 11 => 0x10000015440000001282000000054101000008688000000000008000000000200000121000000042080000000184000000190202000000e1010000042880800000000080000208200000009410000000648800000015440400000142000000006101000000000000000000004000020820000000d510100000030800000005840400000142000000000002000000908080000310400000001c2020000016101
  | 8, 12 => 0xb080000003244040000000000000010d101000008a0800000005840000001aa202000010410100000090808000000000400000000000000012101000000b080000004244040000188202000000a100000000708000000250400000000000200000161000000007080000000000040000208200000000000000000848800000001840000000142000000094100000008a08080000000008000000c2000000000002
  | 8, 13 => 0x8408080000000004000001c2020000006101000004a080800000284040000128200000000610000000000000000042440400000142020000000000000000000080000018404000020a202000000000200000090808000031440000002082000000094101000000b08000000048404000012820000000000010000042880800002104040000000002000010410000000050800000004840400000000040000094101
  | 8, 14 => 0x310400000018a20000000c5101000000b08080000410404000001c202000001210000000070800000001840400001282000000104101000000308000000000008000010a2000000094100000000508000000454400000000c2020000104100000000308000000028400000002c200000010410000000090800000003840400000000040000012100000000000100000028404000002c2020000000002
  | 8, 15 => 0x2000000a101000006a08000000028404000022a2020000006101000000908080000250404000002c200000009410000000000008000045440400000242000000104101000000000100000028400000000000400001041000000007080000004544040000000000000000a10000000000008000025040400000a8200000000e101
  | 9, 0 => 0x100000000008000000000000000000020000000000000000000080000000000000000000200000000000000000000800000000000000000002000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000800000000040000000000000000000100000000008000000000000000000000000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 1 => checkCutEntry dom_125 roots_125 9 s ws hint
  | 2 => checkCutEntry dom_119 roots_119 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 41 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 66 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 66 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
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
private theorem z7_560 : ∀ i, 560 ≤ i → i < 568 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 8 560 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 568 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)) (range_split (range_split z7_208 z7_224) (range_split z7_240 (range_split z7_256 z7_272))))) (range_split (range_split (range_split (range_split z7_288 z7_304) (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 (range_split z7_400 z7_416)))) (range_split (range_split (range_split z7_432 z7_448) (range_split z7_464 z7_480)) (range_split (range_split z7_496 z7_512) (range_split z7_528 (range_split z7_544 z7_560))))))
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
private theorem z8_416 : ∀ i, 416 ≤ i → i < 428 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 12 416 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 428 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)))) (range_split (range_split (range_split z8_208 (range_split z8_224 z8_240)) (range_split (range_split z8_256 z8_272) (range_split z8_288 z8_304))) (range_split (range_split z8_320 (range_split z8_336 z8_352)) (range_split (range_split z8_368 z8_384) (range_split z8_400 z8_416)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 32 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 7 → Bool) : Bool := (340282304879717447996580517316711677952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [10, 3]⟩, ⟨.and, [10, 11]⟩, ⟨.and, [13, 2]⟩, ⟨.or, [12, 9]⟩, ⟨.or, [14, 6]⟩, ⟨.and, [15, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_110894__k11_aux

theorem PEqualNP.Outside.V_meta_110894__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282304879717447996580517316711677952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282304879717447996580517316711677952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_110894__k11_aux.upper, PEqualNP.Outside.V_meta_110894__k11_aux.lower⟩
